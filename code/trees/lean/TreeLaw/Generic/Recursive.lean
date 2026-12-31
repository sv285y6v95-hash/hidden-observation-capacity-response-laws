module

public import TreeLaw.Generic.Prices

/-! An unordered inverse. Siblings may be put in any order by adjacent
    exchanges. Node activities are always compared. Retention labels are
    compared when masses as well as the support are observed. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Forest

inductive Reorder : Forest → Forest → Prop where
  | same (F) : Reorder F F
  | swap (a p b q C D R) :
      Reorder (cons a p C (cons b q D R)) (cons b q D (cons a p C R))
  | under (a p C) {R T} : Reorder R T → Reorder (cons a p C R) (cons a p C T)
  | trans {F G H} : Reorder F G → Reorder G H → Reorder F H

/-- Recursively match every child, after bringing its partner to the
    front in the second list. No size, degree, or ordering information
    about the prospective partner is used. -/
inductive Same (paid : Prop) : Forest → Forest → Prop where
  | nil : Same paid nil nil
  | join {a p q C D R T G} :
      Reorder G (cons a q D T) → (paid → p = q) →
      Same paid C D → Same paid R T → Same paid (cons a p C R) G

variable {m : Model} {F G H C D R T : Forest} {a b p q x : ℝ} {paid : Prop}

theorem Reorder.perm (e : Reorder F G) : F.acts.Perm G.acts := by
  induction e with
  | same _ => exact .refl _
  | under a p C _ ih => exact .cons a (ih.append_left _)
  | trans _ _ ih jh => exact ih.trans jh
  | swap a p b q C D R =>
    simp only [acts]
    refine (List.Perm.cons a List.perm_middle).trans ?_
    refine (List.Perm.swap b a _).trans ?_
    refine List.Perm.cons b (List.Perm.trans (List.Perm.cons a ?_) List.perm_middle.symm)
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem Reorder.sound_forward (e : Reorder F G) (h : F.sound) : G.sound := by
  induction e with
  | same _ => exact h
  | under a p C _ ih => exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih h.2.2.2.2⟩
  | trans _ _ ih jh => exact jh (ih h)
  | swap a p b q C D R =>
    obtain ⟨ha,hp,up,hc,hb,hq,uq,hd,hr⟩ := h
    exact ⟨hb,hq,uq,hd,ha,hp,up,hc,hr⟩

theorem Reorder.regular_forward (e : Reorder F G) (h : F.Regular) : G.Regular :=
  ⟨e.perm.nodup_iff.mp h.1,h.2.mono (fun _ m => e.perm.mem_iff.mpr m)⟩

theorem Reorder.expect (e : Reorder F G) (m : Model) (f : ℝ → ℝ) :
    F.avg m f = G.avg m f := by
  induction e generalizing f with
  | same _ => rfl
  | swap a p b q C D R => exact swap_avg a p b q C D R m f
  | under a p C _ ih => simp only [avg,ih]
  | trans _ _ ih jh => exact (ih f).trans (jh f)

theorem expose (h : G.sound) (t : m.indiv (G.vals m) x) :
    ∃ b q D T, Reorder G (cons b q D T) ∧ ∃ u ∈ D.vals m, m.emit b u = x := by
  induction G with
  | nil =>
    have mem := t.1
    rw [vals,mem_singleton] at mem
    exact (t.2.1 mem).elim
  | cons a p C R _ ih =>
    rcases indiv_cases h t with r | y
    · obtain ⟨b,q,D,T,e,u,hu,eq⟩ := ih h.2.2.2.2 r
      exact ⟨b,q,D,cons a p C T,(Reorder.under a p C e).trans (.swap ..),u,hu,eq⟩
    · exact ⟨a,p,C,R,.same _,y⟩

theorem match_first (hf : (cons a p C R).sound) (gf : (cons a p C R).Regular)
    (hg : (cons b q D T).sound) (gg : (cons b q D T).Regular)
    (eq : (cons a p C R).vals m = (cons b q D T).vals m)
    (hx : x ∈ D.vals m) (signal : m.emit b x = m.emit a m.base) :
    a = b ∧ C.vals m = D.vals m ∧ R.vals m = T.vals m := by
  have left := recover_group hf gf (neutral C m)
  have right := recover_group hg gg hx
  rw [eq] at left
  rw [signal, left] at right
  obtain ⟨e,kids⟩ := scale_child hf.2.2.2.1 hg.2.2.2.1 hf.1 hg.1 right
  refine ⟨e,kids,?_⟩
  rw [← recover_rest hf gf (neutral C m),← recover_rest hg gg hx,signal,eq]

theorem identify_regular (hf : F.sound) (gf : F.Regular)
    (hg : G.sound) (gg : G.Regular) (eq : F.vals m = G.vals m)
    (law : paid → ∀ f, F.avg m f = G.avg m f) : Same paid F G := by
  induction F generalizing G with
  | nil =>
    cases G with
    | nil => exact .nil
    | cons a p C R =>
      have z := alone a p R (neutral C m)
      rw [← eq,vals,mem_singleton] at z
      exact (m.active hg.1 m.valid_base z).elim
  | cons a p C R ih jh =>
    have t := pure hf gf (neutral C m)
    rw [eq] at t
    obtain ⟨b,q,D,T,order,x,hx,sig⟩ := expose hg t
    have hk := order.sound_forward hg
    have gk := order.regular_forward gg
    have support := eq.trans (vals_ext hg hk (order.expect m))
    obtain ⟨ab,kids,tail⟩ := match_first hf gf hk gk support hx sig
    subst b
    have prices (yes : paid) := recover_prices hf gf hk gk kids tail
      (fun f => (law yes f).trans (order.expect m f))
    exact .join order (fun yes => (prices yes).1)
      (ih hf.2.2.2.1 gf.split.2.2.2.1 hk.2.2.2.1 gk.split.2.2.2.1 kids
        (fun yes => (prices yes).2.1))
      (jh hf.2.2.2.2 gf.split.2.2.2.2 hk.2.2.2.2 gk.split.2.2.2.2 tail
        (fun yes => (prices yes).2.2))

end TreeLaw.Generic.Forest
