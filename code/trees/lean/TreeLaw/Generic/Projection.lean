module

public import TreeLaw.Generic.Specialize

/-! Two tests on the first branch. Keeping its top activity alone tests
    whether it is active. Removing the whole branch reads the remaining
    forest. These tests are proof devices, not extra observations. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Generic.Forest

def params (F : Forest) : Set ℝ := {x | x ∈ F.acts}
def Regular (F : Forest) := F.acts.Nodup ∧ Free F.params

variable {m : Model} {a p x y z : ℝ} {F C R : Forest} {S : Set ℝ} {φ : ℝ → ℝ}

theorem vars : x ∈ (cons a p C R).params ↔ x = a ∨ x ∈ C.params ∨ x ∈ R.params := by
  simp only [params,acts,Set.mem_ofPred_eq,List.mem_cons,List.mem_append]

theorem Regular.split (g : (cons a p C R).Regular) :
    a ∉ C.params ∧ a ∉ R.params ∧ Disjoint C.params R.params ∧
      C.Regular ∧ R.Regular := by
  have n := g.1
  simp only [acts,List.nodup_cons,List.mem_append,not_or,List.nodup_append] at n
  exact ⟨n.1.1,n.1.2,Set.disjoint_left.mpr fun _ hu hv => n.2.2.2 _ hu _ hv rfl,
    ⟨n.2.1,g.2.mono (fun _ h => vars.mpr (.inr (.inl h)))⟩,
    ⟨n.2.2.1,g.2.mono (fun _ h => vars.mpr (.inr (.inr h)))⟩⟩

/-- Uniformly keep or suppress every activity in an entire subforest. -/
theorem project (hf : F.sound) (sub : F.params ⊆ S) (b : Bool)
    (act : ∀ i ∈ F.params, φ i = if b then i else 0) (hx : x ∈ F.vals m) :
    Spec S φ x (if b then x else m.base) := by
  induction F generalizing x with
  | nil =>
    simp only [vals,mem_singleton] at hx
    subst x
    simpa using (Spec.base (S := S) (φ := φ) m)
  | cons a p C R ih jh =>
    have L : C.params ⊆ (cons a p C R).params := fun _ h => vars.mpr (.inr (.inl h))
    have T : R.params ⊆ (cons a p C R).params := fun _ h => vars.mpr (.inr (.inr h))
    have A : a ∈ (cons a p C R).params := vars.mpr (.inl rfl)
    have iC {u} (hu : u ∈ C.vals m) := ih hf.2.2.2.1 (L.trans sub) (fun i h => act i (L h)) hu
    have iR {v} (hv : v ∈ R.vals m) := jh hf.2.2.2.2 (T.trans sub) (fun i h => act i (T h)) hv
    rcases at_cons.mp hx with r | ⟨u,hu,v,hv,rfl⟩
    · exact iR r
    · have var := Spec.var (φ := φ) (sub A)
      rw [act _ A] at var
      have vx := valid hf.2.2.2.1 hu
      have sv := Spec.emit m var (iC hu) hf.1.le (by split; exact hf.1.le; exact le_rfl)
        vx (by split; exact vx; exact m.valid_base)
      have ss := Spec.op m sv (iR hv)
      cases b <;> simpa using ss

def mark (a i : ℝ) := if i = a then i else 0
def keep (R : Forest) (i : ℝ) := if i ∈ R.params then i else 0

theorem off_mark (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
    (hy : y ∈ R.vals m) :
    Spec (cons a p C R).params (mark a) y m.base := by
  apply project (b := false) h.2.2.2.2 (fun _ e => vars.mpr (.inr (.inr e))) _ hy
  intro i hi
  have ne : i ≠ a := fun e => g.split.2.1 (e ▸ hi)
  simp [mark,ne]

theorem signal_mark (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
    (hx : x ∈ C.vals m) :
    Spec (cons a p C R).params (mark a) (m.emit a x) (m.emit a m.base) := by
  have v := Spec.var (φ := mark a) (show a ∈ (cons a p C R).params from vars.mpr (.inl rfl))
  simp only [mark,ite_true] at v
  refine Spec.emit m v ?_ h.1.le h.1.le (valid h.2.2.2.1 hx) m.valid_base
  apply project (b := false) h.2.2.2.1 (fun _ e => vars.mpr (.inr (.inl e))) _ hx
  intro i hi
  have ne : i ≠ a := fun e => g.split.1 (e ▸ hi)
  simp [mark,ne]

theorem on_mark (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
    (hx : x ∈ C.vals m) (hy : y ∈ R.vals m) :
    Spec (cons a p C R).params (mark a) (m.op (m.emit a x) y) (m.emit a m.base) := by
  simpa using Spec.op m (signal_mark h g hx) (off_mark h g hy)

theorem off_keep (h : (cons a p C R).sound) (hy : y ∈ R.vals m) :
    Spec (cons a p C R).params (keep R) y y := by
  apply project (b := true) h.2.2.2.2 (fun _ e => vars.mpr (.inr (.inr e))) _ hy
  intro i hi
  simp [keep,hi]

theorem signal_keep (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
    (hx : x ∈ C.vals m) :
    Spec (cons a p C R).params (keep R) (m.emit a x) m.base := by
  have v := Spec.var (φ := keep R) (show a ∈ (cons a p C R).params from vars.mpr (.inl rfl))
  have k : keep R a = 0 := ite_eq_right g.split.2.1
  rw [k] at v
  have den : Spec (cons a p C R).params (keep R) x m.base := by
    apply project (b := false) h.2.2.2.1 (fun _ e => vars.mpr (.inr (.inl e))) _ hx
    intro i hi
    have no := Set.disjoint_left.mp g.split.2.2.1 hi
    simp [keep,no]
  simpa using Spec.emit m v den h.1.le le_rfl (valid h.2.2.2.1 hx) m.valid_base

theorem on_keep (h : (cons a p C R).sound) (g : (cons a p C R).Regular)
    (hx : x ∈ C.vals m) (hy : y ∈ R.vals m) :
    Spec (cons a p C R).params (keep R) (m.op (m.emit a x) y) y := by
  simpa using Spec.op m (signal_keep h g hx) (off_keep h hy)

end TreeLaw.Generic.Forest
