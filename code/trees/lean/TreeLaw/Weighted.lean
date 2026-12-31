module

public import TreeLaw.Inverse
/-!
The conditional response of an incoming branch has its largest code D.
At position i the coefficient stores (L/2) times the odds of retention
times the conditional mass at D-i. The common odd L clears denominators.
Positions outside [0,D) vanish. The root uses a fixed virtual incoming edge.
Thus the packet determines its activation probability and scale.
-/
@[expose] public section
noncomputable section
namespace TreeLaw.Weighted
open Polynomial

structure Packet where
  D : ℕ
  pos : 0 < D
  w : Mass
  high : ∀ i ≥ D, w i = 0
  marked : Odd (w 0)

structure Scheme where
  L : ℤ
  odd : Odd L
  inverse : ℕ → ℕ → ℕ

variable (s : Scheme) (a : Packet)
def config : Code := ⟨a.D,a.pos,s.L,s.odd,id,by simp⟩
def poly := (config s a).factor a.w
theorem monic : (poly s a).Monic := Code.monic _ _
theorem irr : Irreducible (poly s a) := Code.eis _ _ a.marked
theorem degree : (poly s a).natDegree = a.D := Code.deg _ _

theorem recover {a b : Packet} (e : Associated (poly s a) (poly s b)) : a = b := by
  have dd : a.D = b.D := by
    rw [← degree s a,← degree s b,eq_of_monic_of_associated (monic _ _) (monic _ _) e]
  cases a with
  | mk D pos f hf of' =>
    cases b with
    | mk E p g hg og =>
      dsimp at dd
      subst E
      let c : Code := ⟨D,pos,s.L,s.odd,id,by simp⟩
      have eq : f = g := c.read_factor hf hg e
      subst g
      rfl

lemma nz₀ : (poly s a).coeff 0 ≠ 0 := by
  have h : a.w 0 ≠ 0 := by have := Int.odd_iff.mp a.marked; omega
  let c := config s a
  change (c.factor a.w).coeff 0 ≠ 0
  rw [Code.coefficient,ite_eq_right c.pos.ne,ite_eq_left c.pos,zero_add]
  exact mul_ne_zero (by decide) (mul_ne_zero h (pow_ne_zero _ c.nz))

def childProd {β : Type} (f : β → Packet) (xs : Multiset β) :=
   (xs.map (fun x => poly s (f x))).prod

theorem nzProd {β : Type} (f : β → Packet) (xs : Multiset β) :
    (childProd s f xs).coeff 0 ≠ 0 := by
  induction xs using Multiset.induction_on with
  | empty => simp [childProd]
  | cons x xs ih =>
    rw [show childProd s f (x ::ₘ xs) = poly s (f x) * childProd s f xs by simp [childProd],
      mul_coeff_zero]
    exact mul_ne_zero (nz₀ _ _) ih

def pull (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range a.D, if s.inverse a.D i = j then a.w i else 0

/-- Normalize the distribution of the sum of the child codes by its mass at zero.
The left side reads the product in reverse coefficient order. -/
def Compatible (p : ℤ[X]) : Prop :=
  ∀ j : ℕ, (if j ≤ p.natDegree then a.w 0 * p.coeff (p.natDegree-j) else 0)
      = s.L ^ j * pull s a j

theorem compare_degree {p q : ℤ[X]} (hp : Compatible s a p) (hq : Compatible s a q)
    (np : p.coeff 0 ≠ 0) : p.natDegree ≤ q.natDegree := by
  by_contra h
  have g := (hp p.natDegree).trans (hq p.natDegree).symm
  rw [ite_eq_left le_rfl,Nat.sub_self,ite_eq_right h] at g
  have h0 := Int.odd_iff.mp a.marked
  exact mul_ne_zero (by omega : a.w 0 ≠ 0) np g

theorem compare {p q : ℤ[X]} (hp : Compatible s a p) (hq : Compatible s a q)
    (np : p.coeff 0 ≠ 0) (nq : q.coeff 0 ≠ 0) : p = q := by
  have d := le_antisymm (compare_degree _ _ hp hq np) (compare_degree _ _ hq hp nq)
  ext i
  by_cases h : i ≤ p.natDegree
  · have e := (hp (p.natDegree-i)).trans (hq (p.natDegree-i)).symm
    rw [← d,ite_eq_left (Nat.sub_le _ _),ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self h] at e
    have h0 := Int.odd_iff.mp a.marked
    exact mul_left_cancel₀ (by omega : a.w 0 ≠ 0) e
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

def Decor : ℕ → Type
  | 0 => Empty
  | h+1 => Packet × Multiset (Decor h)

def label : {h : ℕ} → Decor h → Packet
  | 0, v => nomatch (show Empty from v)
  | _+1, v => v.1

def Legal : {h : ℕ} → Decor h → Prop
  | 0, _ => False
  | h+1, v => Compatible s v.1 (childProd s (@label h) v.2) ∧ ∀ u ∈ v.2, Legal u

/-- Different span, activity and retention at each edge are allowed.
The whole tree of integer distributions is recovered up to all child permutations. -/
theorem identify {h : ℕ} {t u : Decor h} (v : Legal s t) (v' : Legal s u)
    (same : label t = label u) : t = u := by
  induction h with
  | zero => simp [Legal] at v
  | succ h ih =>
    change Packet × Multiset (Decor h) at t u
    obtain ⟨a,xs⟩ := t
    obtain ⟨b,ys⟩ := u
    change a = b at same
    subst b
    change Compatible s a (childProd s (@label h) xs) ∧ ∀ z ∈ xs, @Legal s h z at v
    change Compatible s a (childProd s (@label h) ys) ∧ ∀ z ∈ ys, @Legal s h z at v'
    have eq := compare _ _ v.1 v'.1 (nzProd _ _ _) (nzProd _ _ _)
    unfold childProd at eq
    have rel := UniqueFactorizationMonoid.factors_unique (h := Associated.of_eq eq)
      (by intro z hz
          obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
          exact irr _ _)
      (by intro z hz
          obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hz
          exact irr _ _)
    rw [Multiset.rel_map] at rel
    have e : xs = ys := Multiset.rel_eq.mp (rel.mono (by
      intro x hx y hy assoc
      exact ih (v.2 x hx) (v'.2 y hy) (recover s assoc)))
    rw [e]

end TreeLaw.Weighted
