module

public import TreeLaw.Square
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The law on masks obtained by tossing one independent coin per element. -/
@[expose] public section
noncomputable section
open Classical Finset

namespace TreeLaw.Nested
variable {α K : Type} [Fintype α] [Field K]

def toss (p : α → K) (S : Set α) : K :=
  ∏ i, if i ∈ S then p i else 1 - p i

namespace toss

def bits (α : Type) : Set α ≃ (α → Bool) where
  toFun A i := decide (i ∈ A)
  invFun x := {i | x i = true}
  left_inv A := by ext; simp
  right_inv x := by funext i; simp

theorem factor (f : α → Bool → K) :
    ∑ S : Set α, (∏ i, f i (decide (i ∈ S))) = ∏ i, (f i true + f i false) := by
  simp_rw [← Fintype.sum_bool]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (bits α) _ _ fun _ => rfl

theorem inclusion (p : α → K) (D : Set α) :
    first (toss p) (fun S => D ⊆ S) = ∏ i ∈ D.toFinset, p i := by
  let f (i : α) (b : Bool) := if b then p i else if i ∈ D then 0 else 1 - p i
  calc
    _ = ∑ S : Set α, ∏ i, f i (decide (i ∈ S)) := by
      unfold first
      apply sum_congr rfl
      intro S _
      by_cases h : D ⊆ S
      · rw [ite_eq_left h]
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [hi,f]
        · have hn : i ∉ D := fun he => hi (h he)
          simp [hi,hn,f]
      · rw [ite_eq_right h]
        obtain ⟨i,hi,hn⟩ := Set.not_subset.mp h
        exact (prod_eq_zero (mem_univ i) (by simp [f,hi,hn])).symm
    _ = _ := by
      rw [factor]
      have he : D.toFinset = univ.filter (· ∈ D) := by ext; simp
      rw [he,prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ D <;> simp [f,hi]

theorem total (p : α → K) : ∑ S, toss p S = 1 := by
  simpa [first] using inclusion p ∅

theorem positive [LinearOrder K] [IsStrictOrderedRing K] (p : α → K)
    (hi : ∀ i, 0 < p i) (lo : ∀ i, p i < 1) (S : Set α) : 0 < toss p S := by
  apply prod_pos
  intro i _
  split
  · exact hi i
  · exact sub_pos.mpr (lo i)

end toss
end TreeLaw.Nested
