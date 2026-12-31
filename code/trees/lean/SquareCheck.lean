module

import TreeLaw.Inverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Prod
open Finset
#check Finset.sum_lt_sum
#check Finset.sum_le_sum
#check Finset.sum_eq_sum_iff_of_le
#check Finset.sum_congr
#check Finset.sum_mul_sum
#check Finset.sum_mul
#check Finset.mul_sum
#check Fintype.sum_prod_type
#check Set.inter_subset_left
#check Set.subset_inter
#check Set.inter_subset_inter_left
#check Eq.trans
#check IsTrans.trans
#check Function.Injective
#synth Fintype (Set (Fin 3))

/- A two-element chain of feasible sets ∅, {a}, {a,b}. Both experiments
   draw two independent copies of a mask. Each table has denominator 8.
   The nine joint counts have denominator 64. -/
@[expose] public section
namespace SquareCheck

abbrev Mask := Bool × Bool

def code (s : Mask) : Fin 3 := if s.1 then (if s.2 then 2 else 1) else 0
def inter (s t : Mask) : Mask := (s.1 && t.1, s.2 && t.2)
def uniform (_ : Mask) : ℕ := 2
def correlated (s : Mask) : ℕ := if s.1 then 2 else if s.2 then 3 else 1

def table (w : Mask → ℕ) (i j : Fin 3) : ℕ :=
  ∑ s : Mask, ∑ t : Mask, if code s = i ∧ code (inter s t) = j then w s * w t else 0

def marginalB (w : Mask → ℕ) : ℕ := ∑ s : Mask, if s.2 then w s else 0

theorem same_nested_law :
    (∀ s, 0 < uniform s ∧ 0 < correlated s) ∧
    (∑ s, uniform s) = 8 ∧ (∑ s, correlated s) = 8 ∧
    (∀ i j, table uniform i j = table correlated i j) ∧
    marginalB uniform = 4 ∧ marginalB correlated = 5 := by
  decide +kernel

end SquareCheck
