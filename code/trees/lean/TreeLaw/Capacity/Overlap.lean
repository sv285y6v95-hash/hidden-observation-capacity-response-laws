module

public import TreeLaw.Capacity.Encoder
public import TreeLaw.Finite.BoundedDifferences
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Two distinct d-sets are jointly visible with probability at most q p.
For the sum over all possible partners, the powerset expansion of a
product avoids any constants depending on n.
-/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ}

namespace Setting
variable (A : Setting V d r)

def overlap (e f : Edge V d) := A.masks.pr fun S => sees S e ∧ sees S f
def budget := exp (d + (Fintype.card V : ℝ) * A.p)

theorem q_pos : 0 < A.q := pow_pos A.pos _
theorem budget_pos : 0 < A.budget := exp_pos _

theorem overlap_eq (e f : Edge V d) :
    A.overlap e f = A.p ^ (e.val ∪ f.val).card := by
  rw [← A.mask_include,coe_union]
  simp only [overlap,sees,Set.union_subset_iff]

theorem overlap_nn (e f : Edge V d) : 0 ≤ A.overlap e f :=
  (A.masks.pr_mem _).1

theorem overlap_le {e f : Edge V d} (ne : e ≠ f) :
    A.overlap e f ≤ A.q * A.p := by
  have lt : e.val ⊂ e.val ∪ f.val := by
    refine ⟨subset_union_left,fun h => ne (Subtype.ext ?_)⟩
    exact (eq_of_subset_of_card_le (subset_union_right.trans h)
      (by rw [e.property,f.property])).symm
  have card := card_lt_card lt
  rw [e.property] at card
  rw [A.overlap_eq,q,← pow_succ]
  exact pow_le_pow_of_le_one A.pos.le A.lt.le card

theorem overlap_row (e : Edge V d) :
    ∑ f : Edge V d, A.overlap e f ≤ A.q * A.budget := by
  let g (i : V) := if i ∉ e.val then A.p else 1
  have gn (i) : 0 ≤ g i := by unfold g; split; exact A.pos.le; exact zero_le_one
  have factor (f : Edge V d) : A.overlap e f = A.q * ∏ i ∈ f.val, g i := by
    have gprod : ∏ i ∈ f.val, g i = A.p ^ (f.val \ e.val).card := by
      rw [sdiff_eq_filter,← prod_const,prod_filter]
    have dis : Disjoint e.val (f.val \ e.val) :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
    rw [gprod,A.overlap_eq,q,← pow_add,← union_sdiff_self_eq_union (s := e.val) (t := f.val),
      card_union_of_disjoint dis,e.property]
  have sum_g : ∑ i, g i ≤ d + (Fintype.card V : ℝ) * A.p := by
    have eq : ∑ i, hit (i ∈ e.val) = (d : ℝ) := by rw [hit_sum]; simp [e.property]
    calc
      _ ≤ ∑ i, (hit (i ∈ e.val) + A.p) := by
        apply sum_le_sum
        intro i _
        by_cases h : i ∈ e.val <;> simp [g,h,A.pos.le]
      _ = _ := by rw [sum_add_distrib,eq]; simp
  simp_rw [factor]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ A.q_pos.le
  calc
    _ = ∑ t ∈ univ.image (fun f : Edge V d => f.val), ∏ i ∈ t, g i := by
      rw [sum_image (fun _ _ _ _ h => Subtype.ext h)]
    _ ≤ ∑ t ∈ (univ : Finset V).powerset, ∏ i ∈ t, g i :=
      sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_powerset.mpr (subset_univ _))
        (fun _ _ _ => prod_nonneg fun i _ => gn i)
    _ = ∏ i, (1 + g i) := (prod_one_add _).symm
    _ ≤ ∏ i, exp (g i) := prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (gn i))
      (fun i _ => by rw [add_comm]; exact add_one_le_exp _)
    _ ≤ _ := by rw [← exp_sum,budget,exp_le_exp]; exact sum_g

def sensitivity (J : Finset (Edge V d)) (f : Edge V d) :=
  ∑ e ∈ J, if e = f then 0 else A.overlap e f

theorem sens_nonneg (J : Finset (Edge V d)) (f : Edge V d) :
    0 ≤ A.sensitivity J f := by
  apply sum_nonneg
  intro e _
  split
  · exact le_rfl
  · exact A.overlap_nn _ _

theorem sens_le (J : Finset (Edge V d)) (f : Edge V d) :
    A.sensitivity J f ≤ J.card * (A.q * A.p) := by
  unfold sensitivity
  refine (sum_le_sum (g := fun _ => A.q * A.p) ?_).trans_eq (by simp)
  intro e _
  split
  · exact mul_nonneg A.q_pos.le A.pos.le
  · next h => exact A.overlap_le h

theorem sens_sum (J : Finset (Edge V d)) :
    ∑ f, A.sensitivity J f ≤ J.card * (A.q * A.budget) := by
  unfold sensitivity
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => A.q * A.budget) ?_).trans_eq (by simp)
  intro e _
  apply le_trans _ (A.overlap_row e)
  apply sum_le_sum
  intro f _
  split
  · exact A.overlap_nn _ _
  · exact le_rfl

theorem sens_sq (J : Finset (Edge V d)) :
    ∑ f, (A.sensitivity J f)^2 ≤ (J.card : ℝ)^2 * A.q^2 * A.p * A.budget := by
  have nn : 0 ≤ (J.card : ℝ) * (A.q * A.p) :=
    mul_nonneg (by positivity) (mul_nonneg A.q_pos.le A.pos.le)
  calc
    _ ≤ J.card * (A.q * A.p) * ∑ f, A.sensitivity J f := by
      rw [mul_sum]
      exact sum_le_sum fun f _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (A.sens_le J f) (A.sens_nonneg J f)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (A.sens_sum J) nn).trans_eq (by ring)

end Setting
end TreeLaw.Capacity
