module

public import TreeLaw.Distance
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact coefficients for the sparse product comparison. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Distance
open Finset Real

def poisson (x : ℝ) (j : ℕ) := exp (-x) * (x^j / j.factorial)

lemma series (x : ℝ) : ∑' j : ℕ, x^j / j.factorial = exp x := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

theorem poisson_sum (x : ℝ) : ∑' j, poisson x j = 1 := by
  unfold poisson
  rw [tsum_mul_left, series, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem poisson_empty (x : ℝ) : poisson x 0 = exp (-x) := by simp [poisson]

lemma root_poisson {x : ℝ} (h : 0 ≤ x) (j : ℕ) :
    √(poisson x j) = exp (-x/2) * ((√x)^j / √(j.factorial : ℝ)) := by
  rw [poisson,Real.sqrt_mul (exp_pos _).le,← Real.exp_half,Real.sqrt_div (pow_nonneg h j)]
  have sq : √(x^j) = (√x)^j := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) j),← pow_mul,mul_comm j, pow_mul,
      Real.sq_sqrt h]
  rw [sq]

theorem poisson_affinity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∑' j, √(poisson x j)*√(poisson y j) = exp (-((√x-√y)^2)/2) := by
  have term (j : ℕ) :
      √(poisson x j)*√(poisson y j) =
        exp (-x/2-y/2) * ((√x*√y)^j / (j.factorial:ℝ)) := by
    rw [root_poisson hx, root_poisson hy,show (-x/2-y/2) = -x/2 + -y/2 by ring,
      Real.exp_add,mul_pow,mul_mul_mul_comm,div_mul_div_comm,← pow_two,
      Real.sq_sqrt (by positivity)]
  simp_rw [term]
  rw [tsum_mul_left,series,← Real.exp_add]
  congr 1
  rw [sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  ring

theorem rare_error {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x-(1-exp (-x)) ∧ x-(1-exp (-x)) ≤ x^2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · rw [Real.exp_neg]
    have hi := one_div_le_one_div_of_le (show 0 < x+1 by linarith) (Real.add_one_le_exp x)
    rw [one_div,one_div] at hi
    have aux : (x+1)⁻¹ ≤ x^2 - x + 1 := by
      rw [← one_div,div_le_iff₀ (show 0 < x+1 by linarith)]
      nlinarith only [pow_nonneg hx 3]
    linarith

variable {E : Type} [Fintype E]

/-- A product of binary successes is bounded by the mean log error. -/
theorem product_bound (g a : E → ℝ) {b μ : ℝ} (hb : 0 ≤ b)
    (pos : ∀ i, 0 ≤ g i) (miss : ∀ i, g i ≤ 1-b*exp (a i))
    (mean : ∑ _ : E, μ ≤ ∑ i, a i) :
    ∏ i, g i ≤ exp (-(∑ _ : E, b*exp μ)) := by
  have tangent (i : E) : (a i-μ+1)*exp μ ≤ exp (a i) := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a i-μ)) (Real.exp_pos μ).le).trans
    rw [← Real.exp_add, sub_add_cancel]
  have total : ∑ _ : E, exp μ ≤ ∑ i, exp (a i) := by
    apply le_trans _ (sum_le_sum (s:=univ) fun i _ => tangent i)
    rw [← sum_mul,sum_add_distrib,sum_sub_distrib,add_mul, sum_mul (f:=fun _ : E => (1:ℝ))]
    simp only [one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr mean) (Real.exp_pos _).le)
  have ub (i : E) : g i ≤ exp (-(b*exp (a i))) := (miss i).trans (by
    linarith only [Real.add_one_le_exp (-(b*exp (a i)))])
  apply (prod_le_prod₀ (s:=univ) (fun i _ => pos i) (fun i _ => ub i)).trans
  rw [← Real.exp_sum,Real.exp_le_exp, sum_neg_distrib,neg_le_neg_iff, ← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left total hb

lemma empty_overlap (x y : ℝ) :
    min (poisson x 0) (poisson y 0) = exp (-(max x y)) := by
  rw [poisson_empty,poisson_empty]
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_right (Real.exp_le_exp.mpr (neg_le_neg h))]
  · rw [max_eq_left h,min_eq_left (Real.exp_le_exp.mpr (neg_le_neg h))]

end TreeLaw.Distance
