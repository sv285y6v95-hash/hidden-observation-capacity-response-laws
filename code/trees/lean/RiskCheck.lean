module

import TreeLaw.Poisson
import TreeLaw.Distance
import Mathlib.Analysis.SpecialFunctions.Exp
open Real Finset
example (x : ℝ) : exp x = ∑' n : ℕ, x^n / n.factorial :=
  (TreeLaw.Distance.series x).symm
#check Real.exp_sum
theorem RiskCheck.series (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x
example (a x : ℝ) : HasSum (fun n : ℕ => a * (x^n / n.factorial)) (a * exp x) :=
  (RiskCheck.series x).mul_left a
#check Real.exp_half
example (x : ℝ) : √(exp x) = exp (x/2) := (Real.exp_half x).symm
example {x : ℝ} (h : 0 ≤ x) (j : ℕ) : √(x^j) = (√x)^j := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) j), ← pow_mul,
      mul_comm j, pow_mul, Real.sq_sqrt h]
#check Real.sqrt_div
#check Real.exp_sub
#check Real.add_one_le_exp
#check prod_le_prod
#check tsum_mul_left
#check HasSum.tsum_eq
#check sqrt_sq
#check Nat.factorial_pos
#check Real.sqrt_mul
#check Real.one_le_exp
#check Real.exp_neg
#check Finset.sum_nonneg
#check div_le_iff₀
#check Real.sq_sqrt
#check Real.summable_pow_div_factorial
#check Fintype.prod_sum
#check Fintype.prod_sum_type
#check Fintype.prod_option
#check Real.exp_bound'
