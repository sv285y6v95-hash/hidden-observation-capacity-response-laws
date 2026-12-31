module

public import TreeLaw.Capacity.Influence

/-!
A uniform two-sided estimate for j fixed active coordinates. We
integrate the conditional miss probability over the whole flag cube.
This avoids discarding any exceptional flag arrays and multiplying a
tail error by the number of j-tuples.
-/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity

theorem exp_average {Ω : Type} [Fintype Ω] (P : Dist Ω) (f : Ω → ℝ) :
    exp (P.E f) ≤ P.E (fun x => exp (f x)) := by
  let a := P.E f
  have point (x) : (f x - a + 1) * exp a ≤ exp (f x) := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le)
    rw [← exp_add,sub_add_cancel]
  have := P.mono point
  rw [Dist.mul_right,Dist.add,Dist.sub,Dist.const,Dist.const] at this
  simpa [a] using this

theorem miss_upper (n : ℕ) {x : ℝ} (hi : x ≤ 1) :
    (1-x)^n ≤ exp (-(n : ℝ)*x) := by
  rw [neg_mul,← mul_neg,exp_natCast_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith [add_one_le_exp (-x)]) _

theorem miss_lower (n : ℕ) {x : ℝ} (hi : x ≤ 1/2) :
    exp (-(n : ℝ)*(x+2*x^2)) ≤ (1-x)^n := by
  rw [neg_mul,← mul_neg,exp_natCast_mul]
  refine pow_le_pow_left₀ (exp_pos _).le ?_ _
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have nn : 0 ≤ 1-x := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) nn)
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

variable {V : Type} [Fintype V] {d r : ℕ}
namespace Setting
variable (A : Setting V d r) (n : ℕ) (J : Finset (Edge V d))

def conditionalMiss := (Cube.fair (Edge V d)).E fun z => (1 - A.unionRate J z)^n

def lowerErr (j : ℕ) := (n : ℝ) * (A.error j + 2*(j*A.q)^2)
def upperErr (j : ℕ) := (n : ℝ) * A.error j +
  (n : ℝ)^2 * ((j : ℝ)^2 * A.q^2 * A.p * A.budget)/8

theorem conditional_lower (small : (J.card : ℝ)*A.q ≤ 1/2) :
    exp (-(n : ℝ)*(J.card * A.theta) - A.lowerErr n J.card) ≤ A.conditionalMiss n J := by
  let P := Cube.fair (Edge V d)
  let f (z) := -(n : ℝ) * (A.unionRate J z + 2 * (J.card * A.q)^2)
  calc
    _ ≤ exp (P.E f) := by
      rw [exp_le_exp]
      unfold f
      rw [Dist.mul,Dist.add,Dist.const]
      have u := (abs_le.mp (A.union_mean J)).2
      unfold lowerErr P
      nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ _ := by
      apply (exp_average P f).trans
      apply Dist.mono
      intro z
      have u := A.union_le J z
      apply le_trans _ (miss_lower n (u.trans small))
      rw [exp_le_exp]
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (Nat.cast_nonneg _))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (A.union_nn J z) u 2) (by norm_num))

theorem conditional_upper :
    A.conditionalMiss n J ≤ exp (-(n : ℝ)*(J.card * A.theta) + A.upperErr n J.card) := by
  let P := Cube.fair (Edge V d)
  let f (z) := -(n : ℝ) * A.unionRate J z
  let c (i) := (n : ℝ) * A.sensitivity J i
  have lip (i z) : |f z - f (Cube.flip i z)| ≤ c i := by
    unfold f c
    rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (A.union_lip J i z) (by positivity)
  calc
    _ ≤ P.E (fun z => exp (f z)) := Dist.mono P
      fun z => miss_upper n (show A.unionRate J z ≤ 1 from (Dist.pr_mem _ _).2)
    _ ≤ _ := by
      apply (Cube.mgf f c lip).trans
      rw [exp_le_exp]
      unfold f c
      rw [Dist.mul]
      simp only [mul_pow,← mul_sum]
      have lo := (abs_le.mp (A.union_mean J)).1
      have sq := A.sens_sq J
      unfold upperErr
      nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left sq (sq_nonneg (n : ℝ))]

end Setting
end TreeLaw.Capacity
