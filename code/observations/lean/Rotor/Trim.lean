import Rotor.Cyclic
/-! Decision and channel identities for the circulation example. The finite
optimization is pointwise on a transcript. It therefore also bounds each
branch of a decision tree after the chart has been observed. -/
namespace Rotor.Trim
open Rotor.Cyclic
/-- Cleared squared parity bias when z cells are erased, t are ternary.
    The common denominator is 9^t. Repair i erased cells and j ternary cells. -/
def earned (z i j : Nat) := if z ≤ i then 9 ^ j else 0
def best (z t r : Nat) := if z ≤ r then 9 ^ (t - (z+t-r)) else 0

theorem upper (z t r i j : Nat) (budget : i+j ≤ r) (feasible : j ≤ t) :
    earned z i j ≤ best z t r := by
  unfold earned best
  split
  · rw [ite_eq_left (by omega)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.zero_le _

theorem attain (z t r : Nat) :
    ∃ i j, i ≤ z ∧ j ≤ t ∧ i+j ≤ r ∧ earned z i j = best z t r := by
  refine ⟨min z r,min t (r-z),by omega,by omega,by omega,?_⟩
  unfold earned best
  split <;> split
  · rw [show min t (r-z) = t-(z+t-r) by omega]
  · omega
  · omega
  · rfl

/-- The post-trimming deficit counts required by the two-character coupling.
If D initially defective cells are joined by K new defects then the number
of extra surviving defects is exactly min(K,(D+K-r)₊). -/
theorem extra (d k r : Nat) : (d+k-r)-(d-r) = min k (d+k-r) := by omega

theorem gap (d k r weak all : Nat) (hweak : d-r ≤ weak) (hb : weak ≤ all)
    (ha : d+k-r ≤ all) :
    9^(d-r) * 2^(min k (d+k-r)) ≤ 9^weak * 2^(all-weak) := by
  have h : min k (d+k-r) ≤ (weak-(d-r)) + (all-weak) := by omega
  have t := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [Nat.pow_add] at t
  refine Nat.le_trans (Nat.mul_le_mul_left _ t) ?_
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have h2 : 2^(weak-(d-r)) ≤ 9^(weak-(d-r)) :=
    Nat.pow_le_pow_left (by decide) _
  refine Nat.le_trans (Nat.mul_le_mul_left _ h2) ?_
  rw [← Nat.pow_add,show d-r+(weak-(d-r)) = weak by omega]
  exact Nat.le_refl _

/-- At one half, all single-cell weights are counts of masks. -/
def weighted (xs : List (Nat × Nat)) (f : Nat → Nat) :=
    (xs.map fun a => a.2*f a.1).sum
def joint (xs : List (Nat × Nat)) (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => weighted xs (fun i => f i * joint xs f n)
theorem factor (xs : List (Nat × Nat)) (f : Nat → Nat) (a : Nat) :
    weighted xs (fun i => f i * a) = weighted xs f * a := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    simp only [weighted,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.add_mul,Nat.mul_assoc]
theorem factorJoint (xs : List (Nat × Nat)) (f : Nat → Nat) (m : Nat) :
    joint xs f m = (weighted xs f)^m := by
  induction m with
  | zero => simp [joint]
  | succ n ih => rw [joint,factor,ih,Nat.pow_succ,Nat.mul_comm]

def half := supportKeys.zip (counts 1)
theorem from_all_masks (m : Nat) :
   joint half quality9 m * 12288^m = 12145^m * (9*65536)^m := by
  have localRate : weighted half quality9 * 12288 = 12145 * (9*65536) := by
    unfold half
    rw [at_half]
    decide +kernel
  rw [factorJoint,← Nat.mul_pow,localRate,Nat.mul_pow]

/-- Algebra of the comparison simulation. Here h is the envelope of the
absolute bias b. Clearing denominators makes the identity valid at h=0. -/
theorem simulate {R : Type} [Lean.Grind.CommRing R] (h b : R) :
    (1+h)*(h+b) + (1-h)*(h-b) = 2*h*(1+b) ∧
    (1-h)*(h+b) + (1+h)*(h-b) = 2*h*(1-b) := by grind

/-- Conditional weights for both hypotheses are nonnegative. -/
theorem kernel_weights (h b : Int) (lo : -h ≤ b) (hi : b ≤ h) :
    0 ≤ h+b ∧ 0 ≤ h-b ∧ (h+b)+(h-b)=2*h := by omega

end Rotor.Trim
