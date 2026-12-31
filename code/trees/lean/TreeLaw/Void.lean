module

public import TreeLaw.Poisson
public import Mathlib.Data.Nat.Choose.Basic

/-!
The probability of no missed coordinates. Keep the truncation order fixed
until after taking the limit in the sample size. This avoids any interchange
of an infinite sum with a sequence of changing probability laws.
-/
@[expose] public section
noncomputable section
open Finset Filter Topology

namespace TreeLaw.Void

def decode {E : Type} [DecidableEq E] (base : E → Bool) (A : Finset E) (e : E) : Bool :=
  if e ∈ A then !(base e) else base e

/-- A default is flipped precisely on reported active coordinates. -/
theorem success_iff {E : Type} [DecidableEq E] (base : E → Bool)
    (active reported : Finset E) (valid : reported ⊆ active) :
    decode base reported = decode base active ↔ (active \ reported).card = 0 := by
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro ok e he
    by_contra hn
    have same := congrFun ok e
    cases hb : base e <;> simp [decode,he,hn,hb] at same
  · intro sub
    exact congrArg (decode base) (Finset.Subset.antisymm valid sub)

def cut (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1 : ℝ)^j * n.choose j

lemma cut_zero (k : ℕ) : cut 0 k = 1 := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [cut, sum_range_succ, ← cut, ih, Nat.choose_zero_succ]
    simp

lemma cut_succ (n k : ℕ) : cut (n+1) k = (-1 : ℝ)^k * n.choose k := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [cut, sum_range_succ, ← cut, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

lemma signs (n k : ℕ) :
    cut n (2*k+1) ≤ (if n = 0 then 1 else 0) ∧
    (if n = 0 then 1 else 0) ≤ cut n (2*k) := by
  cases n with
  | zero => simp [cut_zero]
  | succ n =>
    rw [cut_succ, cut_succ, pow_succ, pow_mul]
    simp

def binomial (w : ℕ → ℝ) (N j : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), w n * n.choose j

def partialMass (w : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1 : ℝ)^j * binomial w N j

theorem swap (w : ℕ → ℝ) (N k : ℕ) :
    partialMass w N k = ∑ n ∈ range (N+1), w n * cut n k := by
  simp only [partialMass, binomial, cut, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem bonferroni (w : ℕ → ℝ) (N k : ℕ) (pos : ∀ n, 0 ≤ w n) :
    partialMass w N (2*k+1) ≤ w 0 ∧ w 0 ≤ partialMass w N (2*k) := by
  have id0 : (∑ n ∈ range (N+1), w n * (if n = 0 then 1 else 0)) = w 0 := by
    simp
  rw [swap,swap]
  constructor
  · exact (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (signs n k).1 (pos n)).trans_eq id0
  · exact id0.symm.trans_le (sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (signs n k).2 (pos n))

/-- The finite support bound N may grow arbitrarily quickly. -/
theorem binomial_to_void (w : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (μ : ℝ)
    (pos : ∀ i n, 0 ≤ w i n)
    (mom : ∀ j : ℕ, Tendsto (fun i => binomial (w i) (N i) j) atTop
      (𝓝 (μ^j / j.factorial))) :
    Tendsto (fun i => w i 0) atTop (𝓝 (Real.exp (-μ))) := by
  let term (j : ℕ) := (-μ)^j / (j.factorial : ℝ)
  have series : HasSum term (Real.exp (-μ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-μ)
  have finite (k : ℕ) : Tendsto (fun i => partialMass (w i) (N i) k) atTop
      (𝓝 (∑ j ∈ range (k+1), term j)) := by
    unfold partialMass
    apply tendsto_finsetSum
    intro j _
    have idt : term j = (-1 : ℝ)^j * (μ^j / j.factorial) := by
      unfold term
      rw [← mul_div_assoc, ← mul_pow, neg_one_mul]
    rw [idt]
    exact (mom j).const_mul _
  obtain ⟨below,above⟩ := tendsto_order.mp series.tendsto_sum_nat
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := eventually_atTop.1 (below a ha)
    have eventuallyAbove := (tendsto_order.mp (finite (2*r+1))).1 a (hr (2*r+1+1) (by omega))
    exact eventuallyAbove.mono fun i hi => hi.trans_le (bonferroni _ _ r (pos i)).1
  · intro b hb
    obtain ⟨r,hr⟩ := eventually_atTop.1 (above b hb)
    have eventuallyBelow := (tendsto_order.mp (finite (2*r))).2 b (hr (2*r+1) (by omega))
    exact eventuallyBelow.mono fun i hi => (bonferroni _ _ r (pos i)).2.trans_lt hi

/-- The input is convergence of each fixed factorial moment. No independence
    between missed coordinates is assumed in the passage to the void limit. -/
theorem factorial_to_void (w : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (μ : ℝ)
    (pos : ∀ i n, 0 ≤ w i n)
    (mom : ∀ j : ℕ, Tendsto (fun i =>
      ∑ n ∈ range (N i + 1), w i n * n.descFactorial j) atTop (𝓝 (μ^j))) :
    Tendsto (fun i => w i 0) atTop (𝓝 (Real.exp (-μ))) := by
  apply binomial_to_void w N μ pos
  intro j
  have fj : (j.factorial : ℝ) ≠ 0 := by positivity
  have h := (mom j).div_const (j.factorial : ℝ)
  refine h.congr' (Eventually.of_forall ?_)
  intro i
  simp only [binomial, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

end TreeLaw.Void
