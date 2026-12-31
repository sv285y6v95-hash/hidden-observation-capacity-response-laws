module

public import TreeLaw.Capacity.Scale
public import Mathlib.Data.Nat.Choose.Bounds

/-! A sequence of experiments. The vertex sets need only tend to infinity,
    so the finitely many indices with alpha/n outside (0,1) are immaterial. -/
@[expose] public section
noncomputable section
open Classical Finset Real Filter Topology
namespace TreeLaw.Capacity
variable {V : ℕ → Type} [∀ i, Fintype (V i)] {d r : ℕ}
  {A : ∀ i, Setting (V i) d r} {N : ℕ → ℕ} {α c : ℝ}

structure Window (A : ∀ i, Setting (V i) d r) (N : ℕ → ℕ) (α c : ℝ) : Prop where
  dpos : 2 ≤ d
  radius : d ≤ r
  alpha : 0 < α
  grows : Tendsto (fun i => Fintype.card (V i)) atTop atTop
  intensity : ∀ i, (Fintype.card (V i) : ℝ) * (A i).p = α
  limit : Tendsto (fun i => N i * (A i).theta - log (Fintype.card (Edge (V i) d))) atTop (𝓝 c)

namespace Window
variable (W : Window A N α c)
include W

theorem vertices :
    Tendsto (fun i => (Fintype.card (V i) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp W.grows

theorem edges_grow : Tendsto (fun i => Fintype.card (Edge (V i) d)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [W.grows.eventually (eventually_ge_atTop (k+d))] with i hi
  rw [edges]
  have := choose_grows (show 1 ≤ d from le_trans (by decide) W.dpos) (Fintype.card (V i))
  omega

theorem p_eq (i) : (A i).p = α / Fintype.card (V i) := by
  have pos : 0 < Fintype.card (V i) := lt_of_lt_of_le
    (lt_of_lt_of_le (by decide : 0 < 2) W.dpos) (A i).size
  rw [eq_div_iff (by positivity),mul_comm]
  exact W.intensity i

theorem p_zero : Tendsto (fun i => (A i).p) atTop (𝓝 0) :=
  (W.vertices.const_div_atTop α).congr' (Eventually.of_forall fun i => (W.p_eq i).symm)

theorem q_le_p (i) : (A i).q ≤ (A i).p :=
  (pow_le_pow_of_le_one (A i).pos.le (A i).lt.le
    (le_trans (by decide : 1 ≤ 2) W.dpos)).trans_eq (pow_one _)

theorem q_zero : Tendsto (fun i => (A i).q) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds W.p_zero
    (Eventually.of_forall fun i => (A i).q_pos.le) (Eventually.of_forall W.q_le_p)

theorem small (j : ℕ) :
    ∀ᶠ i in atTop, (j : ℝ)*(A i).q ≤ 1/2 :=
  (W.q_zero.const_mul (j : ℝ)).eventually_le_const (by simp)

theorem lambda_upper :
    ∀ᶠ i in atTop, (N i : ℝ)*(A i).q ≤
      (exp (2*α) * (d + 1 : ℝ)) * log (Fintype.card (V i)) := by
  filter_upwards [W.p_zero.eventually_le_const (show 0 < (1:ℝ)/2 by norm_num),
    W.limit.eventually_le_const (show c < c+1 by linarith),
    (Real.tendsto_log_atTop.comp W.vertices).eventually (eventually_ge_atTop (c+1))]
    with i small win lg
  change c+1 ≤ log (Fintype.card (V i)) at lg
  have h := (A i).theta_ratio W.radius small
  rw [W.intensity] at h
  have edge_log : log (Fintype.card (Edge (V i) d)) ≤ d * log (Fintype.card (V i)) := by
    rw [← Real.log_pow,edges]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (A i).size)
      (by exact_mod_cast Nat.choose_le_pow (Fintype.card (V i)) d)
  calc
    _ ≤ exp (2*α) * (N i * (A i).theta) :=
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (N i))).trans_eq (by ring)
    _ ≤ exp (2*α) * ((d + 1 : ℝ) * log (Fintype.card (V i))) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = _ := by ring

theorem lambda_pow (k : ℕ) :
    Tendsto (fun i => ((N i : ℝ)*(A i).q)^k * (A i).p) atTop (𝓝 0) := by
  let D := exp (2*α) * (d + 1 : ℝ)
  have raw : Tendsto (fun i => log (Fintype.card (V i)) ^ k / (Fintype.card (V i) : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp W.vertices
  have top : Tendsto (fun i => (D * log (Fintype.card (V i)))^k * (A i).p) atTop (𝓝 0) := by
    have t := raw.const_mul (D^k * α)
    rw [mul_zero] at t
    refine t.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [W.p_eq]
    simp only [mul_pow]
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact Eventually.of_forall fun i => by
      have := (A i).q_pos
      have := (A i).pos
      positivity
  · exact W.lambda_upper.mono fun i h => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (A i).q_pos.le) h _) (A i).pos.le

theorem lambda_q : Tendsto (fun i => (N i : ℝ)*(A i).q*(A i).q) atTop (𝓝 0) := by
  have up := W.lambda_pow 1
  simp only [pow_one] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · exact Eventually.of_forall fun i => by have := (A i).q_pos; positivity
  · exact Eventually.of_forall fun i => mul_le_mul_of_nonneg_left (W.q_le_p i)
      (mul_nonneg (Nat.cast_nonneg _) (A i).q_pos.le)

theorem error_zero (j : ℕ) :
    Tendsto (fun i => (N i : ℝ)*(A i).error j) atTop (𝓝 0) := by
  have h := (W.lambda_pow 1).const_mul ((j+1:ℝ)*(j:ℝ)^2)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  unfold Setting.error
  ring

theorem lower_zero (j : ℕ) :
    Tendsto (fun i => -(A i).lowerErr (N i) j) atTop (𝓝 0) := by
  have h := ((W.error_zero j).add (W.lambda_q.const_mul (2*(j:ℝ)^2))).neg
  simp only [mul_zero,add_zero,neg_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  unfold Setting.lowerErr
  ring

theorem upper_zero (j : ℕ) :
    Tendsto (fun i => (A i).upperErr (N i) j) atTop (𝓝 0) := by
  have h := (W.error_zero j).add
    ((W.lambda_pow 2).const_mul ((j:ℝ)^2*exp (d+α)/8))
  simp only [mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Setting.upperErr,Setting.budget]
  rw [W.intensity]
  ring

end Window
end TreeLaw.Capacity
