module

public import TreeLaw.Exposure

/-! Construct the finite posterior law directly from a local randomized experiment. -/
@[expose] public section
noncomputable section
open Finset
namespace TreeLaw.Exposure
variable {S E Y K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype S] [Fintype E] [Fintype Y] {q L : K}

/-- The incidence is binary. The two bounds also allow nonnegative fractional
incidences for computations that do not use locality. -/
structure Sampler (S E K : Type) [Fintype S] [Fintype E] [Field K] [LinearOrder K]
    (q L : K) where
  w : S → K
  inc : S → E → K
  nonneg : ∀ s e, 0 ≤ inc s e
  unit : ∀ s e, inc s e ≤ 1
  binary : ∀ s e, inc s e = 0 ∨ inc s e = 1
  load : ∀ s, ∑ e, inc s e ≤ L
  pair : ∀ e, ∑ s, inc s e * w s = q
  size : 0 ≤ L

structure Local (d : Sampler S E K q L) (Y : Type) [Fintype Y] where
  t : S → Y → K
  nonneg : ∀ s y, 0 ≤ t s y
  row : ∀ s, ∑ y, t s y = d.w s

namespace Local
variable {d : Sampler S E K q L} (a b : Local d Y)

def margin (y : Y) := ∑ s, a.t s y

def joint (e : E) (y : Y) := ∑ s, d.inc s e * a.t s y

lemma pos (y : Y) : 0 ≤ a.margin y := sum_nonneg fun s _ => a.nonneg s y

lemma lower (e : E) (y : Y) : 0 ≤ a.joint e y :=
  sum_nonneg fun s _ => mul_nonneg (d.nonneg s e) (a.nonneg s y)

lemma upper (e : E) (y : Y) : a.joint e y ≤ a.margin y :=
  sum_le_sum fun s _ => mul_le_of_le_one_left (a.nonneg s y) (d.unit s e)

lemma posterior (e : E) (y : Y) :
    a.margin y * (a.joint e y / a.margin y) = a.joint e y := by
  by_cases z : a.margin y = 0
  · have h := le_antisymm ((a.upper e y).trans z.le) (a.lower e y)
    simp [z,h]
  · exact mul_div_cancel₀ _ z

lemma total (y : Y) : ∑ e, a.joint e y ≤ L*a.margin y := by
  unfold joint margin
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun s _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (d.load s) (a.nonneg s y)

omit [IsStrictOrderedRing K] in
lemma norm (e : E) : ∑ y, a.joint e y = q := by
  unfold joint
  rw [sum_comm]
  simp only [← mul_sum, a.row]
  exact d.pair e

def law : Law E Y K q L where
  p := a.margin
  b := fun e y => a.joint e y / a.margin y
  pos := a.pos
  nonneg := fun e y => div_nonneg (a.lower e y) (a.pos y)
  load := fun y => by
    rcases (a.pos y).eq_or_lt with z | lt
    · simp [← z,d.size]
    · simp only [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ lt).mpr (a.total y)
  norm := fun e => by simp only [a.posterior]; exact a.norm e

lemma joint_eq (e : E) (y : Y) : a.law.r e y = a.joint e y := a.posterior e y

def Avoid (f : E) := ∀ s, d.inc s f = 0 → ∀ y, a.t s y = b.t s y

lemma same_background (f : E) (h : a.Avoid b f) (y : Y) :
    a.law.p y - a.law.r f y = b.law.p y - b.law.r f y := by
  rw [joint_eq,joint_eq]
  change a.margin y - a.joint f y = b.margin y - b.joint f y
  unfold margin joint
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rcases d.binary s f with z|z
  · rw [h s z y]
  · simp [z]

lemma variation (f : E) (h : a.Avoid b f) :
    ∑ s, ∑ y, |a.t s y - b.t s y| ≤ 2*q := by
  calc
    _ ≤ ∑ s, 2 * (d.inc s f * d.w s) := by
      apply sum_le_sum
      intro s _
      rcases d.binary s f with z|z
      · simp [h s z,z]
      · rw [z, one_mul, two_mul, ← a.row s]
        conv_rhs => rhs; rw [a.row s, ← b.row s]
        rw [← sum_add_distrib]
        exact sum_le_sum fun y _ => (abs_sub_le_iff.mpr
          ⟨by linarith [b.nonneg s y], by linarith [a.nonneg s y]⟩)
    _ = _ := by rw [← mul_sum,d.pair]

lemma output_change (f : E) (h : a.Avoid b f) :
    ∑ y, |a.law.p y-b.law.p y| ≤ 2*q := by
  change ∑ y, |a.margin y-b.margin y| ≤ _
  apply le_trans _ (a.variation b f h)
  rw [sum_comm (f:=fun s y => |a.t s y - b.t s y|)]
  apply sum_le_sum
  intro y _
  unfold margin
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma joint_change (f : E) (h : a.Avoid b f) :
    ∑ e, ∑ y, |a.law.r e y-b.law.r e y| ≤ 2*L*q := by
  calc
    _ ≤ ∑ e, ∑ y, ∑ s, d.inc s e * |a.t s y-b.t s y| := by
      refine sum_le_sum fun e _ => sum_le_sum fun y _ => ?_
      rw [joint_eq,joint_eq]
      unfold joint
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun s _ => by rw [← mul_sub,abs_mul,abs_of_nonneg (d.nonneg s e)]
    _ ≤ L * ∑ s, ∑ y, |a.t s y-b.t s y| := by
      rw [sum_comm, sum_comm (f:=fun s y => |a.t s y-b.t s y|),mul_sum]
      apply sum_le_sum
      intro y _
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun s _ => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (d.load s) (abs_nonneg _)
    _ ≤ _ := by
      have hv := mul_le_mul_of_nonneg_left (a.variation b f h) d.size
      linarith

/-- One coordinate can change many output bins. The total change of all
smoothed conditional loss rates is independent of the alphabet size. -/
theorem local_stability {τ : K} (ht : 0 < τ) (hq : 0 < q)
    (f : E) (h : a.Avoid b f) :
    ∑ e, |a.law.loss τ e-b.law.loss τ e| ≤ 8*L :=
  stability a.law b.law ht hq d.size (a.output_change b f h) (a.joint_change b f h)

end Local
end TreeLaw.Exposure

namespace TreeLaw.Exposure
open Finset

variable {S E Y K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype E] [Fintype Y] {q L : K}

/-- Unnormalized smoothed exposure in a single trial. -/
def Law.raw (u : Law E Y K q L) (τ : K) (e : E) :=
  ∑ y, u.r e y * ramp τ (u.b e y)

omit [IsStrictOrderedRing K] in
theorem Law.raw_eq (u : Law E Y K q L) (hq : 0 < q) (τ : K) (e : E) :
    u.raw τ e = q * (1 - u.loss τ e) := by
  rw [Law.loss, sub_sub_cancel, mul_div_cancel₀ _ hq.ne']
  rfl

theorem raw_stability (u v : Law E Y K q L) {τ : K}
    (ht : 0 < τ) (hq : 0 < q) (hl : 0 ≤ L)
    (out : ∑ y, |u.p y - v.p y| ≤ 2*q)
    (joint : ∑ e, ∑ y, |u.r e y - v.r e y| ≤ 2*L*q) :
    ∑ e, |u.raw τ e - v.raw τ e| ≤ 8*L*q := by
  have eq (e : E) : |u.raw τ e - v.raw τ e| = |u.loss τ e - v.loss τ e| * q := by
    rw [u.raw_eq hq,v.raw_eq hq,← mul_sub,sub_sub_sub_cancel_left,
      abs_mul,abs_of_pos hq,abs_sub_comm,mul_comm]
  simp_rw [eq, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (stability u v ht hq hl out joint) hq.le

/-- The changed coordinate f is fixed across the entire sum over e. -/
theorem Local.raw_stability [Fintype S] {d : Sampler S E K q L} (a b : Local d Y)
    {τ : K} (ht : 0 < τ) (hq : 0 < q) (f : E) (h : a.Avoid b f) :
    ∑ e, |a.law.raw τ e - b.law.raw τ e| ≤ 8*L*q :=
  TreeLaw.Exposure.raw_stability a.law b.law ht hq d.size
    (a.output_change b f h) (a.joint_change b f h)

/-- If exposures are divided by Nq, an average raw bound must be divided by q.
    Retain the error term in the same units as the main term. -/
theorem scale_bound (N m q H θ err : K) (hq : 0 < q) :
    H / (m * N * q) ≤ θ / q + err ↔ H / (m * N) ≤ θ + q * err := by
  rw [← div_div, div_le_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne', mul_comm err q]

end TreeLaw.Exposure
