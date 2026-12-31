module

public import TreeLaw.Variation

/-! From incident weak posterior mass to a two-sided bound at the same object. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Exposure.Local
open Finset TreeLaw.Orientation
variable {S E Y K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype S] [Fintype E] [Fintype Y] {q L τ : K}
  {d : Sampler S E K q L} (a : Local d Y)

def charge (τ : K) (w : E → K) (s : S) (y : Y) :=
  ∑ e, w e * d.inc s e * (1 - ramp τ (a.law.b e y))

lemma loss_id (hq : 0 < q) (τ : K) (e : E) :
    q * a.law.loss τ e = ∑ y, ∑ s, a.t s y * (d.inc s e * (1-ramp τ (a.law.b e y))) := by
  unfold Law.loss
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hq.ne']
  calc
    _ = ∑ y, a.joint e y * (1-ramp τ (a.law.b e y)) := by
      simp only [joint_eq,mul_sub,mul_one,sum_sub_distrib,a.norm]
    _ = _ := sum_congr rfl fun y _ => by
      unfold joint
      rw [sum_mul]
      exact sum_congr rfl fun s _ => by ring

theorem charge_id (hq : 0 < q) (τ : K) (w : E → K) :
    q * ∑ e, w e * a.law.loss τ e = ∑ y, ∑ s, a.t s y * a.charge τ w s y := by
  rw [mul_sum]
  calc
    _ = ∑ e, ∑ y, ∑ s, a.t s y * (w e * d.inc s e * (1-ramp τ (a.law.b e y))) := by
      apply sum_congr rfl
      intro e _
      rw [mul_left_comm,loss_id a hq]
      simp only [mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      simp only [charge, mul_sum]

theorem star_bound {w : E → K} {κ : K} (s : S) (y : Y) (star : Finset E)
    (ht : 0 < τ) (hw : ∀ e, 0 ≤ w e)
    (present : ∀ e ∈ star, d.inc s e = 1)
    (miss : ∀ e ∈ star, a.law.b e y ≤ κ*τ) :
    (∑ e ∈ star, w e)*(1-κ) ≤ a.charge τ w s y := by
  unfold charge
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ star)
    (f:=fun e => w e*d.inc s e*(1-ramp τ (a.law.b e y)))
    (fun e _ _ => mul_nonneg (mul_nonneg (hw e) (d.nonneg s e))
      (sub_nonneg.mpr (min_le_left _ _))))
  apply sum_le_sum
  intro e he
  rw [present e he,mul_one]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  exact sub_le_sub_left ((min_le_right _ _).trans ((div_le_iff₀ ht).mpr (miss e he))) _

/-- Each right-hand charge may come from a different witness star. -/
theorem two_sided {ζ : K} (hz : 0 < ζ) (hq : 0 < q) (τ : K) (y : E → K)
    (B : S → Y → K)
    (bd : ∀ s j, B s j ≤ a.charge τ (fun e => weight ζ (a.law.loss τ e) (y e)) s j) :
    2 * (∑ j, ∑ s, a.t s j * B s j) ≤
    q * ((∑ e, min (a.law.loss τ e) (y e)) + (∑ _ : E, ζ) +
        ∑ e, imbalance ζ (a.law.loss τ e) (y e)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (min_recovery hz (a.law.loss τ) y) hq.le)
  rw [mul_left_comm, charge_id a hq τ (fun e => weight ζ (a.law.loss τ e) (y e))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun j _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (bd s j) (a.nonneg s j)

end TreeLaw.Exposure.Local
