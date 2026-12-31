module

public import TreeLaw.Square
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Finite exposure estimates for a channel observing a random set of coordinates.
The scalar field may be the rationals or the reals. -/
@[expose] public section
noncomputable section

namespace TreeLaw.Exposure
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open Finset

def ramp (τ b : K) := min 1 (b/τ)

lemma ramp_nonneg {τ b : K} (ht : 0 < τ) (hb : 0 ≤ b) :
    0 ≤ ramp τ b := le_min zero_le_one (div_nonneg hb ht.le)

lemma ramp_aux {τ b a : K} (ht : 0 < τ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (ramp τ b - ramp τ a) ≤ b - a := by
  unfold ramp
  rcases le_total τ a with t | t
  · rw [min_eq_left ((one_le_div ht).mpr t), min_eq_left ((one_le_div ht).mpr (t.trans hab))]
    simpa using sub_nonneg.mpr hab
  · rw [min_eq_right (show a / τ ≤ 1 from (div_le_one ht).mpr t)]
    calc
      _ ≤ a * (b / τ - a / τ) := by gcongr; exact min_le_right _ _
      _ = a / τ * (b-a) := by ring
      _ ≤ b-a := mul_le_of_le_one_left (sub_nonneg.mpr hab) ((div_le_one ht).mpr t)

lemma ramp_change_le {τ b a p q : K}
    (ht : 0 < τ) (ha : 0 ≤ a) (hab : a ≤ b) (_hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p*b*ramp τ b - q*a*ramp τ a| ≤ 2*|p*b-q*a| + (b+a)*|p-q| := by
  have hb := ha.trans hab
  have mono : ramp τ a ≤ ramp τ b := min_le_min (le_refl _) (div_le_div_of_nonneg_right hab ht.le)
  have bd : q*a*(ramp τ b-ramp τ a) ≤ |p*b-q*a| + (b+a)*|p-q| := by
    calc
      _ = q*(a*(ramp τ b-ramp τ a)) := mul_assoc _ _ _
      _ ≤ q*(b-a) := mul_le_mul_of_nonneg_left (ramp_aux ht ha hab) hq
      _ = (p*b-q*a)+b*(q-p) := by ring
      _ ≤ _ := by
        apply add_le_add (le_abs_self _)
        have e : q-p ≤ |p-q| := by rw [abs_sub_comm]; exact le_abs_self _
        exact (mul_le_mul_of_nonneg_left e hb).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) (abs_nonneg _))
  calc
    _ = |(p*b-q*a)*ramp τ b + q*a*(ramp τ b-ramp τ a)| := by congr 1; ring
    _ ≤ |(p*b-q*a)*ramp τ b| + |q*a*(ramp τ b-ramp τ a)| := abs_add_le _ _
    _ ≤ |p*b-q*a| + (|p*b-q*a| + (b+a)*|p-q|) := by
      rw [abs_mul, abs_of_nonneg (ramp_nonneg ht hb),
        abs_of_nonneg (mul_nonneg (mul_nonneg hq ha) (sub_nonneg.mpr mono))]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)) bd
    _ = _ := by ring

/-- The bound is independent of the width of the ramp, including on zero bins. -/
theorem ramp_change {τ b a p q : K}
    (ht : 0 < τ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p*b*ramp τ b - q*a*ramp τ a| ≤ 2*|p*b-q*a| + (b+a)*|p-q| := by
  rcases le_total a b with h | h
  · exact ramp_change_le ht ha h hp hq
  · rw [abs_sub_comm, abs_sub_comm (p*b), add_comm b a, abs_sub_comm p]
    exact ramp_change_le ht hb h hq hp

variable {E Y : Type} [Fintype E] [Fintype Y]

structure Law (E Y K : Type) [Fintype E] [Fintype Y] [Field K] [LinearOrder K]
    (q L : K) where
  p : Y → K
  b : E → Y → K
  pos : ∀ y, 0 ≤ p y
  nonneg : ∀ e y, 0 ≤ b e y
  load : ∀ y, (∑ e, b e y) ≤ L
  norm : ∀ e, ∑ y, p y * b e y = q

variable {q L : K} (u v : Law E Y K q L)

def Law.r (e : E) (y : Y) := u.p y * u.b e y

def Law.loss (τ : K) (e : E) := 1 - (∑ y, u.r e y * ramp τ (u.b e y)) / q

lemma Law.loss_range {τ : K} (ht : 0 < τ) (hq : 0 < q) (e : E) :
    0 ≤ u.loss τ e ∧ u.loss τ e ≤ 1 := by
  have h (y : Y) : 0 ≤ u.r e y := mul_nonneg (u.pos y) (u.nonneg e y)
  unfold loss
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one hq).mpr
    exact (sum_le_sum fun y _ => mul_le_of_le_one_right (h y)
      (show ramp τ (u.b e y) ≤ 1 from min_le_left _ _)).trans (u.norm e).le
  · exact sub_le_self _ (div_nonneg (sum_nonneg fun y _ => mul_nonneg (h y)
        (ramp_nonneg ht (u.nonneg e y))) hq.le)

theorem stability {τ : K} (ht : 0 < τ) (hq : 0 < q) (hl : 0 ≤ L)
    (out : ∑ y, |u.p y - v.p y| ≤ 2*q)
    (joint : ∑ e, ∑ y, |u.r e y - v.r e y| ≤ 2*L*q) :
    ∑ e, |u.loss τ e - v.loss τ e| ≤ 8*L := by
  have perturb (e : E) :
      q * |u.loss τ e - v.loss τ e| ≤
      2 * ∑ y, |u.r e y-v.r e y| + ∑ y, (u.b e y + v.b e y)*|u.p y-v.p y| := by
    rw [show q * |u.loss τ e - v.loss τ e| = |q * (u.loss τ e - v.loss τ e)| by rw [abs_mul,abs_of_pos hq]]
    unfold Law.loss
    rw [show q * (1 - (∑ y, u.r e y * ramp τ (u.b e y))/q -
               (1 - (∑ y, v.r e y * ramp τ (v.b e y))/q)) =
             (∑ y, v.r e y * ramp τ (v.b e y)) - ∑ y, u.r e y * ramp τ (u.b e y) by
               field_simp; ring]
    rw [abs_sub_comm, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
      ramp_change ht (v.nonneg e y) (u.nonneg e y) (u.pos y) (v.pos y))
  apply le_of_mul_le_mul_left _ hq
  rw [mul_sum]
  apply (sum_le_sum fun e _ => perturb e).trans
  rw [sum_add_distrib, ← mul_sum, sum_comm (s:=univ) (t:=univ)
        (f:=fun e y => (u.b e y + v.b e y) * |u.p y - v.p y|)]
  have hy (y : Y) : ∑ e, (u.b e y+v.b e y)*|u.p y-v.p y| ≤ 2*L*|u.p y-v.p y| := by
    rw [← sum_mul, sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (by linarith [u.load y, v.load y]) (abs_nonneg _)
  have hp := sum_le_sum (s:=univ) fun y _ => hy y
  rw [← mul_sum] at hp
  have bo := hp.trans (mul_le_mul_of_nonneg_left out (show 0 ≤ 2*L by positivity))
  linarith

end TreeLaw.Exposure
