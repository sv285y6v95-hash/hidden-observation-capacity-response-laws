module

public import TreeLaw.Distance
public import Mathlib.Data.Finset.NAry

/-!
Two versions of the same inverse calculation. Values in a forest
are normalized root messages, before the last vacancy transform.
-/
@[expose] public section
noncomputable section
namespace TreeLaw.Generic
open Classical Finset

inductive Model where
  | matching
  | independent
  deriving DecidableEq

namespace Model
variable (m : Model) {a b x y z : ℝ}

def base : Model → ℝ
  | matching => 0
  | independent => 1

def op : Model → ℝ → ℝ → ℝ
  | matching => (· + ·)
  | independent => (· * ·)

def valid : Model → ℝ → Prop
  | matching, x => 0 ≤ x
  | independent, x => 0 < x ∧ x ≤ 1

def emit : Model → ℝ → ℝ → ℝ
  | matching, a, x => a / (1+x)
  | independent, a, x => (1+a*x)⁻¹

def strength : Model → ℝ → ℝ
  | matching, x => x
  | independent, x => x⁻¹-1

/-- b is one for matchings, and is the always-present root activity
    for the independent-set model. -/
def read (b x : ℝ) := (1 + b*x)⁻¹

@[simp] theorem base_op (x) : m.op m.base x = x := by cases m <;> simp [base,op]
@[simp] theorem op_base (x) : m.op x m.base = x := by cases m <;> simp [base,op]
theorem comm (x y) : m.op x y = m.op y x := by cases m <;> simp [op,mul_comm,add_comm]
theorem assoc (x y z) : m.op (m.op x y) z = m.op x (m.op y z) := by
  cases m <;> simp [op,mul_assoc,add_assoc]
theorem inter (x y z) : m.op x (m.op y z) = m.op y (m.op x z) := by
  rw [← m.assoc,m.comm x y,m.assoc]

theorem valid_base : m.valid m.base := by cases m <;> simp [valid,base]
theorem valid_op (hx : m.valid x) (hy : m.valid y) : m.valid (m.op x y) := by
  cases m
  · exact add_nonneg hx hy
  · change 0 < x ∧ x ≤ 1 at hx
    change 0 < y ∧ y ≤ 1 at hy
    exact ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_right hx.1.le hy.2).trans hx.2⟩

theorem nonneg (hx : m.valid x) : 0 ≤ x := by
  cases m
  · exact hx
  · exact hx.1.le

theorem valid_emit (ha : 0 ≤ a) (hx : m.valid x) : m.valid (m.emit a x) := by
  cases m
  · change 0 ≤ x at hx
    exact div_nonneg ha (by positivity)
  · change 0 < x ∧ x ≤ 1 at hx
    exact ⟨inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha hx.1.le)),inv_le_one_of_one_le₀ (by simpa using mul_nonneg ha hx.1.le)⟩

@[simp] theorem emit_zero (x : ℝ) : m.emit 0 x = m.base := by
  cases m <;> simp [emit,base]

theorem active (ha : 0 < a) (hx : m.valid x) : m.emit a x ≠ m.base := by
  cases m
  · change 0 ≤ x at hx
    exact (div_pos ha (by positivity)).ne'
  · change 0 < x ∧ x ≤ 1 at hx
    simp [emit,base,ha.ne',hx.1.ne']

theorem stop (hx : m.valid x) (hy : m.valid y) (h : m.op x y = m.base) :
    x = m.base ∧ y = m.base := by
  cases m
  · simp only [valid,op,base] at *
    constructor <;> linarith
  · simp only [valid,op,base] at *
    constructor
    · exact le_antisymm hx.2 (by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hy.2)])
    · exact le_antisymm hy.2 (by nlinarith [mul_nonneg hy.1.le (sub_nonneg.mpr hx.2)])

theorem cancel (hx : m.valid x) (e : m.op x y = m.op x z) : y = z := by
  cases m
  · exact add_left_cancel e
  · exact mul_left_cancel₀ hx.1.ne' e

theorem emit_injective (ha : 0 < a) : Function.Injective (m.emit a) := by
  intro u v e
  cases m
  · simp only [emit,div_eq_mul_inv] at e
    exact add_left_cancel (inv_injective (mul_left_cancel₀ ha.ne' e))
  · simp only [emit] at e
    exact mul_left_cancel₀ ha.ne' (add_left_cancel (inv_injective e))

theorem read_injective (hb : 0 < b) : Function.Injective (read b) := by
  intro u v e
  exact mul_left_cancel₀ hb.ne' (add_left_cancel (inv_injective e))

@[simp] theorem strength_peak (a) : m.strength (m.emit a m.base) = a := by
  cases m <;> simp [strength,emit,base]

theorem strength_le (ha : 0 < a) (hx : m.valid x) :
    m.strength (m.emit a x) ≤ a := by
  cases m
  · change 0 ≤ x at hx
    change a / (1+x) ≤ a
    exact div_le_self ha.le (by simpa)
  · change 0 < x ∧ x ≤ 1 at hx
    simp only [strength,emit,inv_inv]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 ha.le]

end Model
end TreeLaw.Generic
