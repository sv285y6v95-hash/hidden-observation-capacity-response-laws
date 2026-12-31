module

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import TreeLaw.Incidence
public import TreeLaw.Observation
public import Mathlib.Data.Fintype.Fin
#check abs_sub_le_iff
#check abs_sub_le
#check abs_sub_comm
#check abs_le
#check le_abs_self
#check neg_le_abs
#check Finset.abs_sum_le_sum_abs
#check Finset.sum_le_sum
#check Finset.sum_mul
#check Finset.sum_product
#check Finset.sum_comm
#check Fintype.sum_equiv
#check Equiv.sum_comp
#check Function.Involutive.toPerm
#check Finset.sum_mul_sum
example (x y : ℚ) : x - y ≤ |x - y| := le_abs_self _
example (x y : ℚ) {s : ℚ} (hs : 0 < s) : |x/s - y/s| ≤ |x-y|/s := by
  rw [← sub_div, abs_div, abs_of_pos hs]
#check min_le_min
example (a x y : ℚ) : |min a x - min a y| ≤ |x-y| := by
  rcases le_total x a with hx|hx <;> rcases le_total y a with hy|hy
  · rw [min_eq_right hx, min_eq_right hy]
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _
#check max_le_max
#check div_mul_cancel₀
#check mul_div_cancel₀
#check Fintype.sum_prod_type
example (f : ℚ →+* ℚ) (a b : ℚ) : f (a/b) = f a / f b := map_div₀ f a b
#check mul_min_of_nonneg
example {a : ℚ} (h : 0 ≤ a) (b c : ℚ) :
    a * min b c = min (a*b) (a*c) := mul_min_of_nonneg b c h
#check Finset.sum_sub_distrib
#check Finset.sum_le_card_nsmul
#check Finset.sum_const_zero
#check Finset.mul_sum
#check Finset.sum_const
#check Fintype.sum_bool
#check Finset.mul_sum

/- A uniform singleton sampler reads exactly one of sixteen bits. The
   all-zero input returns false. Flipping bit f changes only row f.
   A fixed flip satisfies the stability estimate. Choosing a different
   flip for each summand in general violates that estimate. -/
@[expose] public section
noncomputable section
namespace PrecisionCheck
open TreeLaw.Exposure

abbrev E := Fin 16

def singleton : Sampler E E ℚ (1/16) 1 where
  w := fun _ => 1/16
  inc := fun s e => if s = e then 1 else 0
  nonneg := by intros; split <;> norm_num
  unit := by intros; split <;> norm_num
  binary := by intros; split <;> simp
  load := by intro s; simp
  pair := by intro e; simp [ite_mul]
  size := by norm_num

def readBit (x : E → Bool) : Local singleton Bool where
  t := fun s y => if y = x s then 1/16 else 0
  nonneg := by intros; split <;> norm_num
  row := by intro s; simp [singleton]

def zeroInput : Local singleton Bool := readBit fun _ => false
def oneFlip (f : E) : Local singleton Bool := readBit fun s => decide (s = f)

theorem avoids (f : E) : zeroInput.Avoid (oneFlip f) f := by
  intro s h y
  simp [singleton] at h
  simp [zeroInput, oneFlip, readBit, h]

theorem fixed_flip (f : E) :
    ∑ e, |zeroInput.law.raw (1/2) e - (oneFlip f).law.raw (1/2) e| ≤ 8*1*(1/16) :=
  Local.raw_stability _ _ (by norm_num) (by norm_num) f (avoids f)

theorem diagonal :
    (∑ e, |zeroInput.law.raw (1/2) e - (oneFlip e).law.raw (1/2) e|) = 7/8 := by
  have zero (e : E) : zeroInput.law.raw (1/2) e = 1/128 := by
    rw [Law.raw,Fintype.sum_bool,Local.joint_eq,Local.joint_eq]
    norm_num [Local.law,Local.joint,Local.margin,zeroInput,readBit,singleton,ite_mul,ramp,E]
  have one (e : E) : (oneFlip e).law.raw (1/2) e = 1/16 := by
    rw [Law.raw,Fintype.sum_bool,Local.joint_eq,Local.joint_eq]
    norm_num [Local.law,Local.joint,Local.margin,oneFlip,readBit,singleton,ite_mul,ramp,E]
    left
    apply Finset.sum_eq_zero
    intro s _
    by_cases h : s = e <;> simp [h]
  simp_rw [zero,one]
  norm_num [E]

theorem diagonal_exceeds :
    8*1*(1/16) < ∑ e, |zeroInput.law.raw (1/2) e - (oneFlip e).law.raw (1/2) e| := by
  rw [diagonal]
  norm_num

end PrecisionCheck
