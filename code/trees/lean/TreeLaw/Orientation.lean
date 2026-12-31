module

public import TreeLaw.Observation

/-! Soft orientation on the Boolean cube and a second-moment inequality.
In particular, the preferred side of a coordinate may depend on all bits. -/
@[expose] public section
noncomputable section
namespace TreeLaw.Orientation
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def trunc (ζ x : K) := min ζ (max (-ζ) x)

def weight (ζ x y : K) := (1+trunc ζ (y-x)/ζ)/2

lemma trunc_range {ζ : K} (hz : 0 < ζ) (x : K) :
    -ζ ≤ trunc ζ x ∧ trunc ζ x ≤ ζ :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

lemma trunc_neg {ζ : K} (hz : 0 < ζ) (x : K) :
    trunc ζ (-x) = - trunc ζ x := by
  unfold trunc
  rcases le_total x (-ζ) with l|l
  · rw [max_eq_left l, min_eq_right (show -ζ ≤ ζ by linarith),
      min_eq_left ((show ζ ≤ -x by linarith).trans (le_max_right _ _))]
    ring
  · rw [max_eq_right l, min_eq_right (max_le (by linarith) (by linarith))]
    rcases le_total x ζ with h|h
    · rw [min_eq_right h, max_eq_right (by linarith)]
    · rw [min_eq_left h, max_eq_left (by linarith)]

lemma trunc_shift {ζ x y c : K} (hc : 0 ≤ c) (h : x-y ≤ c) :
    trunc ζ x - trunc ζ y ≤ c := by
  unfold trunc
  rw [sub_le_iff_le_add, add_min]
  apply le_min
  · exact (min_le_left _ _).trans (le_add_of_nonneg_left hc)
  · apply (min_le_right _ _).trans
    exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_left hc))
      ((sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (le_max_right _ _)))

lemma trunc_distance (ζ x y : K) : |trunc ζ x-trunc ζ y| ≤ |x-y| :=
  abs_sub_le_iff.mpr ⟨trunc_shift (abs_nonneg _) (le_abs_self _),
    trunc_shift (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)⟩

theorem reverse {ζ : K} (hz : 0 < ζ) (x y : K) :
    weight ζ y x = 1 - weight ζ x y := by
  unfold weight
  rw [show x-y = -(y-x) by ring,trunc_neg hz]
  ring

lemma bounds {ζ : K} (hz : 0 < ζ) (x y : K) :
    0 ≤ weight ζ x y ∧ weight ζ x y ≤ 1 := by
  obtain ⟨a,b⟩ := trunc_range hz (y-x)
  have lo : -1 ≤ trunc ζ (y-x)/ζ := (le_div_iff₀ hz).mpr (by linarith)
  have hi := (div_le_one hz).mpr b
  unfold weight
  constructor <;> linarith

theorem cost {ζ : K} (hz : 0 < ζ) (x y : K) :
    weight ζ x y * x + weight ζ y x * y ≤ min x y + ζ := by
  have h := bounds hz x y
  rw [reverse hz x y]
  rcases le_total x y with xy|xy
  · rw [min_eq_left xy]
    rcases le_total ζ (y-x) with c|c
    · have a : weight ζ x y = 1 := by
        unfold weight trunc
        rw [min_eq_left (c.trans (le_max_right _ _)),div_self hz.ne']
        ring
      rw [a]
      linarith
    · nlinarith [mul_nonneg h.1 (sub_nonneg.mpr xy)]
  · rw [min_eq_right xy]
    rcases le_total ζ (x-y) with c|c
    · have a : weight ζ x y = 0 := by
        unfold weight trunc
        rw [max_eq_left (show y-x ≤ -ζ by linarith),min_eq_right (show -ζ ≤ ζ by linarith),
          neg_div,div_self hz.ne']
        ring
      rw [a]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr xy)]

theorem lipschitz {ζ : K} (hz : 0 < ζ) (x y u v : K) :
    2*ζ*|weight ζ x y - weight ζ u v| ≤ |x-u|+|y-v| := by
  have hz' : 0 < 2*ζ := by positivity
  have a : 2*ζ*|weight ζ x y - weight ζ u v| = |trunc ζ (y-x)-trunc ζ (v-u)| := by
    rw [← abs_of_pos hz', ← abs_mul]
    congr 1
    unfold weight
    field_simp
    ring
  rw [a]
  apply (trunc_distance _ _ _).trans
  rw [show y-x-(v-u) = -(x-u)+(y-v) by ring]
  simpa only [abs_neg] using abs_add_le (-(x-u)) (y-v)

variable {G E : Type} [Fintype G] [Fintype E]

theorem odd_pair (g h : G → K) (σ : Equiv.Perm G) (odd : ∀ x, g (σ x) = -g x) :
    2 * ∑ x, g x * h x = ∑ x, g x * (h x - h (σ x)) := by
  have shift := Equiv.sum_comp σ fun x => g x * h x
  simp only [odd,neg_mul,sum_neg_distrib] at shift
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- A finite second-moment bound without independence of the oriented costs. -/
theorem odd_square (F : E → G → K) (σ : E → Equiv.Perm G)
    (odd : ∀ f x, F f (σ f x) = -F f x) (unit : ∀ f x, |F f x| ≤ 1) :
    2 * ∑ x, (∑ e, F e x)^2 ≤
        ∑ f, ∑ e, ∑ x, |F e x - F e (σ f x)| := by
  have pair (f e : E) :
      2 * ∑ x, F f x * F e x ≤ ∑ x, |F e x-F e (σ f x)| := by
    rw [odd_pair _ _ (σ f) (odd f)]
    apply sum_le_sum
    intro x _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (unit f x))
  calc
    _ = ∑ f, ∑ e, 2 * ∑ x, F f x * F e x := by
      simp only [pow_two, sum_mul_sum, ← mul_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      simp only [mul_sum]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun f _ => sum_le_sum fun e _ => pair f e

def imbalance (ζ : K) (x y : K) := weight ζ x y*x - weight ζ y x*y

lemma imbalance_unit {ζ x y : K} (hz : 0 < ζ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |imbalance ζ x y| ≤ 1 := by
  have a := bounds hz x y
  have b := bounds hz y x
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mul_nonneg b.1 hy.1)).trans
      ((mul_le_of_le_one_left hx.1 a.2).trans hx.2),
    (sub_le_self _ (mul_nonneg a.1 hx.1)).trans ((mul_le_of_le_one_left hy.1 b.2).trans hy.2)⟩

theorem min_recovery {ζ : K} (hz : 0 < ζ) (x y : E → K) :
    2 * ∑ e, weight ζ (x e) (y e)*x e ≤
      (∑ e, min (x e) (y e)) + (∑ _ : E, ζ) + ∑ e, imbalance ζ (x e) (y e) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  unfold imbalance
  linarith [cost hz (x e) (y e)]

end TreeLaw.Orientation
