module

public import TreeLaw.Converse.Weighted

/-!
A change-of-measure estimate for a reversible orientation of the cube.
Testing against a Lipschitz function of the mean exposure avoids a
separate variance calculation.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Cube
variable {E : Type} [Fintype E]

theorem half (i : E) (f : Set E → ℝ) :
    (fair E).E (fun z => (f z + f (flip i z))/2) = (fair E).E f :=
  smooth_mean i f

theorem halves (i : E) (f : Set E → ℝ) :
    (fair E).E (fun z => (f (insert i z) + f (z \ {i}))/2) = (fair E).E f := by
  have := smooth_mean i f
  exact (Dist.E_congr _ fun z => (smooth_pair i f z).symm).trans this

theorem reverse_average (i : E) (w f b : Set E → ℝ)
    (unit : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (rev : ∀ z, w (flip i z) = 1 - w z)
    (bd : ∀ z, |f z - f (flip i z)| ≤ b z) :
    (fair E).E (fun z => w z * f z) ≤ ((fair E).E f + (fair E).E b)/2 := by
  rw [← half i (fun z => w z * f z),← Dist.add,div_eq_mul_inv,← Dist.mul_right]
  apply Dist.mono
  intro z
  rw [rev]
  have t : (1-w z) * (f (flip i z)-f z) ≤ b z := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr (unit z).2))
    rw [abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (unit z).1)).trans (bd z)
  linarith

end TreeLaw.Cube
namespace TreeLaw.Capacity

variable {V : Type} [Fintype V] {d r : ℕ}

/-- An orientation may depend on all the input bits. -/
structure Orientation (V : Type) [Fintype V] (d : ℕ) where
  w : Flags V d → Edge V d → ℝ
  unit : ∀ G e, 0 ≤ w G e ∧ w G e ≤ 1
  reverse : ∀ G e, w (Cube.flip e G) e = 1 - w G e

namespace Orientation
variable (O : Orientation V d) (h : Flags V d → ℝ)

def splice (I : Finset (Edge V d)) (G z : Flags V d) (e : Edge V d) :=
  if e ∈ I then O.w G e else hit (e ∈ z)

def diff (e f : Edge V d) (G : Flags V d) :=
  if f = e then 0 else |O.w G f - O.w (Cube.flip e G) f|

def cost (r : ℕ) (s : Finset V) (e : Edge V d) (G : Flags V d) :=
  load r d * |h G - h (Cube.flip e G)| + ∑ f ∈ inside d s, O.diff e f G

def scoreAt (r : ℕ) (s : Finset V) (I : Finset (Edge V d)) (G z : Flags V d) :=
  h G * peak r s (O.splice I G z)

theorem splice_unit (I : Finset (Edge V d)) (G z) (e) :
    0 ≤ O.splice I G z e ∧ O.splice I G z e ≤ 1 := by
  unfold splice
  split
  · exact O.unit G e
  · exact hit_mem _

theorem diff_nn (e f : Edge V d) (G) : 0 ≤ O.diff e f G := by
  unfold diff
  split <;> simp [abs_nonneg]

theorem scoreAt_change (hh : ∀ G, 0 ≤ h G ∧ h G ≤ 1)
    (r : ℕ) (s : Finset V) {I : Finset (Edge V d)} {e} (hi : e ∉ I) (z G) :
    |O.scoreAt h r s I G z - O.scoreAt h r s I (Cube.flip e G) z| ≤ O.cost h r s e G := by
  let u := peak r s (O.splice I G z)
  let v := peak r s (O.splice I (Cube.flip e G) z)
  have step : |u-v| ≤ ∑ f ∈ inside d s, O.diff e f G := by
    apply le_trans (peak_distance r s)
    apply sum_le_sum
    intro f _
    by_cases m : f ∈ I
    · have ne : f ≠ e := by rintro rfl; exact hi m
      simp [splice,m,diff,ne]
    · simp only [splice,ite_eq_right m,sub_self,abs_zero]
      exact O.diff_nn e f G
  have b : 0 ≤ v ∧ v ≤ load r d := peak_bounds r s (O.splice_unit _ _ _)
  change |h G*u-h (Cube.flip e G)*v| ≤ _
  rw [show h G*u-h (Cube.flip e G)*v = v*(h G-h (Cube.flip e G)) + h G*(u-v) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg b.1,abs_of_nonneg (hh G).1]
  exact add_le_add (mul_le_mul_of_nonneg_right b.2 (abs_nonneg _))
    ((mul_le_of_le_one_left (abs_nonneg _) (hh G).2).trans step)

theorem scoreAt_blend (hh : ∀ G, 0 ≤ h G ∧ h G ≤ 1)
    (r : ℕ) (s : Finset V) {I : Finset (Edge V d)} {e} (hi : e ∉ I) (z G) :
    O.scoreAt h r s (insert e I) G z ≤
      O.w G e * O.scoreAt h r s I G (insert e z) +
      (1-O.w G e) * O.scoreAt h r s I G (z \ {e}) := by
  unfold scoreAt
  rw [mul_left_comm (O.w G e),mul_left_comm (1-O.w G e),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hh G).1
  apply peak_blend (O.unit G e)
  intro f _
  by_cases ne : f = e
  · subst f; simp [splice,hi]
  · by_cases m : f ∈ I <;> simp [splice,ne,m] <;> ring

end Orientation
end TreeLaw.Capacity
