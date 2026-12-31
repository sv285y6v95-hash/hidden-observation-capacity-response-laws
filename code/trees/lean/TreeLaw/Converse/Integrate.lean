module

public import TreeLaw.Converse.Rounding

/-! Integrating a comparison over the mask. An off-diagonal influence
    incurs the extra factor p because two different d-sets are needed. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ}

def variation {E : Type} [Fintype E] (h : Set E → ℝ) :=
  ∑ e, (Cube.fair E).E (fun G => |h G - h (Cube.flip e G)|)

theorem inside_sum (f : Edge V d → ℝ) (S : Set V) :
    ∑ e ∈ inside d S.toFinset, f e = ∑ e, hit (sees S e) * f e := by
  rw [inside,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : sees S e <;> simp only [← sees_iff,he,hit] <;> simp

namespace Orientation
variable (O : Orientation V d) (h : Flags V d → ℝ) (A : Setting V d r)

def total := ∑ e, ∑ f, (Cube.fair (Edge V d)).E (O.diff e f)

theorem integrated_cost (e : Edge V d) :
    A.masks.E (fun S => hit (sees S e) * (Cube.fair (Edge V d)).E (O.cost h r S.toFinset e)) ≤
      A.q * (load r d * (Cube.fair (Edge V d)).E (fun G => |h G - h (Cube.flip e G)|)) +
      A.q * A.p * ∑ f, (Cube.fair (Edge V d)).E (O.diff e f) := by
  let P := Cube.fair (Edge V d)
  let B := load r d * P.E (fun G => |h G - h (Cube.flip e G)|)
  let D (f) := P.E (O.diff e f)
  have split (S : Set V) : hit (sees S e) * P.E (O.cost h r S.toFinset e) =
      hit (sees S e) * B + ∑ f, hit (sees S e ∧ sees S f) * D f := by
    unfold cost
    simp only [inside_sum,Dist.add,Dist.mul,Dist.sum,mul_add,mul_sum,hit_and,mul_assoc]
    rfl
  rw [Dist.E_congr _ split,Dist.add,Dist.mul_right,Dist.sum]
  apply add_le_add
  · exact le_of_eq (congrArg (· * B) (A.includes e))
  · rw [mul_sum]
    apply sum_le_sum
    intro f _
    rw [Dist.mul_right]
    change A.overlap e f * D f ≤ A.q * A.p * D f
    by_cases ne : e = f
    · subst f
      have de : D e = 0 := by
        unfold D diff
        simp
      rw [de]
      simp
    exact mul_le_mul_of_nonneg_right (A.overlap_le ne) (P.nonneg (O.diff_nn e f))

theorem cost_bound :
    A.masks.E (fun S => ∑ e ∈ inside d S.toFinset,
      (Cube.fair (Edge V d)).E (O.cost h r S.toFinset e)) ≤
      A.q * load r d * variation h + A.q * A.p * O.total := by
  simp only [inside_sum,Dist.sum]
  apply le_trans (sum_le_sum (fun e _ => O.integrated_cost h A e))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  simp only [variation,total,mul_assoc,le_refl]

theorem integrate (hh : ∀ G, 0 ≤ h G ∧ h G ≤ 1) :
    (Cube.fair (Edge V d)).E (fun G => h G *
      A.masks.E (fun S => peak r S.toFinset (O.w G))) ≤
      (Cube.fair (Edge V d)).E h * A.maximum +
      (A.q * load r d * variation h + A.q * A.p * O.total) := by
  let P := Cube.fair (Edge V d)
  have e (G) : h G * A.masks.E (fun S => peak r S.toFinset (O.w G)) =
      A.masks.E (fun S => h G * peak r S.toFinset (O.w G)) := (Dist.mul ..).symm
  rw [Dist.E_congr P e,Dist.swap]
  apply (A.masks.mono (fun S => O.compare h hh r S.toFinset)).trans
  rw [Dist.add,Dist.mul,Dist.swap A.masks P]
  exact add_le_add le_rfl (O.cost_bound h A)

end Orientation
end TreeLaw.Capacity
