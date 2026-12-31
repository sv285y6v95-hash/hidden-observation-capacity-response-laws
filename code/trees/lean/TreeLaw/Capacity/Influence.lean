module

public import TreeLaw.Capacity.UnionRate

/-! The one-trial union probability under a random public default. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ}
namespace Setting
variable (A : Setting V d r) (J : Finset (Edge V d))

def unionRate (z : Flags V d) := (A.trial (↑J ∪ z)).pr (touches J)
def error (j : ℕ) := (j + 1 : ℝ) * ((j : ℝ)^2 * (A.q * A.p))

theorem union_eq (z) : A.unionRate J z = A.masks.E (fun S => chance J S z r) :=
  Dist.mix_E _ _ _

theorem union_nn (z) : 0 ≤ A.unionRate J z := (Dist.pr_mem _ _).1

theorem union_le (z) : A.unionRate J z ≤ J.card * A.q := by
  rw [A.union_eq]
  calc
    _ ≤ A.masks.E (fun S => ∑ e ∈ J, hit (sees S e)) := by
      apply Dist.mono
      intro S
      have nn (e : Edge V d) (_ : e ∈ J) := (hit_mem (sees S e)).1
      by_cases h : visible J S
      · obtain ⟨e,he,se⟩ := h
        exact (chance_mem J S z r).2.trans ((hit_true se).symm.trans_le (single_le_sum nn he))
      · rw [chance_zero J S z h]
        exact sum_nonneg nn
    _ = _ := by
      rw [Dist.sum]
      have eq (e) := A.includes e
      unfold Dist.pr at eq
      simp [eq]

theorem bad_le : A.masks.pr (bad J) ≤ (J.card : ℝ)^2 * (A.q * A.p) := by
  let t (e f : Edge V d) (S : Set V) :=
    if e = f then 0 else hit (sees S e ∧ sees S f)
  have nn (S : Set V) (e f : Edge V d) : 0 ≤ t e f S := by
    unfold t
    split
    · exact le_rfl
    · exact (hit_mem _).1
  calc
    _ ≤ A.masks.E (fun S => ∑ e ∈ J, ∑ f ∈ J, t e f S) := by
      apply Dist.mono
      intro S
      have pos (e) (_ : e ∈ J) : 0 ≤ ∑ f ∈ J, t e f S := sum_nonneg (fun _ _ => nn S e _)
      by_cases h : bad J S
      · rw [hit_true h]
        obtain ⟨e,he,f,hf,ne,pair⟩ := h
        apply le_trans _ (single_le_sum pos he)
        exact le_trans (by simp [t,ne,pair])
          (single_le_sum (f := fun u => t e u S) (fun _ _ => nn S e _) hf)
      · rw [hit_false h]
        exact sum_nonneg pos
    _ ≤ ∑ _ ∈ J, ∑ _ ∈ J, A.q * A.p := by
      simp only [Dist.sum]
      refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
      by_cases eq : e = f
      · simp only [t,eq,ite_true,Dist.const]
        exact mul_nonneg A.q_pos.le A.pos.le
      · simp only [t,ite_eq_right eq]
        exact A.overlap_le eq
    _ = _ := by simp; ring

theorem union_lip (f : Edge V d) (z) :
    |A.unionRate J z - A.unionRate J (Cube.flip f z)| ≤ A.sensitivity J f := by
  rw [A.union_eq,A.union_eq,← Dist.sub]
  apply le_trans (A.masks.abs _)
  apply le_trans (A.masks.mono (fun S => local_flip J S z r f))
  rw [Dist.sum,sensitivity]
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  by_cases h : e = f
  · simp [h]
  · simp only [ite_eq_right h,overlap,Dist.pr]

theorem forced_mean (e : Edge V d) :
    (Cube.fair (Edge V d)).E (fun z => A.report (insert e z) e) = A.theta := by
  have h := A.conditional e
  rw [Dist.fair_bit,Cube.force] at h
  linarith

theorem union_mean :
    |(Cube.fair (Edge V d)).E (A.unionRate J) - J.card * A.theta| ≤ A.error J.card := by
  let L (z : Flags V d) := ∑ e ∈ J, A.report (insert e z) e
  have eq : (Cube.fair (Edge V d)).E L = J.card * A.theta := by
    unfold L
    rw [Dist.sum]
    simp [A.forced_mean]
  rw [← eq,← Dist.sub]
  apply le_trans (Dist.abs _ _)
  apply Dist.upper
  intro z
  unfold L report
  rw [A.union_eq,← Dist.sum,← Dist.sub]
  apply le_trans (A.masks.abs _)
  apply le_trans (A.masks.mono (fun S => local_error J S z r))
  rw [Dist.mul]
  exact mul_le_mul_of_nonneg_left (A.bad_le J) (by positivity)

end Setting
end TreeLaw.Capacity
