module

public import TreeLaw.Converse.Mask

/-! Locality is stated for the encoder on an actual induced subarray.
    All posterior, variation and common-background claims are derived. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity

structure Channel (V : Type) [Fintype V] (d : ℕ) (Y : Type) [Fintype Y] where
  kernel : Set V → Flags V d → Dist Y
  local_on : ∀ S z u, Agree S.toFinset z u → kernel S z = kernel S u

namespace Channel
variable {V Y : Type} [Fintype V] [Fintype Y] {d r K : ℕ}
  (C : Channel V d Y) (A : Setting V d r)

def output (G : Flags V d) := A.masks.mix fun S => C.kernel S G

def cut (K : ℕ) (S : Set V) (G : Flags V d) :=
  if S.toFinset.card ≤ K then C.kernel S G else C.kernel ∅ ∅

def reduced (K : ℕ) (G : Flags V d) := A.masks.mix fun S => C.cut K S G

def realization (K : ℕ) (G : Flags V d) : Exposure.Local (A.sampler K) Y where
  t S y := A.masks.pm S * (C.cut K S G).pm y
  nonneg S y := mul_nonneg (A.masks.nn S) (Dist.nn _ _)
  row S := by rw [← mul_sum,Dist.total,mul_one]; rfl

theorem cut_local (K : ℕ) (S : Set V) (G : Flags V d) (f : Edge V d)
    (notSeen : ¬ visibleAt K S f) :
    C.cut K S G = C.cut K S (Cube.flip f G) := by
  unfold cut
  split
  · next h =>
    apply C.local_on
    intro e sub
    have ne : e ≠ f := by
      rintro rfl
      exact notSeen ⟨h,(sees_iff S e).mpr sub⟩
    exact (Cube.untouched ne G).symm
  · rfl

theorem avoids (K : ℕ) (G : Flags V d) (f : Edge V d) :
    (C.realization A K G).Avoid (C.realization A K (Cube.flip f G)) f := by
  intro S hz y
  change hit (visibleAt K S f) = 0 at hz
  have n : ¬ visibleAt K S f := fun h => one_ne_zero ((hit_true h).symm.trans hz)
  simp only [realization,C.cut_local K S G f n]

abbrev profile (K : ℕ) (G : Flags V d) := (C.realization A K G).law

theorem marginal (K : ℕ) (G : Flags V d) (y : Y) :
    (C.profile A K G).p y = (C.reduced A K G).pm y := rfl

theorem common (K : ℕ) (G : Flags V d) (f : Edge V d) (y : Y) :
    (C.profile A K G).p y - (C.profile A K G).r f y =
    (C.profile A K (Cube.flip f G)).p y - (C.profile A K (Cube.flip f G)).r f y :=
  Exposure.Local.same_background _ _ f (C.avoids A K G f) y

theorem output_variation (K : ℕ) (G : Flags V d) (f : Edge V d) :
    ∑ y, |(C.profile A K G).p y - (C.profile A K (Cube.flip f G)).p y| ≤ 2*A.q :=
  (Exposure.Local.output_change _ _ _ (C.avoids A K G f)).trans
    (mul_le_mul_of_nonneg_left (A.qCut_le K) (by norm_num))

theorem joint_variation (K : ℕ) (G : Flags V d) (f : Edge V d) :
    ∑ e, ∑ y, |(C.profile A K G).r e y - (C.profile A K (Cube.flip f G)).r e y| ≤
      2 * load K d * A.q :=
  (Exposure.Local.joint_change _ _ _ (C.avoids A K G f)).trans
    (mul_le_mul_of_nonneg_left (A.qCut_le K) (by unfold load; positivity))

theorem stability {τ : ℝ} (ht : 0 < τ) (K : ℕ) (G : Flags V d) (f : Edge V d) :
    ∑ e, |(C.profile A K G).raw τ e - (C.profile A K (Cube.flip f G)).raw τ e| ≤
      8 * load K d * A.q := by
  by_cases h : d ≤ K
  · exact (Exposure.Local.raw_stability _ _ ht (A.qCut_pos h) _ (C.avoids A K G f)).trans
      (mul_le_mul_of_nonneg_left (A.qCut_le K) (by unfold load; positivity))
  have n (S : Set V) : ¬ visibleAt K S f := by
    rintro ⟨l,sub⟩
    exact h (f.property.symm.trans_le ((card_le_card ((sees_iff S f).mp sub)).trans l))
  have eq : C.realization A K G = C.realization A K (Cube.flip f G) := by
    have same : (fun S y => A.masks.pm S * (C.cut K S G).pm y) =
        (fun S y => A.masks.pm S * (C.cut K S (Cube.flip f G)).pm y) := by
      funext S y
      rw [C.cut_local K S G f (n S)]
    unfold realization
    congr
  unfold profile
  rw [eq]
  simp [load,Nat.choose_eq_zero_of_lt (not_le.mp h)]

end Channel
end TreeLaw.Capacity
