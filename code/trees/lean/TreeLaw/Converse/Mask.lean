module

public import TreeLaw.Capacity.Achievability
public import TreeLaw.Observation

/-! The sampler seen by a truncated local encoder. Masks larger than K
    are discarded. qCut is its true coordinate marginal; we use q=p^d
    only as an upper bound. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r K : ℕ}

def visibleAt (K : ℕ) (S : Set V) (e : Edge V d) := S.toFinset.card ≤ K ∧ sees S e

def load (K d : ℕ) := (K.choose d : ℝ)

theorem sees_count (S : Set V) (d : ℕ) :
    ∑ e : Edge V d, hit (sees S e) = (S.toFinset.card.choose d : ℝ) := by
  rw [hit_sum,← subedges]
  congr 2
  ext e
  simp [sees_iff]

theorem cut_load (K d : ℕ) (S : Set V) :
    ∑ e : Edge V d, hit (visibleAt K S e) ≤ load K d := by
  by_cases h : S.toFinset.card ≤ K
  · simp only [visibleAt,h,true_and,sees_count,load]
    exact_mod_cast Nat.choose_le_choose d h
  · simp only [visibleAt,h,false_and]
    simp [load]

namespace Setting
variable (A : Setting V d r)

def anchor : Edge V d := Classical.choice (Fintype.card_pos_iff.mp
  (by rw [edges]; exact Nat.choose_pos A.size))

def qCut (K : ℕ) := A.masks.pr fun S => visibleAt K S A.anchor

theorem cut_marginal (K : ℕ) (e : Edge V d) :
    A.masks.pr (fun S => visibleAt K S e) = A.qCut K := by
  obtain ⟨π,hπ⟩ := transitive e A.anchor
  unfold qCut Dist.pr
  apply Dist.relabel _ _ π.setCongr (A.mask_perm π)
  intro S
  have eq : (π.setCongr S).toFinset = π.finsetCongr S.toFinset := by
    ext i
    obtain ⟨j,rfl⟩ := π.surjective i
    simp [Equiv.setCongr_apply]
  rw [← hπ]
  simp only [visibleAt,sees_iff,eq,rename_sub]
  simp

theorem qCut_le (K : ℕ) : A.qCut K ≤ A.q := by
  rw [qCut,← A.includes A.anchor]
  exact Dist.pr_mono _ fun _ h => h.2

theorem qCut_pos (k : d ≤ K) : 0 < A.qCut K := by
  have hitM : visibleAt K (↑A.anchor.val : Set V) A.anchor :=
    ⟨by simpa [A.anchor.property],Set.Subset.rfl⟩
  unfold qCut Dist.pr Dist.E
  apply sum_pos' (fun S _ => mul_nonneg (A.masks.nn _) (hit_mem _).1)
  refine ⟨_,mem_univ (↑A.anchor.val : Set V),?_⟩
  rw [hit_true hitM,mul_one,A.mask_atom]
  exact mul_pos (pow_pos A.pos _) (pow_pos (sub_pos.mpr A.lt) _)

def sampler (K : ℕ) :
    Exposure.Sampler (Set V) (Edge V d) ℝ (A.qCut K) (load K d) where
  w := A.masks.pm
  inc S e := hit (visibleAt K S e)
  nonneg _ _ := (hit_mem _).1
  unit _ _ := (hit_mem _).2
  binary S e := by by_cases h : visibleAt K S e <;> simp [h]
  load := cut_load K d
  pair e := by
    rw [← A.cut_marginal K e]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  size := Nat.cast_nonneg _

end Setting
end TreeLaw.Capacity
