module

public import TreeLaw.Capacity.Witness

/-! The two one-trial probabilities. Conditional on a fixed array
    only the mask and the tie-break are averaged. The symmetry giving
    theta is taken over the fair array as well. -/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity

structure Setting (V : Type) [Fintype V] (d r : ℕ) where
  p : ℝ
  pos : 0 < p
  lt : p < 1
  size : d ≤ Fintype.card V

variable {V : Type} [Fintype V] {d r : ℕ}

def sees (s : Set V) (e : Edge V d) : Prop := (↑e.val : Set V) ⊆ s

theorem sees_iff (s : Set V) (e : Edge V d) : sees s e ↔ e.val ⊆ s.toFinset := by
  simp [sees,Set.subset_def,Finset.subset_iff]

theorem rate_bound (r : ℕ) (s : Finset V) (z : Flags V d) (e : Edge V d) :
    0 ≤ rate r s z e ∧ rate r s z e ≤ 1 := (draw r s z).pr_mem _

theorem rate_vanish (r : ℕ) (s : Finset V) (z : Flags V d) (e : Edge V d)
    (h : ¬(e ∈ z ∧ e.val ⊆ s)) : rate r s z e = 0 := by
  refine Eq.trans ?_ ((draw r s z).const 0)
  apply Dist.E_on
  intro t ht
  have sub := (chosen (Dist.uniform_on (winner_exists r s z) ht)).1
  exact hit_false fun q => h ⟨q.1,q.2.trans sub⟩

namespace Setting
variable (A : Setting V d r)

def masks := Dist.coins (fun _ : V => A.p) (fun _ => A.pos) (fun _ => A.lt)
def report (z : Flags V d) (e : Edge V d) := A.masks.E fun S => rate r S.toFinset z e
def reportMean (e : Edge V d) := (Dist.flat (Flags V d)).E fun z => A.report z e
def maximum := (Dist.flat (Flags V d)).E fun z => A.masks.E fun S => (best r S.toFinset z : ℝ)
def theta := 2 * A.maximum / Fintype.card (Edge V d)
def q := A.p^d

theorem mask_include (t : Finset V) :
    A.masks.pr (fun S => (↑t : Set V) ⊆ S) = A.p ^ t.card := by
  rw [masks,Dist.contains]
  simp

theorem includes (e : Edge V d) : A.masks.pr (fun S => sees S e) = A.q := by
  unfold sees q
  rw [A.mask_include,e.property]

theorem mask_perm (π : Equiv.Perm V) (S : Set V) :
    A.masks.pm (π.setCongr S) = A.masks.pm S := by
  unfold masks Dist.coins
  dsimp only [Nested.toss]
  symm
  refine Fintype.prod_equiv π _ _ fun i => ?_
  simp [Equiv.setCongr_apply]

theorem report_perm (π : Equiv.Perm V) (z : Flags V d) (e : Edge V d) :
    A.report z e = A.report ((rename d π).setCongr z) (rename d π e) := by
  apply Dist.relabel _ _ π.setCongr (A.mask_perm π)
  intro S
  have eq : (π.setCongr S).toFinset = π.finsetCongr S.toFinset := by
    ext i
    obtain ⟨j,rfl⟩ := π.surjective i
    simp [Equiv.setCongr_apply]
  rw [eq,rate_rename]

theorem all_equal (e f : Edge V d) : A.reportMean e = A.reportMean f := by
  obtain ⟨π,rfl⟩ := transitive e f
  exact Dist.relabel _ _ (rename d π).setCongr (fun _ => rfl) _ _
    (fun z => (A.report_perm π z e).symm)

theorem yield_sum : ∑ e : Edge V d, A.reportMean e = A.maximum := by
  unfold reportMean report maximum
  simp only [← Dist.sum,rate_sum]

theorem unconditional (e : Edge V d) : A.reportMean e = A.theta / 2 := by
  have z := A.yield_sum
  have pos : 0 < (Fintype.card (Edge V d) : ℝ) :=
    by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  simp_rw [fun f => A.all_equal f e] at z
  rw [sum_const,card_univ,nsmul_eq_mul] at z
  rw [theta,← z]
  field_simp

theorem inactive {z : Flags V d} {e : Edge V d} (h : e ∉ z) : A.report z e = 0 := by
  refine Eq.trans ?_ (A.masks.const 0)
  apply Dist.E_congr
  exact fun _ => rate_vanish _ _ _ _ fun q => h q.1

theorem conditional (e : Edge V d) :
    ((Dist.flat (Flags V d)).E fun z => hit (e ∈ z) * A.report z e) /
      (Dist.flat (Flags V d)).pr (fun z => e ∈ z) = A.theta := by
  have eq (z : Flags V d) : hit (e ∈ z) * A.report z e = A.report z e := by
    by_cases h : e ∈ z
    · simp [h]
    · rw [A.inactive h,mul_zero]
  rw [Dist.E_congr _ eq,Dist.fair_bit]
  change A.reportMean e / _ = _
  rw [A.unconditional]
  ring

theorem report_bounds (z : Flags V d) (e : Edge V d) :
    0 ≤ A.report z e ∧ A.report z e ≤ hit (e ∈ z) * A.q := by
  refine ⟨A.masks.nonneg fun S => (rate_bound _ S.toFinset z e).1,?_⟩
  rw [← A.includes e,Dist.pr,← Dist.mul]
  apply Dist.mono
  intro S
  by_cases h : e ∈ z ∧ e.val ⊆ S.toFinset
  · rw [hit_true h.1,hit_true ((sees_iff S e).mpr h.2),one_mul]
    exact (rate_bound ..).2
  · rw [rate_vanish _ _ _ _ h]
    exact mul_nonneg (hit_mem _).1 (hit_mem _).1

theorem theta_le : A.theta ≤ A.q := by
  have ne : Nonempty (Edge V d) := Fintype.card_pos_iff.mp
    (by rw [edges]; exact Nat.choose_pos A.size)
  obtain ⟨e⟩ := ne
  have u : A.reportMean e ≤ (Dist.flat (Flags V d)).pr (fun z => e ∈ z) * A.q := by
    rw [Dist.pr,← Dist.mul_right]
    exact Dist.mono _ fun z => (A.report_bounds z e).2
  rw [A.unconditional,Dist.fair_bit] at u
  linarith

end Setting
end TreeLaw.Capacity
