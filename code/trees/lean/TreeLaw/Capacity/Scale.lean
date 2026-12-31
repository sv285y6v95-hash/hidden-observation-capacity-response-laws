module

public import TreeLaw.Capacity.Misses
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! Elementary estimates on the capacity scale. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ}

theorem choose_grows (hd : 1 ≤ d) (n : ℕ) : n+1 ≤ n.choose d + d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [Nat.choose_succ_succ]
      have := Nat.choose_pos h
      omega
    · omega

namespace Setting
variable (A : Setting V d r)

theorem mask_atom (t : Finset V) :
    A.masks.pm (↑t : Set V) = A.p ^ t.card * (1-A.p) ^ (Fintype.card V - t.card) := by
  simp only [masks,Dist.coins,Nested.toss,mem_coe]
  rw [prod_ite]
  have h : (univ.filter fun i => i ∉ t) = univ \ t := by ext; simp
  rw [h,prod_const,prod_const,card_sdiff_of_subset (subset_univ _)]
  simp

theorem full_visible (s : Finset V) (z : Flags V d) (e : Edge V d)
    (small : s.card ≤ r) (sub : e.val ⊆ s) (active : e ∈ z) :
    rate r s z e = 1 := by
  refine Eq.trans ?_ ((draw r s z).const 1)
  apply Dist.E_on
  intro t ht
  obtain ⟨⟨ts,sz⟩,_⟩ := mem_winners.mp (Dist.uniform_on (winner_exists r s z) ht)
  rw [min_eq_right small] at sz
  have eq := eq_of_subset_of_card_le ts sz.symm.le
  exact hit_true ⟨active,eq.symm ▸ sub⟩

theorem theta_lower (hr : d ≤ r) :
    A.q * (1-A.p) ^ (Fintype.card V - d) ≤ A.theta := by
  have ne : Nonempty (Edge V d) := Fintype.card_pos_iff.mp
    (by rw [edges]; exact Nat.choose_pos A.size)
  obtain ⟨e⟩ := ne
  rw [← A.forced_mean e]
  apply Dist.lower
  intro z
  unfold report Dist.E
  have nn (S : Set V) (_ : S ∈ univ) :
      0 ≤ A.masks.pm S * rate r S.toFinset (insert e z) e :=
    mul_nonneg (A.masks.nn S) (rate_bound ..).1
  apply le_trans _ (single_le_sum nn (mem_univ (↑e.val : Set V)))
  rw [A.mask_atom,Finset.toFinset_coe,full_visible _ _ e (e.property.trans_le hr)
    (Subset.refl _) (Set.mem_insert ..),e.property,mul_one]
  exact le_rfl

theorem theta_ratio (hr : d ≤ r) (small : A.p ≤ 1/2) :
    A.q ≤ exp (2 * (Fintype.card V * A.p)) * A.theta := by
  have b : exp (-(2 * (Fintype.card V * A.p))) ≤ (1-A.p)^(Fintype.card V-d) := by
    apply le_trans _ (pow_le_pow_of_le_one (sub_nonneg.mpr A.lt.le)
      (sub_le_self _ A.pos.le) (Nat.sub_le _ d))
    apply le_trans _ (miss_lower _ small)
    rw [exp_le_exp]
    have bound : A.p + 2 * A.p^2 ≤ 2*A.p := by nlinarith [A.pos]
    nlinarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  rw [mul_comm,← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
  exact (mul_le_mul_of_nonneg_left b A.q_pos.le).trans (A.theta_lower hr)

end Setting
end TreeLaw.Capacity
