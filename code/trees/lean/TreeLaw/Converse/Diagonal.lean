module

public import TreeLaw.Converse.Channel

/-! The common flip in the stability estimate cannot be replaced by the
    summation index. The counterexample uses actual iid Bernoulli vertex
    masks, the logarithmic cutoff and a two-symbol local channel. -/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity.Diagonal
variable {V : Type} [Fintype V] {d r K : ℕ}

def alarm (V : Type) [Fintype V] (d : ℕ) : Channel V d Bool where
  kernel S G := Dist.pure (decide (∃ e ∈ G, sees S e))
  local_on S z u h := by
    have eq : (∃ e ∈ z, sees S e) ↔ (∃ e ∈ u, sees S e) := by
      constructor
      · rintro ⟨e,m,k⟩
        exact ⟨e,(h e ((sees_iff S e).mp k)).mp m,k⟩
      · rintro ⟨e,m,k⟩
        exact ⟨e,(h e ((sees_iff S e).mp k)).mpr m,k⟩
    simp only [eq]

theorem empty_cut (V : Type) [Fintype V] (d K) (S : Set V) :
    (alarm V d).cut K S ∅ = Dist.pure false := by
  unfold Channel.cut
  split <;> simp [alarm]

theorem single_cut (K : ℕ) (S : Set V) (e : Edge V d) :
    ((alarm V d).cut K S {e}).pm true = hit (visibleAt K S e) := by
  unfold Channel.cut
  split
  · next k =>
    rw [visibleAt]
    simp only [k,true_and]
    simp only [alarm,Dist.pure,Set.mem_singleton_iff,exists_eq_left]
    by_cases b : sees S e <;> simp [b]
  · next k =>
    have n : ¬visibleAt K S e := fun v => k v.1
    rw [hit_false n]
    simp [alarm,Dist.pure]

variable (A : Setting V d r)

theorem raw_empty (K : ℕ) (e : Edge V d) :
    ((alarm V d).profile A K ∅).raw (1/2) e =
      A.qCut K * Exposure.ramp (1/2) (A.qCut K) := by
  let B := (alarm V d).realization A K ∅
  have prob : B.margin false = 1 := by
    simp [B,Exposure.Local.margin,Channel.realization,empty_cut,Dist.pure,Dist.total]
  have no : B.joint e true = 0 := by
    simp [B,Exposure.Local.joint,Channel.realization,empty_cut,Dist.pure]
  have yes : B.joint e false = A.qCut K := by
    have h := B.norm e
    rwa [Fintype.sum_bool,no,zero_add] at h
  change B.law.raw (1/2) e = _
  rw [Exposure.Law.raw,Fintype.sum_bool,B.joint_eq,B.joint_eq,no,yes,zero_mul,zero_add]
  change A.qCut K * Exposure.ramp _ (B.joint e false / B.margin false) = _
  rw [yes,prob,div_one]

theorem raw_single (k : d ≤ K) (e : Edge V d) :
    ((alarm V d).profile A K {e}).raw (1/2) e = A.qCut K := by
  let B := (alarm V d).realization A K {e}
  have prob : B.margin true = A.qCut K := by
    refine Eq.trans ?_ (A.cut_marginal K e)
    simp only [B,Exposure.Local.margin,Channel.realization,single_cut,Dist.pr,Dist.E]
  have yes : B.joint e true = A.qCut K := by
    refine Eq.trans ?_ prob
    rw [Exposure.Local.joint,Exposure.Local.margin]
    apply sum_congr rfl
    intro S _
    change hit (visibleAt K S e) * (A.masks.pm S * ((alarm V d).cut K S {e}).pm true) = _
    rw [single_cut]
    change _ = A.masks.pm S * ((alarm V d).cut K S {e}).pm true
    rw [single_cut]
    by_cases h : visibleAt K S e <;> simp [h]
  have no : B.joint e false = 0 := by
    have h := B.norm e
    rw [Fintype.sum_bool,yes] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  change B.law.raw (1/2) e = _
  rw [Exposure.Law.raw,Fintype.sum_bool,B.joint_eq,B.joint_eq,no,yes,zero_mul,add_zero]
  change A.qCut K * Exposure.ramp _ (B.joint e true / B.margin true) = _
  rw [yes,prob,div_self (A.qCut_pos k).ne']
  norm_num [Exposure.ramp]

theorem gap (k : d ≤ K) (small : A.q ≤ 1/4) (e : Edge V d) :
    A.qCut K / 2 ≤ |((alarm V d).profile A K ∅).raw (1/2) e -
      ((alarm V d).profile A K (Cube.flip e ∅)).raw (1/2) e| := by
  rw [Cube.force_eq (Set.notMem_empty e),show insert e (∅ : Flags V d) = {e} by ext; simp,raw_empty,raw_single A k]
  refine le_trans ?_ (neg_le_abs _)
  have r : Exposure.ramp (1/2) (A.qCut K) ≤ 1/2 :=
    (min_le_right _ _).trans (by linarith [A.qCut_le K])
  linarith [mul_le_mul_of_nonneg_left r (A.qCut_pos k).le]

theorem cut_floor (k : d ≤ K) (sparse : (Fintype.card V : ℝ) * A.p ≤ 1/2) :
    A.q / 2 ≤ A.qCut K := by
  have base : 1/2 ≤ (1-A.p)^(Fintype.card V-d) := by
    apply le_trans _ (pow_le_pow_of_le_one (sub_nonneg.mpr A.lt.le)
      (sub_le_self _ A.pos.le) (Nat.sub_le _ d))
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow
      (show -2 ≤ -A.p from by linarith [A.lt]) (Fintype.card V))
  apply le_trans ((show A.q / 2 = A.q * (1/2) by ring).trans_le
    (mul_le_mul_of_nonneg_left base A.q_pos.le))
  let t := A.anchor.val
  have h : visibleAt K (↑t : Set V) A.anchor :=
    ⟨by simpa [t,A.anchor.property],Set.Subset.rfl⟩
  unfold Setting.qCut Dist.pr Dist.E
  apply le_trans _ (single_le_sum (f := fun S => A.masks.pm S * hit (visibleAt K S A.anchor))
    (fun S _ => mul_nonneg (A.masks.nn _) (hit_mem _).1) (mem_univ (↑t : Set V)))
  rw [hit_true h,mul_one,A.mask_atom,show t.card = d from A.anchor.property]
  exact le_rfl

theorem violates (k : d ≤ K) (sparse : (Fintype.card V : ℝ) * A.p ≤ 1/2)
    (small : A.q ≤ 1/4) (many : 32 * load K d < Fintype.card (Edge V d)) :
    8 * load K d * A.q <
      ∑ e, |((alarm V d).profile A K ∅).raw (1/2) e -
        ((alarm V d).profile A K (Cube.flip e ∅)).raw (1/2) e| := by
  apply lt_of_lt_of_le _ (sum_le_sum (s := univ) (fun e _ => gap A k small e))
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h := mul_lt_mul_of_pos_right many A.q_pos
  have g := mul_le_mul_of_nonneg_left (cut_floor A k sparse)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Edge V d)))
  linarith

theorem log_cut : 2 ≤ ⌈log 2016⌉₊ ∧ ⌈log 2016⌉₊ ≤ 11 := by
  have low : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have high : exp 1 ≤ 3 := by
    linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))).2]
  constructor
  · have e : 1 < log 2016 := (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
    have f := Nat.le_ceil (log 2016)
    have g : (1:ℝ) < ↑⌈log 2016⌉₊ := e.trans_le f
    exact_mod_cast g
  · rw [Nat.ceil_le,log_le_iff_le_exp (by norm_num)]
    have h := pow_le_pow_left₀ (by norm_num) low 11
    rw [← exp_natCast_mul,mul_one] at h
    exact le_trans (by norm_num) h

def example64 : Setting (Fin 64) 2 2 :=
  ⟨1/128,by norm_num,by norm_num,by simp⟩

/-- A concrete instance of the printed diagonal inequality with the
    opposite strict sign. The alphabet consists of two symbols. -/
theorem counterexample :
    let K := ⌈log (Fintype.card (Edge (Fin 64) 2))⌉₊
    let C := alarm (Fin 64) 2
    8 * load K 2 * example64.q <
      ∑ e, |(C.profile example64 K ∅).raw (1/2) e -
        (C.profile example64 K (Cube.flip e ∅)).raw (1/2) e| := by
  have m : Fintype.card (Edge (Fin 64) 2) = 2016 := by
    rw [edges,Fintype.card_fin]; decide
  intro K C
  have e : K = ⌈log 2016⌉₊ := by unfold K; rw [m]; norm_num
  refine violates example64 (e.symm ▸ log_cut.1) ?_ ?_ ?_
  · norm_num [example64]
  · norm_num [example64,Setting.q]
  · have l : load K 2 ≤ 55 := by
      have g := Nat.choose_le_choose 2 (show K ≤ 11 from e.trans_le log_cut.2)
      have y : Nat.choose 11 2 = 55 := by decide
      unfold load
      exact_mod_cast g.trans_eq y
    rw [m]
    norm_num
    linarith

end TreeLaw.Capacity.Diagonal
