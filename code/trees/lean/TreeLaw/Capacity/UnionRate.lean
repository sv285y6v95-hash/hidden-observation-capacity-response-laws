module

public import TreeLaw.Capacity.Overlap

/-!
Freeze a set J of flags at one. A trial hits J if it reports at least
one of them. Its probability depends on all the remaining flags. Here
we control both its mean and the effect of changing any one flag.
-/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r : ℕ}
variable (J : Finset (Edge V d)) (S : Set V) (z : Flags V d)

def touches (l : Letter V d r) := ∃ e ∈ J, e ∈ read l

def chance (r : ℕ) := (encoder r S.toFinset (↑J ∪ z)).pr (touches J)

def visible (J : Finset (Edge V d)) (S : Set V) := ∃ e ∈ J, sees S e
def bad (J : Finset (Edge V d)) (S : Set V) :=
  ∃ e ∈ J, ∃ f ∈ J, e ≠ f ∧ sees S e ∧ sees S f

theorem chance_mem (r : ℕ) : 0 ≤ chance J S z r ∧ chance J S z r ≤ 1 :=
  Dist.pr_mem _ _

theorem chance_zero (h : ¬visible J S) (r : ℕ) : chance J S z r = 0 := by
  refine Eq.trans ?_ ((encoder r S.toFinset (↑J ∪ z)).const 0)
  apply Dist.E_on
  intro l hl
  apply hit_false
  rintro ⟨e,he,see⟩
  obtain ⟨t,ht,_,readout⟩ := encoder_support hl
  exact h ⟨e,he,(sees_iff S e).mpr (((readout e).mp see).2.trans (chosen ht).1)⟩

theorem chance_single {e : Edge V d} (he : e ∈ J) (r : ℕ)
    (only : ∀ f ∈ J, sees S f → f = e) :
    chance J S z r = rate r S.toFinset (insert e z) e := by
  have agree : Agree S.toFinset (↑J ∪ z) (insert e z) := by
    intro f sub
    have eq : f ∈ J ↔ f = e := ⟨fun h => only f h ((sees_iff ..).mpr sub),by rintro rfl; exact he⟩
    simp only [Set.mem_union,Set.mem_insert_iff,mem_coe,eq]
  rw [← rate_local agree,← encoded_rate,chance]
  apply Dist.E_on
  intro l hl
  obtain ⟨t,ht,_,readout⟩ := encoder_support hl
  have iff : touches J l ↔ e ∈ read l := by
    refine ⟨?_,fun h => ⟨e,he,h⟩⟩
    rintro ⟨f,hf,a⟩
    have eq := only f hf ((sees_iff S f).mpr (((readout f).mp a).2.trans (chosen ht).1))
    rwa [← eq]
  rw [iff]

theorem local_error (r : ℕ) :
    |chance J S z r - ∑ e ∈ J, rate r S.toFinset (insert e z) e| ≤
      (J.card + 1 : ℝ) * hit (bad J S) := by
  by_cases b : bad J S
  · rw [hit_true b,mul_one]
    have g := chance_mem J S z r
    have nn : 0 ≤ ∑ e ∈ J, rate r S.toFinset (insert e z) e :=
      sum_nonneg fun _ _ => (rate_bound ..).1
    have up : ∑ e ∈ J, rate r S.toFinset (insert e z) e ≤ (J.card : ℝ) :=
      (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => (rate_bound ..).2).trans_eq (by simp)
    rw [abs_le]
    constructor <;> linarith
  rw [hit_false b,mul_zero]
  by_cases v : visible J S
  · obtain ⟨e,he,se⟩ := v
    have only (f) (hf : f ∈ J) (sf : sees S f) : f = e :=
      Classical.byContradiction fun ne => b ⟨f,hf,e,he,ne,sf,se⟩
    rw [sum_eq_single_of_mem e he, chance_single J S z he r only,sub_self,abs_zero]
    exact fun f hf ne => rate_vanish _ _ _ _ fun k =>
      ne (only f hf ((sees_iff S f).mpr k.2))
  · rw [chance_zero J S z v,sum_eq_zero,sub_self,abs_zero]
    exact fun f hf => rate_vanish _ _ _ _ fun k => v ⟨f,hf,(sees_iff S f).mpr k.2⟩

theorem local_flip (r : ℕ) (f : Edge V d) :
    |chance J S z r - chance J S (Cube.flip f z) r| ≤
      ∑ e ∈ J, if e = f then 0 else hit (sees S e ∧ sees S f) := by
  have nn (e : Edge V d) (_ : e ∈ J) :
      0 ≤ if e = f then (0 : ℝ) else hit (sees S e ∧ sees S f) := by
    split
    · exact le_rfl
    · exact (hit_mem _).1
  by_cases h : ∃ e ∈ J, e ≠ f ∧ sees S e ∧ sees S f
  · obtain ⟨e,he,ne,pair⟩ := h
    apply le_trans _ (single_le_sum nn he)
    rw [ite_eq_right ne,hit_true pair,abs_le]
    have a := chance_mem J S z r
    have b := chance_mem J S (Cube.flip f z) r
    constructor <;> linarith
  have eq : chance J S z r = chance J S (Cube.flip f z) r := by
    by_cases v : visible J S
    · have agree : Agree S.toFinset (↑J ∪ z) (↑J ∪ Cube.flip f z) := by
        intro i sub
        by_cases e : i = f
        · subst i
          obtain ⟨j,hj,sj⟩ := v
          have eq : j = f := Classical.byContradiction fun ne => h ⟨j,hj,ne,sj,(sees_iff ..).mpr sub⟩
          subst j
          simp [hj]
        · simp [Cube.untouched e]
      rw [chance,chance,agree.local_encoder]
    · rw [chance_zero J S z v,chance_zero J S _ v]
  rw [eq,sub_self,abs_zero]
  exact sum_nonneg nn

end TreeLaw.Capacity
