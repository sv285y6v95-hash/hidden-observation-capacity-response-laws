module

public import TreeLaw.Capacity.MissBounds
public import TreeLaw.Void

/-!
The decoder flips the public default at precisely the reported
coordinates. The distribution of its errors is obtained from a single
fair default followed by conditionally independent letters.
-/
@[expose] public section
noncomputable section
open Classical Finset Real
namespace TreeLaw.Capacity
variable {V : Type} [Fintype V] {d r n : ℕ}

def announced (y : Fin n → Letter V d r) : Flags V d :=
  {e | ∃ i, e ∈ read (y i)}

def missed (z : Flags V d) (y : Fin n → Letter V d r) : Finset (Edge V d) :=
  (z \ announced y).toFinset

def guess (base : Flags V d) (y : Fin n → Letter V d r) :=
  Cube.toggle base (announced y)

theorem all_missed (J : Finset (Edge V d)) (z : Flags V d) (y : Fin n → Letter V d r) :
    J ⊆ missed z y ↔ (↑J : Set (Edge V d)) ⊆ z ∧ ∀ i, ¬touches J (y i) := by
  constructor
  · intro h
    constructor
    · exact fun _ he => (Set.mem_toFinset.mp (h he)).1
    · rintro i ⟨e,he,t⟩
      exact (Set.mem_toFinset.mp (h he)).2 ⟨i,t⟩
  · rintro ⟨sub,no⟩ e he
    refine Set.mem_toFinset.mpr ⟨sub he,?_⟩
    rintro ⟨i,t⟩
    exact no i ⟨e,he,t⟩

namespace Setting
variable (A : Setting V d r)

def errors (n : ℕ) : Dist (Finset (Edge V d)) :=
  (Cube.fair (Edge V d)).mix fun z => ((A.trial z).iid n).map (missed z)

def weight (n k : ℕ) := (A.errors n).pr (fun T => T.card = k)

def success (n : ℕ) (G : Flags V d) :=
  (Cube.fair (Edge V d)).E fun base =>
    ((A.trial (Cube.toggle base G)).iid n).pr (fun y => guess base y = G)

theorem valid_trace {z : Flags V d} {y : Fin n → Letter V d r}
    (hy : ((A.trial z).iid n).pm y ≠ 0) : announced y ⊆ z := by
  rintro e ⟨i,see⟩
  have hi : (A.trial z).pm (y i) ≠ 0 :=
    fun h => hy (prod_eq_zero (mem_univ i) h)
  exact A.no_false hi see

theorem exact_success (n : ℕ) (G : Flags V d) : A.success n G = A.weight n 0 := by
  let k := Cube.xorBy G
  have eq (base) : k base = Cube.toggle base G := by
    ext e
    by_cases h : e ∈ G <;> by_cases hb : e ∈ base <;> simp [k,Cube.xorBy,Cube.toggle,h,hb]
  rw [success,weight,Dist.pr,errors,Dist.mix_E]
  symm
  rw [← Dist.flat_perm k]
  symm
  apply Dist.E_congr
  intro base
  rw [eq,Dist.map_E]
  apply Dist.E_on
  intro y hy
  have sub := A.valid_trace hy
  have good : guess base y = G ↔ (missed (Cube.toggle base G) y).card = 0 := by
    rw [guess,missed,card_eq_zero,Set.toFinset_eq_empty,Set.sdiff_eq_empty]
    constructor
    · intro ok
      rw [← ok,Cube.toggle_twice]
    · intro t
      rw [Set.Subset.antisymm sub t,Cube.toggle_twice]
  exact congrArg hit (propext good)

theorem all_probability (n : ℕ) (J : Finset (Edge V d)) :
    (A.errors n).pr (fun T => J ⊆ T) = (1/2 : ℝ)^J.card * A.conditionalMiss n J := by
  let f (z : Flags V d) := (1 - (A.trial z).pr (touches J))^n
  unfold Dist.pr errors
  rw [Dist.mix_E]
  refine Eq.trans ?_ (Cube.force_all J f)
  apply Dist.E_congr
  intro z
  rw [Dist.map_E]
  simp only [all_missed,hit_and,Dist.mul]
  congr 1
  exact ((A.trial z).iid_pr n (fun y => ¬ touches J y)).trans
    (congrArg (· ^ n) ((A.trial z).pr_not (touches J)))

end Setting

variable {E : Type} [Fintype E]

theorem count_contained (t : Finset E) (j : ℕ) :
    ∑ J ∈ univ.powersetCard j, hit (J ⊆ t) = (t.card.choose j : ℝ) := by
  have h : ((univ : Finset E).powersetCard j).filter (· ⊆ t) = t.powersetCard j := by
    ext J
    simp [mem_powersetCard,and_comm]
  calc
    _ = ∑ J ∈ (univ : Finset E).powersetCard j, if J ⊆ t then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun J _ => ?_
      by_cases m : J ⊆ t <;> simp [m]
    _ = _ := by rw [← sum_filter,h]; simp [card_powersetCard]

theorem combinatorial_moment (P : Dist (Finset E)) (j : ℕ) :
    Void.binomial (fun k => P.pr (fun T => T.card = k)) (Fintype.card E) j =
      ∑ J ∈ univ.powersetCard j, P.pr (fun T => J ⊆ T) := by
  simp only [Void.binomial,Dist.pr,← Dist.mul_right,← Dist.sum]
  apply Dist.E_congr
  intro T
  rw [count_contained,sum_eq_single_of_mem T.card]
  · simp
  · exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  · intro k _ h
    simp [Ne.symm h]

namespace Setting
variable (A : Setting V d r)
def mainTerm (n j : ℕ) (e : ℝ) :=
  ((Fintype.card (Edge V d)).choose j : ℝ) * ((1/2 : ℝ)^j *
    exp (-(n : ℝ)*(j * A.theta) + e))

theorem moments (n j : ℕ) (small : (j : ℝ)*A.q ≤ 1/2) :
    A.mainTerm n j (-A.lowerErr n j) ≤
      Void.binomial (A.weight n) (Fintype.card (Edge V d)) j ∧
    Void.binomial (A.weight n) (Fintype.card (Edge V d)) j ≤
      A.mainTerm n j (A.upperErr n j) := by
  have eq (e : ℝ) : A.mainTerm n j e = ∑ _ ∈ (univ : Finset (Edge V d)).powersetCard j,
      (1/2 : ℝ)^j * exp (-(n : ℝ)*(j * A.theta) + e) := by
    simp [mainTerm,card_powersetCard]
  unfold weight
  rw [combinatorial_moment,eq,eq]
  constructor
  · apply sum_le_sum
    intro J hJ
    have size := (mem_powersetCard.mp hJ).2
    rw [A.all_probability,← size,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (A.conditional_lower n J (size.symm ▸ small)) (by positivity)
  · apply sum_le_sum
    intro J hJ
    have size := (mem_powersetCard.mp hJ).2
    rw [A.all_probability,← size]
    exact mul_le_mul_of_nonneg_left (A.conditional_upper n J) (by positivity)

end Setting
end TreeLaw.Capacity
