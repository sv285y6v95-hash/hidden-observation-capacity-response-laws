module

public import TreeLaw.MaskInformation

/-!
Independence between the two draws alone does not justify a square.
For faithful labels, the correct expression is a product. In a spanning
antimatroid with product masks, the square check is then equivalent
to equality of the two entire vectors of retention probabilities.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Nested
variable {α β K : Type} [Fintype α] [Field K]
namespace Channel
variable (c : Channel α β) (w z : Set α → K)

def pair : Report β K := fun P =>
  ∑ S : Set α, ∑ T : Set α, if P (c.out S) (c.out (S ∩ T)) then w S * z T else 0

theorem pair_self : c.pair w w = c.report w := rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem pair_below (hw : positiveLaw w) (hz : positiveLaw z) (x y : β) :
    Report.below (c.pair w z) x y ↔ c.Reach x y := by
  let t (S T : Set α) :=
    @ite K (c.out S = y ∧ c.out (S ∩ T) = x) (Classical.propDecidable _) (w S * z T) 0
  have nn (S T : Set α) : 0 ≤ t S T := by
    unfold t
    split
    · exact (mul_pos (hw.1 S) (hz.1 T)).le
    · exact le_rfl
  change (0 < ∑ S : Set α, ∑ T : Set α, t S T) ↔ _
  rw [sum_pos_iff_of_nonneg (fun S _ => sum_nonneg fun T _ => nn S T)]
  constructor
  · rintro ⟨S,_,h⟩
    obtain ⟨T,_,ht⟩ := (sum_pos_iff_of_nonneg (fun T _ => nn S T)).mp h
    unfold t at ht
    split at ht
    · next e => exact ⟨S ∩ T,S,Set.inter_subset_left,e.2,e.1⟩
    · exact (lt_irrefl _ ht).elim
  · rintro ⟨A,B,ab,rfl,rfl⟩
    refine ⟨B,mem_univ _,sum_pos' (fun T _ => nn B T) ⟨A,mem_univ _,?_⟩⟩
    simpa [t,Set.inter_eq_self_of_subset_right ab] using mul_pos (hw.1 B) (hz.1 A)

theorem pair_first (hw : positiveLaw w) (hz : positiveLaw z) (x : β) :
    Report.a (c.pair w z) x = first w (c.Upper x) := by
  unfold Report.a first
  rw [pair]
  refine sum_congr rfl fun S _ => ?_
  simp only [c.pair_below w z hw hz,Upper]
  by_cases h : c.Reach x (c.out S) <;> simp [h,← mul_sum,hz.2]

theorem pair_product (hw : positiveLaw w) (hz : positiveLaw z) (h : c.Faithful) (A : Set α) :
    Report.b (c.pair w z) (c.out A) =
    first w (c.Upper (c.out A)) * first z (c.Upper (c.out A)) := by
  unfold Report.b first
  rw [pair,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [c.pair_below w z hw hz,Upper,c.through h]
  have sub (B : Set α) : c.core A ⊆ c.core B ↔ c.core A ⊆ B :=
    (c.through h A B).symm.trans (c.principal h A B)
  have inter : c.core A ⊆ S ∩ T ↔ c.core A ⊆ S ∧ c.core A ⊆ T :=
    ⟨fun l => ⟨l.trans Set.inter_subset_left,l.trans Set.inter_subset_right⟩,
      fun l => Set.subset_inter l.1 l.2⟩
  simp only [sub,inter]
  by_cases s : c.core A ⊆ S <;> by_cases t : c.core A ⊆ T <;> simp [s,t]

theorem equal_upper (hw : positiveLaw w) (hz : positiveLaw z) (h : c.Faithful)
    (pass : Report.passes (c.pair w z)) (A : Set α) :
    first w (c.Upper (c.out A)) = first z (c.Upper (c.out A)) := by
  have pos : 0 < first w (c.Upper (c.out A)) := by
    unfold first
    apply sum_pos'
    · intro S _
      split
      · exact (hw.1 S).le
      · exact le_rfl
    · exact ⟨A,mem_univ _,by rw [ite_eq_left
        (show c.Upper (c.out A) A from c.reach Set.Subset.rfl)]; exact hw.1 A⟩
  have eq := pass.2 (c.out A)
  rw [c.pair_product w z hw hz h,c.pair_first w z hw hz,pow_two] at eq
  exact (mul_left_cancel₀ pos.ne' eq).symm

theorem square_iff_rates (p q : α → K)
    (hp : ∀ i, 0 < p i) (hu : ∀ i, p i < 1) (hq : ∀ i, 0 < q i) (hv : ∀ i, q i < 1)
    (h : c.Faithful) (acc : c.Accessible) (ground : c.core Set.univ = Set.univ) :
    Report.passes (c.pair (toss p) (toss q)) ↔ p = q := by
  have hw : positiveLaw (toss p) := ⟨toss.positive p hp hu,toss.total p⟩
  have hz : positiveLaw (toss q) := ⟨toss.positive q hq hv,toss.total q⟩
  constructor
  · intro pass
    have eq := c.equal_upper _ _ hw hz h pass
    funext i
    obtain ⟨A,B,m,a⟩ := c.exposed_of_accessible acc ground i
    rw [← c.retention _ h p hp (toss.inclusion p) m a,
      ← c.retention _ h q hq (toss.inclusion q) m a,eq,eq]
  · rintro rfl
    constructor
    · simp only [Report.ordered,c.pair_below _ _ hw hw]
      exact c.ordered h
    · intro x
      by_cases seen : ∃ S, c.out S = x
      · obtain ⟨A,rfl⟩ := seen
        rw [c.pair_product _ _ hw hw h,c.pair_first _ _ hw hw,pow_two]
      · have never (y : β) : ¬Report.below (c.pair (toss p) (toss p)) x y := by
          rw [c.pair_below _ _ hw hw]
          rintro ⟨S,_,_,e,_⟩
          exact seen ⟨S,e⟩
        unfold Report.b Report.a
        simp only [never,false_and]
        simp [pair]

end Channel
end TreeLaw.Nested
