module

public import TreeLaw.Principal

/-!
The observable law. An event of a pair of reported labels has a mass.
All definitions in Report take just these masses as inputs. Labels may
live in an infinite alphabet, even though the mask sets are finite.
-/
@[expose] public section
noncomputable section
open Classical Finset

namespace TreeLaw.Nested
variable {α β γ K : Type}

abbrev Report (β K : Type) := (β → β → Prop) → K

namespace Report
variable (J : Report β K)

def atom (x y : β) := J fun u v => u = x ∧ v = y

variable [Field K] [LinearOrder K]

def below (x y : β) : Prop := 0 < atom J y x
def ordered : Prop :=
  (∀ x y, below J x y → below J y x → x = y) ∧
  (∀ x y z, below J x y → below J y z → below J x z)

def a (x : β) := J fun y _ => below J x y
def b (x : β) := J fun y z => below J x y ∧ below J x z
def passes : Prop := ordered J ∧ ∀ x, b J x = (a J x)^2

def cover (x y : β) : Prop :=
  below J x y ∧ x ≠ y ∧ ∀ z, below J x z → below J z y → z = x ∨ z = y

def column (x y z : β) : Prop :=
  ∀ t, below J x t → below J z t → below J y t

def rate (x y : β) := a J y / a J x

end Report

variable [Field K]

namespace Channel
variable [Fintype α] (c : Channel α β) (w : Set α → K)

/-- Independent copies of a mask of law w. No independence within a mask. -/
def report : Report β K := fun P =>
  ∑ S : Set α, ∑ T : Set α, if P (c.out S) (c.out (S ∩ T)) then w S * w T else 0

def alphabet := univ.image c.out

theorem atoms_sum (U : Finset β) (large : ∀ S, c.out S ∈ U) (P : β → β → Prop) :
    c.report w P = ∑ x ∈ U, ∑ y ∈ U, if P x y then Report.atom (c.report w) x y else 0 := by
  let t (x y : β) (S T : Set α) :=
    if P x y then
      @ite K (c.out S = x ∧ c.out (S ∩ T) = y) (Classical.propDecidable _) (w S * w T) 0
    else 0
  have one (S T : Set α) :
      (if P (c.out S) (c.out (S ∩ T)) then w S * w T else 0) =
        ∑ x ∈ U, ∑ y ∈ U, t x y S T := by
    rw [sum_eq_single_of_mem (c.out S) (large S)]
    · rw [sum_eq_single_of_mem (c.out (S ∩ T)) (large _)]
      · simp [t]
      · intro y _ h
        simp [t,Ne.symm h]
    · intro x _ h
      simp [t,Ne.symm h]
  unfold report
  simp_rw [one]
  calc
    _ = ∑ x ∈ U, ∑ S : Set α, ∑ y ∈ U, ∑ T : Set α, t x y S T := by
      rw [sum_comm (s := U) (t := univ)]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : P x y <;> simp [t,h,Report.atom]

theorem report_eq_of_atoms [Fintype γ] (d : Channel γ β) (z : Set γ → K)
    (eq : ∀ x y, Report.atom (c.report w) x y = Report.atom (d.report z) x y) :
    c.report w = d.report z := by
  let U := c.alphabet ∪ d.alphabet
  have left (S) : c.out S ∈ U := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have right (S) : d.out S ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  funext P
  rw [c.atoms_sum w U left P,d.atoms_sum z U right P]
  simp_rw [eq]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem below_iff (pos : ∀ S, 0 < w S) (x y : β) :
    Report.below (c.report w) x y ↔ c.Reach x y := by
  let t (S T : Set α) :=
    @ite K (c.out S = y ∧ c.out (S ∩ T) = x) (Classical.propDecidable _) (w S * w T) 0
  have nn (S T : Set α) : 0 ≤ t S T := by
    unfold t
    split
    · exact (mul_pos (pos S) (pos T)).le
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
    simpa [t,Set.inter_eq_self_of_subset_right ab] using mul_pos (pos B) (pos A)

theorem observed_first (pos : ∀ S, 0 < w S) (norm : ∑ S, w S = 1) (x : β) :
    Report.a (c.report w) x = first w (c.Upper x) := by
  unfold Report.a first
  change (∑ S : Set α, ∑ T : Set α, if Report.below (c.report w) x (c.out S)
    then w S * w T else 0) = _
  apply sum_congr rfl
  intro S _
  by_cases h : c.Upper x S
  · have b := (c.below_iff w pos _ _).mpr h
    simp [b, h, ← mul_sum, norm]
  · have b : ¬Report.below (c.report w) x (c.out S) :=
      fun e => h ((c.below_iff w pos _ _).mp e)
    simp [b,h]

theorem observed_both (pos : ∀ S, 0 < w S) (ord : c.Ordered) (x : β) :
    Report.b (c.report w) x = second w (c.Upper x) := by
  unfold Report.b second
  rw [report]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  have h : c.Upper x (S ∩ T) → c.Upper x S := c.increasing ord x Set.inter_subset_left
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  apply propext
  simp only [c.below_iff w pos,Upper]
  exact and_iff_right_of_imp h

theorem observable_criterion (pos : ∀ S, 0 < w S) (norm : ∑ S, w S = 1)
    (paths : c.Paths) :
    Report.passes (c.report w) ↔ c.Faithful := by
  rw [← c.criterion w pos paths]
  have ord : Report.ordered (c.report w) ↔ c.Ordered := by
    simp only [Report.ordered,Ordered,c.below_iff w pos]
  constructor
  · rintro ⟨o,m⟩
    refine ⟨ord.mp o,fun x => ?_⟩
    rw [← c.observed_both w pos (ord.mp o),← c.observed_first w pos norm,m]
  · rintro ⟨o,m⟩
    refine ⟨ord.mpr o,fun x => ?_⟩
    rw [c.observed_both w pos o,c.observed_first w pos norm,m]

end Channel
end TreeLaw.Nested
