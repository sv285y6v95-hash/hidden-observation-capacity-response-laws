module

public import TreeLaw.Antimatroid
public import TreeLaw.Bernoulli

/-!
Recover a labelled set system from a probability table. The new ground
set consists of distinct observable columns. Each column is represented
by the set of labels at which its value is one. No canonical choice of
a representative cover, a representative mask or a maximal chain enters
the definition of the reconstructed data.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Nested

variable {α β K : Type} [Field K] [LinearOrder K]
namespace Report

variable (J : Report β K)
def seen (z : β) := below J z z
def name (x y : β) : Set β := {z | seen J z ∧ column J x y z}
def names : Set (Set β) := {L | ∃ x y, cover J x y ∧ name J x y = L}
def row (z : β) : Set (Set β) := {L | L ∈ names J ∧ z ∈ L}
def priced (L : Set β) (k : K) : Prop :=
  ∃ x y, cover J x y ∧ name J x y = L ∧ rate J x y = k

end Report

namespace Channel

variable (c : Channel α β)

def fingerprint (v : α) : Set β := {z | ∃ S, c.out S = z ∧ v ∈ c.core S}

theorem mem_fingerprint (h : c.Faithful) (S : Set α) (v : α) :
    c.out S ∈ c.fingerprint v ↔ v ∈ c.core S := by
  refine ⟨?_,fun hv => ⟨S,rfl,hv⟩⟩
  rintro ⟨T,e,m⟩
  rwa [← h T S e]

variable [Fintype α]

theorem fingerprint_injective (h : c.Faithful) (acc : c.Accessible)
    (ground : c.core Set.univ = Set.univ) : Function.Injective c.fingerprint := by
  intro u v e
  apply c.unique_name (c.exposed_of_accessible acc ground)
  intro S
  rw [← c.mem_fingerprint h,← c.mem_fingerprint h,e]

variable [IsStrictOrderedRing K] (w : Set α → K)

lemma seen_iff (pos : ∀ S, 0 < w S) (z : β) :
    Report.seen (c.report w) z ↔ ∃ S, c.out S = z := by
  rw [Report.seen,c.below_iff w pos]
  constructor
  · rintro ⟨S,_,_,e,_⟩
    exact ⟨S,e⟩
  · rintro ⟨S,rfl⟩
    exact c.reach Set.Subset.rfl

lemma cover_observed (pos : ∀ S, 0 < w S) (x y : β) :
    Report.cover (c.report w) x y ↔ c.Cover x y := by
  simp only [Report.cover,Cover,c.below_iff w pos]

lemma name_eq (pos : ∀ S, 0 < w S) (h : c.Faithful)
    {A B : Set α} {v : α} (miss : v ∉ c.core A)
    (add : c.core B = insert v (c.core A)) :
    Report.name (c.report w) (c.out A) (c.out B) = c.fingerprint v := by
  have eq (z) : Report.column (c.report w) (c.out A) (c.out B) z ↔
      c.Column (c.out A) (c.out B) z := by
    simp only [Report.column,Column,c.below_iff w pos]
  ext z
  simp only [Report.name,Set.mem_ofPred_eq,c.seen_iff w pos,eq]
  constructor
  · rintro ⟨⟨S,rfl⟩,e⟩
    exact ⟨S,rfl,(c.column h miss add S).mp e⟩
  · rintro ⟨S,rfl,m⟩
    exact ⟨⟨S,rfl⟩,(c.column h miss add S).mpr m⟩

/-- This step is valid even for dependent coordinates within each mask. -/
theorem names_eq (pos : ∀ S, 0 < w S) (h : c.Faithful) (acc : c.Accessible)
    (ground : c.core Set.univ = Set.univ) :
    Report.names (c.report w) = Set.range c.fingerprint := by
  ext L
  constructor
  · rintro ⟨x,y,cov,rfl⟩
    have cover := (c.cover_observed w pos x y).mp cov
    obtain ⟨A,B,_,rfl,rfl⟩ := cover.1
    obtain ⟨v,miss,add⟩ := (c.cover_iff h acc A B).mp cover
    exact ⟨v,(c.name_eq w pos h miss add).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨A,B,miss,add⟩ := c.exposed_of_accessible acc ground v
    exact ⟨_,_,(c.cover_observed w pos _ _).mpr
      ((c.cover_iff h acc A B).mpr ⟨v,miss,add⟩),c.name_eq w pos h miss add⟩

theorem row_eq (pos : ∀ S, 0 < w S) (h : c.Faithful) (acc : c.Accessible)
    (ground : c.core Set.univ = Set.univ) (S : Set α) :
    Report.row (c.report w) (c.out S) = c.fingerprint '' c.core S := by
  ext L
  simp only [Report.row,Set.mem_ofPred_eq,c.names_eq w pos h acc ground]
  constructor
  · rintro ⟨⟨v,rfl⟩,m⟩
    exact ⟨v,(c.mem_fingerprint h S v).mp m,rfl⟩
  · rintro ⟨v,m,rfl⟩
    exact ⟨⟨v,rfl⟩,(c.mem_fingerprint h S v).mpr m⟩

variable (p : α → K)

theorem rate_eq (hp : ∀ v, 0 < p v) (hu : ∀ v, p v < 1) (h : c.Faithful)
    {A B : Set α} {v : α} (miss : v ∉ c.core A)
    (add : c.core B = insert v (c.core A)) :
    Report.rate (c.report (toss p)) (c.out A) (c.out B) = p v := by
  have eq := c.observed_first (toss p) (toss.positive p hp hu) (toss.total p)
  rw [Report.rate,eq,eq]
  exact c.retention _ h p hp (toss.inclusion p) miss add

/-- Each cover contributes precisely the price of the column it names.
    The converse includes all ground elements and excludes spurious columns. -/
theorem priced_iff (hp : ∀ v, 0 < p v) (hu : ∀ v, p v < 1) (h : c.Faithful)
    (acc : c.Accessible) (ground : c.core Set.univ = Set.univ)
    (L : Set β) (k : K) :
    Report.priced (c.report (toss p)) L k ↔ ∃ v, c.fingerprint v = L ∧ p v = k := by
  have pos := toss.positive p hp hu
  constructor
  · rintro ⟨x,y,cov,rfl,rfl⟩
    have cover := (c.cover_observed _ pos x y).mp cov
    obtain ⟨A,B,_,rfl,rfl⟩ := cover.1
    obtain ⟨v,miss,add⟩ := (c.cover_iff h acc A B).mp cover
    exact ⟨v,(c.name_eq _ pos h miss add).symm,(c.rate_eq p hp hu h miss add).symm⟩
  · rintro ⟨v,rfl,rfl⟩
    obtain ⟨A,B,miss,add⟩ := c.exposed_of_accessible acc ground v
    exact ⟨_,_,(c.cover_observed _ pos _ _).mpr
      ((c.cover_iff h acc A B).mpr ⟨v,miss,add⟩),c.name_eq _ pos h miss add,
      c.rate_eq p hp hu h miss add⟩

end Channel
end TreeLaw.Nested
