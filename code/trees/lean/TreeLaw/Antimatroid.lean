module

public import TreeLaw.Joint

/-!
A finite antimatroid and an arbitrary response function. Only values
on feasible sets are ever used. Ground elements absent from all feasible
sets are allowed until reconstruction of the ground set is requested.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Nested

structure Antimatroid (α : Type) where
  good : Set α → Prop
  empty : good ∅
  union : ∀ {A B}, good A → good B → good (A ∪ B)
  peel : ∀ {B}, good B → B.Nonempty → ∃ v ∈ B, good (B \ {v})

namespace Antimatroid
variable {α β K : Type} (F : Antimatroid α)

def core (S : Set α) : Set α := {v | ∃ T, F.good T ∧ T ⊆ S ∧ v ∈ T}

def Spans : Prop := ∀ v, ∃ T, F.good T ∧ v ∈ T

def Path (P : Set α) (v : α) : Prop :=
  F.good P ∧ v ∈ P ∧ ∀ T, F.good T → T ⊆ P → v ∈ T → P ⊆ T

def Separates (r : Set α → β) : Prop :=
  ∀ v P, F.Path P v → ∀ T, F.good T → T ⊂ P → r T ≠ r P

def Distinguishes (r : Set α → β) : Prop :=
  ∀ A B, F.good A → F.good B → r A = r B → A = B

lemma inside (S) : F.core S ⊆ S := by
  rintro v ⟨T,_,sub,hv⟩
  exact sub hv

lemma mono {S T} (h : S ⊆ T) : F.core S ⊆ F.core T := by
  rintro v ⟨U,g,su,hv⟩
  exact ⟨U,g,su.trans h,hv⟩

lemma fixed {S} (h : F.good S) : F.core S = S :=
  Set.Subset.antisymm (F.inside _) fun _ hv => ⟨_,h,Set.Subset.rfl,hv⟩

lemma ground (h : F.Spans) : F.core Set.univ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨T,g,m⟩ := h v
  exact ⟨T,g,Set.subset_univ _,m⟩

variable [Fintype α]

/-- Union closure makes the largest feasible subset well defined. -/
lemma good_core (S) : F.good (F.core S) := by
  let pool := univ.filter fun T : Set α => F.good T ∧ T ⊆ S
  have ne : pool.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,F.empty,Set.empty_subset _⟩⟩
  obtain ⟨A,ha,big⟩ := exists_max_image pool Set.ncard ne
  obtain ⟨g,sub⟩ := (mem_filter.mp ha).2
  suffices F.core S = A by rwa [this]
  refine Set.Subset.antisymm ?_ (fun _ hv => ⟨A,g,sub,hv⟩)
  rintro v ⟨B,hb,bs,vb⟩
  by_contra hn
  have drop : A ⊂ A ∪ B := ⟨Set.subset_union_left,fun l => hn (l (.inr vb))⟩
  exact (not_lt.mpr (big (A ∪ B) (mem_filter.mpr
    ⟨mem_univ _,F.union g hb,Set.union_subset sub bs⟩))) (Set.ncard_lt_ncard drop)

lemma fixed_iff (S) : F.core S = S ↔ F.good S :=
  ⟨fun h => h ▸ F.good_core S,F.fixed⟩

def channel (r : Set α → β) : Channel α β where
  core := F.core
  inside := F.inside
  mono := F.mono
  fixed S := F.fixed (F.good_core S)
  tag := r

theorem accessible (r : Set α → β) : (F.channel r).Accessible := by
  intro B eq ne
  obtain ⟨v,h,g⟩ := F.peel ((F.fixed_iff B).mp eq) ne
  exact ⟨v,h,F.fixed g⟩

theorem path_exists {A : Set α} {v} (hv : v ∈ F.core A) :
    ∃ P, P ⊆ F.core A ∧ F.Path P v := by
  let pool := univ.filter fun P : Set α => F.good P ∧ P ⊆ F.core A ∧ v ∈ P
  have ne : pool.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,F.good_core A,Set.Subset.rfl,hv⟩⟩
  obtain ⟨P,hp,small⟩ := exists_min_image pool Set.ncard ne
  obtain ⟨g,sub,m⟩ := (mem_filter.mp hp).2
  refine ⟨P,sub,g,m,fun T gt ts mt => ?_⟩
  by_contra hn
  exact (not_lt.mpr (small T (mem_filter.mpr ⟨mem_univ _,gt,ts.trans sub,mt⟩)))
    (Set.ncard_lt_ncard (show T ⊂ P from ⟨ts,hn⟩))

theorem paths {r : Set α → β} (h : F.Separates r) : (F.channel r).Paths := by
  intro A v hv
  obtain ⟨P,sub,path⟩ := F.path_exists (A := A) hv
  refine ⟨P,sub,fun T ts eq => ?_⟩
  change r (F.core T) = r (F.core P) at eq
  rw [F.fixed path.1] at eq
  by_contra hn
  exact h v P path (F.core T) (F.good_core _) ⟨(F.inside T).trans ts,
    fun e => hn (F.inside T (e path.2.1))⟩ eq

theorem faithful_iff (r : Set α → β) :
    (F.channel r).Faithful ↔ F.Distinguishes r := by
  constructor
  · intro h A B ga gb eq
    have hh : r (F.core A) = r (F.core B) := by rwa [F.fixed ga,F.fixed gb]
    have e : F.core A = F.core B := h A B hh
    rwa [F.fixed ga,F.fixed gb] at e
  · exact fun h A B => h _ _ (F.good_core A) (F.good_core B)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- No coordinate independence or spanning hypothesis is needed for this equivalence. -/
theorem square_law (r : Set α → β) (w : Set α → K)
    (pos : ∀ S, 0 < w S) (norm : ∑ S, w S = 1) (sep : F.Separates r) :
    Report.passes ((F.channel r).report w) ↔ F.Distinguishes r :=
  ((F.channel r).observable_criterion w pos norm (F.paths sep)).trans (F.faithful_iff r)

end Antimatroid
end TreeLaw.Nested
