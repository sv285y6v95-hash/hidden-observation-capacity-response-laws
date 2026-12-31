module

public import TreeLaw.Inverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sets

/-!
An observable criterion for injectivity of a label on the fixed points
of a finite interior operator. Masks may have any full-support law.
-/
@[expose] public section
noncomputable section
open Classical
namespace TreeLaw.Nested
variable {α β K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Probability
variable [Fintype α] (w : Set α → K) (P : Set α → Prop)

def first := ∑ S : Set α, if P S then w S else 0

def second := ∑ S : Set α, ∑ T : Set α, if P (S ∩ T) then w S * w T else 0

theorem square (pos : ∀ S, 0 < w S) (inc : ∀ {S T}, S ⊆ T → P S → P T) :
    second w P = (first w P)^2 ↔ ∀ S T, P S → P T → P (S ∩ T) := by
  have weak (S T : Set α) :
      (if P (S ∩ T) then w S * w T else 0) ≤
      (if P S then w S else 0) * (if P T then w T else 0) := by
    by_cases st : P (S ∩ T)
    · simp [st,inc Set.inter_subset_left st,inc Set.inter_subset_right st]
    · rw [ite_eq_right st]
      exact mul_nonneg (by split <;> simp [le_of_lt (pos S)]) (by split <;> simp [le_of_lt (pos T)])
  rw [second,first,pow_two,Finset.sum_mul_sum]
  rw [Finset.sum_eq_sum_iff_of_le (fun S _ => Finset.sum_le_sum (fun T _ => weak S T))]
  constructor
  · intro h S T hs ht
    have z := (Finset.sum_eq_sum_iff_of_le (fun t _ => weak S t)).mp
      (h S (Finset.mem_univ _)) T (Finset.mem_univ _)
    by_contra st
    simp only [ite_eq_right st,ite_eq_left hs,ite_eq_left ht] at z
    exact (mul_pos (pos S) (pos T)).ne z
  · intro h S _
    apply Finset.sum_congr rfl
    intro T _
    have iff : P (S ∩ T) ↔ P S ∧ P T :=
      ⟨fun z => ⟨inc Set.inter_subset_left z,inc Set.inter_subset_right z⟩,
      fun z => h S T z.1 z.2⟩
    by_cases hs : P S <;> by_cases ht : P T <;> simp [iff,hs,ht]

end Probability

structure Channel (α β : Type) where
  core : Set α → Set α
  inside : ∀ S, core S ⊆ S
  mono : ∀ {S T}, S ⊆ T → core S ⊆ core T
  fixed : ∀ S, core (core S) = core S
  tag : Set α → β

namespace Channel
variable (c : Channel α β)

def out (S : Set α) := c.tag (c.core S)
def Faithful := ∀ A B, c.out A = c.out B → c.core A = c.core B
def Reach (x y : β) := ∃ A B, A ⊆ B ∧ c.out A = x ∧ c.out B = y
def Upper (x : β) (A : Set α) := c.Reach x (c.out A)

/-- Each retained element has a feasible witness separated from every
submask losing that element. Induced paths supply these witnesses in graphs. -/
def Paths := ∀ A, ∀ v ∈ c.core A, ∃ P : Set α, P ⊆ c.core A ∧
  ∀ T, T ⊆ P → c.out T = c.out P → v ∈ T

def Ordered := (∀ x y, c.Reach x y → c.Reach y x → x = y) ∧
  (∀ x y z, c.Reach x y → c.Reach y z → c.Reach x z)

lemma reach {A B : Set α} (h : A ⊆ B) : c.Reach (c.out A) (c.out B) :=
  ⟨A,B,h,rfl,rfl⟩

lemma out_core (A : Set α) : c.out (c.core A) = c.out A := by simp [out,c.fixed]

lemma through (h : c.Faithful) (A B : Set α) :
    c.Reach (c.out A) (c.out B) ↔ c.core A ⊆ c.core B := by
  constructor
  · rintro ⟨S,T,st,a,b⟩
    rw [← h S A a, ← h T B b]
    exact c.mono st
  · exact fun ab => ⟨_,_,ab,c.out_core A,c.out_core B⟩

lemma ordered (h : c.Faithful) : c.Ordered := by
  constructor
  · rintro x y ⟨A,B,ab,rfl,rfl⟩ k
    have e := Set.Subset.antisymm (c.mono ab) ((c.through h B A).mp k)
    simp only [out,e]
  · rintro x y z ⟨A,B,ab,rfl,rfl⟩ ⟨S,T,st,e,rfl⟩
    apply (c.through h A T).mpr
    exact (c.mono ab).trans ((h S B e) ▸ c.mono st)

lemma increasing (ord : c.Ordered) (x : β) {A B : Set α} (ab : A ⊆ B) :
    c.Upper x A → c.Upper x B := fun k => ord.2 _ _ _ k (c.reach ab)

variable [Fintype α] (w : Set α → K)

def Test := c.Ordered ∧
  ∀ x, second w (c.Upper x) = (first w (c.Upper x))^2

theorem criterion (pos : ∀ S, 0 < w S) (paths : c.Paths) :
    c.Test w ↔ c.Faithful := by
  constructor
  · rintro ⟨ord,eqs⟩
    have reflect (A B : Set α) (hyp : c.Reach (c.out A) (c.out B)) :
        c.core A ⊆ c.core B := by
      intro v hv
      obtain ⟨P,small,witness⟩ := paths A v hv
      have step := c.reach (small.trans (c.inside A))
      have pb : c.Upper (c.out P) B := ord.2 _ _ _ step hyp
      have equal := square w (c.Upper (c.out P)) pos (c.increasing ord _)
      have lower := equal.mp (eqs _) P B (c.reach (Set.Subset.refl _)) pb
      have same := ord.1 _ _ (c.reach (Set.inter_subset_left (s:=P) (t:=B))) lower
      have inside : c.core (P ∩ B) ⊆ P := (c.inside _).trans Set.inter_subset_left
      have mem := witness _ inside ((c.out_core _).trans same)
      exact c.mono Set.inter_subset_right mem
    intro A B e
    exact Set.Subset.antisymm (reflect A B (by rw [e]; exact c.reach (Set.Subset.refl _)))
      (reflect B A (by rw [e]; exact c.reach (Set.Subset.refl _)))
  · intro h
    have ord := c.ordered h
    refine ⟨ord,?_⟩
    intro x
    apply (square w _ pos (c.increasing ord _)).mpr
    rintro A B ⟨S,T,st,rfl,e⟩ hb
    have sa : c.core S ⊆ A := ((c.through h S A).mp ⟨S,T,st,rfl,e⟩).trans (c.inside A)
    have sb := ((c.through h S B).mp hb).trans (c.inside B)
    exact ⟨_,_,Set.subset_inter sa sb,c.out_core _,rfl⟩

end Channel
end TreeLaw.Nested
