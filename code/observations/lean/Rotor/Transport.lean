import Rotor.Schedule
import Rotor.Transfer
/-! One transport involution for a whole family of pending coordinates.
    Graph-specific obligations are stated explicitly as fields. -/
namespace Rotor.Transport
open Rotor.Schedule
variable {C I A : Type}

structure System (C I A : Type) where
  hits : C → List Nat
  cost : C → Nat
  threshold : I → Nat
  turn : Nat → C → C
  plus : I → C → A
  minus : I → C → A
  hitBound : ∀ u, (hits u).length ≤ cost u
  stable : ∀ t u, hits (turn t u) = hits u
  preserve : ∀ t u, cost (turn t u) = cost u
  twice : ∀ t u, turn t (turn t u) = u
  absorb : ∀ i u t, t ∉ hits u → t < threshold i → plus i u = minus i (turn t u)

noncomputable def index (h : List Nat) : Nat := Classical.choose (clean_round h)
noncomputable def move (s : System C I A) (u : C) : C := s.turn (index (s.hits u)) u

theorem self_inverse (s : System C I A) (u : C) : move s (move s u) = u := by
  simp only [move,s.stable,s.twice]

theorem common_bijection (s : System C I A) :
    ∃ f : C → C, (∀ u, f (f u) = u) ∧ (∀ u, s.cost (f u) = s.cost u) ∧
      ∀ u i, s.cost u < s.threshold i → s.plus i u = s.minus i (f u) := by
  refine ⟨move s,self_inverse s,fun u => s.preserve _ u,?_⟩
  intro u i hi
  have hp : index (s.hits u) ≤ (s.hits u).length ∧
      index (s.hits u) ∉ s.hits u := Classical.choose_spec (clean_round (s.hits u))
  exact s.absorb i u _ hp.2 (Nat.lt_of_le_of_lt (Nat.le_trans hp.1 (s.hitBound u)) hi)

def moment : List Int → Int
| [] => 0
| x::xs => x*x + moment xs

theorem perm_moment {a b : List Int} (h : a.Perm b) : moment a = moment b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [moment,moment,ih]
  | swap _ _ _ => simp only [moment]; omega
  | trans _ _ i j => exact i.trans j

theorem separate {a b : List Int} (h : moment a - moment b ≠ 0) :
    ¬ a.Perm b := fun he => h (Int.sub_eq_zero.mpr (perm_moment he))

def reflects {α : Type} [BEq α] (a b c d : α) : Bool :=
  let t := [c,b,a,d]
  (t==[a,b,c,d]) || (t==[b,c,d,a]) || (t==[c,d,a,b]) || (t==[d,a,b,c])

theorem binary : ∀ a b c d : Bool, reflects a b c d = true := by decide +kernel

def pattern (a b c d : Fin 4) := [a==b,a==c,a==d,b==c,b==d,c==d]
def reflectsPartition (a b c d : Fin 4) : Bool :=
  let t := pattern c b a d
  t == pattern a b c d || t == pattern b c d a ||
  t == pattern c d a b || t == pattern d a b c

theorem partitions : ∀ a b c d : Fin 4, reflectsPartition a b c d = true := by
  decide +kernel

/-- Simultaneous covariance is logically weaker than the single-side tests. -/
theorem independent_swaps {α : Type} (F : Bool → Bool → Bool → Bool → α)
    (rot : ∀ a b c d, F a b c d = F b c d a) :
    ∀ a b c d, F a b c d = F c b a d := by
  intro a b c d
  have h := binary a b c d
  simp [reflects] at h
  have h₁ := rot a b c d
  have h₂ := rot b c d a
  have h₃ := rot c d a b
  grind

end Rotor.Transport
