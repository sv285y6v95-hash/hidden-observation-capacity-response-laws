import Std
/-! No cancellation in products of the remaining initial matrices. -/
namespace Rotor.Initial
abbrev V := Int × Int × Int
def dot (x y : V) : Int := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def times (c : Int) (x : V) : V := (c*x.1,c*x.2.1,c*x.2.2)

def contract (row : V) (right : V) : List V → V
| [] => right
| v::w => times (dot row (contract row right w)) v

theorem rank_one (row right : V) (vs : List V)
    (right_ok : dot row right ≠ 0) (nz : ∀ v ∈ vs, dot row v ≠ 0) :
    dot row (contract row right vs) ≠ 0 := by
  induction vs with
  | nil => exact right_ok
  | cons v vs ih =>
    have a := ih (by intro x hx; exact nz x (by simp [hx]))
    have b := nz v (by simp)
    have h (c : Int) : dot row (times c v) = c*dot row v := by
      unfold dot times; simp; grind
    rw [contract,h]
    exact Int.mul_ne_zero a b

def spinRow : V := (1,0,0)
def coverRow : V := (0,2,1)
theorem spin_or_independence (vs : List V) (right : V) (h : right.1 ≠ 0)
    (nz : ∀ v ∈ vs, v.1 ≠ 0) : dot spinRow (contract spinRow right vs) ≠ 0 := by
  apply rank_one
  · simpa [spinRow,dot] using h
  · intro v hv; simpa [spinRow,dot] using nz v hv

theorem cover (vs : List V) (nz : ∀ v ∈ vs, 2*v.2.1+v.2.2 ≠ 0) :
    dot coverRow (contract coverRow (0,0,1) vs) ≠ 0 := by
  apply rank_one
  · decide
  · intro v hv; simpa [coverRow,dot] using nz v hv

abbrev Pair := Int × Int
def heavy (z : Pair) : Prop := z.1.natAbs < z.2.natAbs

def diag (right : Pair) : List Pair → Pair
| [] => right
| (a,b)::w => (a*(diag right w).1,b*(diag right w).2)

theorem dominance (right : Pair) (w : List Pair) (hr : heavy right)
    (ha : ∀ v ∈ w, heavy v) : heavy (diag right w) := by
  induction w with
  | nil => exact hr
  | cons p w ih =>
    rcases p with ⟨a,b⟩
    have h := ha (a,b) (by simp)
    have g := ih (by intro x hx; exact ha x (by simp [hx]))
    simp only [diag,heavy,Int.natAbs_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt h g

theorem cut (w : List Pair) (ha : ∀ v ∈ w, heavy v)
    (a b : Int) (hab : a.natAbs < b.natAbs) :
    a*(diag (1,16) w).1 + b*(diag (1,16) w).2 ≠ 0 := by
  have r := dominance (1,16) w (by unfold heavy; decide) ha
  have q : (a*(diag (1,16) w).1).natAbs < (b*(diag (1,16) w).2).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt hab r
  omega

def scaleProduct : List Int → Int
| [] => 1
| a::t => a*scaleProduct t

theorem spectrum (s : List Int) (hs : ∀ a ∈ s, a ≠ 0) : -2*scaleProduct s ≠ 0 := by
  apply Int.mul_ne_zero (by decide)
  induction s with
  | nil => decide
  | cons a t ih =>
    exact Int.mul_ne_zero (hs a (by simp)) (ih (by intro b hb; exact hs b (by simp [hb])))
end Rotor.Initial
