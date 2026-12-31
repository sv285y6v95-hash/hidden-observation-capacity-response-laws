module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
/-! Arbitrarily high first disagreement for marked boundaries of unary-binary trees.
    X is the mark variable. All other weights range over any commutative ring. -/
@[expose] public section
namespace TreeLaw.Boundary
open Polynomial

inductive Tree where
  | leaf
  | up (a : Tree)
  | fork (a b : Tree)
open TreeLaw.Boundary.Tree
noncomputable section

def size : Tree → ℕ
  | leaf => 1
  | up a => size a + 1
  | fork a b => size a + size b + 1

variable {R : Type} [CommRing R]

def avoid (x y : R) : Tree → R
  | leaf => y
  | up a => y + x * avoid x y a
  | fork a b => y + x * (avoid x y a * avoid x y b)

def weight (z : R) : Tree → R
  | leaf => 1
  | up a => 1 - avoid z (1-z) a
  | fork a b => 1 - avoid z (1-z) a * avoid z (1-z) b

theorem fringe (z : R) (t : Tree) : 1 - avoid z (1-z) t = z * weight z t := by
  cases t <;> simp only [avoid,weight] <;> ring

def marks (x y z : R) : Tree → R[X]
  | leaf => C y + X
  | up a => C y + X * C (weight z (up a)) + C x * marks x y z a
  | fork a b => C y + X * C (weight z (fork a b)) +
      C x * (marks x y z a * marks x y z b)

theorem unmarked (x y z : R) (a : Tree) :
    constantCoeff (marks x y z a) = avoid x y a := by
  induction a <;> simp_all [avoid,marks]

inductive Same : Tree → Tree → Prop where
  | tip : Same leaf leaf
  | up {a b} : Same a b → Same (Tree.up a) (Tree.up b)
  | fork {a b c d} : Same a c → Same b d → Same (Tree.fork a b) (Tree.fork c d)
  | flip {a b c d} : Same a d → Same b c → Same (Tree.fork a b) (Tree.fork c d)

theorem Same.avoid_eq {a b : Tree} (e : Same a b) (x y : R) :
    avoid x y a = avoid x y b := by
  induction e <;> simp_all only [avoid]
  ring

theorem Same.mark_eq {a b : Tree} (e : Same a b) (x y z : R) :
    marks x y z a = marks x y z b := by
  induction e with
  | tip => rfl
  | up u h => simp only [marks,weight,u.avoid_eq z (1-z),h]
  | fork u v h k => simp only [marks,weight,u.avoid_eq z (1-z),v.avoid_eq z (1-z),h,k]
  | flip u v h k =>
    simp only [marks,weight,u.avoid_eq z (1-z),v.avoid_eq z (1-z),h,k,mul_comm]

def c := up leaf
def b := fork leaf leaf
def d := fork leaf (up b)
def e := up (fork leaf c)
def seed₀ := fork d c
def seed₁ := fork e b
def left (a b c d : Tree) := fork (fork a c) (fork b d)
def right (a b c d : Tree) := fork (fork a d) (fork b c)

def EqualBase (a b : Tree) : Prop :=
  ∀ {R : Type} [CommRing R] (x y : R), avoid x y a = avoid x y b

theorem base : EqualBase seed₀ seed₁ := by
  intro R i x y
  simp only [seed₀,seed₁,d,c,e,b,avoid]
  ring

theorem crossBase {a b c d : Tree} (u : EqualBase a b) (v : EqualBase c d) :
    EqualBase (left a b c d) (right a b c d) := by
  intro R i x y
  simp only [left,right,avoid,u x y,v x y]

def joint (y z : R) (a c : Tree) := C y + X * C (weight z (fork a c))

theorem cross {a b c d : Tree} (u : EqualBase a b) (v : EqualBase c d) (x y z : R) :
    marks x y z (left a b c d) - marks x y z (right a b c d) =
      ((C x)^2 * joint y z a c) * ((marks x y z a - marks x y z b) *
       (marks x y z c - marks x y z d)) := by
  simp only [left,right,joint,marks,weight,avoid,u z (1-z),v z (1-z)]
  ring

def witness (t : Tree) := marks (1 : ℤ) 2 0 t

structure Gap (k : ℕ) (a b : Tree) : Prop where
  base : EqualBase a b
  through : ∀ {R : Type} [CommRing R] (x y z : R),
    X ^ k ∣ marks x y z a - marks x y z b
  strict : ∃ f : ℤ[X], witness a - witness b = X ^ k * f ∧ constantCoeff f ≠ 0

theorem Gap.exact {k a b} (g : Gap k a b) :
    (witness a).coeff k ≠ (witness b).coeff k := by
  obtain ⟨f,h,nz⟩ := g.strict
  rw [← sub_ne_zero,← coeff_sub,h,coeff_X_pow_mul']
  simpa using nz

theorem Gap.separates {k a b} (g : Gap k a b) : ¬ Same a b := by
  intro iso
  exact g.exact (congrArg (fun f : ℤ[X] => f.coeff k) (iso.mark_eq 1 2 0))

theorem Gap.lower {k a b} (g : Gap k a b) (x y z : R) {j : ℕ} (lt : j < k) :
    (marks x y z a).coeff j = (marks x y z b).coeff j := by
  rw [← sub_eq_zero, ← coeff_sub]
  exact (X_pow_dvd_iff.mp (g.through x y z)) j lt

theorem first : Gap 1 seed₀ seed₁ := by
  refine ⟨base, ?_, ?_⟩
  · intro R i x y z
    rw [pow_one,X_dvd_iff]
    rw [← constantCoeff_apply]
    rw [map_sub,unmarked,unmarked,base x y,sub_self]
  · refine ⟨-2 * (X + 1),?_,?_⟩
    · simp only [witness,seed₀,seed₁,d,c,e,b,marks,weight,avoid, map_sub, map_one,
        map_zero,map_mul,map_add,map_ofNat]
      ring
    · norm_num

theorem liftGap {i j a b c d} (u : Gap i a b) (v : Gap j c d) :
    Gap (i+j) (left a b c d) (right a b c d) := by
  refine ⟨crossBase u.base v.base,?_,?_⟩
  · intro R inst x y z
    rw [cross u.base v.base,pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (u.through x y z) (v.through x y z)) _
  · obtain ⟨f,hf,nf⟩ := u.strict
    obtain ⟨g,hg,ng⟩ := v.strict
    refine ⟨joint 2 0 a c * f * g, ?_, ?_⟩
    · unfold witness at *
      rw [cross u.base v.base,hf,hg,map_one,pow_add]
      ring
    · rw [map_mul, map_mul]
      have hc : constantCoeff (joint (2 : ℤ) 0 a c) = 2 := by simp [joint]
      rw [hc]
      exact mul_ne_zero (mul_ne_zero (by norm_num) nf) ng

def Realized (k m : ℕ) := ∃ a b, Gap k a b ∧ size a = size b ∧
    size a + 1 + 20 * m^2 = 30 * m * k

theorem interval (n k : ℕ) (lo : 2^n ≤ k) (hi : k ≤ 2 * 2^n) :
    Realized k (2^n) := by
  induction n generalizing k with
  | zero =>
    norm_num at lo hi
    rcases (by omega : k=1 ∨ k=2) with rfl|rfl
    · exact ⟨_,_,first,rfl,rfl⟩
    · exact ⟨_,_,liftGap first first,rfl,rfl⟩
  | succ n ih =>
    rw [pow_succ] at lo hi ⊢
    let p := k / 2
    let q := k - p
    have h : k = p+q := by unfold q p; omega
    obtain ⟨a,b,g,e,hp⟩ := ih p (by unfold p; omega) (by unfold p; omega)
    obtain ⟨c,d,f,u,hq⟩ := ih q (by unfold q p; omega) (by unfold q p; omega)
    rw [h]
    refine ⟨_,_,liftGap g f,?_,?_⟩
    · simp only [left,right,size]; omega
    · simp only [left,size,← e,← u]
      nlinarith only [hp,hq]

theorem hierarchy (k : ℕ) (pos : 0 < k) :
    ∃ a b, Gap k a b ∧ ¬ Same a b ∧ size a = size b ∧ 4 * (size a + 1) ≤ 45*k^2 := by
  have segment (j : ℕ) (hj : 0 < j) (le : j ≤ k) (hj' : k ≤ 2*j) (h : Realized k j) :
      ∃ a b, Gap k a b ∧ ¬ Same a b ∧ size a = size b ∧ 4 * (size a + 1) ≤ 45*k^2 := by
    obtain ⟨a,b,g,e,H⟩ := h
    refine ⟨a,b,g,g.separates,e,?_⟩
    have sq : 2 * (3*k) * (4*j) ≤ (3*k)^2 + (4*j)^2 := by
      rcases le_total (3*k) (4*j) with w|w <;> nlinarith
    nlinarith only [H,sq]
  have hx : ∃ i : ℕ, k ≤ 2^i := ⟨k, Nat.lt_two_pow_self.le⟩
  let i := Nat.find hx
  have top : k ≤ 2^i := Nat.find_spec hx
  by_cases h : i = 0
  · rw [h] at top
    exact segment 1 (by decide) pos (by omega) (interval 0 k pos (by omega))
  · have lo : 2^(i-1) < k := Nat.lt_of_not_ge (Nat.find_min hx (show i-1 < i by omega))
    have hi : k ≤ 2*2^(i-1) := by
      rw [mul_comm,← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
      exact top
    exact segment _ (by exact pow_pos (by decide) _) lo.le hi (interval _ _ lo.le hi)

end
end TreeLaw.Boundary
