import Std
/-! A dual form of the arbitrary-rank transfer law. E and O need not
    have finite bases. Every marked family is given by its orbits under
    conjugation. The action uses no fractions or eigenvector choice. -/
namespace Rotor.Transfer
open Lean.Grind
variable {E O R : Type} [Add E] [Neg E] [Add O] [Neg O] [CommRing R]

structure Hom (A B : Type) [Add A] [Neg A] [Add B] [Neg B] where
  val : A → B
  add : ∀ x y, val (x+y) = val x + val y
  neg : ∀ x, val (-x) = -val x

structure Form (O E R : Type) [Add O] [Neg O] [Add E] [Neg E] [CommRing R] where
  val : O → E → R
  fa : ∀ x y z, val (x+y) z = val x z + val y z
  sa : ∀ z x y, val z (x+y) = val z x + val z y
  fn : ∀ x y, val (-x) y = -val x y
  sn : ∀ x y, val x (-y) = -val x y

def zero : Form O E R :=
  ⟨fun _ _ => 0, by intros; grind, by intros; grind, by intros; grind, by intros; grind⟩

def plus (u v : Form O E R) : Form O E R where
  val x y := u.val x y + v.val x y
  fa := by intros; rw [u.fa,v.fa]; grind
  sa := by intros; rw [u.sa,v.sa]; grind
  fn := by intros; rw [u.fn,v.fn]; grind
  sn := by intros; rw [u.sn,v.sn]; grind

def direct (f : Form O E R) (a : Hom E E) (d : Hom O O) : Form O E R where
  val x y := f.val (d.val x) (a.val y)
  fa := by intros; rw [d.add,f.fa]
  sa := by intros; rw [a.add,f.sa]
  fn := by intros; rw [d.neg,f.fn]
  sn := by intros; rw [a.neg,f.sn]

def crossTerm (f : Form O E R) (b : Hom O E) (c : Hom E O) : Form O E R where
  val x y := f.val (c.val y) (b.val x)
  fa := by intros; rw [b.add,f.sa]
  sa := by intros; rw [c.add,f.fa]
  fn := by intros; rw [b.neg,f.sn]
  sn := by intros; rw [c.neg,f.fn]

inductive Orbit (O E : Type) [Add O] [Neg O] [Add E] [Neg E] where
| fixed (a : Hom E E) (d : Hom O O)
| pair (a : Hom E E) (b : Hom O E) (c : Hom E O) (d : Hom O O)

def pull (f : Form O E R) : Orbit O E → Form O E R
| .fixed a d => direct f a d
| .pair a b c d =>
  let g := plus (direct f a d) (crossTerm f b c)
  plus g g

def atOrbit (out : O → E → R) (u : Orbit O E) (o : O) (e : E) : R :=
  match u with
  | .fixed a d => out (d.val o) (a.val e)
  | .pair a b c d =>
    out (c.val e+d.val o) (a.val e+b.val o) +
    out (-c.val e+d.val o) (a.val e + -b.val o)

theorem orbit_identity (f : Form O E R) (u : Orbit O E) (o : O) (e : E) :
    atOrbit f.val u o e = (pull f u).val o e := by
  cases u with
  | fixed a d => rfl
  | pair a b c d =>
    simp only [atOrbit,pull,plus,direct,crossTerm,f.fa,f.sa,f.fn,f.sn]
    grind

def stage (f : Form O E R) : List (Orbit O E) → Form O E R
| [] => zero
| u::us => plus (pull f u) (stage f us)

def sumStage (out : O → E → R) : List (Orbit O E) → O → E → R
| [],_,_ => 0
| u::us,o,e => atOrbit out u o e + sumStage out us o e

theorem family_identity (f : Form O E R) (us : List (Orbit O E)) :
    sumStage f.val us = (stage f us).val := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    funext o e
    simp only [sumStage,stage,plus,orbit_identity,ih]

def product (f : Form O E R) : List (List (Orbit O E)) → Form O E R
| [] => f
| t::ts => stage (product f ts) t

def expandAll (out : O → E → R) : List (List (Orbit O E)) → O → E → R
| [] => out
| t::ts => sumStage (expandAll out ts) t

/-- All choices in all marked stages are summed, with multiplicity. -/
theorem composition (f : Form O E R) (w : List (List (Orbit O E))) :
    expandAll f.val w = (product f w).val := by
  induction w with
  | nil => rfl
  | cons t ts ih => rw [expandAll,ih,family_identity,product]

theorem square_difference (a b : R) : (a+b)^2 - (a-b)^2 = 4*a*b := by grind

def root (u : Hom O R) (v : Hom E R) : Form O E R where
  val o e := 4*(v.val e)*(u.val o)
  fa := by intros; rw [u.add]; grind
  sa := by intros; rw [v.add]; grind
  fn := by intros; rw [u.neg]; grind
  sn := by intros; rw [v.neg]; grind

theorem square_moment (u : Hom O R) (v : Hom E R)
    (w : List (List (Orbit O E))) :
    expandAll (fun o e => (v.val e+u.val o)^2 - (v.val e-u.val o)^2) w =
    (product (root u v) w).val := by
  have h : (fun o e => (v.val e+u.val o)^2 - (v.val e-u.val o)^2) =
      (root u v).val := by
    funext o e
    exact square_difference _ _
  rw [h,composition]

/-- Commuting with the flip alone is insufficient for absorption. -/
def flip (x : Int × Int) : Int × Int := (x.1,-x.2)
theorem commuting_counterexample :
    (∀ x, flip (id (flip x)) = id x) ∧ flip (id (0,1)) ≠ id (0,1) := by
  constructor
  · intro x; simp [flip]
  · decide

end Rotor.Transfer
