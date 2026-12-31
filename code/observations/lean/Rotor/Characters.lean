import Std
/-! Moment identities for the four-shift channel. No floating point. -/
namespace Rotor.Characters
open Lean.Grind
structure Law (R : Type) where
  a : R
  b : R
  c : R
  d : R
variable {R : Type} [CommRing R]

def conv (p q : Law R) : Law R :=
 ⟨p.a*q.a+p.b*q.d+p.c*q.c+p.d*q.b,
  p.a*q.b+p.b*q.a+p.c*q.d+p.d*q.c,
  p.a*q.c+p.b*q.b+p.c*q.a+p.d*q.d,
  p.a*q.d+p.b*q.c+p.c*q.b+p.d*q.a⟩

def re (p : Law R) := p.a-p.c
def im (p : Law R) := p.b-p.d
def sign (p : Law R) := p.a-p.b+p.c-p.d
def power (p : Law R) := re p ^ 2 + im p ^ 2
def distance (p : Law R) :=
  (p.a-p.b)^2+(p.b-p.c)^2+(p.c-p.d)^2+(p.d-p.a)^2

theorem frequency (p q : Law R) :
    re (conv p q) = re p*re q-im p*im q ∧
    im (conv p q) = re p*im q+im p*re q ∧
    sign (conv p q) = sign p*sign q := by
  simp only [re,im,sign,conv]; grind

theorem convolution_energy (p q : Law R) :
    power (conv p q) = power p * power q ∧
    sign (conv p q)^2 = sign p^2 * sign q^2 := by
  obtain ⟨a,b,c⟩ := frequency p q
  simp only [power,a,b,c]
  grind

theorem parseval (p : Law R) : distance p = (sign p)^2 + power p := by
  simp only [distance,sign,power,re,im]; grind

def sumLaw : List (Law R) → Law R
| [] => ⟨1,0,0,0⟩
| x::xs => conv x (sumLaw xs)

def product (f : Law R → R) : List (Law R) → R
| [] => 1
| x::xs => f x*product f xs

theorem whole_channel (l : List (Law R)) :
    power (sumLaw l) = product power l ∧
    sign (sumLaw l)^2 = product (fun x => sign x^2) l := by
  induction l with
  | nil => simp only [sumLaw,product,power,re,im,sign]; grind
  | cons x xs ih =>
    rw [sumLaw,product,product,(convolution_energy x (sumLaw xs)).1,
        (convolution_energy x (sumLaw xs)).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem observable_distance (l : List (Law R)) :
    distance (sumLaw l) = product (fun x => sign x^2) l + product power l := by
  rw [parseval,(whole_channel l).1,(whole_channel l).2]
end Rotor.Characters
