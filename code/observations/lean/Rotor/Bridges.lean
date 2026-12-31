import Rotor.Direct
import Rotor.Cyclic
/-! Local graph certificates from edges. In the spin tests, a monomial is
    coded by the exponent k + 16*e + 256*c, or its indicated projection.
    Each coefficient is smaller than 4096, so twelve bits per slot suffice.
    Edge-mask sums use twenty bits. The signed determinant has twelve rows,
    with absolute coefficient bound 12!, so 40 bits suffice. -/
namespace Rotor.Bridges
open Rotor.Walk
def b8 : List Edge :=
 [(0,3),(0,4),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7)]
def b9 : List Edge :=
 [(0,4),(0,5),(0,8),(1,5),(1,6),(1,8),(2,6),(2,7),(3,7),(3,8),(4,7)]
def b11 : List Edge :=
 [(0,5),(0,6),(1,5),(1,7),(2,6),(2,8),(3,7),(3,9),(4,8),(4,9),
  (4,10),(5,10),(6,10),(7,9)]
def m15 : List Edge :=
 [(8,14),(2,14),(0,14),(7,13),(5,13),(3,13),(6,12),(4,12),(1,12),
  (6,11),(2,11),(0,11),(5,10),(4,10),(3,9),(2,9),(1,8),(0,7)]
def i8 : List Edge :=
 [(4,7),(3,7),(2,7),(3,6),(1,6),(2,5),(0,5),(1,4),(0,4)]
def e12 : List Edge :=
 [(5,11),(3,11),(2,11),(6,10),(4,10),(3,10),(4,9),(2,9),(3,8),
  (1,8),(2,7),(0,7),(1,6),(0,5)]
def d14 : List Edge :=
 [(0,6),(2,6),(4,6),(0,7),(3,7),(5,7),(1,8),(2,8),(5,8),
  (1,9),(3,9),(4,9),(4,10),(5,13),(10,11),(10,12),(11,12),(12,13)]

def pop : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,u => u%2 + pop n (u/2)

def within (u : Nat) (g : List Edge) : Nat :=
  (g.map fun (a,b) => if u &&& (2^a+2^b) == (2^a+2^b) then 1 else 0).sum
def boundary (u : Nat) (g : List Edge) : Nat :=
  (g.map fun (a,b) => if (u >>> a)%2 != (u >>> b)%2 then 1 else 0).sum

def spin (g : List Edge) (n r s e c : Nat) : Nat :=
 ((List.range (2^n)).map fun u =>
  if u &&& (2^r+2^s) == 2^r then
    1 <<< (12*(pop n u + e*within u g + c*boundary u g))
  else 0).sum

set_option maxRecDepth 24000
set_option maxHeartbeats 40000000
theorem full_bridge : spin b8 8 4 5 16 256 = spin b8 8 5 4 16 256 := by decide +kernel
theorem induced_bridge : spin b11 11 0 1 16 0 = spin b11 11 1 0 16 0 := by decide +kernel
theorem cut_bridge : spin b9 9 3 5 0 16 = spin b9 9 5 3 0 16 := by decide +kernel

def base : Nat := 2^20
def matching (N : List (List Nat)) : Nat → Nat → Nat
| 0,_ => 1
| i+1,D =>
  let M := D % (2^i)
  let a := matching N i M
  if D &&& (2^i) != 0 then a
  else a+base*(N[i]!.map (fun b =>
      if M &&& b == 0 then matching N i (M ||| b) else 0)).sum

def mat (g : List Edge) (n mask : Nat) := matching (Rotor.Direct.lower g n) n mask

theorem bridges_match :
   mat b8 8 (2^4) = mat b8 8 (2^5) ∧ mat b9 9 (2^3) = mat b9 9 (2^5) ∧
   mat b11 11 1 = mat b11 11 2 := by decide +kernel

def identify (a : List Nat) := Rotor.Cyclic.polynomial a base

theorem small_match :
   mat m15 15 (2^7+2^9) = identify [1,14,73,176,197,89,10] ∧
   mat m15 15 (2^7+2^8) = identify [1,14,73,176,197,89,10] := by decide +kernel

def ind (mask : Nat) :=
 ((List.range 256).map fun u =>
   if u%16 == mask && within u i8 == 0 then base^(pop 8 u) else 0).sum

theorem small_ind : ind 12 = identify [0,0,1,1] ∧ ind 10 = identify [0,0,1,1] := by
  decide +kernel

def cover (mask : Nat) : Int :=
 ((List.range 4096).map fun u =>
   if u &&& mask == mask then
     (-1:Int)^(12-pop 12 u)*((base:Int)+1)^(within u e12)
   else 0).sum
def evalue : Int := identify [0,0,0,0,0,1,36,236,597,786,609,291,85,14,1]
theorem small_cover :
   cover (2^9+2^8) = evalue ∧ cover (2^9+2^5) = evalue := by decide +kernel

def diagVal : Int := 2^40
def row (i : Nat) : List (Nat × Int) :=
 (i,1)::(d14.filterMap fun (a,b) =>
   if a==i then some (b,-diagVal) else if b==i then some (a,-diagVal) else none)

def laplace : List Nat → Nat → Int
 | [],_ => 1
 | i::l,mask => ((row i).map fun (j,a) =>
    if mask &&& (2^j) == 0 then 0
    else (-1:Int)^(pop 14 (mask%(2^j))) * a * laplace l (mask-2^j)).sum

def minor (d : Nat) :=
  laplace ((List.range 14).filter fun j => d &&& 2^j == 0) (2^14-1-d)
def dvalue : Int := ([1,0,-14,-2,70,18,-153,-50,143,46,-51,-12,4] : List Int).foldr
 (fun a b => a + diagVal*b) 0
theorem small_det : minor 10 = dvalue ∧ minor 6 = dvalue := by decide +kernel
end Rotor.Bridges
