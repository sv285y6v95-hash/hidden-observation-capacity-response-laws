import Std
/-! The four-layer observation channel, at its true shift 0.
    Each of the two middle layers has one of 16 retention masks.
    The outer two are grouped by whether any vertex remains, using their
    exact generating polynomial. No sampling is used. -/
namespace Rotor.Cyclic

def rotate (a k : Nat) : Nat :=
  let t := k%4
  (a <<< t) % 16 + (a >>> (4-t))

def pop (a : Nat) : Nat := a%2 + (a/2)%2 + (a/4)%2 + (a/8)%2

/-- Index 0 is always consistent. A nonzero shift must give an empty
    matching in both short tests. Long edges distinguish parity. -/
def support (b c : Nat) (long : Bool) : Nat :=
  let compat := fun j =>
    if (long && j%2 == 1) || (rotate b 3 &&& c) != 0 ||
       (rotate b (j+3) &&& c) != 0 then 0 else 2^j
  1 + compat 1 + compat 2 + compat 3

def mass (z : Nat) (a : Bool) : Nat :=
  if a then (1+z)^4-1 else 1

def enumerate (z : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap fun b =>
    (List.range 16).flatMap fun c =>
      [false,true].flatMap fun a =>
        [false,true].map fun d =>
          let test := (a && c != 0) || (d && b != 0)
          (support b c test, z^(pop b+pop c)*mass z a*mass z d)

def supportKeys : List Nat := [1,3,5,7,9,11,13,15]
def counts (z : Nat) : List Nat :=
  supportKeys.map (fun s =>
    ((enumerate z).map (fun (k,m) => if k==s then m else 0)).sum)

def polynomial (a : List Nat) (z : Nat) := a.foldr (fun v r => v+z*r) 0
def packed (z : Nat) : List Nat :=
  [polynomial [0,0,4,88,610,2152,5124,8744,11069,10600,7748,4320,1816,560,120,16,1] z,
   8*z^3,
   polynomial [0,0,32,296,1002,2048,2800,2672,1798,840,260,48,4] z,
   4*z^2, 8*z^3, 4*z^2, 4*z^2,
   polynomial [1,16,72,160,208,168,84,24,3] z]

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000
theorem full_histogram : counts 65537 = packed 65537 := by decide +kernel
theorem at_half : counts 1 = [52972,8,11800,4,8,4,4,736] := by decide +kernel

/-- Nine times squared conditional parity bias. -/
def quality9 (m : Nat) : Nat :=
  let u := pop (m &&& 5)
  let v := pop (m &&& 10)
  9*((u-v)+(v-u))^2 / (u+v)^2
def numerator (weights : List Nat) : Nat :=
  (List.zipWith (fun k w => quality9 k * w) supportKeys weights).sum

theorem half_energy :
    numerator (counts 1) * 12288 = 12145 * (9*65536) := by
  rw [at_half]; decide +kernel

theorem closed_rate {R : Type} [Lean.Grind.CommRing R] (x l w : R) :
    9*(2*(x-2*l+w)+w)+8*(3*(l-w)) = 3*(6*x-4*l+w) := by grind

/-- Pointwise comparison when the extra ambiguous mass for frequency one
    covers both ambiguous adjacent pairs. -/
theorem energy_gap (x y l w : Int) :
    (x-2*l+w)+(y-2*l+w)+w - (2*(x-2*l+w)+w) = y-x := by omega

end Rotor.Cyclic
