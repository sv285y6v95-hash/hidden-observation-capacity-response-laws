import Std
/-! The radius-five two-hole calculation. Each incidence of a surviving
    edge contributes the value at the current vertex and at its neighbour.
    Missing vertices may be left isolated for walks of positive length. -/
namespace Rotor.Walk
abbrev Edge := Nat × Nat
def edges : List Edge :=
 [(7,11),(6,11),(4,11),(5,10),(3,10),(1,10),(4,9),
  (3,9),(3,8),(2,8),(2,7),(0,7),(1,6),(0,5)]

def localGraph (a : Nat) : List Edge :=
  [(12,a),(12,13),(12,14),(15,4-a),(1,16),(8,17)] ++ edges

def card (E : List Edge) (holes : List Nat) : List Edge :=
  E.filter (fun (u,v) => !(holes.contains u || holes.contains v))

def row (E : List Edge) (x : List Nat) (i : Nat) : Nat :=
  E.foldl (fun w (u,v) => if i==u || i==v then w+x[u]!+x[v]! else w) 0

def step (E : List Edge) (x : List Nat) : List Nat :=
  (List.range x.length).map (row E x)

def values (E : List Edge) (x : List Nat) : Nat → List Nat
| 0 => []
| k+1 => let y := step E x
         y.sum :: values E y k

def W (a : Nat) (holes : List Nat) : List Int :=
  (values (card (localGraph a) holes) (List.replicate 18 1) 5).map Int.ofNat

def sub (x y : List Int) := List.zipWith (· - ·) x y
def mix (a v : Nat) := sub (sub (W a []) (W a [v])) (sub (W a [12]) (W a [12,v]))
def gap (v : Nat) := sub (mix 0 v) (mix 4 v)

def probes : List Nat := [0,1,4,8,7,10,11,3,5,6,9,2]
def firsts : List (Nat × Int) :=
  [(1,4),(5,8),(1,-4),(5,-8),(2,8),(3,8),(2,-8),(3,-8),
   (2,8),(3,-8),(2,-8),(3,8)]
def first (x : List Int) : Nat × Int :=
  let y := x.takeWhile (· == 0)
  (y.length+1,x[y.length]?.getD 0)

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
theorem far : mix 0 1 = [0,0,0,8,152] ∧ mix 4 1 = [0,0,0,8,144] := by
  decide +kernel

theorem all_twelve : probes.map (fun i => first (gap i)) = firsts := by
  decide +kernel

theorem least_order :
    (∀ i ∈ probes, (gap i).take 5 ≠ [0,0,0,0,0]) ∧
    (gap 1).take 4 = [0,0,0,0] := by
  decide +kernel
end Rotor.Walk
