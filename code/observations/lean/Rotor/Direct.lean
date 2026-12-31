import Rotor.Walk
/-! Exact direct-join matching certificate from two edge lists.
    The integer masks are sets of occupied or missing vertices. -/
namespace Rotor.Direct
open Rotor.Walk
def cap : List Edge :=
  [(0,4),(0,5),(0,9),(1,5),(1,6),(2,6),(2,7),(3,7),(3,8),(3,9),(4,8),(6,9)]

def lower (E : List Edge) (n : Nat) : List (List Nat) :=
  (List.range n).map (fun i => E.filterMap (fun (u,v) =>
    if i=v then some (2^u) else none))

/-- Vertex recurrence. When i is unused, leave it unmatched or pair it
    with one still unused neighbour. Edges have the smaller endpoint first. -/
def matching (N : List (List Nat)) : Nat → Nat → Nat
| 0,_ => 1
| i+1,D =>
  if D &&& (2^i) != 0 then matching N i (D % (2^i))
  else
    let M := D % (2^i)
    matching N i M + (N[i]!.map (fun b =>
      if M &&& b == 0 then matching N i (M ||| b) else 0)).sum

def table (E : List Edge) (n : Nat) (ports : List Nat) (deleted : Nat) : List Int :=
  let N := lower E n
  ports.map (fun u =>
    if deleted &&& u != 0 then 0 else
      Int.ofNat (matching N n (deleted ||| u)))

def L : List Nat := [0,16,1,17]
def R : List Nat := [0,256,2,258]
def T (d : Nat) := table edges 12 (L.flatMap (fun l => R.map fun r => l+r)) d
def X (d : Nat) := table cap 10 [0,16,2,18] d

def capValues : List (List Int) :=
 [[66,39,27,16],[83,40,0,0],[83,38,36,17],[66,27,31,13],[83,0,40,0],
  [83,36,56,24],[66,31,39,19],[83,40,40,20],[83,56,38,27],[76,34,34,16]]

def responses : List (List Int) :=
 [[216,103,103,50,102,50,50,25,0,0,0,0,0,0,0,0],
  [216,102,0,0,103,50,0,0,103,50,0,0,50,25,0,0],
  [216,145,99,68,100,71,47,34,92,61,43,29,44,31,21,15],
  [176,105,77,46,71,42,32,19,83,52,38,24,34,21,16,10],
  [216,103,103,50,0,0,0,0,102,50,50,25,0,0,0,0],
  [216,100,92,44,99,47,43,21,145,71,61,31,68,34,29,15],
  [216,99,145,68,92,43,61,29,100,47,71,34,44,21,31,15],
  [176,71,83,34,77,32,38,16,105,42,52,21,46,19,24,10],
  [216,0,102,0,103,0,50,0,103,0,50,0,50,0,25,0],
  [216,92,100,44,145,61,71,31,99,43,47,21,68,29,34,15],
  [176,77,105,46,83,38,52,24,71,32,42,19,34,16,21,10],
  [176,83,71,34,105,52,42,21,77,38,32,16,46,24,19,10]]

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
theorem cap_table : X 0 = [178,83,83,40] ∧
    (List.range 10).map (fun i => X (2^i)) = capValues := by
  decide +kernel
theorem rotor_table : T 0 = [466,216,216,102,216,103,103,50,216,103,103,50,102,50,50,25] ∧
    (List.range 12).map (fun i => T (2^i)) = responses := by
  decide +kernel

def project (f : Nat → Int) (i : Nat) : Int :=
  if i==0 then 2*f 0 else if i==1 then f 1+f 2 else 2*f 3

def odd (f : Nat → Int) : Int := f 1 - f 2

def extend (f : Nat → Int) (j : Nat) : Int :=
  if j==0 then f 0 else if j==1 then f 1+f 2 else f 3

def twoH (cards : List (List Int)) (i : Nat) : Int :=
  (cards.map (fun z => odd (fun a => z[a]!) * project (fun a => z[a]!) i)).sum

def fourK (cards : List (List Int)) (i j : Nat) : Int :=
  (cards.map fun z =>
    let f := fun a b => z[4*a+b]!
    let g := fun a => odd (f a)
    let h := fun a => extend (f a) j
    odd g * project h i + project g i * odd h).sum

theorem contracted :
  (List.range 3).map (twoH ((List.range 10).map (fun i => X (2^i)))) = [0,0,56] ∧
  (List.range 3).map (fun i => (List.range 3).map
      (fourK ((List.range 12).map (fun j => T (2^j))) i)) =
    [[0,1392,664],[-696,0,144],[-664,-288,0]] := by
  rw [cap_table.2,rotor_table.2]
  decide +kernel

abbrev V := Int × Int × Int
def K (v : V) : V := (348*v.2.1+166*v.2.2, -174*v.1+36*v.2.2,-166*v.1-72*v.2.1)
def scale (c : Int) (v : V) : V := (c*v.1,c*v.2.1,c*v.2.2)
def iter : Nat → V
| 0 => (0,0,28)
| n+1 => K (iter n)

theorem cubic (v : V) : K (K (K v)) = scale (-90700) (K v) := by
  simp only [K,scale,Prod.mk.injEq]
  omega
def witness (n : Nat) : Int := 28*(iter n).1

theorem base_values : witness 1 = 130144 ∧ witness 2 = 9821952 := by decide

theorem gap_nonzero (n : Nat) : witness (n+1) ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      have h := ih k (by omega)
      have rr : witness (k+2+1) = -90700*witness (k+1) := by
        unfold witness
        rw [iter,iter,iter,cubic]
        simp only [scale]
        grind
      rw [rr]
      exact Int.mul_ne_zero (by decide) h

theorem strict_every_host (n : Nat) (p : Int) (hp : p ≠ 0) :
    -2*p*p*witness (n+1) ≠ 0 :=
  Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide) hp) hp) (gap_nonzero n)
end Rotor.Direct
