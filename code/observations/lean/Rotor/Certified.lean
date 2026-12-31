import Rotor.Closure

/-! From prescribed depths to a concrete word of the eight letters. A
    round has one central block and then the single-coordinate resets.
    Counting letters and projecting to matching gates are separate checks. -/
namespace Rotor.Schedule
open Tables Tables.Letter Initial

def inventory (ls : List Letter) : Plan :=
  ⟨ls.count .mat, ls.count .ind, ls.count .det, ls.count .cov,
   ls.count .u, ls.count .j, ls.count .z, ls.count .p⟩

def merge (x y : Plan) : Plan :=
  ⟨x.mat+y.mat, x.ind+y.ind, x.det+y.det, x.cov+y.cov,
   x.u+y.u, x.j+y.j, x.z+y.z, x.p+y.p⟩

theorem inventory_append (xs ys : List Letter) :
    inventory (xs ++ ys) = merge (inventory xs) (inventory ys) := by
  simp only [inventory,merge,List.count_append]

def coreBlock (w : Plan) : List Letter :=
  List.replicate w.u .u ++ List.replicate w.j .j ++
    List.replicate w.z .z ++ List.replicate w.p .p

def resets (w : Plan) : List Letter :=
  List.replicate w.mat .mat ++ List.replicate w.ind .ind ++
    List.replicate w.det .det ++ List.replicate w.cov .cov

def block (w : Plan) := coreBlock w ++ resets w

theorem inventory_block (w : Plan) : inventory (block w) = w := by
  simp [inventory,block,coreBlock,resets,List.count_replicate]

def word (d : Depth) (r : Nat) : Nat → List Letter
| 0 => []
| n+1 => block (plan (active d r)) ++ word d (r+1) n

/-- Number of active rounds of a row at depth x in [r,r+n). -/
def span (r n x : Nat) := min n (x-r)

def window (d : Depth) (r n : Nat) : Depth :=
  ⟨span r n d.a, span r n d.b, span r n d.c, span r n d.e,
   span r n d.h, span r n d.g, span r n d.q⟩

theorem span_step (r n x : Nat) :
    span r (n+1) x = tick r x + span (r+1) n x := by
  unfold span tick
  split <;> omega

theorem span_diff (r n x y : Nat) :
    span r (n+1) x - span r (n+1) y =
      tick r x - tick r y + (span (r+1) n x - span (r+1) n y) := by
  unfold span tick
  split <;> split <;> omega

theorem plan_step (d : Depth) (r n : Nat) :
    plan (window d r (n+1)) = merge (plan (active d r)) (plan (window d (r+1) n)) := by
  have smin (i k x y : Nat) : min (span i k x) (span i k y) = span i k (min x y) := by
    unfold span; omega
  have smax (i k x y : Nat) : max (span i k x) (span i k y) = span i k (max x y) := by
    unfold span; omega
  have tmin (x y : Nat) : min (tick r x) (tick r y) = tick r (min x y) := by
    unfold tick; split <;> split <;> split <;> omega
  have tmax (x y : Nat) : max (tick r x) (tick r y) = tick r (max x y) := by
    unfold tick; split <;> split <;> split <;> omega
  simp only [plan,window,active,merge,smin,smax,tmin,tmax,span_diff]
  simp only [span_step]

theorem inventory_word (d : Depth) (r n : Nat) :
    inventory (word d r n) = plan (window d r n) := by
  induction n generalizing r with
  | zero => simp [word,inventory,plan,window,span]
  | succ n ih => rw [word,inventory_append,inventory_block,ih,plan_step]

def gates (ls : List Letter) := (ls.map projected).map Prod.snd

theorem gates_append (xs ys : List Letter) :
    gates (xs ++ ys) = gates xs ++ gates ys := by simp [gates]

def countResets (w : Plan) := w.mat + w.ind + w.det + w.cov

theorem gates_resets (w : Plan) :
    gates (resets w) = List.replicate (countResets w) Matching.Gate.reset := by
  have add (a b : Nat) :
      List.replicate a Matching.Gate.reset ++ List.replicate b Matching.Gate.reset =
        List.replicate (a+b) Matching.Gate.reset := by
    induction a with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]
  simp only [gates,resets,List.map_append,List.map_replicate,projected,countResets,add]

theorem gates_core (d : Depth) (r : Nat) (hd : valid d) :
    gates (coreBlock (plan (active d r))) = central d r := by
  have qh := hd.2.2.2.2.1
  have qg := hd.2.2.2.2.2
  by_cases h : r < d.h <;> by_cases g : r < d.g <;> by_cases q : r < d.q <;>
    simp [gates,coreBlock,plan,active,tick,central,projected,h,g,q,Nat.lt_min] <;> omega

theorem gates_word (d : Depth) (r n : Nat) (hd : valid d) :
    gates (word d r n) = stages d (fun i => countResets (plan (active d i))) r n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [word,gates_append,block,gates_append,gates_core d r hd,gates_resets,ih,stages]

theorem legal_word (d : Depth) (r n : Nat) (hd : valid d) :
    Matching.Legal (((word d r n).map projected).map Prod.snd) := by
  change Matching.Legal (gates _)
  rw [gates_word d r n hd]
  exact legal_stages _ _ _ _

/-- All seven contractions for the same word and the specified end data. -/
def Nonzero (ls : List Letter) (x : V) (a b : Int) : Prop :=
    Matching.total (Matching.weighted (ls.map projected)) ≠ 0 ∧
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (independentData l)))) ≠ 0 ∧
    -2*scaleProduct (ls.map (fun l => (spectralData l).2)) ≠ 0 ∧
    dot coverRow (contract coverRow (0,0,1) (ls.map (fun l => lastCol (coverData l)))) ≠ 0 ∧
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (inducedData l)))) ≠ 0 ∧
    (let v := diag (1,16) (ls.map (fun l => extremes (cutData l)))
     a*v.1+b*v.2 ≠ 0) ∧
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (spinData l)))) ≠ 0

theorem nonzero_word (d : Depth) (hd : valid d) (r n : Nat)
    (x : V) (hx : x.1 ≠ 0) (a b : Int) (dom : a.natAbs < b.natAbs) :
    Nonzero (word d r n) x a b :=
  all_seven _ (legal_word d r n hd) x hx a b dom

def rounds (d : Depth) := max (max d.a d.b) (max d.c d.e)

theorem full_window (d : Depth) (hd : valid d) :
    window d 0 (rounds d) = d := by
  obtain ⟨ha,hb,he,ga,qh,qg⟩ := hd
  rcases d with ⟨a,b,c,e,h,g,q⟩
  simp only [window, span, rounds, Depth.mk.injEq, Nat.sub_zero] at *
  omega

theorem prefix_depth (d : Depth) (hd : valid d) (r n : Nat) :
    total (inventory (word d r n)) = window d r n := by
  have mono (x y : Nat) (le : x ≤ y) : span r n x ≤ span r n y := by
    unfold span; omega
  rw [inventory_word]
  apply sufficient
  exact ⟨mono _ _ hd.1,mono _ _ hd.2.1,mono _ _ hd.2.2.1,
    mono _ _ hd.2.2.2.1,mono _ _ hd.2.2.2.2.1,mono _ _ hd.2.2.2.2.2⟩

/-- At the level of the given letter tables, the explicit word realizes
    every required depth, attains minimum cost among plans, and satisfies
    all seven nonvanishing tests. -/
theorem certificate (d : Depth) (hd : valid d)
    (x : V) (hx : x.1 ≠ 0) (a b : Int) (dom : a.natAbs < b.natAbs) :
    let ls := word d 0 (rounds d)
    total (inventory ls) = d ∧
    (∀ w, total w = d → size (inventory ls) ≤ size w) ∧
    Nonzero ls x a b := by
  dsimp only
  refine ⟨(prefix_depth d hd _ _).trans (full_window d hd),?_,
    nonzero_word d hd _ _ x hx a b dom⟩
  rw [inventory_word,full_window d hd]
  exact minimal_plan d

end Rotor.Schedule
