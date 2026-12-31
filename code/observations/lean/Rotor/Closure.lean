import Rotor.Tables
namespace Rotor.Tables
open Rotor.Initial

def firstCol (z : Nat × List Int) : V := (z.2[0]!,z.2[3]!,z.2[6]!)
def lastCol (z : Nat × List Int) : V := (z.2[2]!,z.2[5]!,z.2[8]!)
def extremes (z : Nat × List Int) : Pair := (z.2[0]!,z.2[8]!)

def spinValid (z : Nat × List Int) : Bool :=
  let v := firstCol z
  z.2 == [v.1,0,0,v.2.1,0,0,v.2.2,0,0] && v.1 != 0

def coverValid (z : Nat × List Int) : Bool :=
  let v := lastCol z
  z.2 == [0,2*v.1,v.1,0,2*v.2.1,v.2.1,0,2*v.2.2,v.2.2] && 2*v.2.1 + v.2.2 != 0

def cutValid (z : Nat × List Int) : Bool :=
  let v := extremes z
  z.2 == [v.1,0,0,0,0,0,0,0,v.2] && v.1.natAbs < v.2.natAbs

def projected (l : Letter) : Int × Matching.Gate := match l with
| .mat => (-2,.reset)
| .ind => (1,.reset)
| .det => (2,.reset)
| .cov => (-1,.reset)
| .u => (4,.u)
| .z => (-4,.u)
| .j => (4,.j)
| .p => (-8,.p)

def matchValid (l : Letter) : Bool :=
  let (a,g) := projected l
  let t := (matchingData l).2
  let x := Matching.mul a (Matching.act g (1,0))
  let y := Matching.mul a (Matching.act g (0,1))
  a != 0 && t == [x.1,y.1,0,x.2,y.2,0,t[6]!,t[7]!,0]

theorem verify_entry (l : Letter) :
    spinValid (independentData l) = true ∧ spinValid (inducedData l) = true ∧
    spinValid (spinData l) = true ∧ coverValid (coverData l) = true ∧
    cutValid (cutData l) = true ∧ matchValid l = true ∧ (spectralData l).2 ≠ 0 := by
  cases l <;> decide +kernel

theorem spin_coefficient (f : Letter → Nat × List Int)
    (h : ∀ l, spinValid (f l) = true) (ls : List Letter)
    (x : V) (hx : x.1 ≠ 0) :
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (f l)))) ≠ 0 := by
  apply spin_or_independence _ _ hx
  intro v hv
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
  have hh := h k
  simp only [spinValid,Bool.and_eq_true,bne_iff_ne] at hh
  exact hh.2

theorem all_seven (ls : List Letter)
    (ok : Matching.Legal ((ls.map projected).map Prod.snd))
    (x : V) (hx : x.1 ≠ 0) (a b : Int) (dom : a.natAbs < b.natAbs) :
    Matching.total (Matching.weighted (ls.map projected)) ≠ 0 ∧
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (independentData l)))) ≠ 0 ∧
    -2*scaleProduct (ls.map (fun l => (spectralData l).2)) ≠ 0 ∧
    dot coverRow (contract coverRow (0,0,1) (ls.map (fun l => lastCol (coverData l)))) ≠ 0 ∧
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (inducedData l)))) ≠ 0 ∧
    (let v := diag (1,16) (ls.map (fun l => extremes (cutData l)))
     a*v.1+b*v.2 ≠ 0) ∧
    dot spinRow (contract spinRow x (ls.map (fun l => firstCol (spinData l)))) ≠ 0 := by
  refine ⟨Matching.weighted_nonvanishing _ ok ?_,
    spin_coefficient _ (fun l => (verify_entry l).1) _ _ hx,
    spectrum _ ?_,cover _ ?_,
    spin_coefficient _ (fun l => (verify_entry l).2.1) _ _ hx, cut _ ?_ a b dom,
    spin_coefficient _ (fun l => (verify_entry l).2.2.1) _ _ hx⟩
  · intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    cases k <;> decide
  · intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    exact (verify_entry k).2.2.2.2.2.2
  · intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    have q := (verify_entry k).2.2.2.1
    simp only [coverValid,Bool.and_eq_true,bne_iff_ne] at q
    exact q.2
  · intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    have q := (verify_entry k).2.2.2.2.1
    simp only [cutValid,Bool.and_eq_true,decide_eq_true_eq] at q
    exact q.2
end Rotor.Tables
