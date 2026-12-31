module

public import TreeLaw.Recover
/-!
Counting on the surviving root component. For each present child, a matching
either avoids the joining edge, or uses it and leaves both ends free beforehand.
The absent child contributes no edge. Components separated by a missing
vertex cancel in the free-to-total ratio.
-/
@[expose] public section
noncomputable section
namespace TreeLaw.Trials

structure Counts where
  total : ℕ
  vacant : ℕ
  tp : 0 < total
  vp : 0 < vacant

namespace Counts

def tip : Counts := ⟨1,1,by decide,by decide⟩

def join (child root : Counts) : Counts where
  total := root.total * child.total + root.vacant * child.vacant
  vacant := root.vacant * child.total
  tp := Nat.add_pos_left (Nat.mul_pos root.tp child.tp) _
  vp := Nat.mul_pos root.vp child.tp

def free (a : Counts) : ℚ := (a.vacant:ℚ) / a.total
def excess (a : Counts) : ℚ := (a.total:ℚ) / a.vacant - 1

lemma ratio (a : Counts) : free a = response (excess a) := by
  simp [free,response,excess,add_sub_cancel,inv_div]

theorem joining (a b : Counts) : excess (join a b) = free a + excess b := by
  have ha : (a.total:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.tp.ne'
  have hb : (b.vacant:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.vp.ne'
  unfold excess free join
  dsimp only
  push_cast
  field_simp
  ring

end Counts
abbrev Runs := Multiset Counts

def branch (m n : Runs) : Runs := m.bind fun a => n.map (Counts.join a)
def tally : List Runs → Runs
  | [] => {Counts.tip}
  | m :: xs =>
    let n := tally xs
    m.card • n + branch m n + branch m n

def counts : {h : ℕ} → Plant h → Runs
  | 0, t => nomatch (show Empty from t)
  | h+1, t => tally (List.map (@counts h) (show List (Plant h) from t))

theorem branch_sum (m n : Runs) :
    (branch m n).map Counts.excess =
      cross (m.map Counts.free) (n.map Counts.excess) := by
  unfold branch cross
  rw [Multiset.map_bind,Multiset.bind_map]
  simp only [Multiset.map_map,Function.comp_def,Counts.joining]

theorem tally_sum (xs : List Runs) :
    (tally xs).map Counts.excess = forest (xs.map (Multiset.map Counts.free)) := by
  induction xs with
  | nil => simp [tally,forest,Counts.excess,Counts.tip]
  | cons m xs ih =>
    simp only [tally,List.map_cons,forest,step,Multiset.map_add,
      Multiset.map_nsmul,Multiset.card_map,branch_sum,ih]

theorem histogram {h : ℕ} (t : Plant h) : (counts t).map Counts.free = run t := by
  induction h with
  | zero => exact (show Empty from t).elim
  | succ h ih =>
    rw [counts,run,show Counts.free = response ∘ Counts.excess from funext Counts.ratio,
        ← Multiset.map_map,tally_sum,observe,List.map_map]
    simp only [Function.comp_def,ih]

theorem matching_inverse {h : ℕ} (t u : Plant h)
    (e : Equal ((counts t).map Counts.free) ((counts u).map Counts.free)) :
    shape t = shape u := by
  rw [histogram,histogram] at e
  exact identify t u e

end TreeLaw.Trials
