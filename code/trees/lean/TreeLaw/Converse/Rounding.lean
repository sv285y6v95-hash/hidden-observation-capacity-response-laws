module

public import TreeLaw.Converse.Test

/-!
Comparison with independent fair bits, under an arbitrary test h.
The cost at a single mask involves only off-diagonal influences
between coordinates visible together in that mask.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity.Orientation
variable {V : Type} [Fintype V] {d : ℕ} (O : Orientation V d)
  (h : Flags V d → ℝ) (hh : ∀ G, 0 ≤ h G ∧ h G ≤ 1)
  (r : ℕ) (s : Finset V)

def mixed (I : Finset (Edge V d)) :=
  (Cube.fair (Edge V d)).E fun z =>
    (Cube.fair (Edge V d)).E fun G => O.scoreAt h r s I G z

include hh
theorem step {I : Finset (Edge V d)} {e} (hi : e ∉ I) (z : Flags V d) :
    (Cube.fair (Edge V d)).E (fun G => O.scoreAt h r s (insert e I) G z) ≤
      ((Cube.fair (Edge V d)).E (fun G => O.scoreAt h r s I G (insert e z)) +
       (Cube.fair (Edge V d)).E (fun G => O.scoreAt h r s I G (z \ {e})))/2 +
      (Cube.fair (Edge V d)).E (O.cost h r s e) := by
  have l := Cube.reverse_average e (fun G => O.w G e)
    (fun G => O.scoreAt h r s I G (insert e z)) (O.cost h r s e)
    (fun G => O.unit G e) (fun G => O.reverse G e)
    (O.scoreAt_change h hh r s hi _)
  have rr := Cube.reverse_average e (fun G => 1 - O.w G e)
    (fun G => O.scoreAt h r s I G (z \ {e})) (O.cost h r s e)
    (fun G => ⟨sub_nonneg.mpr (O.unit G e).2,sub_le_self _ (O.unit G e).1⟩)
    (fun G => by rw [O.reverse])
    (O.scoreAt_change h hh r s hi _)
  apply (Dist.mono _ (O.scoreAt_blend h hh r s hi z)).trans
  rw [Dist.add]
  linarith

theorem one_less {I : Finset (Edge V d)} {e} (hi : e ∉ I) :
    O.mixed h r s (insert e I) ≤ O.mixed h r s I + (Cube.fair (Edge V d)).E (O.cost h r s e) := by
  let P := Cube.fair (Edge V d)
  have b := P.mono (O.step h hh r s hi)
  rw [Dist.add,Dist.const,Cube.halves e (fun z => P.E fun G => O.scoreAt h r s I G z)] at b
  exact b

theorem round (I : Finset (Edge V d)) :
    O.mixed h r s I ≤ O.mixed h r s ∅ +
      ∑ e ∈ I, (Cube.fair (Edge V d)).E (O.cost h r s e) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert e I hi ih =>
    rw [sum_insert hi,add_comm ((Cube.fair _).E _),← add_assoc]
    exact (O.one_less h hh r s hi).trans (add_le_add_left ih _)

theorem compare :
    (Cube.fair (Edge V d)).E (fun G => h G * peak r s (O.w G)) ≤
      (Cube.fair (Edge V d)).E h *
        (Cube.fair (Edge V d)).E (fun z => (best r s z : ℝ)) +
      ∑ e ∈ inside d s, (Cube.fair (Edge V d)).E (O.cost h r s e) := by
  have left : O.mixed h r s (inside d s) =
      (Cube.fair (Edge V d)).E (fun G => h G * peak r s (O.w G)) := by
    refine Eq.trans ?_ (Dist.const (Cube.fair (Edge V d)) _)
    apply Dist.E_congr
    intro z
    apply Dist.E_congr
    intro G
    unfold scoreAt
    rw [peak_congr (u := O.w G) r (fun e m => by simp [splice,m])]
  have right : O.mixed h r s ∅ =
      (Cube.fair (Edge V d)).E h * (Cube.fair (Edge V d)).E (fun z => (best r s z : ℝ)) := by
    unfold mixed scoreAt
    have empty (G z) : O.splice ∅ G z = fun e => hit (e ∈ z) := by funext e; simp [splice]
    simp only [empty,peak_fair,Dist.mul_right,Dist.mul]
  rw [← left,← right]
  exact O.round h hh _ _ _

end TreeLaw.Capacity.Orientation
