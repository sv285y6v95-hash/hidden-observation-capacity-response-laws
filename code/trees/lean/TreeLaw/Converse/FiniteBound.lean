module

public import TreeLaw.Converse.Integrate

/-!
A finite, machine-checked converse core. It applies to every local
channel and every reversible orientation. It is deliberately stated
before any asymptotic passage.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity
variable {V Y : Type} [Fintype V] [Fintype Y] {d r : ℕ}
variable (O : Orientation V d) (A : Setting V d r)

theorem weighted_peak_bound (h : Flags V d → ℝ)
    (hh : ∀ G, 0 ≤ h G ∧ h G ≤ 1) :
    (Cube.fair (Edge V d)).E (fun G => h G *
      A.masks.E (fun S => peak r S.toFinset (O.w G))) ≤
      (Cube.fair (Edge V d)).E h * A.maximum +
      (A.q * load r d * (∑ e, (Cube.fair (Edge V d)).E
        (fun G => |h G - h (Cube.flip e G)|)) +
       A.q * A.p * O.total) :=
  O.integrate h A hh

theorem unweighted_peak_bound :
    (Cube.fair (Edge V d)).E (fun G =>
      A.masks.E (fun S => peak r S.toFinset (O.w G))) ≤
      A.maximum + A.q * A.p * O.total := by
  have h (G : Flags V d) : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by simp
  have z := weighted_peak_bound O A (fun _ => 1) h
  simpa using z

end TreeLaw.Capacity
