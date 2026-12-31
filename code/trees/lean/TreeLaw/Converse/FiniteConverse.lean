module

public import TreeLaw.Converse.FiniteBound

/-!
Named finite corollaries of the local converse. These statements expose the
constant-test case explicitly, so later asymptotic arguments can cite a
single theorem without silently dropping the stability term.
-/
@[expose] public section
noncomputable section
open Classical Finset
namespace TreeLaw.Capacity
variable {V Y : Type} [Fintype V] [Fintype Y] {d r : ℕ}
variable (O : Orientation V d) (A : Setting V d r)

theorem constant_test_bound (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) :
    (Cube.fair (Edge V d)).E (fun G => c *
      A.masks.E (fun S => peak r S.toFinset (O.w G))) ≤
      c * A.maximum + A.q * A.p * O.total := by
  have z := weighted_peak_bound O A (fun _ => c) (fun _ => hc)
  simpa [variation] using z

theorem unit_test_bound :
    (Cube.fair (Edge V d)).E (fun G =>
      A.masks.E (fun S => peak r S.toFinset (O.w G))) ≤
      A.maximum + A.q * A.p * O.total := by
  simpa using unweighted_peak_bound O A

end TreeLaw.Capacity
