# Formalization scope

The current Lean package builds with Lean 4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

Formalized and compiled with no `sorry` declarations in the imported project files

* `TreeLaw.Exposure.ramp_change` and `TreeLaw.Exposure.stability`
* `TreeLaw.Exposure.Local.local_stability`, `variation`, and `joint_change`
* `TreeLaw.Orientation.odd_square`, `variation_sum`, and `min_recovery`
* `TreeLaw.Exposure.Local.charge_id` and `two_sided`
* `TreeLaw.Distance.square_tv`, `tensor_bound`, and `discard`
* `TreeLaw.Distance.poisson_sum` and `poisson_affinity`

`Audit.lean` prints the axioms used by each theorem. They are the standard classical and quotient axioms used by Mathlib. The remaining analytic layer of the main theorem is not claimed to be machine checked. In particular, the typical-channel coupling, factorial-moment convergence, and robust asymmetry union bound are supplied as ordinary written proofs in the manuscript.
