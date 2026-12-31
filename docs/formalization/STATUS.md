# Formal verification status

This file is an engineering status record for the three-paper formalization. It does not replace the theorem-by-theorem coverage table.

## Reproducible command

From this directory, run

```text
python3 code/verify_lean.py --with-tables
```

The command first regenerates and checks the 48 binary transfer matrices and eight spectral terms. It then builds both Lean projects with warnings treated as errors, checks every local source module is imported by the audit root, compares the named axiom reports, and replays every source file with Lean's kernel checker.

## Latest verified run

- TreeLaw: 78 source files, 77 imported modules, 1,943 declarations, 1,222 theorem declarations, 145 named axiom reports.
- Rotor: 20 source files, 19 imported modules, 1,158 declarations, 628 theorem declarations, 61 named axiom reports.
- Combined: 98 Lean source files replayed, 206 named axiom reports.
- Result: `PASS`.

The reports list the ordinary logical axioms used by the library and by finite constructions, including `propext`, `Classical.choice`, and `Quot.sound`. No new `axiom`, `sorry`, or `admit` placeholder occurs in the newly added files `TreeLaw/Converse/FiniteConverse.lean`, `Rotor/ParityTV.lean`, or `Rotor/ParityTVBounds.lean`.

## What this verifies

The first paper has a verified direct lower-bound/achievability chain, a fixed-flip counterexample to the printed diagonal claim, and a finite converse core with named constant-test and unit-test corollaries. The universal critical-window converse for arbitrary encoders remains open in the current formalization.

The second paper has formal generic-channel, antimatroid, weighted-root, and square-law modules, together with explicit collision and boundary counterexamples. Its uniqueness statements retain the minimality and genericity hypotheses stated in `SECOND.md`.

The third paper has the abstract seven-coordinate schedule certificate, transport and transfer algebra, the all-parameter recurrence witness, exact hidden-word batch counts, and budget monotonicity. The graph realization and the graph-to-experiment optimality bridge remain separate obligations documented in `THIRD.md`.

The finite parity-count layer also has an exact-integer regression script at `code/observations/tools/check_parity_tv.py`. Its current run checks 1,800 parameter tuples without floating-point arithmetic.

The complete latest run output is preserved in [verification-20261231.txt](verification-20261231.txt).

The Paper I source has been corrected so the stability lemma fixes the flip coordinate `f` while summing over response coordinates `e`. The earlier varying-flip reading is recorded as a Lean-verified counterexample in `TreeLaw.Capacity.Diagonal.counterexample`.
