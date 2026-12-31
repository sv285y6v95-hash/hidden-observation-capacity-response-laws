# Submission package

## Manuscript

- `main.pdf` is the primary manuscript.
- `main.tex` is the source.
- `figures/` contains the generated vector figure and the plotting script.
- `supplement_build/supplement.pdf` contains the expanded proof bookkeeping.
- `supplement.tex` is the source of the supplement.

## Mathematical scope

The principal theorem is the critical-window precision--sample curve for hidden induced observations. The lower bound is an explicit witness code. The upper bound applies to arbitrary preassigned randomized channels, including nonstationary schedules. The fair-subgraph capacity is the bridge between the communication alphabet and the sample threshold.

The paper separates three layers of evidence.

1. The finite algebraic inequalities used by the converse are checked in Lean without `sorry` declarations in the imported project files.
2. The finite enumerations and scalar decoder experiments are reproducible with the local Python scripts and retained logs.
3. The asymptotic coupling, factorial-moment convergence, and robust-asymmetry argument are ordinary written proofs. They are not claimed to be fully machine checked.

## Priority language

The paper does not claim worldwide priority. It reports a targeted comparison with graph-trace reconstruction, random covering designs, communication-constrained inference, finite-field multiset recovery, and public repositories. The claimed independent increment is the hidden-mask converse for arbitrary local encoders in the stated model, together with the parity refinement. Classical covering, Sidon, Newton-identity, and robust-asymmetry ingredients are cited as background.

## Reproducibility

The relevant scripts are under `research/trees/`. The main finite checks are `capacity.py`, `capacity_table.py`, `digit_probe.py`, `sparse.py`, and `sparse_code.py`. The Lean package is under `research/trees/lean/`. The build log and formalization boundary are retained beside the source.

## Author and disclosure

The manuscript is authored by Ben Teng. No external service was used to upload or submit the manuscript. The package is a local submission candidate and still requires the author's final scientific approval before any external disclosure.
