# The precision--sample curve for hidden induced observations

Ben Teng's standalone manuscript and reproducibility package.

The main statement is the fixed-channel and preassigned-schedule theorem for random induced observations. `paper/precision/main.pdf` is generated from `main.tex`; exact finite checks are in `research/trees/capacity.py` and `capacity_table.py`.

The Lean files in `research/trees/lean` formalize the finite algebraic layers used in the proof, including the corrected fixed-flip smoothed exposure stability estimate, local sampler variation, the orientation second moment, charge identities, Hellinger bounds, and Poisson affinity. The asymptotic concentration, factorial-moment limit, and graph asymmetry argument remain written proofs and are listed explicitly in the manuscript's verification section.
