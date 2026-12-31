# Publication gate

This document records the final reproducibility and written-source checks for the three-paper release. It is a release audit, not a claim that every prose argument has already been formalized in Lean.

## Lean kernel regression

Run from the repository root:

```text
python3 code/verify_lean.py --with-tables
```

The final run completed with the following results:

- 48 exact binary transfer initials and 8 spectral terms regenerated and matched to the Lean tables.
- TreeLaw: 78 source files, 77 replayed modules, 1,943 declarations, 1,222 theorem declarations, 145 named reports.
- Rotor: 20 source files, 19 replayed modules, 1,158 declarations, 628 theorem declarations, 61 named reports.
- Combined: 98 Lean files replayed and 206 named axiom reports.
- Result: `PASS`.

No newly added source file contains `sorry`, `admit`, or a new untrusted axiom placeholder. The ordinary library axioms reported by the audit remain listed in the verification log.

## Written-source checks

The following checks were run after the Paper I fixed-flip correction and the repository-path cleanup.

1. Paper I, Paper II, Paper III, and the Paper I supplement were compiled with Tectonic. Each final build used two forced reruns after the initial pass.
2. Final page counts are 9 pages for Paper I, 6 pages for its supplement, 7 pages for Paper II, and 17 pages for Paper III.
3. The final compilation pass for every manuscript had zero unresolved references, citations, or compilation errors. First-pass warnings about newly created auxiliary files were cleared by the forced reruns.
4. A combined source audit over `papers/` and `arxiv-source/` found no missing `\\label`/`\\ref` targets.
5. Extracted PDF text contains no unresolved-reference markers, TODO/FIXME markers, or generative-assistant attribution markers. The English manuscripts contain no Chinese characters.
6. The stale-path audit found no remaining references to the superseded repository directory names in the release documentation and manuscript sources.
7. The three arXiv source archives were rebuilt and extracted into clean temporary directories. Their primary sources compiled successfully with the same rerun procedure.

## Corrected mathematical statement

Paper I now states the stability estimate with one fixed flip coordinate `f` while summing over response coordinates `e`:

```text
sum_e |ell_ie(G) - ell_ie(G^f)| <= 8 L_i p^d.
```

The earlier reading in which the flip coordinate varied with the summation index was removed from the theorem statement. The Lean module `TreeLaw.Capacity.Diagonal.counterexample` records a strict counterexample to that reading, while `TreeLaw.Capacity.Channel.stability` verifies the fixed-flip estimate under its stated hypotheses.

## Remaining mathematical boundary

Lean verifies the finite algebraic layers listed in `docs/formalization/STATUS.md`. It does not yet formalize every asymptotic or graph-realization step in the three manuscripts. In particular, the universal critical-window converse for arbitrary encoders in Paper I, the full graph reconstruction instantiation in Paper II, and the concrete graph realization and optimality bridge in Paper III remain explicitly marked as written-proof obligations. These boundaries are disclosed in the papers and in the coverage tables.

Accordingly, this gate certifies a reproducible Lean build and a clean written release with no known compiler, reference, path, or placeholder errors found by the checks above. It does not certify unformalized prose by implication.
