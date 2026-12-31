# Reproducing the checks

## Lean

Run from the repository root with Git, Elan and Python 3. The driver uses only the Python standard library. The first build needs access to the pinned dependencies. Each project has its own `lean-toolchain` and `lake-manifest.json`.

```sh
python3 code/verify_lean.py --with-tables
```

Both projects use Lean 4.37.1. TreeLaw pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Rotor uses the Lean standard library. On a fresh machine the Mathlib cache can save substantial compilation time.

```sh
(cd code/trees/lean && lake exe cache get)
```

| Project | Source files, including the audit | Named axiom reports |
| --- | ---: | ---: |
| [TreeLaw](../code/trees/lean) | 78 | 145 |
| [Rotor](../code/observations/lean) | 20 | 61 |
| Total | 98 | 206 |

The two projects each have a module named `Audit`. Run Lake inside the corresponding directory. The following commands show the reports for a single project.

```sh
cd code/trees/lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

Four checks serve different purposes.

1. Each default build includes its audit. TreeLaw also builds `GridCheck`, `LawsCheck`, `PrecisionCheck`, `Probecheck`, `RiskCheck`, `SquareCheck`, `Survey` and `Types`. A missing API or a failed proof stops the build. Warnings in project code are errors.
2. The audit scans declarations in the imported project modules. It rejects local axioms and transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The named reports select results for inspection. Their count measures the list of reports, not the number of independent mathematical results.
3. The driver inventories all local Lean source files, excludes Lake's dependency and build directory, and checks the compiled files and the audit's module count.
4. The bundled `leanchecker` replays project declarations against the imports of each module. The driver compares the replayed module names with the source inventory. This uses Lean's own kernel and trusts the installed toolchain and dependency builds.

## From graph edges to the tables in Paper III

The following commands were tested with Python 3.13. The optional step recomputes the graph data in memory. It does not rely on saved logs or alter the Lean input.

```sh
python3.13 -m venv .venv
.venv/bin/python -m pip install -r code/observations/requirements.txt
.venv/bin/python code/verify_lean.py --with-tables
```

The [certificate](../code/observations/certificate.py) checks the eight module geometries, their involutions, the boundary conditions and the initial coefficients. The [comparison](../code/observations/tools/export_initials.py) renders all 48 binary matrices with their degrees and all eight spectral terms. A difference from [Tables.lean](../code/observations/lean/Rotor/Tables.lean) fails the run. These graph computations take place in Python. The Lean proof starts from the explicit tables.

## Independent finite examples

Run these separately to compare whole deletion decks, check direct chains, or regenerate the graph census. The large deck examples include two consecutive J modules on 155 vertices. Use Python with assertions enabled.

```sh
.venv/bin/python code/observations/chain.py
.venv/bin/python code/observations/check_graphs.py --large
.venv/bin/python -m pip install -r code/trees/requirements.txt
.venv/bin/python code/trees/capacity_table.py
.venv/bin/python code/trees/capacity.py
```

See the [scope of the proofs](../code/trees/FORMALIZATION_SCOPE.md) for mathematical assumptions and the remaining written arguments.


The latest formalization boundary and theorem-by-theorem audit are in [docs/formalization/STATUS.md](formalization/STATUS.md), [COVERAGE.md](formalization/COVERAGE.md), [FIRST.md](formalization/FIRST.md), [SECOND.md](formalization/SECOND.md), and [THIRD.md](formalization/THIRD.md).
