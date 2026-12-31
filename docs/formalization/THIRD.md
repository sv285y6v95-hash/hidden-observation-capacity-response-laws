# Third paper: deletion-deck and adaptive-observation formalization

This note records the current Lean boundary for the third paper. It is an audit record, not a claim that every statement in the release manuscript has already been formalized.

The observations project was checked with Lean 4.37.1 and the pinned Mathlib environment. The complete project audit currently reports 19 imported modules, 1,158 declarations, and 628 theorem declarations. The repository-wide verifier replayed all 20 source files, including `Audit.lean`, with no warning-as-error failure.

## III.1 Seven-coordinate schedule certificate

The central finite schedule is formalized in `Rotor.Certified`.

- `inventory_word` computes the exact letter inventory of a depth profile.
- `gates_word` computes the corresponding gate count.
- `legal_word` verifies the admissibility inequalities for every valid profile.
- `nonzero_word` proves the seven prescribed nonvanishing tests for the formal response model.
- `full_window` gives the certified round window.
- `prefix_depth` gives the prefix depth at every admissible round.
- `certificate` packages the inventory, gate, legality, nonvanishing, and window statements.

These are kernel-checked finite statements about the declared schedule and response model. The bridge from this abstract schedule to the concrete graph family in the manuscript is still external. In particular, the current Lean file does not yet construct the claimed graph from the schedule, prove the graph's biconnectivity and degree bound, or prove that the concrete deletion-deck polynomial specializes to the formal response model. Those are separate obligations and remain open.

## III.2 Common transport

`Rotor.Transport` defines a system with a self-inverse move and proves `common_bijection`. It also proves the permutation invariance of the fourth-moment statistic and the independent-swap identities used by the transport argument. The theorem applies to an abstract `System` satisfying its stated fields. Instantiating those fields with the concrete half-turn, absorption rule, and hit set from the manuscript is not part of the current kernel proof.

## III.3 Transfer and square-moment algebra

`Rotor.Transfer` formalizes the algebraic layer.

- `composition` expands a product of orbit stages.
- `square_difference` gives the exact two-term square identity.
- `square_moment` derives the corresponding moment factorization for rank-one forms.
- `commuting_counterexample` records the non-commuting obstruction.

The remaining work is semantic. The actual deck family must be partitioned into the independent families, completed endpoints, and parity classes used by the manuscript, and each class must be shown to satisfy the hypotheses of the abstract expansion.

## III.4 Direct chain and the claimed arbitrary-`k` family

`Rotor.Direct` contains the finite tables, the contraction map `K`, its cubic identity, and the recursively generated witness. `strict_every_host` proves that the formal witness is nonzero for every nonzero integer host parameter. This is a genuine all-parameter Lean theorem for the declared recurrence.

It does not yet prove the manuscript's graph-level statement for every `k`. The graph construction, its host correspondence, the exact `12k-1` deck realization, and strict separation from all lower-order companions still need to be connected to the recurrence. The present result should therefore be described as a verified algebraic witness theorem, not as a complete arbitrary-`k` graph theorem.

## III.5 Parity, trial counts, and a finite batch count

`Rotor.Parity` proves the query-tree cancellation and histogram invariance under a permutation of queried coordinates. `Rotor.Trials` proves the exact weighted recurrence for the number of hidden strings after a query budget, including `no_reveal`, `tail`, and the full-query identity.

The new module `Rotor.ParityTV` supplies a single finite counting entry point. For alphabet sizes `a,b`, query length `m`, query budget `r`, and `B` independent batches it defines

- `total = (a+b)^m`, the total number of words,
- `hidden = learn a b m r`, the exact hidden-word count,
- `revealed = total - hidden`, the revealed count,
- `tvNumerator = total^B - hidden^B`, the unnormalised batch discrepancy.

Lean checks the nonnegativity, the exact decomposition of total into hidden plus revealed, the batch power identities, the zero-query formula, and the full-query formula under `m ≤ B`. This makes the finite combinatorial part auditable and reusable.

The notation `tvNumerator` is deliberately unnormalised. A normalized total-variation statement requires a specified probability space and a proof that the graph experiment induces this exact hidden event. Neither the graph-to-event reduction nor the full minimax optimality theorem is currently formalized. The finite identities must not be advertised as that stronger result.

## Current status

The third project now has a clean kernel audit, including the new finite batch module. The strongest verified claims are the schedule certificate, the abstract transport and transfer lemmas, the all-parameter recurrence witness, and the exact finite hidden-word count. The graph realization and the global optimality bridge remain the main formalization gaps.

### Monotonicity extension

`Rotor.ParityTVBounds` adds the order structure that is useful for optimization statements. It proves that increasing the query budget can only increase the hidden count, can only decrease the revealed count, and can only decrease the unnormalised batch discrepancy. It also proves the exact zero-query discrepancy and the zero discrepancy at full query budget. These are finite order identities. They do not supply the missing graph-to-experiment reduction.

The executable companion `code/observations/tools/check_parity_tv.py` mirrors the Lean recurrence with exact integers and checks 1,800 small parameter tuples. It is a regression check for the finite count layer, not a substitute for the kernel proof.
