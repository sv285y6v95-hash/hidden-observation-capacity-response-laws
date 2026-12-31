# Formalization scope

The repository contains two Lean projects for three papers. The links below point to the statements and hypotheses that determine what the machine has checked. The [verification guide](../../docs/VERIFICATION.md) gives build and replay commands.

## I. Hidden induced observations

The [exposure estimates](lean/TreeLaw/Exposure.lean) and [local sampler](lean/TreeLaw/Observation.lean) handle zero-probability outputs, ramp smoothing, total variation under a fixed flip and conversion between normalized loss and raw exposure. Write $q=p^d$. Lean's `Law.loss` equals $1-\ell/q$, where $\ell$ is `Law.raw`.

Three distinctions matter when using the finite results in the manuscript.

* In `Local.raw_stability`, fix one changed coordinate $f$ and then sum over $e$. The bound is $8Lq$, as in (2.3) of the supplement. The diagonal expression in the main text changes the flip with each summand. [PrecisionCheck](lean/PrecisionCheck.lean) gives a finite example in the general sampler model. A uniformly chosen singleton reads one of 16 bits. With one fixed flip the bound is $1/2$. With a separate flip at each index the sum is $7/8$. This tests the abstract inference. A singleton sampler has a different law from the Bernoulli vertex mask.
* With $x_e=H_e/(Nq)$, dividing a raw average by $q$ also divides its comparison term by $q$. The exact equivalence in `scale_bound` sends $\theta+q\varepsilon$ to $\theta/q+\varepsilon$. The normalization in the orientation display and supplement (3.5) requires a separate check before use.
* [The decoder and void probability](lean/TreeLaw/Void.lean) use the event that no active coordinate was missed. When reports contain only active coordinates, flipping the reported bits of the default succeeds exactly on that event. Given convergence of each fixed factorial moment to $\mu^j$, the finite Bonferroni bounds imply convergence of the success probability to $\exp(-\mu)$. This implication requires no conditional fairness assumption about unseen bits.

The [odd-square identity](lean/TreeLaw/Orientation.lean), [variation bounds](lean/TreeLaw/Variation.lean), [charge argument](lean/TreeLaw/Charge.lean), [distance estimates](lean/TreeLaw/Distance.lean) and [Poisson identities](lean/TreeLaw/Poisson.lean) address other finite or analytic steps. The model-specific factorial moments, fair-array coupling, robust asymmetry estimate, growing-uniformity argument and full minimax limit remain outside the formal proof.

## II. Response laws

[Square](lean/TreeLaw/Square.lean) proves the equivalence between the order and square-mass test and faithfulness, assuming a finite interior operator, path witnesses and strictly positive weights. The two draws use the same weight function and are independent. For probability laws this means iid masks.

[Incidence](lean/TreeLaw/Incidence.lean) and [Principal](lean/TreeLaw/Principal.lean) recover an element's incidence column from a cover. Accessibility gives single-element steps. Feasibility of the full ground set ensures every element occurs. The theorem `TreeLaw.Nested.Channel.recover` also recovers the retention rate when inclusion probabilities factor across coordinates.

Full support alone cannot justify that last ratio. In [SquareCheck](lean/SquareCheck.lean), the feasible sets are the empty set, $\{a\}$ and $\{a,b\}$. In mask order $\varnothing,\{b\},\{a\},\{a,b\}$, the two laws have counts $(2,2,2,2)$ and $(1,3,2,2)$ out of eight. They give identical joint probabilities for all nine nested outcomes, yet the probabilities of retaining $b$ are $1/2$ and $5/8$. Each experiment uses two iid draws. Only the first law has independent coordinates.

The project also contains proofs for coded tree recurrences, factorization, probe decoding and the marked-boundary hierarchy. The graph-theoretic reduction to the path hypotheses, generic minimality, star enumeration and the full graph inverse are written arguments.

## III. Deletion decks

[Rotor](../observations/lean/Rotor.lean) imports the transfer, transport, scheduling, matrix and finite query results. [Certified](../observations/lean/Rotor/Certified.lean) constructs a word of the eight letters for a valid depth vector. It verifies the counts on each interval of rounds, the matching gates, and the simultaneous nonvanishing of all seven contractions with the stated end data. Its minimum-cost conclusion compares plans using this particular library of letters.

[Bridges](../observations/lean/Rotor/Bridges.lean), [Direct](../observations/lean/Rotor/Direct.lean) and [Walk](../observations/lean/Rotor/Walk.lean) compute selected cases directly from edges. For the larger letters, Python derives the tables and Lean checks the resulting algebra. The graph gluing argument, justification of the external coefficient extraction and all probability reductions together are not formalized end to end.
