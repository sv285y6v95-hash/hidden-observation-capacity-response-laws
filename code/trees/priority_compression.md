# Priority audit for compressed observations of a random induced hypergraph

**Scope and date.** 31 December 2026 UTC. This is a targeted mathematical comparison of the statements in [transition.md](transition.md), its [preassigned-schedule extension](nonstationary.md), [digits.md](digits.md) and the earlier scalar constructions in [precision.md](precision.md). The target is a binary \(d\)-uniform hypergraph, \(d\ge2\) fixed. Each user knows one independently retained **labelled** vertex set and its induced bits. The observer receives just one of \(Q\) symbols per user. Public randomness and distinct encoders fixed in advance are allowed. There is no feedback. The object must be recovered up to isomorphism. The additional sensing result for graphs constrains the channel to a quantized hard-core vacancy with persistent vertex marks.

## What survives comparison

| Statement | Assessment |
|---|---|
| Poisson law for unseen positions, full-information success and success of uniform truncation | Standard covering arguments give these once a truncation rule has been chosen. The full-information success is a probability generating function of the number of missed bits. |
| Distinct completions under a uniform prior when few entries are unknown | Direct consequence of robust asymmetry for graphs. A short independent argument works for every fixed \(d\). |
| No arbitrary \(Q\)-symbol encoder can improve the one-vertex truncation limit on the stated intervals | **Strongest candidate contribution.** No implication from the checked coverage, communication or graph-trace results was found. The part requiring proof is the correction \(dA_0/k\) for *arbitrary reports*, which need not name any vertices. |
| \(Q=o(\binom nd)\) gives vanishing success throughout \(N=O(n^d\log n)\) | **Second candidate contribution.** Stronger than the histogram count in the stationary case. It also applies to preassigned schedules for which that count is unavailable. |
| \(Q=O(n^2)\) root measurement with enough samples | Short application of a classical Sidon construction and coverage. The observation rule, noise allowance and graph interpretation are useful, but the integer code is old. |
| One scalar at the sharp leading number of bits, decoded in polynomial time | **Candidate constructive contribution.** Power sums, finite-field multiset recovery and splitting identifiers into fragments have precedents. The additional task is to identify both the subset and its induced graph through one nonlinear evaluation with adversarial rounding. |

The search found no matching theorem for the three candidate contributions. This is evidence about the sources examined. It does not establish worldwide priority or the absence of a shorter proof.

## Which steps follow from older work?

### Coverage and the full-information benchmark

[Godbole and Janson, *Random Covering Designs* (1996)](https://doi.org/10.1006/jcta.1996.0065), [author manuscript, Theorem 2, equations (1.6)–(1.7) and the corollary in §3](https://www2.math.uu.se/~svantejs/papers/sj115.pdf), give Poisson approximation for uncovered \(t\)-sets when blocks of fixed size are selected independently. They derive the extreme-value limit in the fixed-count version. [Athreya, Mukherjee and Mukherjee, Theorem 2.3](https://doi.org/10.1007/s10959-025-01417-w) treat independent uniform fixed-size blocks drawn with replacement. Their [proof on p. 12](https://arxiv.org/pdf/2304.01145#page=12) already studies the number of missing subsets by a Poisson limit. [Falgas-Ravry, Larsson and Markström, Theorems 3–4](https://doi.org/10.1017/apr.2020.5) give a general concentration criterion for structured coupons. Here a coupon consists of all \(d\)-sets in a reported vertex set.

The following reduction explains why varying the block size does little by itself. For one **mask-only** reporting rule, let \(q\) be the common probability of reporting a position, with joint inclusion probability at most \(p^{d+1}\) for any two distinct positions. For the full and uniformly truncated rules the assumptions hold. With a Poisson number of trials of mean \(\lambda\), independent clocks index the possible reported blocks. Conditioning on a position being missed deletes just the clocks meeting it. All other missed indicators can only increase. Write \(H\) for the number missed, \(m=\binom nd\), and \(\mu=m e^{-\lambda q}\). Equation (1.7) in Godbole–Janson, attributed there to Barbour–Holst–Janson, Corollary 2.C.4, gives
\[
d_{\rm TV}(\mathcal L(H),{\rm Po}(\mu))
\le (1-e^{-\mu})\left\{\frac{\mu}{m}+
             \mu\big(e^{\lambda p^{d+1}}-1\big)\right\}.
\]
Indeed two missed indicators have joint probability at most \((\mu/m)^2 e^{\lambda p^{d+1}}\). In the bounded-mean window the bound vanishes. For fixed sample counts the same conclusion follows immediately by factorial moments since \(j\) fixed positions are missed in one draw with probability \(1-jq+O_j(p^{d+1})\).

For labelled recovery, fair guessing gives \(2^{-H}\) conditionally, and a uniform prior makes this optimal. Consequently the limiting success is \(e^{-\mu/2}\) when the uncovered count has limiting mean \(\mu\). The familiar complete-coverage limit is \(e^{-\mu}\). Confusing the two would lose the factor \(1/2\). For a uniform deletion of one vertex of a \(k\)-mask the fraction of reported \(d\)-sets lost is exactly \(d/k\). Thus the positive direction of the transition is elementary once uniform truncation has been proposed.

Two nearby collector models require different data. [Tan et al., Definition 1 and Theorem 1](https://arxiv.org/pdf/2507.15231#page=2) match distinct coupon labels to coupon identities from subsets accompanied by shuffled labels. [Xu and Tang, Theorems 1–2](https://people.ece.cornell.edu/atang/pub/11/Coupon_collector.pdf) allow the collector to choose a coupon using past counts. The related [package optimization preprint by Long, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2611.00814v2#page=2) concerns the law of sets of already identified coupons. Its optimization variable differs from a local code that may output an arbitrary function of unknown binary marks. The preprint is treated only as a comparator.

### Removing the labels

[Feige, *On robustly asymmetric graphs*, Definition 1 and Theorem 3](https://arxiv.org/pdf/1402.1047#page=2), applied at graph edge probability \(1/2\), gives order \(sn\) disagreements for every permutation moving \(s\) vertices, with high probability. At most \(2|U|\) comparisons meet unresolved coordinates in the domain or image. Thus \(|U|=o(n)\) already implies the desired separation in the graph case. For hypergraphs see the related [O’Donnell, Wright, Wu and Zhou, §6, Theorem 6.9](https://arxiv.org/pdf/1401.2436#page=17). Their model fixes an edge count. It is safer to keep the short independent permutation argument with independent fair bits. This step is a standard reduction.

### Communication bounds and why the converse needs more

[Acharya, Canonne and Tyagi, Theorem 16 and Corollary 17](https://proceedings.mlr.press/v99/acharya19a/acharya19a.pdf#page=9) control chi-square contraction for learning a discrete distribution. [Acharya, Kairouz, Liu and Sun, Theorem 2](https://proceedings.mlr.press/v132/acharya21b/acharya21b.pdf) give bounds for learning sparse discrete distributions in total variation under a bit constraint. [Chen, Kairouz and Özgür, Theorems 1–2](https://arxiv.org/pdf/2106.08597#page=5) use support localization in sparse distribution estimation. [Acharya, Canonne, Sun and Tyagi, Theorems 1 and 3](https://proceedings.mlr.press/v178/acharya22b/acharya22b.pdf) address estimation of sparse means of product distributions. [Xu and Raginsky, Theorems 1–2](https://arxiv.org/pdf/1607.00550#page=6) give general Bayes-risk inequalities in terms of information and concentration.

There are two obstacles to citing these bounds as a proof. First, possible input laws lie in a small, highly constrained family. Every two reported graphs containing the same position must agree on its bit. A lower bound for all sparse input laws does not automatically restrict to this family. Second, distributions at Hamming distance one here differ in total variation \(p^d\) before encoding. Exact recovery poses a simultaneous decision problem at this small scale. Generic lower bounds on average loss give no sharp penalty for the occasional sample containing \(k\) vertices. Applying a general information inequality would still require the central, model-specific comparison.

One useful check for a fixed common channel is the elementary bound
\[
\Pr(\text{success under the uniform prior})
   \le n!\binom{N+Q-1}{Q-1}\,2^{-m}.
\]
Condition on any persistent seed for which the outputs are identically distributed and independent given the graph. The histogram is sufficient and each isomorphism class has at most \(n!\) labelled representatives. If \(N=O(m\log m)\), this argument forces only \(Q\ge(\log 2-o(1))m/\log\log m\) for nonvanishing success. It cannot establish the asserted \(Q=\Omega(m)\) bound. For a schedule of different encoders the ordered outputs can carry more information than their histogram.

The proof under review instead associates a posterior inclusion probability to every potential position and output. It controls the mass hidden on **both** sides of a single bit flip. The independent resampling comparison for the incident weights, followed by cancellation of the antisymmetric terms, is where the full \(d/k\) loss enters. It then compares the remaining information to independent binary experiments. A general theorem about covering sets cannot be applied until the effect of an arbitrary code on those bits has been quantified.

## Comparison with reconstruction and coding results

### Graph traces

[McGregor and Sengupta, ICALP 2022, Theorems 5 and 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol229-icalp2022/LIPIcs.ICALP.2022.96/LIPIcs.ICALP.2022.96.pdf) give a \(p^{-2}\log n\) sample scale at fixed confidence for distinctive graphs in a range including \(p=\widetilde\Omega(n^{-1/6})\). The condition excludes \(p=\alpha/n\). Their unordered trace does not retain persistent identifiers. Their [noisy extension, Theorem 1.1](https://arxiv.org/pdf/2405.04261#page=1) uses a random graph prior for its positive result and a vertex rate \(\omega((\log n)/\sqrt n)\). [Gandikota, Grootveld and Yang, Theorems 3.1–3.2 and 4.1](https://arxiv.org/pdf/2609.09397) concern edge counts and degree sequences. [Mazzawi, §1](https://doi.org/10.1137/1.9781611973075.51) and [*Graph Reconstruction via MIS Queries*, §1](https://doi.org/10.4230/LIPIcs.ITCS.2025.66) have the investigator choose and know the query sets.

These distinctions matter even before a bit budget is imposed. Take the example from [McGregor and Sengupta, Theorem 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol229-icalp2022/LIPIcs.ICALP.2022.96/LIPIcs.ICALP.2022.96.pdf#page=9). For even \(n\), compare an \(n\)-cycle with two cycles of length \(n/2\). A short argument in the present range of \(p\) suffices. For any fixed connected graph on at most \(\lfloor n/5\rfloor\) vertices, the number of homomorphisms into either host is the same. Once the first vertex is mapped, the relevant rooted balls are equal paths. Multiplication gives the same counts for disconnected graphs. Inclusion–exclusion for collisions of vertices and for additional edges then gives equality of the induced counts in that size range. At \(p=\alpha/n\) the chance of a larger trace is smaller than any inverse polynomial. Thus polynomially many unmarked traces cannot reliably distinguish this pair. By contrast the encoder in the present problem sees the identities in its own mask. The scalar protocol creates persistent identifiers through activities. It does not solve general reconstruction from unmarked unordered traces.

### Scalar measurements

The lower-degree coefficients of a multivariate independence polynomial already reveal its vertex set and its nonedges. At infinite precision a generic evaluation separates any prescribed finite list of such polynomials almost surely. This observation, and a union bound after a polynomial identity test, should receive little weight in the originality argument.

* [Erdős and Turán (1941), §I, pp. 212–213](https://www.renyi.hu/~p_erdos/1941-01.pdf) use the precise pair code \(2Pi+(i^2\bmod P)\), originally indexed by \(1,\ldots,P-1\). Allowing index zero follows from the same congruences. [Journal record](https://doi.org/10.1112/jlms/s1-16.4.212).
* [Ruíz and Trujillo (2016), Theorem 2.1](https://revistas.unal.edu.co/index.php/recolma/article/download/62208/58532/316272#page=3) give the \(B_h\) property of \(x\mapsto(x,x^2,\ldots,x^h)\) in characteristic zero or greater than \(h\), via Newton identities. The official [journal issue](https://doi.org/10.15446/recolma.v50n2.62208) lists 50(2), 165–174. Its 2017 Crossref date differs from the 2016 issue year.
* [Eppstein and Goodrich, §2 and Theorem 1](https://arxiv.org/pdf/0704.3313#page=7) recover a small set from finite-field power sums with \((1+o(1))(d+1)\log_2 n\) bits of storage. [Published version](https://doi.org/10.1109/TKDE.2010.132). The \(d\) in their bound is the maximum remaining set size.
* Splitting messages into pieces and assembling compatible fragments is well established. [Amalladinne, Chamberland and Narayanan, §III](https://arxiv.org/pdf/1809.04745#page=5) do this in an unsourced multiple-access model, with [the journal version under a slightly different title](https://doi.org/10.1109/TIT.2020.3012948). [Gu, §2.1](https://arxiv.org/pdf/1809.07364#page=4) gives the additive-channel analogue of unique decoding.

Those results handle additive data or separately accessible blocks. In a single hard-core reading the quadratic and higher terms depend on the unknown graph. For the proposed construction the nontrivial statements are that successive *estimates* of the linear digit sums can be rounded after conditioning on a candidate graph and its prefix, that the list before the random tag check is small, and that the masks still ambiguous on the same identifiers cost \(o(1/\log n)\) conditionally on **each pair**. This last conditional estimate preserves the collection window. A mere average over all masks would be insufficient.

## Proof checks and qualifications

1. The upper and lower inequalities on \(Q\) serve different purposes. The matching limit holds on the displayed intervals. It gives no exact answer inside the small gaps left between successive intervals. The hard-core construction matches the leading bit coefficient in the graph case and makes no claim to the whole fine transition.
2. In the schedule extension the relevant mixture draws a uniform band index first. The bound on the number of possible endpoint sets is per index. Using \(tQ\) in the union bound would introduce a spurious factor. The diagonal estimate uses \(r_e(j,y)\le q/t\), which cancels this same index count.
3. In the product comparison, discarding weak mass from each categorical law without replacing it would change the normalizing constant. The replacement by a known background law in [nonstationary.md](nonstationary.md) addresses this. Its cost is controlled by the squared Hellinger distance, while Poisson simulation of the retained part costs at most the sum of the squared retained masses divided by two. No global equivalence of multinomial and Poisson experiments is assumed.
4. In the same-mask calculation fix the two distinguished vertices first and give the other \(s-2\) vertices a uniform random ordering. Then the last variable really is a uniform draw without replacement. Take the union over **all** graph pairs on those ordered slots. Conditioning instead on their sorted identity order could invalidate the conditional first-digit bound.
5. With adversarial one-bin errors a converse may set all errors to zero. Positive results must work simultaneously for every error choice. The arguments using exact untagged lists and same-mask separation have this stronger form. The time guarantee concerns decoding readings. Evaluating an arbitrary large independence polynomial is a separate operation.
6. The claim is about minimax success in a specified experiment. Arbitrary correlated design coins independent of the object and masks can be fixed and revealed in the converse. Feedback, reading previous masks at the encoder or sending a list of vertices out of band would be different experiments.

## Public repositories

These files were inspected at the indicated revisions using the GitHub commits API for each path and the corresponding raw source. Organizational ownership identifies the source, not the truth of every claim in a repository.

| Revision | Actual input or conclusion |
|---|---|
| [OpenAI math, adc7f124, manuscript lines 34–48](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026/build/manuscript/main.tex#L34-L48) | Deletion traces of binary strings. No induced hypergraph or optimization of a local message alphabet. |
| [Google Research, ff7ba34f, README lines 7–15](https://github.com/google-research/google-research/blob/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/edge_reconstruction/README.md#L7-L15) | Reconstruction from the full edge-deletion deck in a density range. |
| [Samuel Schlesinger, e9132b32, README lines 9–20](https://github.com/SamuelSchlesinger/reconstruction-conjecture/blob/e9132b327420fbcc153d20b92af686fa16ec11ce/README.md#L9-L20) | The classical vertex-deletion deck and a Lean formulation of equality of decks. |

The targeted Anthropic search returned application examples involving other kinds of graph extraction or stack traces. None warranted inclusion as a competing theorem. Repository search was web-indexed and file-level for the matches. It did not exhaust private repositories or unindexed code.

## Suggested wording for the manuscript

> For each alphabet interval in the theorem we determine the asymptotic minimax probability of exact recovery. The converse allows different local encoders fixed before sampling. It shows that an arbitrary report pays the same leading coverage penalty as deleting one vertex of a critical-size sample uniformly at random. For graphs we also give a polynomial-time decoder that attains the leading bit threshold from a single quantized hard-core vacancy per trial.

## Search record

This was a targeted priority check. Results were screened for the observation model, loss, parameter range and possible direct implication. Full texts or relevant theorem passages were read for the cited mathematical comparisons. Discovery used general web and arXiv-oriented literature searches, followed by publisher, repository and Crossref checks. The arXiv search sometimes returned rewritten abstracts. The links above point to original papers. Repeated versions and related preprints were compared by title and authors. This record makes no claim to exhaustive database or citation-graph coverage. The date applies to every query below. Raw search counts would include duplicates, unrelated hits and alternate versions, so they are not interpreted as counts of papers.

<details>
<summary>Search strings for the 101 discovery queries</summary>

```text
001 [web] "coupon collector" "compression" graph unknown data compressed samples label recovery information theory grouped
002 [web] "communication constrained" "coupon collector" distributed estimation exact recovery multiple sensors bits high-dimensional unknown subset censored observations
003 [web] "communication-constrained" "support recovery" exact sparse distribution bits Acharya compression minimax sample communication alphabet public coins
004 [web] "Communication" "censored" noisy subset queries graph recovery random partial observations independent bits hypergraph communication constraints statistical estimation
005 [web] "compressed" "induced subgraphs" graph reconstruction random samples vertex deletion trace sparse graphs limited communication bits polynomial time
006 [web] "graph trace reconstruction" sample complexity random induced subgraphs quantization budget statistics
007 [web] "Reconstruction" "coupon collector" hypergraphs random subsets group drawings all pairs r-sets coverage limit distribution
008 [arXiv literature] communication distributed estimation support recovery compressed sparse samples noninteractive exact recovery point masses
009 [arXiv literature] graph reconstruction induced subgraphs graph trace reconstruction constrained communication bits
010 [arXiv literature] coupon collector grouped samples coverage dependent subsets coupon collection random k tuples
011 [arXiv literature] moment powers Newton identities B_h additive channel code multiset recovery finite field
012 [arXiv literature] reconstructing hidden graphs weighted independence polynomial probes hard core activity evaluation random observations
013 [web] "coupon collector" group drawing every subset r-sets coverage Poisson limit graph Mukherjee extension
014 [web] "coupon collector" "all subsets" random subsets coverage hypergraph group drawings poisson limit random sizes 2026
015 [web] "structured coupon collector" Poisson limit distribution uncollected coupons random set size
016 [web] "random covering" Poisson random covering designs random sets all t-subsets threshold growing block size coupon collector
017 [web] "sparse" "coupon collector" communication constrained sample compression distributed recovery coupon random labels
018 [web] "support recovery" "communication constraints" distribution estimation Acharya information constraints compressed sparse discrete distribution total variation identity learning
019 [web] "exact recovery" distributed "communication-constrained" sparse distribution estimation support recovery data dependent message length network sensors
020 [web] "distributed estimation" sparse distributions noninteractive communication minimax sparsity alphabet size samples compressive sensing local communication lower bound Hadamard
021 [web] "communications" "coupon collector" constrained bits distributed detection information theoretic sample complexity source localization multi-party support identification exact sparse
022 [web] "quantized observations" communication-constrained minimax sample complexity partial observations compressed graph recovery statistical estimation binary vector compressed observations exact learning
023 [web] graph reconstruction random induced subgraphs trace sample complexity Sengupta compressed graph trace hidden labels coupon collector graph reconstruction samples all pairs n^2 log n
024 [web] "graph trace reconstruction" random induced subgraphs coupon collector vertex labels hypergraphs sample complexity statistical lower bounds
025 [web] "samples" "graph recovery" random induced subgraph graph trace reconstruction no labels graph queries exact graph reconstruction induced vertex random masks limited communication
026 [web] "graph reconstruction" hidden graph weighted independence polynomial graph probes independence oracle independent sets scalar recovery tests weighted partition function
027 [web] "weighted graph" learning graph additive queries reconstructing unknown hypergraph induced subsets Fourier query reconstruction
028 [web] "Newton's identities" "B_h" code finite field staggered power sums multiset reconstruction efficient group testing
029 [web] "B_h" "power sums" Sidon sets finite fields construction moment curve Newton identities sums of powers sumset additive combinatorics
030 [web] "power sums" "multiset" communication recovering multiset finite field symmetric sums polynomial Newton identities randomized sparse recovery
031 [web] "Erdos" "Turan" Sidon construction "2pi" additive combinatorics formula translated integer sequence original paper
032 [web] "multilinear polynomial" anti-concentration Schwartz Zippel lower bound continuous product unit interval small ball integer coefficients anti-concentration
033 [web] site:github.com "graph trace reconstruction" communication sample masks induced subgraphs coverage
034 [web] site:github.com "graph reconstruction" induced random subgraphs sample complexity coupon collector bit precision
035 [web] site:github.com "coupon collector" "compressed" hypergraph graph recovery partial labels threshold communication constrained
036 [web] site:github.com/openai/math graph reconstruction random samples bits partial observations coverage
037 [web] site:github.com/google-research/cogentic_research_papers edge reconstruction trace graph samples
038 [web] site:github.com/anthropics graph trace reconstruction compressed graph sample precision coupon
039 [web] "B_h" "finite fields" construction Sidon x^2 x^3 moment curve Ruiz Trujillo
040 [web] "B_h sets" ``Newton'' identities Sidon prime power sums modular coordinates finite group
041 [web] "B_h sequences" generalization Erdos Turan elementary construction integers prime powers Newton identities
042 [web] "x, x^2" "Sidon" B_h sets finite fields moment curve power sums
043 [web] "On a problem of Sidon in additive number theory" 1941 Erdos Turan pdf Sidon set
044 [web] weighted multivariate independence polynomial reconstruct adjacency graph graph invariant independence polynomial labelled graph multivariate independent sets complete invariant
045 [web] distributed estimation communication constraints Fisher Information non-interactive Paninski matrix chi-square contraction discrete distributions Acharya limits data processing inequalities
046 [web] "noninteractive" "support recovery" communication constrained discrete distributions pointwise bounds distributed support learning constant alphabet estimation minimax exact full recovery TV loss
047 [web] "support recovery" "communication-constrained" sparse distribution support size testing estimating discrete distribution transport communication complexity Bernoulli observation
048 [web] information-limited learning exact recovery local communication compression random observations bit budget lower bounds communication support identification sparse coordinates noiseless
049 [web] "coupon collector" compressed group observations communication one-way random messages exact recovery all bits minimax communication complexity identification information theoretic sample complexity
050 [web] Ruiz and Trujillo 2013 Bh sets finite field construction Newton Identities arxiv Sidon sequences
051 [web] "Construction of Bh" Ruiz Trujillo product of groups arxiv Revista Colombiana 163
052 [web] "communication constrained" "exact recovery" distributions discrete random support histogram sample lower bounds noisy labels distributed estimation ℓ∞
053 [web] "pointwise bounds" distribution estimation communication constraints sup norm minimax high probability estimation support recovery distribution l infinity
054 [web] "learn" "support" "sample size" communication-efficient learning sparse discrete distributions support recovery sensors uncompressed samples non-interactive constraints
055 [web] "samples" "reports" "communication" sparse support minimax distributed inference exact sparse support bounded message distributed observations support size compression sparse graph prediction categorical
056 [web] "exact recovery" combinatorial hidden labels random groups tests strings masking observations compressed local symbols communication minimax Bernoulli random subsets distributed sensing
057 [web] 2026 graph trace recovery "Degree Sequence Reconstruction from Subgraph Traces" unknown graph random masks recovered hidden labels count arxiv
058 [web] "Graph Reconstruction from Random Subgraphs" induced subgraphs order random Bernoulli vertices edge-count sample complexity labelled polylog 2026 arxiv
059 [web] "Gumbel" random coupon collections arbitrary distribution missing sets Poisson convergence balanced subsets independent draw 2026 graph covering designs Athreya
060 [web] "coupon collector" hypergraph arbitrary group distribution combination tuples poisson asymptotic random super coupons expected time coverage generalized recent arxiv n² ln n
061 [web] "Poisson" random covering designs distributions all t subsets random number of blocks 2026
062 [web] graph reconstruction from "partition functions" hidden graph hard-core oracle independence polynomial fingerprint graph recovery weighted random activities independent sets
063 [web] graph reconstruction independence polynomial vertex weighted one probe random subset hidden graph unlabelled queries root hard core Ising partition function fingerprint interpolation
064 [web] "graph reconstruction" activity independent polynomial quantized root count unknown graph exact recovery hidden masks sample trace weighted graph Cayley independence partition function
065 [web] "sparse interpolation" graph reconstruction multilinear polynomial unknown hypergraph value queries extracting coefficients sparse polynomials Bshouty Mazzawi
066 [web] "Sidon" "graph reconstruction" independent set queries edge identification graph group testing induced vertex pairs weighted random signatures
067 [web] "positively related" "Poisson" total variation theorem positive correlation Barbour Holst Janson variance bound Stein Chen rare events uncovered pdf
068 [web] "positive relation" Poisson approximation total variation variance Chen Stein theorem sums Bernoulli indicators size-biased coupling probability zero Barbour theorem 2.C.2
069 [web] "coverage" coupon collector arbitrary subsets Poisson count indicators positive relation variance Stein bound Poissonization
070 [web] "asymmetry" random graph robust minimum edges Erdős Rényi (1+o(1)) n/2 almost all graphs resilience vertex permutation
071 [web] "robust asymmetry" random hypergraph d-uniform permutations number of edges k-uniform Erdos Renyi asymptotic
072 [web] "asymmetry" random uniform hypergraph asymmetry number n^{k-1} random 2 colors permutation Asymmetry Erdos Renyi
073 [web] "Schwartz-Zippel" "without replacement" multivariate polynomial anti concentration without replacement multiaffine
074 [web] "Schwartz-Zippel" "small ball" continuous distribution coefficients polynomial approximate anti concentration multiaffine grid distance robust
075 [web] "Schwartz-Zippel" "anti-concentration" continuous multiaffine independent unit cubes bounded density degree small ball inverse moments
076 [web] independence polynomial multiaffine multivariate independent sets partition function Scott Sokal definition theorem elementary coefficients
077 [web] "random covering designs" Godbole Janson theorem fixed t k pdf (n,k) covering distribution
078 [web] "The speed and concentration of the covering time for structured coupon collectors" Theorem 4 balanced maximum pair inclusion arxiv
079 [web] "coupon collector" Poisson approximation "random subsets" pairs Gumbel continuous time negative dependence all t-sets random subset graph
080 [web] "asymmetric" random graph 1/2 permutation \"Feige\" robustly self ordered dense random graphs Ω(n) distance permutations theorem graph robust 2014
081 [web] "robustly self-ordered" random dense graphs permutation robust asymmetry "random graphs" G(n,1/2)
082 [web] "robust asymmetry" hypergraphs "random" k-uniform random hypergraphs permutations half probability k-proper dense uniform robustly self-ordered asymmetry hypergraph
083 [web] "communication complexity" "coupon collector" labeled distributed exact learning communication sample tradeoff group coupon random samples single communication protocol encoded snapshots
084 [web] "random subset" "exact recovery" "alphabet size" compressed samples hypergraph bit encoding one shot coupon collector sensing communication costs
085 [web] "graph reconstruction" "number of bits" random subset observation source coding unknown graph communication induced subgraphs precision compressed graph independent weighted
086 [web] "Poissonization" "noninteractive" "sample compression" support estimation high dimensional discrete distributions alphabet data processing constraints Hellinger Assouad hypercube learning
087 [web] "coupon" "noninteractive" estimation compressed random samples subset size exact recovery communication complexity sparse vector observation censored
088 [web] "unsourced" additive channel "power sums" finite field active user identification message segments stitching Newton codes sums
089 [web] "B_h" unsourced random access adder channel split messages finite field decodable codes active user communication partitions signal
090 [web] "adder channel" "Sidon" identification multiple access integer sum codewords support reconstruction rapidly decodable near optimal signatures
091 [web] "Newton" "power sums" unsourced random access finite field erasure multiset message slotted ALOHA code B codes signatures
092 [web] "unsourced" "stitching" list short messages parity tree codes coded compressed sensing polynomial complexity
093 [web] "power sums" "set reconciliation" "Newton" finite field Minsky Trachtenberg polynomial recovery multiset sets
094 [web] "power sums" "multiset" frequency sparse recovery integer sum Newton-Girard near optimal bits streaming K-sparse vectors Stein sketch
095 [web] "sum" coding "Sidon" unsourced multiple access spectrum chunked polynomial interpolation noisy nonlinear interaction sparse recovery weighted graph set identification
096 [web] "hidden graph" additive queries random induced subsets reconstruction sample unknown interactions pooled tests probes binary signatures unlabelled observability
097 [web] "Straggler Identification" Newton arxiv multiset power sums finite field Goodrich counting
098 [web] "non-interactive" "communication constraints" distributed statistical inference different channels exact support unobserved labels sample compression graph sparse partial observation
099 [web] "non-interactive" minimax inference compressed observations hypercube exact recovery public randomness each user one sample Hellinger lower bound distributed constraints support
100 [web] "data processing" communication constrained distributed inference interactive bounds Assouad lower bounds compressed Hellinger random location estimation samples partial visual random uniform subset
101 [web] "Poissonization" "Le Cam" nonidentical independent categorical observations Hellinger rare events probability experiment asymptotic equivalence binomial counts
```

Crossref lookups by DOI were supplemented by title searches for Eppstein–Goodrich, Amalladinne–Chamberland–Narayanan, Falgas-Ravry–Larsson–Markström, Feige and Mazzawi. The lookup by title for Feige did not establish a matching journal record, so the citation above uses the arXiv version. GitHub paths and exact revisions are in the table.

</details>

## GitHub search performed on 31 December 2026

The GitHub code-search connector was queried for `hidden mask graph reconstruction compressed induced subgraph symbols`, `random induced subgraph communication alphabet graph reconstruction`, `fair subgraph capacity witness graph reconstruction`, `power sums Newton identities independent set polynomial graph reconstruction`, and a scoped OpenAI search for `graph trace reconstruction compressed local encoder`. The returned files were unrelated surveys, vocabularies, or generic graph-learning material. No matching implementation or manuscript for the capacity theorem was found. This is a negative search result, not a proof of nonexistence.
