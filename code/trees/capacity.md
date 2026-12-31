# The precision–sample curve for hidden induced observations

Ben Teng. This is a new unified proof, superseding the restricted transition and nonstationary proofs in these notes. It does not require Poissonization, independent observations with a common law, or any genie that reveals physical masks. Key ideas: one-sided reporting, a random set of ambiguous coordinates on which the full posterior is almost invariant under all flips, and an extremal problem on a small fair random hypergraph.

## Statement

Fix d≥2 and α>0. There are m=binom(n,d) binary positions in a d-uniform hypergraph. In trial i an encoder sees the vertex mask S_i (independent vertex probability p=α/n) and all positions on this mask, returning a single symbol in an alphabet of size at most Q. A schedule of channels, public and/or private coins, may be chosen in advance independently of the masks and object. There is no feedback, no memory and no mask side information. The target is exact recovery up to isomorphism, or labelled recovery. Take the supremum over methods of the minimum over all objects of the success probability. Write q=p^d, λ=Nq, for N trials, and define
 M_r(S,z)= max_{R⊆S, |R|≤r} ∑_{e⊆R} z_e,
 θ_{n,r}= (2/m) E M_r(S,Z),
where Z is an independent array of iid fair bits. In particular θ≤q. If r≥d, then θ≥p^d (1-p)^{n-d}. We may use r=r(n). Say
  ∑_{s=0}^r binom(n,s) 2^{binom(s,d)} ≤ Q ≤ ( n/(ln n)^{d+23} )^{r+1}.     (1)
Then if N θ_{n,r} = ln m + c + o(1), c fixed, the minimax success tends to
  exp(−exp(−c)/2).                                                   (2)
Achievability requires only the first inequality. The converse requires only the second. The ±∞ cases follow by monotonicity. For fixed r and Q=n^{r+β+o(1)} with 0<β<1, this is a sharp staircase including the additive critical window. For r variable there is a narrow undecided strip near an integer power of n. For Q=o(m) and N=O(m ln m) success tends to zero (separate argument below). The full-information limit at Nq=ln m+c is (2) by the standard coupon calculation and asymmetry.

## One-sided reporting

Before starting, independently guess a default bit for every position using public random coins. A position is active if its value differs from its default. For every fixed object the activation flags are iid fair bits. On each mask send the smallest necessary description of a maximizing subset in the definition of M_r together with the flags there, breaking ties uniformly. Guess the default unless an active position is reported. A successful trial for an active e occurs with mean θ_{n,r} over the other flags by symmetry. Conditional on the flags, let t_e be its per-trial chance of being reported. Changing the flag at f≠e changes t_e/q by at most p^{|f setminus e|}. The sum of squares of those bounds is O(1/n) for fixed d. Thus by bounded differences all active positions satisfy |t_e−θ|≤q n^{-1/4} with high probability. Their number is (1+o(1))m/2. Two distinct positions are co-reported with probability at most p^{d+1}. For any fixed j distinct active positions the chance all remain unreported is (1−jθ+o(1/N))^N uniformly on these typical flag arrays. Factorial moments give the Poisson limit of unreported active positions with mean exp(−c)/2. This also gives a uniform labelled lower bound for exact recovery. For r growing with n, an exhaustive search for a maximizing subset need not be efficient. At the coverage window, uniform truncation and a single parity suffice as described separately.

## Channel algebra

For the converse take G uniform on the labelled cube, granting all independent seeds to the decoder. A different channel is allowed in each trial. We can truncate masks larger than K=ceil(ln m) to the empty mask. The change in the joint law is smaller than any inverse polynomial, since N=O(m ln m). Let q'≤q be the new one-trial inclusion chance and L=binom(K,d). Write P_{iG}(y) for a symbol probability, r_{ieG}(y) the joint mass with e sampled, b=r/P (zero when P=0). Fix τ=(ln m)^{-8} and put
 ψ(b)=min(1,b/τ), z=bψ(b), l_{ie}(G)=E_{P_{iG}} z_{ieG}, H_e(G)=∑_i l_{ie}(G),
 D_e(G)=−∑_i ln(1−l_{ie}(G)), T_e(G)=max(D_e(G),D_e(G^e)).
Here G^e denotes the single flip. Then l≤q, D=H+O(Nq²) uniformly, ∑_e b_e(y)≤L, and P_G−r_{eG}=P_{G^e}−r_{e,G^e}. For a flip f, in each trial,
 ∑_y |P−P'|≤2q,   ∑_{e,y}|r_e−r'_e|≤2Lq,
since only masks sampling f can change. The ramp estimate of Exposure.lean is
 |P z−P' z'|≤2|r−r'|+(b+b')|P−P'|.
This implies ∑_e |l_{ie}(G)−l_{ie}(G^f)|≤8Lq, and ∑_e |D_e(G)−D_e(G^f)|=O(Lλ). Moreover ∑_e E_G |T_e(G)−T_e(G^f)|=O(Lλ) by the invariance of G under each flip and commutation of flips. These estimates also apply to zero bins. Below polylog denotes a fixed power of ln m, whose exponent can depend on d.

## Orientations and the capacity bound

For typical G, uniformly in the schedule, we claim
 (1/m) ∑_e T_e(G) ≤ N θ_{n,r} + o(1).                                (3)
Let x_e(G)=H_e(G)/λ in [0,1]. Set ζ=(ln m)^{-3} and w_e(G)=(1+clip((x_e(G)−x_e(G^e))/ζ,−1,1))/2. The weights reverse to 1−w under e-flip and the weighted mean w x+(1−w)x' is at least max(x,x')−ζ. By stability ∑_e E |w_e(G)−w_e(G^f)|=O(L/ζ) for each f. The same estimate applies to F_e=w_e x_e−(w_e x_e)(G^e). This is odd under flip e, so
 E(∑ F_e)^2=(1/2)∑_{f,e} E F_f(G)(F_e(G)−F_e(G^f))=O(mL/ζ).
Consequently ∑ max(x_e,x'_e)≤2∑ w_e x_e+o_P(m/ln m).

For fixed i,G let V_y comprise the endpoints of positions with b_e(y)≥τ². It has size ≤dL/τ². The chance a random S hits more than r vertices of any V_y is ≤Q(d L p/τ²)^{r+1}. With (1), multiplying this by L gives o(1/ln m), also for d large since r≥d. Otherwise ∑_{e⊆S} w_e ψ(b_e(Y))≤M_r(S,w)+τ L. **For d≥8 replace the last error by τ m q in expectation**: the pointwise error is τ binom(|S|,d), whose expectation is at most τ m q=O(τ). Thus
 ∑_e w_e l_{ie}(G) ≤ E_S M_r(S,w(G))+o(1/ln m).
No independence of w and G is needed.

Independently round each w_e to a Bernoulli variable B_e of mean w_e. Convexity gives E_S M_r(S,w(G))≤F(G)=E_{S,B|G} M_r(S,B). Then
 F(G)=E_{S,Z}M_r(S,Z)+o_P(1/ln m).                                    (4)
To prove this compare first and second moments. Use one or two independent masks and independent roundings conditional on G. The chance the two contain a common position is O(mq²). On their union of sampled positions replace, separately in the calculation of each w_e, all the other sampled bits by the corresponding entries of one common fresh uniform array. Conditional on the masks, the outside bits and the fresh array, the resulting rounded flags on the distinct positions are independent fair bits by the reversal identity. Couple the roundings by the same uniforms before and after. The expected number of changed flags is
  O(p^{d+1}) ∑_{e≠f} E |w_e(G)−w_e(G^f)| = O(polylog/n).
Indeed for each e telescope the replacements in a fixed order. For fixed masks the intermediate arrays are uniform. Two given distinct positions occur in the union with probability O(p^{d+1}). Multiplying by at most 2L² controls the error in both moments, including the overlapping case. The resulting variance is O(polylog/n). This proves (4). Combining the bounds gives (3), since λ=O(ln m) and m q is bounded away from zero.

## A random set of ambiguous bits

The following proof works for any schedule satisfying (3). Put
 α_e(G)=m^{-1} exp(−c) [1+ln m+c−T_e(G)]_+,
 K_e(G)=α_e(G) exp(D_e(G)),   Z_e(G,Y)=K_e(G) ∏_i (1−z_{ieG}(Y_i)).
The linear function is a truncated tangent, so α_e≤exp(−T_e), 0≤K_e≤1. We have α_e(G)=α_e(G^e), α_e=O(ln m/m), and α_e>0 implies D_e on both sides ≤ln m+c+1. Write ν=∑ α_e. By (3), ν≥exp(−c)−o(1) with high probability, and always ν=O(ln m).

Given G,Y, include each e in B independently with probability Z_e. Then Pr(e in B|G)=α_e and the conditional outputs given G,e in B are independent with laws
  P^e_{iG}=P_{iG}(1−z_{ieG})/(1−l_{ie}(G)).
These laws are close to a common product R_e with ith factor
  R_{ie}=(P_{iG}−r_{ieG})/(1−q')=(P_{i,G^e}−r_{ie,G^e})/(1−q').
Indeed the signed correction before normalization consists of adding a mass r_e(1−ψ)≤2τ(P−r_e) of total ≤q. The squared Hellinger distance per factor is O(τ q) by centering the added mass (Distance.discard in Lean). Hence each product is within O(√(τ λ)) in total variation of R_e. This error multiplied by ν still tends to zero.

## Controlling interactions

Suppress the G subscript where unambiguous. For e≠f define C_{ief}=E_P z_e z_f at trial i, C_{ef}=∑_i C_{ief}. Then
  ∑_f C_{ef}≤L λ,    C_{ef}≤(D_e+D_f)/4+O(Np^{d+1}).
Indeed z_e+z_f≤1+Pr(e,f⊆S|Y) and z_e z_f≤(z_e+z_f)^2/4. In particular C_{ef}≤(ln m)/2+O(1) when both α's are positive. This is the essential saving over a bound by either individual exposure.

Write L_{if}=(1−z_{if})/(1−l_{if}). Under P, E L_{if}=1. Under P^e and R_e, the expectations are ≤exp(h_{ief}) with
  h_{ief}=(C_{ief}+τ q)/(1−q)^2.
For R_e use E b_e z_f≤C_{ief}+τ q. Thus whenever both α's are positive, any subproduct of the L_{if} under P^e, R_e, P, or mixtures of these at different indices has expectation ≤C√m. When comparing L_{if}^G and L_{if}^{G^e} under the common R_e and all relevant α's are positive, switch factors in increasing order of the change in h_{ief}, taking all decreases first. The exponent sum stays below the larger endpoint sum, so all mixed subproducts have the same bound. This observation prevents a spurious additional √m loss.

## Invariance under the flips in B

Let μ be the joint law of (G,Y,B). For each e, compare the sublaw with e in B and its image after flipping e in G. The sum of these distances tends to zero. Indeed the prior and α_e are invariant, so we may work conditionally on G and e in B and pay the factor α_e. Replace Y by R_e under each hypothesis, at total cost O(ln m √(τ λ)). Given Y and e in B the other membership indicators are independent Bernoulli of parameters Z_f. For each f≠e, the expected discrepancy in its parameter under R_e is at most
 C√m [ |α_f(G)−α_f(G^e)| + (max_g α_f(g)) ∑_i E_{R_{ie}} |L_{if}^G−L_{if}^{G^e}| ].
If only one α_f is positive, use the first term. Otherwise telescope as above. For fixed e,G and each i,
 ∑_f E_{R_{ie}} |L_{if}^G−L_{if}^{G^e}| = O(L q),
by the ramp estimate and R_{ie}≤P_{iG}/(1−q'). More explicitly ∑ P |z−z'|≤∑ |Pz−P'z'|+∑ z'|P−P'|, and normalizers cost O(∑|l−l'|). Also ∑_f E_G|α_f(G)−α_f(G^e)|=O(Lλ/m) by the tangent's Lipschitz constant. Summing with α_e≤C ln m/m gives O(polylog/√m)=o(1) for the Bernoulli discrepancies. This proves the assertion.

Now independently toss fair coins at the positions of B and flip on heads. This changes μ by o(1) in total variation by the triangle inequality and contraction of each kernel. In the randomized law the bits inside B are independent fair bits given Y,B and all other positions. In the original law |B|≤(ln m)^2 with high probability, by E|B|=O(ln m). With probability tending to one a uniform G disagrees with every nonidentity permutation in more than 2(ln m)^2 positions. In fact a permutation moving s vertices moves ≥s binom(n−2,d−1)/d positions, and a third of the comparisons can be chosen with disjoint bits along cycles. Apply a binomial tail bound and sum over at most n^s permutations. Consequently the subcube obtained by changing the coordinates of B is pairwise nonisomorphic with high probability, even though B can depend on G. Every estimator, including for isomorphism, has success at most E 2^{−|B|}+o(1).

## Generating function

For fixed G let F(t)=E_{Y|G}∏_e (1−tZ_e), 0≤t≤1. Then
 |F'(t)+ν F(t)|=o(1)
uniformly. To prove this, differentiate. The contribution from e in −F' is α_e times the expectation of the product without e under P^e. Reinstating e in the original product costs at most ∑ α_e²=o(1). For the other factors couple P→P^e independently across indices. Keep the original symbol except on a coin of probability z_{ie} at that symbol, when it is redrawn from P^e. This gives the required law. The expected change of z_{if} is at most C_{ief}+q²/(1−q). Telescope normalized products as in the interaction bound. For f≠e the expected change of Z_f is at most C√m α_f(C_{ef}+O(Nq²)) when both α's are positive. Since ∑_f C_{ef}≤Lλ, the total error weighted by α_e is O(polylog/√m)=o(1). This proves the differential estimate. Integrating with F(0)=1 gives F(1/2)=exp(−ν/2)+o(1) even for growing ν. By (3) the desired upper bound follows.

## Small alphabet and off-window samples

One can use the very same ambiguity proof at Q=o(m), λ=O(ln m), after choosing a fixed sufficiently large mask size cutoff and/or a different constant in the ramp. Taking τ=(ln m)^{-8} directly does not prove the general small-alphabet claim. The nonstationary.md rare-symbol comparison already proves this case. A simpler fix within the present proof is to fix any target c<0, set τ=ε/ln m and note that the Hellinger replacement must then be controlled below constant ν. This only works under Q=o(m/ln m). The full claim uses the independent companion argument unless improved.

### Resolved. All o(n^{r+1}) alphabets at the leading scale

There is a unified way to handle the off-window case, including the endpoint at one coordinate. It avoids any separate Poisson argument. Let r be fixed, r≥d−1, Q=o(n^{r+1}), λ=O(ln m), and N θ_{n,r}≤(1−ε)ln m for some fixed 0<ε<1. Then success tends to zero. With r=d−1 this is the off-window converse including Q=o(m). By padding if necessary take λ=Θ(ln m). Use the preceding channel algebra but now use z=b and
  H_e(G)=∑_i E b_{ieG}²,   T_e=max(H_e(G),H_e(G^e)).
Stability still holds by the same ramp estimate with ψ(b)=b on [0,1]. The orientation step gives (3) with o(ln m) error. For each symbol draw conditionally independent masks S and S' from their posterior given the object and that symbol. Then
  ∑ w_e E b_e²=E ∑_{e⊆S∩S'} w_e ≤ E M_r(S,w) + o(1)
uniformly for each trial. To bound the error first restrict to |S|≤D for a large fixed D, at a uniform cost ≤E[binom(|S|,d) 1_{|S|>D}] for the other cases. For a fixed y, posterior pair weights for each (r+1)-set T contained in S∩S' sum to at most p^{r+1} binom(D,r+1) after multiplying by P(y), because P(y)Pr(T⊆S'|y)≤p^{r+1} and ∑_T Pr(|S|≤D,T⊆S|y)≤binom(D,r+1). Multiply by Q and binom(D,d), let n grow and then D grow. This proves the error bound. Consequently with high probability a fixed positive fraction of positions have T_e≤(1−ε/2)ln m.

Choose α_e=(ln m/m) φ(T_e/ln m), where φ is 1 up to 1−ε/2 and linear to 0 at 1−ε/3, zero thereafter. Use
  L_{ie}=(1−b_{ie})/(1−q'),   Z_e=min(1, α_e ∏ L_{ie}).
Then ν=Θ(ln m) for typical G. The untruncated product has mass α_e. Clipping costs o(1) in total over all e since for every active e,
  E (∏ L_{ie})² ≤ exp(H_e/(1−q)^2) ≤ O(m^{1−ε/3}).
Indeed the excess of a number over its truncation at one is bounded by its square. Thus in all sublaws with e in B, replacing the tilting probability by the untruncated factor costs at most this total error. The untruncated tilt is exactly R_e. The other Bernoulli parameters stay clipped. Their variation is bounded by that of the untruncated parameters, since clipping is a contraction. For two active coordinates the pair exponent ∑ E b_e b_f/(1−q)^2 is ≤(1−ε/3) ln m+o(1) by Cauchy–Schwarz. Replace C√m by C m^{1−ε/3} in the interaction argument. The mean variation under flips of α_f is still O(polylog/m) when summed over f. Hence the total error tends to zero. The generating function argument also applies with clipping by the same Lipschitz observation, by E Z_e≤α_e, and by paying the total clipping cost in the differentiated factors. It follows that success is bounded by E exp(−ν/2)+o(1), hence tends to zero.

A further simplification for the exact-window case is possible. The preceding proof with the smooth ramp remains the recommended one because K_e≤1 prevents any clipping at the endpoint.

### Achievability with only a parity bit

The lower inequality on Q can be weakened to
  Q≥1+2∑_{s=d}^r binom(n,s)
and for r=d, Q≥m+1. For r=d send the name of one active position if possible, otherwise a null. For r>d always choose a maximizing R of size min(|S|,r), with direct outputs null on masks smaller than d and (R,parity of active positions inside R) otherwise. Truncate masks above ceil(ln m) to empty, a negligible total cost, so even exhaustive search uses polynomial time. Use flags from all size d reports to learn positions absolutely. Call the remaining set U. For a report of size >d containing just one position of U, its parity and the known flags infer that unknown flag. Guess inactive on any remaining positions.

Here is why this has the same limiting success. Let J be the indices with |S|=d. With high probability |J|≥c₁ m ln n for some c₁>0. Given J, the masks on J are independent uniform coupons, so j fixed distinct positions remain unresolved with probability at most n^{-c₁ j}. Put
 D_e(U)=∑_{f in U except e} p^{|f setminus e|}.
Uniformly for every e the sum of weights over all f≠e is O(1), and each weight is O(1/n). Hence conditional on typical J, E D_e(U)^l ≤ C_l ∑_{j=1}^l n^{−(l−j)} n^{−c₁ j} by grouping terms with j distinct indices. Take l large fixed. With high probability all D_e(U)≤1/(ln m)^2. Condition on J, U, and the activation flags. The remaining trials are independent, each with its law conditioned on |S|≠d. For each active e in U the chance to be reported in a remaining trial but not inferred by the parity rule is at most q D_e(U)/Pr(|S|≠d) by a union bound. Thus the conditional probability of no clean report is at most (1+o(1)) times that of no report, uniformly on typical J,U. The difference in probabilities on these events, summed over active e in U and averaged over J,U at fixed typical flags, is o(1) since the expected number of unreported active positions is bounded. The atypical J,U cost only their probability. This proves the parity improvement.

### Critical number of bits

For k→∞, set r=k−1. For a fair array on k vertices the loss of the best deletion equals the minimum degree, whose expectation is (1+o(1)) binom(k−1,d−1)/2 by the Chernoff bound and a union bound. A size k+j trial contributes at most the loss of deleting j+1 vertices uniformly. For k=O(h) with h=ln ln n/ln ln ln n and λ=ln m+c+o(1), this yields
  N(q−θ)=(1+o(1)) (d/k) λ Pr(Bin(n−d,p)=k−d).
The bound on the larger masks follows by the ratio of binomial masses and a union bound on d selected vertices. The absolute o(1) in the success curve follows along all bounded subsequences of this last expression, and by monotonicity if it diverges. The constant-precision staircase therefore implies both the one-vertex rule of transition.md and the sharp leading bit threshold. Where the correction is bounded, uniform truncation of the mask to r rather than maximization is asymptotically equally good. One parity on a chosen r-set remains enough.
