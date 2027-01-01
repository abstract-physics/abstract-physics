# The analysis path and the statistics path compared

**This chapter is partial.** Three comparisons are made. In the first the two paths share the model and agree exactly. In the second both sides are statistical. In the third a candidate statistical law chosen here — not the statistics path of the theory, from whose principles no statistical law is derived here — is set against the analysis path: the two agree for every preparation exactly on the readings whose time-averaged value the shared inputs already fix, so this comparison does not confirm the law independently. A statistical law whose own content the analysis path confirms in general, and the comparison for correlations at a fixed start, are not obtained.

**Results used.** The *analysis path* and the *statistics path* are the two paths of Paper I (I.17.D01); the *analysis side* and the *statistics side* of IV.04.D01 are the two sides of one comparison. The chapter uses the agreement of two routes to correlations in one model (III.10.T01, III.10.C01, III.10.C02), the equilibrium state and the principle of largest entropy (III.08.T01; II.08.C01), joint labels (III.01.T02), the operations that keep the identity (III.09.T02) and the time average of the return amplitude (III.03.T04).

**What a comparison must specify.** A comparison must specify the preparation, the composition, the weights and the shared inputs.

**Known results.** The agreement of counted and canonical weights for a large reservoir (IV.04.T02) is an instance of the equivalence of ensembles, see Gibbs (1902) and Ruelle (1969); the exact gap for a finite reservoir is worked out here. The time-averaged state and its comparison with a statistical state go back to von Neumann (1929); the state of largest entropy under given weights is understood in the sense of Jaynes (1957). Laws that average over a shell of energies are studied under the name of eigenstate thermalization, see Deutsch (1991) and Srednicki (1994), and are not examined here.

## One shared model: the two routes agree

**IV.04.C01 (Conditional theorem; restates III.10.T01, III.10.C02; formal in part).** *(Proof: as for III.10.T01.)* With the preparation, the generator and the order of the insertions fixed and shared, for two modes prepared in the state without quanta the two-point functions and the four-point function computed directly from the evolution and computed by sums over the spectrum of the generator are equal (III.10.T01; for products of finitely many raising and lowering operators the same is proved by hand, by inserting the number states), and for the continuum the spectral route converges to the direct one, with an explicit bound, under the conditions of III.10.C01 (III.10.C02); for two modes the connected four-point function is $e^{-i\theta(\epsilon_1+\epsilon_2)}(e^{-ig\theta}-1)$ by both routes. *(Formal: `two_routes`, `connected_unique`, `two_point_value`, `four_point_value`, `connected_value`, `two_point_value₂`, `heis_comp`, `one_point_vanish`, `cross_pairing_vanish`, the sum over the fifteen partitions of the four insertions, `connected_four_point_partition_sum`, with the abstract chain of III.10.C02; longer products, and the rest of III.10.C02, are by hand.)*

*Shared inputs.* All inputs are shared: the space, the generator, the preparation and the insertions. The two routes are two ways of evaluating one expression: the evolution by its group, or by its spectral resolution. The agreement is therefore a check of consistency inside one model. It is not a comparison of two independently given laws, and it is recorded here so that it is not mistaken for one.

## A counted law against the Gibbs weights

The figure below shows the gap for a reservoir at half filling and illustrates the statement that follows.

<!-- figure: reservoir_gap -->

**IV.04.T02 (Theorem, the counted weights of a system with a finite reservoir; formal).** Let a system holding $k$ quanta exchange them with a reservoir of $M$ two-level units, with $n$ quanta in all, $k<n<M$, and let every joint configuration be counted once. The weight of the system holding $k$ quanta is $\binom{M}{n-k}$, with

$$\frac{w_{k+1}}{w_k}=\frac{n-k}{M-n+k+1}.$$

Successive ratios differ by $\dfrac{M+1}{(M-n+k+1)(M-n+k+2)}$, so, for $n\ge2$, no constant ratio fits a finite reservoir. Against the constant ratio $n/(M-n)$ of Gibbs weights with $\beta$ taken from the filling of the reservoir, the counted ratio differs by exactly

$$\frac{kM+n}{(M-n)(M-n+k+1)},$$

which is of order $1/M$ at fixed filling. This gap is positive for every $k\ge0$, so the counted ratio always lies below the ratio of the Gibbs weights (formal: `counted_ratio_below`).

*Proof.* Count the ways to place $n-k$ quanta on $M$ units, form the ratio of the two binomial coefficients, and subtract. ∎ *(Formal: `reservoir_ratio`, `reservoir_ratio_gap`, `reservoir_ratio_not_constant`; the count, `reservoir_configurations_count`; the order in $1/M$, `reservoir_gap_order`; that no constant ratio fits, `no_constant_ratio_fits`.)*

*What is compared.* Equal counting of joint configurations on one side is compared with the largest entropy at fixed mean energy on the other. *Shared inputs:* the levels; the value of $\beta$, which is defined from the filling of the counted reservoir itself; and that the reservoir is large. *Conditions:* one state of the system for each $k$; $k<n<M$; $k$ bounded as $M$ grows. *Not shared:* the principle on each side. Both sides are statistical derivations; the result is an agreement of the successive ratios of two statistical laws in a limit, with the exact gap for a finite reservoir. At a fixed filling below one half the normalized weights converge as well, because each counted ratio lies below $n/(M-n)<1$; at a filling of one half or more this is not asserted, since the weights with the constant ratio cannot be normalized on all $k\ge0$. It is not a comparison with the analysis path.

## A statistical law against the analysis path

**IV.04.D01 (Definition, the two sides; formal).** Units are such that the action constant is one. Let the dimension be finite, let $H$ be self-adjoint with sectors $P_E$ of dimension $d_E$, and let $\rho$ be a preparation.

- *Analysis side.* The evolution $\rho_t=e^{-iHt}\rho\,e^{iHt}$ and the average over a time interval, $\bar\rho_T=\frac1T\int_0^T\rho_t\,dt$.
- *Statistics side.* The weights $w_E=\mathrm{Tr}(\rho P_E)$ of the conserved label, and the law: among all states with these weights, the one of largest entropy, $\sigma=\sum_E\frac{w_E}{d_E}P_E$.

The law is a choice made here for this comparison; it is obtained without solving the evolution. It is the Gibbs state only for weights $w_E\propto d_Ee^{-\beta E}$. *(Formal, that $\sigma$ is a state with these weights and that no state with them has a larger entropy: `statState_posSemidef`, `statState_reads_functions`, `entropy_le_statState`, `sectors_eq_basisSector`, `entropy_le_statState_basis`; the comparison with the Gibbs state: `statState_eq_gibbs_iff`; that $\sigma$ is the only state of largest entropy: `statState_unique_largest_entropy`.)*

**IV.04.T01 (Theorem, the time average and the state of largest entropy; formal).**

1. *The limit of the analysis side.* $\bar\rho_T\to\bar\rho=\sum_EP_E\rho P_E$, with, in the Hilbert–Schmidt norm, $\lVert\bar\rho_T-\bar\rho\rVert\le\dfrac{2\lVert\rho-\bar\rho\rVert}{T\,g}$, where $g$ is the least distance between two distinct values of the label (with only one value, $\bar\rho_T=\rho$ for every $T$).
2. *What follows from the shared inputs alone.* For every function of the label, $\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)\,w_E$. Every state with the weights $w_E$ gives this value, so the equality is no test of the law.
3. *The exact class of readings on which the two sides agree for every preparation.* For a self-adjoint $A$, $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for all $\rho$ exactly when every compression $P_EAP_E$ is a multiple of $P_E$. The common value is then $\sum_Ec_Ew_E$, which depends on the shared weights alone.
4. *Equality as states.* $\bar\rho=\sigma$ exactly when every block $P_E\rho P_E$ is a multiple of $P_E$. This holds for every preparation exactly when no value of the label is repeated; in that case the law selects nothing beyond the removal of the elements between sectors.
5. *Entropies.* $S(\rho)\le S(\bar\rho)\le S(\sigma)$.

*Proof.* (1) In an eigenbasis the element of $\rho_t$ between levels $E\ne E'$ carries the phase $e^{-i(E-E')t}$, whose average over $[0,T]$ has modulus at most $2/(T|E-E'|)$. (2) $f(H)=\sum_Ef(E)P_E$. (3) $\mathrm{Tr}(\bar\rho A)=\sum_E\mathrm{Tr}(P_E\rho P_E\,P_EAP_E)$ and $\mathrm{Tr}(\sigma A)=\sum_E\frac{w_E}{d_E}\mathrm{Tr}(P_EAP_E)$; if $P_EAP_E=c_EP_E$ both are $\sum_Ec_Ew_E$. Conversely, if some compression is not scalar, choose $\rho$ inside that sector as the projection on an eigenvector of the compression whose eigenvalue is not the mean of the eigenvalues. (4) Likewise, with $A$ ranging over all matrices of a sector. (5) Removing elements between sectors, and replacing a block by the multiple of the identity with the same trace, are operations that preserve the identity (III.09.T02). ∎ *(Formal: `time_average_bound`, `state_reads_functions`, `dephase_reads_functions`, `statState_reads_functions`, `agree_on_scalar_compressions`, `dephase_eq_statState_of_scalar_blocks`, `dephase_ne_statState_example`, `unital_entropy_matrix`, `dephase_posSemidef`, `dephase_weights`, `entropy_dephase_le_statState`; both directions of (3), `agree_iff_scalar_compressions`, and of (4), `dephase_eq_statState_iff`; the second sentence of (4), `dephase_eq_statState_all_iff`. The bound of (1) in norm, `time_average_hilbert_schmidt_bound`, and the limit, `time_average_tends_to_dephase`; in (2) the form $f(H)=\sum_Ef(E)P_E$, `spectral_polynomial`, since in finite dimension every function of $H$ is a polynomial of $H$, and for the evolution `spectral_exponential`; in (5), $S(\rho)\le S(\bar\rho)$ is `unital_entropy_matrix` with $K_E=P_E$ and $S(\bar\rho)\le S(\sigma)$ is `entropy_dephase_le_statState`.)*

So the two orders of evolution and aggregation agree for the aggregation to the weights of the sectors (2). They can disagree for the aggregation to $\sigma$, for readings inside a repeated sector. An agreement fixed by the shared inputs is not a test. The readings of (3) are exactly those whose time-averaged value the shared weights already fix, so the law is not tested on them; and where the law has content of its own — equal weight inside a sector — the two sides agree as states only for preparations that already have it. For a generator with no repeated value, the law selects nothing beyond the removal of the elements between sectors; a law with content would average over a shell of nearby values, with compressions that are nearly scalar on the shell, which is the hypothesis studied under the name of eigenstate thermalization and is not examined here.

**IV.04.X01 (Counterexample: the law need not be compatible with the composition of systems; formal).** For two uncoupled systems of two levels each with equal gaps, with weights $0.9$ and $0.2$ on the lower levels, the product of the two statistical states gives $0.9\times0.8=0.72$ and $0.1\times0.2=0.02$ to the two states of the middle sector of the whole, while the statistical state of the whole, with the total energy as its one label, gives $0.37$ to each. With equal ratios of weights in the two systems, or with both energies kept as labels, the two orders agree. *(Formal: the arithmetic, `composition_example`; the statistical state of the whole, and that it is the product state exactly for equal ratios of weights, `largest_entropy_composition`; both energies as labels, `statState_all_labels`.)*

The result therefore depends on whether one composes first and then applies the law, or applies the law first and then composes: a condition for changing the order of aggregation and composition fails here.

**IV.04.T03 (Theorem, correlations averaged over the start; further labels; formal).** *(Proof: Appendix M.5.)* For insertions at fixed times relative to a start $s$, with ordered product $M$ in the Heisenberg picture, the average over $0\le s\le T$ of $\mathrm{Tr}(\rho_sM)$ tends to $\mathrm{Tr}(\bar\rho M)$; by IV.04.T01 (1) and the inequality of Cauchy and Schwarz the difference is at most $\dfrac{2\lVert\rho-\bar\rho\rVert\,\lVert M\rVert}{T\,g}$, in Hilbert–Schmidt norms (with only one value of the label it is zero for every $T$). It equals $\mathrm{Tr}(\sigma M)$ for every preparation exactly when the compressions of $M$ are scalar ($M$ is not self-adjoint in general; apply IV.04.T01 (3) to its self-adjoint and anti-self-adjoint parts). With a further conserved label $B$ commuting with $H$ and the law $\sigma'$ on the joint sectors: $S(\bar\rho)\le S(\sigma')\le S(\sigma)$; the statistical state depends on which family of labels is given. *(Formal, that scalar compressions are necessary and sufficient, the bound of a time-averaged phase, the largest entropy in a sector and the chain of the three entropies: `agree_iff_scalar_compressions`, `agree_on_scalar_compressions`, `time_average_bound`, `entropy_max_uniform`, `entropy_chain_further_label`; the bound for the ordered product, `ordered_product_average_bound`; the dependence on the family of labels, by an example on two levels, `statistical_state_depends_on_labels`.)*

The correlation at a fixed start, which the two routes of Appendix A.4 (One shared model: the two routes agree) compute, is in general not given by $\sigma$.

**IV.04.T04 (Theorem, a finite classical model; formal).** *(Proof: Appendix M.5.)* For an invertible map of finitely many places, the average of a reading along the map over a whole period, from any start, is its mean over the cycle that contains the start; over $N$ steps it is within $(\text{period})\cdot\max|f|/2N$ of that mean. The mean over all places is obtained for every reading exactly when the map has one cycle. *(Formal: `cycle_time_average`; for a general map and a start that returns, `cycle_sum_any_start`, `periodic_window_sum`, and the bound over $N$ steps, `cycle_average_bound`, `periodic_sum_split`; that every start returns and that a least period runs once through the cycle, `every_start_returns`; the last sentence, `cycle_mean_all_places_iff`.)*

Here invariance under the map alone fixes the weight on a cycle. In the quantum case of IV.04.T01 it does not — every block-diagonal state is invariant under the evolution — and the principle of largest entropy is an added input.

## The test in time as a reading

**IV.04.T05 (Theorem; restates III.03.T04; formal in part).** *(Proof: as for III.03.T04.)* For one state the long average of the squared return amplitude is the sum of the squared weights of the levels. This is a reading, computed on the analysis path, that detects the weight carried by levels; a continuous part of the spectral weight contributes nothing to it. *(Formal, for a finite measure on the line: `time_average_limit`; the average of the squared amplitude and its limit as the mass of the diagonal, `time_average_return_probability`, `return_probability_average_limit`; that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$ and is zero exactly when no single value has a weight, `diagonal_mass_zero_iff`; that it is the sum of the squared weights over the values that carry a weight, so that a continuous part contributes nothing, `diagonal_mass_sum_squares`; the limit as this sum, `return_probability_average_tends_to_sum`. The spectral theorem, by which the return amplitude of a state is that of its spectral measure, is cited.)*

## The equations of chapter 4, with their domains and conditions

| Comparison | Preparation | Composition | Weights | Shared inputs | Result |
|---|---|---|---|---|---|
| two routes to correlations | two modes in the state without quanta | one model | — | all | exact agreement at every finite order; in the continuum, convergence under the conditions of III.10.C01 |
| counted weights against Gibbs weights | every joint configuration once | system with a finite reservoir | $\binom M{n-k}$ against $e^{-\beta k}$ | levels; $\beta$; a large reservoir | agreement of the successive ratios in the limit; gap of order $1/M$, at fixed filling and bounded $k$ |
| time average against the state of largest entropy | any $\rho$ | sectors of one conserved label | $w_E=\mathrm{Tr}(\rho P_E)$ | sectors; trace; observables; the weights | agreement exactly on readings with scalar compressions |

## Conditions and open points of chapter 4

**Conditional.** The agreement of two routes in a shared model is conditional (IV.04.C01).

**What the comparisons show.** Where the two paths share the model, they agree, and this agreement is a check of consistency. Where a candidate statistical law is given independently, the two paths agree for every preparation exactly on the readings whose time-averaged value the shared inputs fix, and inside a repeated sector, as states, only for preparations that already satisfy the law: no independent confirmation is obtained. The law need not be compatible with the composition of systems (IV.04.X01).

**Not shown — the open part of this chapter.**
- A statistical law whose own content the analysis path confirms under stated conditions that are not already the content.
- The comparison for correlations at a fixed start, with the ordered joint weights of the theory.
- The comparison of the time average with the state of largest entropy for infinite dimension or for an interacting continuum.
- A derivation of any statistical law from the two principles.
