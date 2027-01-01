# Classical and quantum descriptions

**Results used.** The chapter uses, from Paper III, the equations of the means (III.02.T05), the mode operators (III.05.T05), the occupation distributions (III.08.C01), density matrices (III.03.T01) and the bound for commuting readings (III.04.T05); from Paper II, the equation of motion (II.05.T01), the field equations and the energy of the field (II.06.C01, II.06.T06) and the Gibbs weights (II.08.C01); the reading of energy at two places and the matching condition (II.03.T04, II.02.C03); from Paper I, the classical sum in a shared diagonal basis and its limitation (I.15.T08, I.15.X01); and the criterion of chapter 2.

**The shared part.** One statement is common to the four comparisons of this chapter (motion, fields, statistics, deformation) and is given first.

**Known results.** The relations between quantum means and the classical motion (IV.03.T02) are those of Ehrenfest (1927); bounds of the kind of IV.03.C01 on the distance from the classical trajectory are known in many forms, see Hepp (1974). The states for which the remainder of IV.03.T04 vanishes are the coherent states of Schrödinger (1926b) and Glauber (1963). The three occupation laws (IV.03.T05, IV.03.T06) are those of Bose (1924), Einstein (1924) and Fermi (1926) with the classical dilute limit. The bound cited for joint distributions is that of Clauser et al. (1969), after Bell (1964).

## Where quantum and classical expectations coincide

**IV.03.T01 (Theorem, trace expectations and classical sums in a shared diagonal basis; restates I.15.T08; formal).** In finite dimension, if a quantity $Q$ and a state $\rho$ are diagonal in one orthonormal basis, with entries $q_i$ and $p_i$, then

$$\mathrm{Tr}(\rho\,Q)=\sum_ip_iq_i,$$

and the same holds for every function of $Q$. *(Formal: `shared_basis_expectation`.)*

**IV.03.X01 (Counterexample: the limitation without commutation; restates I.15.X01; formal).** For the state $\mathrm{diag}(1,0)$ and the quantity with rows $(0,1)$, $(1,0)$, which do not commute: the expectation of the quantity equals the sum of weights times diagonal entries (both are zero), but for its square the expectation is $1$ and the sum of weights times squared diagonal entries is $0$. *(Formal: `noncommuting_expectation_example`.)*

For one quantity $Q$ the classical form is always available: with $p(q)=\mathrm{Tr}(\rho E_q)$ the weights of its values, $\mathrm{Tr}(\rho f(Q))=\sum_qp(q)f(q)$ for every $f$, whether or not $Q$ commutes with $\rho$ (formal in finite dimension: `spectral_weights_read_functions`; where $Q$ has a continuous spectrum the sum is replaced by the integral $\int f\,d\mu_\rho$ over the measure $\mu_\rho(B)=\mathrm{Tr}(\rho E_Q(B))$, with $E_Q$ the spectral projections of $Q$ and $f$ integrable for $\mu_\rho$). What needs a shared basis is the use of the *eigenvalues of the state* as the weights with the diagonal entries of $Q$ as values: in an eigenbasis of $\rho$, and in infinite dimension under the conditions of IV.09.T03 (7), $\mathrm{Tr}(\rho Q^2)-\sum_ip_iQ_{ii}^2=\sum_ip_i\sum_{j\ne i}|Q_{ij}|^2$, which vanishes only if $Q$ commutes with $\rho$ (formal in finite dimension: `eigenvalue_weights_identity`, and for positive eigenvalues `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`; for a bounded $Q$ in any dimension, for each vector of the eigenbasis `eigenvalue_weights_identity_hilbert`, `eigenvalue_weights_zero_iff_hilbert`, and for the sum with positive weights $p_i$ `eigenvalue_weights_weighted_zero_iff_hilbert`, `diagonal_iff_commutes_hilbert`; by hand: that this sum is the trace in infinite dimension, an unbounded $Q$, and the case of eigenvalues zero). For two quantities that do not commute, the product of their two distributions gives every function of each; what can fail is a joint distribution that also gives the expectations of their products and of quantities built from several such pairs (III.04.T05 is a bound that any such joint distribution implies and that is exceeded). The four comparisons below are four ways of proceeding in view of this limitation.

## Quantum motion and classical mechanics

*Readings compared:* the mean place $\langle x\rangle$, the mean momentum $\langle p\rangle$, and the trajectory of the means, against a classical trajectory with the same initial place and momentum.

**IV.03.T02 (Theorem, the error of the mean force; formal in part).** For a wave with mean place $\bar x=\langle x\rangle$ in a force $F$, in any dimension, on a domain on which the equation of the means III.02.T05 holds (in particular without a flux of momentum at a boundary): $\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle$, and

$$\big|\langle F(x)\rangle-F(\bar x)\big|\le\frac M2\,\big\langle|x-\bar x|^2\big\rangle$$

whenever the second derivative of $F$, as a bilinear map, is bounded in norm by $M$ on the whole space, or on a convex region that carries the wave, and the second moment is finite. For a force of first degree the error is zero. For a term $x^3$ in one dimension the error is exactly $3\bar x\sigma^2+\mu_3$, with $\sigma^2$, $\mu_3$ the second and third central moments, both finite.

*Proof.* Taylor's formula with remainder about $\bar x$: $F(x)=F(\bar x)+F'(\bar x)(x-\bar x)+R$ with $|R|\le\frac M2|x-\bar x|^2$; the mean of the middle term is zero. For the cubic, $\langle x^3\rangle=\bar x^3+3\bar x\sigma^2+\mu_3$. ∎ *(Formal: `ehrenfest_rates`, `mean_force_error`, `mean_force_error_vec`, `affine_force_exact`, `cubic_force_mean`, for finitely many weighted points; for a wave, that is, for a probability measure, `mean_force_error_measure`, `first_degree_force_exact_measure`, `cubic_force_mean_measure`, with the remainder of Taylor's formula, `second_order_remainder_bound`; the rate of a mean from a commutator on a common invariant domain, `mean_rate_from_commutator`, and $\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle$ from the commutator of the energy with the momentum, `mean_momentum_rate`; this commutator for the energy operator of the wave (`waveEnergy`, `waveMomentum`), on smooth waves and for a potential of class $C^1$, `wave_energy_momentum_commutator`. By hand: the bound on a convex region in place of the whole space, by the same formula; a common domain of the wave on which the energy is symmetric, and the differentiability of $\hat p\psi$ in the time there.)*

The figure below shows the growth of the bound and illustrates the statement that follows.

<!-- figure: trajectory_bound -->

**IV.03.C01 (Conditional theorem, the distance of the mean trajectory from the classical one; formal).** If, moreover, $m>0$ and $F$ is Lipschitz with a constant $L>0$ on a region containing the mean place and the classical trajectory, $m\,d\langle x\rangle/dt=\langle p\rangle$, the mean and the classical trajectory start with the same place and momentum, and the error of IV.03.T02 stays below $\varepsilon$ up to the time $t$, then

$$\big|\langle x\rangle(t)-x_{\rm cl}(t)\big|\le\frac\varepsilon L\Big(\cosh\big(\sqrt{L/m}\,t\big)-1\Big),\qquad\big|\langle p\rangle(t)-p_{\rm cl}(t)\big|\le\varepsilon\sqrt{m/L}\,\sinh\big(\sqrt{L/m}\,t\big).$$

*Proof.* The difference $\delta=\langle x\rangle-x_{\rm cl}$ satisfies $m\ddot\delta=\big(F(\langle x\rangle)-F(x_{\rm cl})\big)+e(t)$ with $|e|\le\varepsilon$ and $\delta(0)=\dot\delta(0)=0$, so $m|\ddot\delta|\le L|\delta|+\varepsilon$; the comparison equation $m\ddot y=Ly+\varepsilon$ with zero data has the solution displayed, and $|\delta|\le y$. ∎ *(Formal: the solution of the comparison equation, `comparison_solution`; the comparison, `comparison_bound`; the statement, `mean_trajectory_distance`.)*

*The map and its kind.* The map of chapter 2 (map 5) from a wave to its mean place and momentum is a reduction for forces of first degree and, on a domain that contains every smooth normalized wave of compact support, for no other continuous force. Otherwise the correspondence is an inequality with a stated error. The bound is a posteriori: $\varepsilon$ depends on the width of the wave along the motion, which the classical side does not have. *Failure condition:* the factor $\cosh(\sqrt{L/m}\,t)-1$ is $2.8$, $73$, $1.1\cdot10^4$ at $\sqrt{L/m}\,t=2,5,10$: the bound is useful only for short times or small $\varepsilon$. *Limitation:* the mean of a force that is not of first degree can differ from the force at the mean place; IV.03.T02 concerns this difference.

## Quantum fields and classical electromagnetism

*Readings compared:* modes, the mean field, the energy, and the fluctuations.

*Conditions.* The field is taken in a periodic box of volume $V$, with uniform constant coefficients $\rho_s$, $H$, no charge density, a prescribed transverse source with zero mean over the box, and finitely many modes. *Input.* Each mode of the field is assumed to carry a lowering operator $b$ and a raising operator $b^\dagger$ with the relations of III.05.T05 (written $a$, $a^\dagger$ there and in section E.6; here $a$ is the action constant) and the energy below. This assumption is an addition: the joint construction of wave and field in Paper II, chapter 7 (II.07.C01) is not a quantization of the field.

**IV.03.T03 (Theorem, the modes of the classical field; formal in part).** *(Proof: Appendix M.5.)* *Conditions.* $\rho_s>0$, $H>0$; $\mathbf k_j\ne0$; the modes are distinct and orthonormal; the source lies in the span of the modes kept (for a source with a part outside it the equations below are those of the projection on the span, and the field equation is not solved). In the representation with $\psi=0$, the generator $\mathbf a=\sum_jq_j(t)\,\mathbf e_j\sqrt{2/V}\,s_j(\mathbf x)$, with $s_j$ the cosine or sine of $\mathbf k_j\cdot\mathbf x$ and $\mathbf e_j\perp\mathbf k_j$, solves the four field equations of II.06.C01 exactly when each coordinate obeys

$$\rho_s\ddot q=-H|\mathbf k|^2q+\gamma\,c(t):$$

an oscillator of frequency $\omega=|\mathbf k|\sqrt{H/\rho_s}$ driven by the coefficient $c$ of the source $\mathbf J_{\rm eff}$ (section E.3). The field energy is $\sum_j\big(\tfrac{\rho_s}2\dot q_j^2+\tfrac{\rho_s}2\omega_j^2q_j^2\big)=\sum_ja\,\omega_j|\alpha_j|^2$ with $\alpha=(\rho_s\omega q+i\rho_s\dot q)/\sqrt{2\rho_s\omega a}$ for an action constant $a>0$, and $i\dot\alpha=\omega\alpha-\gamma c/\sqrt{2\rho_s\omega a}$. *(Formal: `mode_equation`, `mode_energy`, `energy_of_modes`; the reduction of the field equations and of the field energy to the modes is by hand.)*

**IV.03.C02 (Conditional theorem, the mean field of a state obeys the classical equations; under the input on the modes; formal in part).** For the energy $a\omega\,b^\dagger b-\gamma c\,(b+b^\dagger)\sqrt{a/2\rho_s\omega}$ of each mode and any state with finite mean amplitudes, on a domain on which the equation of the means III.02.T05 holds, the mean amplitude $\langle b\rangle$ obeys the equation of $\alpha$ in IV.03.T03. So the mean field obeys the field equations of Paper II with the same prescribed source. *(The equation of the mean is linear in the mode operators: III.02.T05 for a force of first degree.)* *(Formal, for a vector state: the commutator for one mode, `lowering_commutator`; the rate of a mean from a commutator, `mean_rate_from_commutator`; the equation of the mean amplitude, for one mode, `mean_amplitude_equation`, and for finitely many modes together with the relations of III.05.T05, `mean_amplitude_equation_several_modes`. By hand: a density matrix, and the field equations.)*

**IV.03.T04 (Theorem, the energy of a state against the energy of its mean field; formal in part).** *Conditions.* The state has a finite mean number of quanta in each mode kept; the expectation of the number is read as a quadratic form. The energy of a mode is taken as $a\omega\,(b^\dagger b+\tfrac12)$, the form $\tfrac12\rho_s\dot q^2+\tfrac12\rho_s\omega^2q^2$ of its coordinate; where a statement of this paper writes $a\omega\,b^\dagger b$, the constant is omitted. For one mode in a vector state $\psi$ of unit norm (for a density matrix the remainder is $\mathrm{Tr}\,\rho\,(b-\alpha)^\dagger(b-\alpha)$, zero exactly for the projection on one eigenvector, in the representation with one state without quanta): $\langle b^\dagger b\rangle=|\langle b\rangle|^2+\lVert(b-\langle b\rangle)\psi\rVert^2$. Hence for finitely many modes the field energy of a state is

$$U[\text{mean field}]+\sum_ja\omega_j\,r_j+\sum_j\tfrac12a\omega_j,\qquad r_j=\lVert(b_j-\alpha_j)\psi\rVert^2\ge0,$$

and $r_j=0$ for all $j$ exactly when the state is a joint eigenvector of the lowering operators. In such a state with value $\alpha$, in the representation with one state without quanta, whose number states span a dense set, and with the mode operators on a common invariant domain (they are not bounded, so not defined on the whole of a complete space), the number of quanta has the weights $e^{-|\alpha|^2}|\alpha|^{2n}/n!$, with mean $|\alpha|^2$, variance $|\alpha|^2$ and relative fluctuation $1/|\alpha|$ for $\alpha\ne0$.

*Proof.* $b^\dagger b=(b-\alpha)^\dagger(b-\alpha)+\bar\alpha b+\alpha b^\dagger-|\alpha|^2$ with $\alpha=\langle b\rangle$; take the mean. ∎ *(Formal: `energy_split_of_state`, `remainder_zero_iff`, `energy_equals_mean_field_iff`; the weights in an eigenvector, `lowering_eigenvector_number_weights`, and, when they add to one, `lowering_eigenvector_poisson_weights`; that they add to one when the number states span a dense set, `number_weights_add_to_one`; their mean and variance, `poisson_normalized_mean_variance`, and the relative fluctuation, `poisson_relative_fluctuation`. The case of a density matrix is by hand.)*

**IV.03.X02 (Counterexample: equal mean fields, different energies and correlations; formal).** A state of exactly $n\ge1$ quanta and the state without quanta both have mean amplitude zero; their energies differ by $n\,a\omega$. The mean is the expectation in the state, for each mode kept; its zero is the zero of a reading in the sense of I.20.X01, and the second moments distinguish the states. A thermal mixture also has mean amplitude zero. No single classical amplitude with the same mean reproduces these energies. A classical *ensemble* of amplitudes can: for a random amplitude $\langle|\alpha|^2\rangle=|\langle\alpha\rangle|^2+\mathrm{Var}\,\alpha$, and a suitable variance reproduces the mean number of the thermal mixture, apart from the half quantum. The example therefore distinguishes a state from its mean field; it does not distinguish the quantum description from every classical statistical description. *(Formal, the existence and the mean amplitude of a state of $n$ quanta, from the commutation relation, the adjointness of the two operators and a state without quanta: `number_state_exists`, `lowering_shifts_number`, `number_state_mean_zero`, `number_state_mean_amplitude_zero`; the energies: `number_state_energy`, `no_amplitude_map_keeps_energy`; the identity for an ensemble of finitely many amplitudes: `ensemble_amplitude_identity`; for a general random amplitude: `random_amplitude_identity`; the thermal mixture: `thermal_mixture_mean_amplitude_zero`; an ensemble with its mean number, by the example of the two amplitudes $\pm\sqrt{\bar n}$ with equal weights: `ensemble_matches_mean_number`.)*

*The map and its kind.* The map from states to mean fields (map 6 of chapter 2) is a reduction; it is exact for the mean under linear evolution with a prescribed source and loses the fluctuation part entirely. *Limitation:* states with equal means can have different correlations; IV.03.X02 is an instance. *Failure condition:* at a point the sums have no limit as modes are added — in the state without quanta, in which the number readings vanish, the mean square of the field $\mathbf X$, averaged over the box, is $\sum_ja\omega_j/2\rho_sV$ (at a single point it is $\sum_j(a\omega_j/\rho_sV)\,s_j(\mathbf x)^2$, which has the same value at every point when the cosine and the sine of each wave vector are both kept) and the sum of the half quanta is $\sum_j\tfrac12a\omega_j$, both growing as the fourth power of a cut-off on all wave vectors of three dimensions (this follows by counting modes, by hand, and is not a numbered statement). That fields averaged with a smooth test function have finite mean squares is not shown here. This failure concerns the second moments at a point and not the mean; it is not removed here.

## Quantum and classical statistics

*Readings compared:* ensembles, thermal energy, entropy and variance. *Preparation and exchange conditions:* a mode exchanges energy and quanta with a reservoir at $\beta$, $\mu$; $x=\beta(\epsilon-\mu)>0$.

**IV.03.T05 (Theorem, three occupation laws; formal).** With $n_F=1/(e^x+1)$, $n_c=e^{-x}$, $n_B=1/(e^x-1)$:

$$n_F\le n_c\le n_B,\qquad n_B-n_c=n_Bn_c,\qquad n_c-n_F=n_Fn_c .$$

The three laws agree to first order in $e^{-x}$ and differ at second order. The variances of the occupation are $n(1-n)$, $n$, $n(1+n)$ (for the middle law with the weights $p_m$ proportional to $e^{-xm}/m!$ of the number $m$, whose entropy below is $-\sum_mp_m\ln(p_mm!)$). At one mean occupation $0<n<1$ the entropies of the mode are ordered,

$$-n\ln n-(1-n)\ln(1-n)\ \le\ n-n\ln n\ \le\ (1+n)\ln(1+n)-n\ln n,$$

each differing from the middle form by $n^2/2$ to leading order. *(III.08.C01; proof of the differences, the variances and the entropies: Appendix M.5. Formal: `occupation_order`, `bose_minus_classical`, `classical_minus_fermi`, `occupation_laws_within`, `entropy_order`; the variances, `occupation_variance_first_law`, `poisson_normalized_mean_variance`, `occupation_variance_third_law`; the leading order of the entropies, `entropy_differences_leading_order`; that the three expressions are the entropies of the distributions, `entropy_first_law`, `entropy_middle_law`, `entropy_third_law`; that the laws differ at second order, `occupation_laws_second_order`.)*

**IV.03.T06 (Theorem, one oscillator at a temperature; formal).** The zero of energy is a choice. Here the half quantum is included; another convention takes the ground level as reference and gives the ratio of quantum to classical mean energy $1-\beta a\omega/2$ to first order, a deficit of first order. With the half quantum, the mean energy $a\omega(\tfrac12+n_B)$ exceeds the classical $1/\beta$ by $\beta(a\omega)^2/12$ to leading order in $\beta a\omega$, and the ratio of the variances of the energy tends to one as $\beta a\omega\to0$ (their difference tends to $-(a\omega)^2/12$ at fixed $a\omega$). *(By expansion. Formal: the excess between $0$ and $\beta(a\omega)^2/12$, `oscillator_excess_bounds`; the leading orders and the limits, `oscillator_expansions`.)*

**Two distinct classical limits.** In IV.03.T05 the classical form is the limit of small occupation of each mode. In IV.03.T06, and in Appendix A.3 (Quantum fields and classical electromagnetism) for eigenvectors of the lowering operator, it is the limit of many quanta in a mode. A statement that "the classical limit" holds must specify which limit is meant. *Preparations to be distinguished:* the order of the occupations is at equal $\beta$, $\mu$; the order of the entropies is at equal mean occupation, which needs different $\mu$. *Coarse graining:* the middle form $n-n\ln n$ is the entropy with the counting that divides by the factorial of the number; this is a statement about which configurations are identified. A choice of counting therefore enters the classical side. For the oscillator the classical entropy needs a cell of phase space; with the cell $2\pi a$ the entropies differ by $(\beta a\omega)^2/24$ to leading order (by expansion; not part of IV.03.T06).

*The map and its kind.* The relation between the occupation laws (map 7 of chapter 2) is an indistinguishability at finite resolution in $e^{-x}$; the three laws have one image, so there is no inverse. *Failure condition:* occupations of order one.

## Quantum systems and deformation

*Readings compared:* frequency ratios, phase differences and scale readings. *Limitation:* assumed backgrounds must be distinguished from derived ones.

**IV.03.P01 (Proposition, which backgrounds of the quantum branch are assumed and which derived).**

| Item | Standing |
|---|---|
| the wave functional with its two constants | assumed: one added functional (III.02.C01, premise W1) |
| the wave equation, the relation of frequency and wave number, local conservation | derived from the functional (III.02.C01 to III.02.T04) |
| the commutators | computed in the realization of the momentum as $-ia\,\partial$; in an algebra, premise W2 (III.02.T05) |
| the ratio $a^2/2b$ | derived as a ratio; its identification with inertial mass is a correspondence, supported by the reading of inertia (I.08.D03, I.08.X02) |
| the potential $V$ | its value assumed |
| electromagnetic potentials acting on the wave | assumed as given backgrounds; the response of the wave derived |
| the wave as source of the field | the source data of the wave are specified and the balances of field and wave derived; energy is conserved locally when the potential does not depend on time, momentum when it does not depend on place (II.07.C01) |
| the law of time and frequency as a ratio of energies | an assumed correspondence for matched states in the quantum branch; II.02.C03 gives the condition under which it holds in the kinematic family |
| the square-root energy | taken as an interface in the quantum branch; its expansion to the kinetic form derived (II.05.P01) |
| a static deformed metric acting on the wave functional | assumed background; the equation of the wave functional in it is not derived in Papers I to III (the free scalar and first-order equations on the static family are III.06.C04 and III.06.C05, under F2 and F3) |
| coefficients of the wave depending on a scalar of deformation | assumed |
| wave and deformation as one joint solution | not established in Papers I to III |
| the scale direction, its measure and its constant | assumed (a setting) |
| the levels of the scale direction | not derived in Papers I to III |



**IV.03.T07 (Theorem, frequency ratios in a background of clock rates; formal in part).** Two frequencies must be distinguished. (i) For a state of conserved energy $E$, the frequency read by the local clock where the clock rate is $N$ is $E/(aN)$: $N_1\omega_1=N_2\omega_2=E/a$, so for $E\ne0$ the local frequencies at two places are in the inverse ratio of the clock rates, $\omega_1/\omega_2=N_2/N_1$, and the product of local time and local frequency is the same at both. (ii) The law of II.02.C03, $dt/\omega$ kept, concerns the pair $(\omega,\mathbf k)$ of a matched process in two descriptions related by the kinematic family; it is a different comparison and is not used here. *(II.03.T04, II.02.C03, with $E=a\omega$.)* *(Formal, the ratio of (i): `frequency_ratio`; the reading with the clock rate: `local_energy_ratio`; the product of local time and local frequency: `local_time_frequency_product`; (ii) is a remark by hand on II.02.C03.)*

This is the classical relation of Paper II read with the action constant. It uses an assumed background $N$.

*The map and its kind.* No map is constructed in this comparison, which is a list of assumed and derived backgrounds with one relation of frequencies. *Not treated here:* phase differences in a background, derived as a reading, that is, a difference of phase along two paths computed from the wave equation in a derived background. This part is open; Appendix O computes one such difference on the static configuration taken as given, which is a comparison and not this derivation.

## The equations of chapter 3, with their domains and conditions

| Comparison | Readings | Exact when | Error or loss | Fails when |
|---|---|---|---|---|
| motion | mean place, momentum, trajectory | forces of first degree | $\frac M2\langle\lvert x-\bar x\rvert^2\rangle$ in the force; $\frac\varepsilon L(\cosh\sqrt{L/m}\,t-1)$ in the place | long times; wave functions of large width |
| fields | mean field; energy; fluctuations | the mean, under linear evolution with a prescribed source | $\sum a\omega_jr_j+\sum\tfrac12a\omega_j$ in the energy | at a point, as modes are added; for one mode taken alone, backgrounds that mix it with other modes (the vector of all means still closes under linear mixing) |
| statistics | occupations, variances, entropies | never exactly; to first order in $e^{-x}$ | $n_Bn_c$, $n_Fn_c$; $n^2/2$ in the entropy | occupations of order one |
| deformation | frequency ratios | in an assumed background | — | — |

## Conditions and open points of chapter 3

**Conditional.** The bound on the distance between the trajectories is conditional (IV.03.C01), and so is the statement that the mean field obeys the classical equations, which rests on the input for the modes (IV.03.C02).

**Representability alone.** This label (Appendix A.9) applies to the list of assumed and derived backgrounds (IV.03.P01).

**The kind of relation, case by case.** For motion, the relation is a one-way reduction for forces of first degree and otherwise a bound on the error that depends on the motion under the conditions of IV.03.T02 and IV.03.C01. For fields, it is a one-way reduction for the mean field, with loss. For statistics, it is indistinguishability at finite resolution. For deformation, there is a list of assumed and derived backgrounds and no map is constructed. None of these relations is a two-way equivalence.

**Not shown.**
- A derivation of the mode relations and of the evolution rule for the field, which are an input here.
- Coarse graining beyond the counting named.
- Phase differences in a derived background.
- A classical limit of a composite with entanglement.
