# Common forms and criteria for maps

**The standing of the criterion.** The criterion is a way of examining a claimed relation. It is not a premise of the theory and adds no axiom to it.

**Results used.** The chapter uses results of Paper I, chapters 16 to 19, which are restated here with proofs. The particular maps use results of Papers II and III, each cited where it enters.

**Terms.** A *realization* consists of a set of states, an evolution on it, and readings with units. $F$ is a map of the states of one realization into those of another; $U_t$ and $V_t$ are the two evolutions; $O_1$ and $O_2$ are readings in common units.

**Known results.** The condition of IV.02.T02 is the classical condition for a map of states to carry a dynamics to a quotient. The vector of map 11 is that of Bloch (1946); the sampling of map 13 is that of Shannon (1949).

## The criterion

**IV.02.T01 (Theorem, readings agree when the map intertwines the evolutions and preserves the readout; restates I.18.T01; formal).** If $F\,U_t=V_t\,F$ and $O_1=O_2\,F$, then $O_1\,U_t=O_2\,V_t\,F$ for every $t$ at which both evolutions are defined: the reading of the first description after its evolution equals the reading of the second after its evolution of the image.

*Proof.* $O_1U_t=O_2FU_t=O_2V_tF$. ∎ *(Formal: `readings_agree_of_compatible`, `readings_agree_iterate`.)*

**IV.02.X01 (Counterexample: the converse fails; restates I.18.X01; formal).** There are maps $F$, evolutions $U$, $V$ and readings $O_1$, $O_2$ on a set of four states with $O_1=O_2F$ and the readings in agreement after every number of steps, while $FU\ne VF$. For instance: states are pairs of bits; $F$ and $U$ are the identity; $V$ flips the second bit; both readings read the first bit. The two evolutions differ in a component that is not read. *(Formal: `compatible_not_of_readings_agree`.)*

Hence agreement of the chosen readings at all times does not show that the map intertwines the evolutions, and still less that the two descriptions are equivalent.

**IV.02.T08 (Theorem, a converse when the readings separate states; formal).** Let $O_2^\alpha$ be a family of readings of the second description that separates its states, and $O_1^\alpha=O_2^\alpha F$. If $O_1^\alpha U_t=O_2^\alpha V_tF$ for every $\alpha$, then $FU_t=V_tF$.

*Proof.* $O_2^\alpha(FU_tx)=O_1^\alpha(U_tx)=O_2^\alpha(V_tFx)$ for every $\alpha$, and the family separates. ∎ *(Formal: `intertwines_of_separating`.)*

The separation of states is exactly what fails in the counterexample, where one component is not read by any reading.

**IV.02.D01 (Definition, the kinds of relation).** For a map $F$ with the two hypotheses of IV.02.T01:

- a *reduction* when $F$ is not one-to-one: several states of the first description have one image;
- an *embedding* when $F$ is one-to-one and not onto;
- a *two-way equivalence* when there is a map $G$ back with $GF$ and $FG$ the identity on the specified structures, or on declared classes of states that no admitted reading separates, and $G$ satisfies the two hypotheses as well.

Where classes are declared, *one-to-one* and *onto* are said of the map of the classes. Apart from these, a relation is an *equality of selected readings* when only the conclusion of IV.02.T01 is known, for the readings named, with or without a map of states. Where no evolution is involved (a change of coordinates, a reading, a comparison of formulas) the same words are used for the map alone, and the table says so in the column on the evolution. The same convention applies where an evolution is involved but is shown not to be carried by the map; the word then refers to the map of data only.

Without a shared parameter of time the same definitions are used with explicitly paired transformations in place of $U_t$, $V_t$.

**IV.02.T02 (Theorem, when a reduced evolution exists; restates I.16.T01, I.16.T02; formal).** Let $F$ be onto. A map $V$ with $FU=VF$ exists exactly when $F(x)=F(y)$ implies $F(Ux)=F(Uy)$; it is then unique, and for a family $U_t$ that composes, the $V_t$ compose. A single pair of states whose images are equal before the evolution and different after it shows that no reduced evolution exists.

*Proof.* Define $V(F(x))=F(Ux)$; the condition says this is well defined, and it is necessary because $V(F(x))$ depends on $F(x)$ only. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `no_reduced_evolution_of_distinguishing_pair`; `factor_unique`, `reduced_family_composes`, by which at each $t$ the reduced map is the one of the family, so that the $V_t$ compose.)*

**IV.02.T03 (Theorem, a compression; restates I.18.T02; formal).** For an orthogonal projection $P$ and a unitary group $U(t)$: the compressed evolution $PU(t)P$ preserves the norm of every vector of the range of $P$ at all times of both signs exactly when $P$ commutes with every $U(t)$. *(Proof: Appendix M.5. Formal: `compression_iff_commutes`.)*

**IV.02.T04 (Theorem, the mean as a map; restates I.17.T02, I.18.T03; formal).** A map $f$ of the line satisfies $f(\text{mean})=\text{mean of }f$ for all distributions on two points exactly when it is affine (of degree at most one, constants included). So the map "take the mean" commutes with a law applied to every member only for affine laws. *(Proof: Appendix M.5. Formal: `mean_commutes_iff_affine`.)*

## Agreement to a tolerance

**IV.02.D02 (Definition).** Two descriptions *agree to the tolerance $\varepsilon$ on a domain* for a reading when, for every preparation of the domain, the two readings differ by at most $\varepsilon$; the relation is also called *indistinguishability at finite resolution*. The preparations, the protocols, the range of scales and the tolerance are fixed in advance. Differences between models, uncertainties of measurement and residuals of data are reported separately; a result that has not been tested is labelled a prediction.

**IV.02.T05 (Theorem, what agreement to a tolerance gives; restates I.19.T01, I.19.T02; formal).** Agreement to tolerance zero on a domain is equality of the readings there; a two-way equivalence implies it, but it can hold without one. Agreement says nothing outside the domain. Agreements compose, and their tolerances add, when the second agreement holds on the image of the first domain. If the first set of states carries a distance, $O_1$ and $O_2\circ F$ are Lipschitz with constant $L$ on a set containing the domain and the samples, and every point of the domain is within $\delta$ of a sample, agreement to $\varepsilon$ on a set of samples of mesh $\delta$ becomes agreement to $\varepsilon+2L\delta$ on the domain. *(Proof: Appendix M.5. Formal: `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `exact_agreement_no_bijection`; the passage from samples as stated, with the Lipschitz bounds on a set: `agree_of_net_on`.)*

## The criterion applied to actual maps

**IV.02.T06 (Theorem, thirteen maps examined by four items, domain, evolution, inverse and loss; formal in part, for the items named as evidence).**

| Map | Domain | Preserves the evolution | Inverse | Loss (an example) | Kind | Evidence |
|---|---|---|---|---|---|---|
| 1. the projection that forgets the scale, $(x,s)\mapsto x$ | states with a scale | exactly when equal projections stay equal (IV.02.T02) | none | for $\dot x=-ax+bs$, $\dot s=-cs$: with $b\ne0$, two states with the same $x$ and different $s$ have different $x$ afterwards | reduction; none where the condition fails | I.16; `reduced_evolution_iff`; the example, `forgotten_scale_separates`, `forgotten_scale_no_reduced_evolution` |
| 2. a positive matrix of size two $\mapsto$ its readings $(x,s)$ | positive matrices $R\ne0$ of size two | — (a change of coordinates) | yes, exactly | none | two-way | (In the domain, with $r=\sqrt{\mathrm{Tr}\,R^2}$ and $Q=R/r$, so that $\mathrm{Tr}\,Q^2=1$; $x$ the traceless part of $Q$, with $\mathrm{Tr}\,x^2\le\tfrac12$ on the positive forms (I.09.P01); $s$ the logarithm of the size.) I.09.T02; `model_inverse`, `model_readings_inverted`, `model_posSemidef_two_iff` for real matrices; `model_form_complex`, `model_readings_inverted_complex`, `model_domain_two_matrix`, `traceless_selfAdjoint_two_form` for complex ones |
| 3. data of the deformation theory $\mapsto$ a lift with a scale | metric and clock data on a slice | not examined | a right inverse of the reduction; not unique | what happens off the slice is not fixed | embedding, with a free choice | I.11.T03; `lift_recovers_metric`, `lift_not_unique` |
| 4. continuum fields $\mapsto$ two modes, the projection on the space $S$ spanned by the occupation vectors of two modes | states of the continuum | only if $S$ is invariant; no single mode is kept by the free evolution with $h_0=\epsilon+\kappa(-\Delta)^s$, $\kappa\ne0$, $s>0$, on the whole space $\mathbb R^d$, $d\ge1$ | none | the channels outside the two modes; for the two lowest modes $\phi_0$, $\phi_1$ of a harmonic oscillator on the line, with $u=v=\phi_0$ the mode kept for each species and a constant weight $w$, the channel $00\to11$ has the strength $w\int\phi_0^2\phi_1^2=g_{\rm eff}/2$ (by the Gaussian integrals; the factor depends on the modes) | no exact reduction; on the span the matrix elements of the compressed evolution and of the two-mode model agree to first order in time, for modes in the form domain | III.10.T02; `compression_iff_commutes`, `no_invariant_single_mode`, `no_mode_kept_by_free_evolution` in the variable of the Fourier transform, `offdiagonal_half_overlap` |
| 5. a wave $\mapsto$ its mean place and momentum | wave functions with finite means of place, momentum and force, on a domain on which the equations of the means hold | exactly for forces of first degree and, for continuous forces on a domain that contains every smooth normalized wave of compact support, only for these (Appendix M.3); otherwise within a bound (chapter 3) | none | the width: under a force not of first degree two waves with the same means and different widths can have different means afterwards | reduction for first degree | IV.02.T04; chapter 3; `first_degree_of_two_point_means` for the means over two points; `bump_mean_force_tendsto`, `two_point_means_of_bumps`, `first_degree_of_bump_means` for the limit of small widths |
| 6. a state of a field mode $\mapsto$ its mean amplitude | states of one mode with a finite mean amplitude, under the conditions of IV.03.C02 | for every evolution of that mode that is linear in its operators, with a prescribed drive; when modes mix, only for the mean amplitudes together of a set of modes that are coupled to no mode outside the set | none | the number of quanta beyond the mean field | reduction | chapter 3 |
| 7. the occupation law of a mode $\mapsto$ its dilute form | $e^{-x}$ small | — (formulas, not evolutions) | none: three laws, one image | the second order, a product of two occupations | indistinguishability at finite resolution | III.08.C01; IV.03.T05 |
| 8. system with reservoir $\mapsto$ the system alone | all joint states, the step beginning with a reset of the reservoir | if before each step the reservoir is in its Gibbs weights and uncorrelated (a sufficient condition; an evolution that is a product also reduces); the joint evolution need not keep this, so it is a model with a fresh reservoir at each step | none | the correlations | reduction in that model only | II.10.C02; III.04.T06 |
| 9. a branch of modes $\mapsto$ its frequency at rest, inertia and rest energy | branches $\omega(\mathbf k)$, with $a$, $c$ and the reference of energy fixed; the charge is no reading of $\omega(\mathbf k)$ | — (a reading) | on the square-root branch | off it the readings do not fix the branch: $1+\lvert\mathbf k\rvert^2$ and $1+\lvert\mathbf k\rvert^2+\lvert\mathbf k\rvert^4$ have the same ones; nor is the rest level recovered from the inertia | invertible on one branch; an equality of selected readings (chapter 9), because the result is a consequence of the assumed form | I.08.C01 |
| 10. the field in a background of deformation $\mapsto$ the field with uniform coefficients | pairs of a field and a scalar of deformation, the scalar being forgotten | when the gradient and the rate of the scalar vanish, or the coefficients do not depend on the scalar, the coefficients having one common value on the domain | none | the exchange terms of energy and momentum | reduction under that condition | II.07.C02 |
| 11. a state of two components $\mapsto$ the vector of its three readings | Hermitian matrices of trace one and size two | exactly: $\dot r=b\times r$ for the generator $\tfrac12b\cdot\sigma$ | yes | none for one system; for a pair, the correlations | two-way for one system | `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_rate`, `state_posSemidef_iff`, `state_reading`, `pair_marginals_equal`, `pair_correlation_differs` |
| 12. a point of a finite set $\mapsto$ the weights concentrated on it | all points; any step | exactly | on the image only | none in this direction; for a set of more than one point a mixture is the weights of no point | embedding, for a set of more than one point | `push_point`, `point_reading`, `point_criterion`, `point_injective`, `mixture_not_point` |
| 13. a wave on the line $\mapsto$ its samples on a chain of spacing $a$ | waves $\cos kx$; the sites are $x_n=na$, $n$ an integer | approximately: the eigenvalue of minus the second difference divided by $a^2$ differs from $k^2$ by at most $k^4a^2/12$, and by zero for no $k\ne0$ | on the first band $0\le ka\le\pi$ | wave numbers $k$ and $k+2\pi/a$ have the same samples | agreement to a tolerance for a stated time | `sample_second_difference`, `chain_symbol_bound`, `chain_symbol_strict`, `standing_wave_chain_bound`, `sampling_injective`, `sampling_alias` |



Three of the entries are worked out here; the others are treated in the chapters cited.

*Map 11.* For a real vector $r$ put $\rho(r)=\tfrac12(1+r\cdot\sigma)$, and for a matrix $r(\rho)_k=\mathrm{Re}\,\mathrm{Tr}(\rho\sigma_k)$. Then $r(\rho(r))=r$ and $\rho(r(\rho))=\rho$; $\rho(r)$ is positive semidefinite exactly when $|r|\le1$, because its trace is one and its determinant is $\tfrac14(1-|r|^2)$. The evolution $-i[\tfrac12b\cdot\sigma,\rho(r)]=\tfrac12(b\times r)\cdot\sigma$ is the turning of $r$ about $b$. Every traceless reading is a scalar product, $\mathrm{Tr}(\rho(r)\,m\cdot\sigma)=r\cdot m$, to which a multiple $q$ of the identity adds the constant $q$. But the square of a reading is not carried to the square of its value: $\mathrm{Tr}(\rho\,(m\cdot\sigma)^2)=|m|^2\ne(r\cdot m)^2$ in general. So the vector is not a state in which the readings have definite values: if $r\cdot m$ is read as the value of the quantity, its square is not the value of the squared quantity. A classical variable with a spread also has a mean square different from the square of its mean, so this alone does not separate the two-component system from every classical model; it shows only that the map is a change of coordinates of one system together with its readings of first degree. *(Formal: `state_posSemidef_iff`, `state_trace`, `state_det`, `state_reading`, the square of the matrix $m\cdot\sigma$, `dirMatrix_sq`, and the mean of the square, `state_square_reading`.)*

*Map 12.* This is the finite form of the relation of a deterministic and a statistical description of one step: $f_*\delta_x=\delta_{f(x)}$ and $\sum_y\delta_x(y)g(y)=g(x)$ are the two hypotheses of IV.02.T01.

*Map 13.* $\cos k(x+a)+\cos k(x-a)-2\cos kx=-2(1-\cos ka)\cos kx$, and $0\le k^2-2(1-\cos ka)/a^2\le k^4a^2/12$, strictly positive for $k\ne0$. For $\ddot u=c^2u''$ on the line and its chain, a standing wave started at rest and the chain started from its samples at rest differ at the sites by at most $t\,c\,|k|^3a^2/24$: for a tolerance $\varepsilon$ fixed in advance they agree for $0\le t\le24\varepsilon/(c|k|^3a^2)$ (for $k=0$, at all times). *(Formal: `sample_second_difference`, `chain_symbol_bound`, `chain_symbol_strict`; the frequency and the solution of the chain, `chainFrequency_sq`, `chain_solution`; the bound in time, `standing_wave_chain_bound`.)*

**IV.02.T07 (Theorem, from a statistical state to its thermal readings; formal).** *(Proof: Appendix M.5.)* Let $F$ send a state on finitely many levels to the pair (mean energy, entropy).

1. On the Gibbs family of given levels, not all equal, with $\beta$ ranging over all real numbers, the mean energy alone is one-to-one; its values fill the open interval between the least and the greatest level; every evolution of the family induces one of the reading; and, when the levels are also moved, $\dot S=\beta\,(\dot U-\sum_ip_i\dot E_i)$.
2. On all states with three levels or more there is no inverse, whatever the levels (some direction $v\ne0$ has $\sum_iv_i=0$ and $\sum_iv_iE_i=0$; on the segment of states through the uniform state in this direction the mean energy is constant and the entropy is continuous and largest at the uniform state, which lies inside the segment, so the entropy takes equal values at two points, one on each side of it). For example, on the levels $0,1,2,3$ the weights $(3,1,2,4)/10$ and $(1,3,4,2)/10$ have the same mean energy $17/10$ and the same entropy. Under the exchange of the weights of the first two levels their mean energies become $19/10$ and $15/10$, so no evolution of the pair exists for that step.

*(Formal: `variance_pos`, `mean_energy_strictAnti`, `beta_of_mean_energy`, `gibbs_reading_induces_evolution`, `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `gibbs_energy_rate`; that every value in the open interval is attained and no other, `existsUnique_beta_of_mean_energy`, `gibbs_mean_energy_strictly_between`; the relation of the rates for every $\beta$, zero included, `gibbs_thermal_relation_every_parameter`, from the rate of the entropy, `gibbs_entropy_rate`, and that of the mean energy, `energy_differential_split`, and for $\beta\ne0$ also `gibbs_thermal_relation`; the absence of an inverse, `thermal_reading_no_inverse`; the values $17/10$, $19/10$ and $15/10$ of the example, `thermal_example_mean_energies`.)*

This is a map from a state to readings defined from it. It is not an equivalence of the statistical and the thermodynamic branch: thermodynamics has macroscopic variables with their own postulates of contact and exchange (Paper II, chapter 10).

## The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $O_1U_t=O_2V_tF$ | where both evolutions are defined; $FU_t=V_tF$; $O_1=O_2F$ |
| a reduced evolution exists | exactly when equal images stay equal |
| agreement to $\varepsilon$ | on the domain fixed in advance; nothing is claimed elsewhere |

## Conditions and open points of chapter 2

**What the table shows.** Of the thirteen maps, two are two-way (2; 11 for one system), one is invertible on one assumed branch (9), two are embeddings (3, 12), two are agreements to a stated order or tolerance (7, 13), one is not an exact reduction (4), and the remaining five (1, 5, 6, 8, 10) are reductions that hold under a stated condition. No map between two *branches* of physics in the table is a two-way equivalence.

**Not shown.**
- A map between every pair of branches: the studies of chapters 1 and 3 to 8 take selected pairs.
- Electromagnetism and quantum fields beyond the mean field.
- The conditional branch of gravitation against the quantum branch, beyond the free equations of IV.01.T06.
