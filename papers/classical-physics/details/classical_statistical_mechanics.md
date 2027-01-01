# Classical statistical mechanics

**Results of Paper I and of chapter 5 used.** The chapter uses states as positive normalized functionals and the covariance $\Gamma$ (I.13.D01); the covariance of an aggregate and the criterion of concentration (I.13.T01, I.13.T02); and the preservation of volume by the flow (II.05.T05). These are restated with their proofs where the proofs are short. II.08.C01, II.08.X01 and II.08.T01 restate I.13.T05 and I.13.T06, and II.08.C02 restates the first part of I.13.C01; statistical generation (I.13.T03) is used in Appendix A.8 (Equilibrium).

**Premises of this chapter.**

- *(S1) Finite levels.* A system has levels $E_1,\dots,E_n$ and a state is a list of weights $p_i\ge0$ with $\sum_ip_i=1$. The reading of a weight as a probability is the named input of Paper I (I.15) and is used as such.
- *(S2) The entropy functional.* $S(p)=-\sum_ip_i\ln p_i$, in units with Boltzmann's constant one. It counts each level once: this is the reference measure of equal weights, and it is a choice (I.13.X01 shows the dependence on the measure).
- *(S3) Equilibrium as the largest entropy* at fixed normalization and mean energy. This is a selection principle and an input.
- *(S4) Exchange by jumps in detailed balance*, for the processes of Appendix A.8 (Relaxation by exchange) and Appendix A.8 (Transport in finite models). II.08.C06 and II.08.C07 name their own rates and do not use S4. The models of these sections are not derived from the two principles.

No quantum statistics is used in this chapter: carriers are independent or are described by mean occupations, and no exchange symmetry enters.

**Notation.** $Z(\beta)=\sum_ie^{-\beta E_i}$; $U=\sum_ip_iE_i$; $\beta=1/T$.

**Known results.** The weights of II.08.C01 are the canonical weights of Gibbs (1902), obtained here from the principle of largest entropy as in Jaynes (1957). The statements on rates in detailed balance (II.08.C02) are standard for master equations Schnakenberg (1976); II.08.C05 is the relation of Einstein (1905b) between mobility and diffusion; II.08.C06 is the theorem of Boltzmann (1872) on the collision functional in a discrete model.

## Ensembles and the dynamics of a distribution

**II.08.D01 (Definition).** An *ensemble* is a state in the sense of S1, or a density $f(q,p)\ge0$ with $\int f\,dq\,dp=1$ on the space of states of chapter 5. The *mean* of an observable $F$ is $\sum_ip_iF_i$, or $\int Ff\,dq\,dp$.

**II.08.T02 (Theorem, the dynamics of a density without collisions; formal in a model).** *Conditions.* For the pointwise equation the initial density is of class $C^1$ (for $H$ of class $C^2$ the flow is of class $C^1$); for a density that is only integrable the equation holds in the weak sense, $\frac{d}{dt}\int f\chi=\int f\{\chi,H\}$ for $\chi$ of class $C^1$ with compact support. The flow exists on the support of the density during the time considered (II.05.T05); for the integrals, existence for almost every point of the support suffices. The pointwise equation holds at the points whose solution extends back to the initial time (at the other points no initial point arrives and the density is zero); it holds on the whole space when the support of the initial density is compact and the flow exists at every point of it, or when the flow is complete; otherwise the equation is understood in the weak sense. The integrals are assumed finite; for the mean, $F$ is of class $C^1$, does not depend on time, and $\lvert\{F,H\}\rvert$ along the flow is bounded, locally uniformly in time, by a function integrable against the initial density, so that the mean may be differentiated under the integral. Under the flow of the canonical equations a density obeys $\partial_tf+\{f,H\}=0$; the mean of an observable obeys $\frac{d}{dt}\langle F\rangle=\langle\{F,H\}\rangle$; and $-\int f\ln f\,dq\,dp$ is constant.

*Proof.* The density is transported by a flow that preserves volume (II.05.T05), so it is constant along solutions: $\frac{d}{dt}f(q(t),p(t),t)=0$, which is the equation. For the mean, $\langle F\rangle(t)=\int F(\phi_t(z))f_0(z)\,dz$ by the invariance of volume, with $\phi_t$ the flow; differentiate under the integral, $\frac{d}{dt}F(\phi_t)=\{F,H\}(\phi_t)$. The weak form is the statement on the mean for $F=\chi$; the bound holds because $\{\chi,H\}$ is bounded. A function of $f$ is transported with $f$. ∎ *(Formal: `liouville_solution`, an instance on polynomials; `hamiltonian_divergence_free`; with the invariance of volume as a hypothesis, for a flow that maps the whole space of states one to one onto itself, the transport of the density, `density_carried_by_flow`, and the constant entropy, `integral_of_density_constant`. By hand: the differential equation and its weak form, the equation of the mean, and a flow that does not exist everywhere.)*

This dynamics alone therefore produces no increase of entropy and no approach of the density itself to an equilibrium of larger entropy, although means of selected observables may still relax. An increase of entropy and such an approach both require an additional element: an exchange (Appendix A.8 (Relaxation by exchange)) or collisions with an assumption of independence (Appendix A.8 (An equation with collisions)).

## Means and fluctuations

**II.08.T03 (Theorem; formal).** *Conditions.* Concentration is understood in mean square. For observables $X_1,\dots,X_N$ in a state, with no assumption of independence:

1. $\Gamma\big(\sum_iX_i,\sum_jX_j\big)=\sum_{i,j}\Gamma(X_i,X_j)=:C_N\ge0$;
2. the centred mean $Z_N=N^{-1}\sum_i(X_i-\langle X_i\rangle)$ has $\langle Z_N^*Z_N\rangle=C_N/N^2$, which tends to zero exactly when $C_N=o(N^2)$;
3. if $\Gamma(X_i,X_j)=\sigma^2\delta_{ij}$, the mean has variance $\sigma^2/N$;
4. if all $X_i$ are equal to one observable $X$, the mean has variance $\Gamma(X,X)$ for every $N$.

*Proof.* (1) $\Gamma$ is additive in each argument. (2) $Z_N$ is $N^{-1}$ times a centred sum. (3), (4) Insert into (1). ∎ *(Formal: `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `centred_mean_tendsto_iff`, `cov_mean_identical`, `centred_mean_sq`, `cov_self_im`, `centred_mean_sq_re`.)*

**Where independence enters.** Statement 3 uses that the $X_i$ are uncorrelated, which independence implies, and that their variances are equal, which is a separate condition. Statement 4 shows what happens without it: perfectly correlated copies of a reading with positive variance do not concentrate, whatever their number. The criterion (2) is the exact condition and, for bounded variances, it is weaker than independence. The law $\sigma/\sqrt N$ is therefore a statement about correlations, not about aggregation as such.

## Equilibrium

**II.08.C01 (Conditional theorem, the Gibbs weights; under S2, S3; formal).** Let $p_i=e^{-\beta E_i}/Z(\beta)$ and let $q$ be any weights with $q_i\ge0$ (with $0\ln0=0$), $\sum_iq_i=1$ and $\sum_iq_iE_i=\sum_ip_iE_i$. Then $S(q)\le S(p)$, with equality only for $q=p$. If the levels are not all equal, then for every $U$ strictly between the least and the greatest level there is exactly one real $\beta$ with $\sum_ip_i(\beta)E_i=U$.

*Proof.* For weights $q_i\ge0$ and $p_i>0$, $\sum_iq_i\ln(q_i/p_i)\ge0$ with equality only for $q=p$ (terms with $q_i=0$ contribute zero; since $\sum_ip_i=1$ the bound still holds): this is $\ln x\le x-1$ applied to $x=p_i/q_i$ (Gibbs' inequality). Since $\ln p_i=-\beta E_i-\ln Z$,
$$S(q)\le-\sum_iq_i\ln p_i=\beta\sum_iq_iE_i+\ln Z=\beta\sum_ip_iE_i+\ln Z=S(p).$$
For the last statement, $U(\beta)$ is continuous and strictly decreasing (II.08.T01 below: its derivative is minus a variance, which is positive when the levels are not all equal), and tends to the greatest level as $\beta\to-\infty$ and to the least as $\beta\to+\infty$. ∎ *(Formal: among weights with zeros, the maximum, `reservoir_gibbs_inequality`, and its uniqueness, `gibbs_maximizer_unique_with_zeros`; for strictly positive weights `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`; the existence and uniqueness of $\beta$, `exists_beta_of_mean_energy`, `beta_of_mean_energy`, `existsUnique_beta_of_mean_energy`.)*

The result has three ingredients: normalization, the fixed mean energy, and the concavity of the entropy, which is expressed by Gibbs' inequality. With finitely many levels $\beta$ may have either sign; $\beta>0$ is the case in which the lower levels carry more weight.

**II.08.X01 (Example: aggregation alone does not select weights; formal).** Every list of weights is a state, and the statements of Appendix A.8 (Means and fluctuations) hold for all of them. With normalization as the only condition, S2 and S3 give equal weights $p_i=1/n$; with a fixed mean of another observable $F$ in place of the energy, strictly between its least and greatest value, they give weights proportional to $e^{-\lambda F_i}$. The weights therefore come from the selection principle and from the quantities held fixed, not from the formation of means. *(Elementary; II.08.C01 with $E$ replaced. Formal for strictly positive weights: `uniform_maximizes_entropy`, `uniform_entropy`; for $F$, `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`; among weights with zeros the maximum, `reservoir_gibbs_inequality`, `entropy_max_uniform`, and its uniqueness, `gibbs_maximizer_unique_with_zeros`; the existence of $\lambda$, `existsUnique_beta_of_mean_energy`; that every list of weights is a state to which II.08.T03 applies, `weights_are_state`.)*

**II.08.T01 (Theorem, the partition function, the mean energy and its variance; formal).** For finitely many levels and real $\beta$:

$$Z'(\beta)=-\sum_iE_ie^{-\beta E_i},\qquad U=-\frac{d}{d\beta}\ln Z,\qquad\frac{dU}{d\beta}=-\big(\langle E^2\rangle-\langle E\rangle^2\big)=-\frac{d^2}{d\beta^2}\ln Z .$$

*Proof.* Differentiate the finite sum term by term. With $A=\sum_iE_ie^{-\beta E_i}$ and $B=\sum_iE_i^2e^{-\beta E_i}$: $Z'=-A$, $A'=-B$, and $(A/Z)'=-B/Z+A^2/Z^2$. ∎ *(Formal: `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy`, `moment_deriv`, `finite_levels_assembled`, `log_partition_second_derivative`.)*

In terms of temperature, $dU/dT=\mathrm{Var}(E)/T^2\ge0$: the heat capacity at fixed levels is a variance. This is the statistical generation of I.13.T03 for the generating function $Z$: $(\ln Z)''=-dU/d\beta$, and the second principle $\mathcal L(X)+\mathcal R(X^2)=K$ holds with $X=Z'/Z$ and $K=Z''/Z$.

## Relaxation by exchange

**II.08.C02 (Conditional theorem; under S4; formal).** Let the weights change by jumps, $\dot p_i=\sum_j(W_{ij}p_j-W_{ji}p_i)$, with rates $W_{ij}>0$ for all $i$ and $j$ (the terms with $j=i$ cancel in the equation, and the proof keeps them in its sums), constant in time, in detailed balance at $\beta$: $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$. Let $\dot Q=\sum_i\dot p_iE_i$ be the heat absorbed per unit time. Then:

1. the Gibbs weights at $\beta$ are stationary;
2. for positive weights (with all rates positive, weights that are non-negative with total one at the start are positive for $t>0$), $\dot S-\beta\dot Q=\tfrac12\sum_{i,j}(W_{ij}p_j-W_{ji}p_i)\ln\dfrac{W_{ij}p_j}{W_{ji}p_i}\ \ge0$, with equality exactly at the Gibbs weights;
3. every solution converges to the Gibbs weights. For two levels with rates $a$ up and $b$ down, and $p$ the weight of the upper level, $p(t)=\pi+(p_0-\pi)e^{-(a+b)t}$ with $\pi=a/(a+b)$.

*Proof.* (1) Each bracket vanishes. (2) *Positive weights.* With $m_i=\min(p_i,0)$ the rate equation gives $\frac{d}{dt}\sum_im_i^2\le c\sum_im_i^2$ with a constant $c$, since $m_ip_i=m_i^2$ and $m_ip_j\le m_im_j$; so weights that are non-negative at the start stay non-negative. Then, with $\lambda_i=\sum_jW_{ji}$, $\frac{d}{dt}\big(p_ie^{\lambda_it}\big)=e^{\lambda_it}\sum_jW_{ij}p_j>0$, because the total stays one, and $p_i(t)>0$ for $t>0$. *The inequality.* $\dot S=-\sum_i\dot p_i\ln p_i$ and, by detailed balance, $\beta(E_i-E_j)=\ln(W_{ji}/W_{ij})$; antisymmetrize the double sum. Each term is of the form $(x-y)\ln(x/y)\ge0$, and vanishes only for $x=y$; with all rates positive, equality $x=y$ on every pair gives the Gibbs form. (3) The quantity $\sum_ip_i\ln(p_i/\pi_i)$, with $\pi_i$ the Gibbs weights, decreases strictly away from $\pi$ and is bounded below. With $a_i=\min_jW_{ij}>0$ one has $\dot p_i\ge a_i-\lambda_ip_i$, so $p_i(t)\ge a_i(1-e^{-\lambda_it})/\lambda_i$, and every limit point of a solution has positive weights. By continuity the quantity is constant along the solution that starts at a limit point, so its rate of decrease is zero there, which by (2) holds only at $\pi$; since the weights stay in a compact set, the solution converges to $\pi$. The two-level formula solves $\dot p=a(1-p)-bp$. ∎ *(Formal: `entropy_production_nonneg`, `two_level_relaxation`, `two_level_relaxation_tendsto`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`, `split`, `antisymmetric_sum_half`; (1), `gibbs_weights_stationary`; the displayed form of the sum in (2), `entropy_production_displayed_form`; the logarithmic form $\ln W_{ij}-\ln W_{ji}=\beta(E_j-E_i)$ of the balance, in which the declarations for (2) take it, `detailed_balance_log_form`; that every two-level solution is the one stated, `two_level_solution_unique_from_start` for $t\ge0$ and `two_level_solution_unique` for all times; that each current vanishes at the Gibbs weights, `currents_vanish_at_equilibrium`; the inequality of (2) with equality exactly at the Gibbs weights, from the balance as displayed, `population_entropy_production`; that the weights stay non-negative, `weights_stay_nonneg`, and are positive for $t>0$, with the bound $p_i(t)\ge p_i(0)e^{-\lambda_it}$, `weights_positive_after_start`, for one function `positivity_kept'`; the convergence of (3) for any finite number of levels, `solutions_converge_to_gibbs`, whose proof uses $\sum_i(p_i-\pi_i)^2/\pi_i$ in place of the relative entropy.)*

*Remark (formal: `relative_entropy_rate`).* With $\pi$ the Gibbs weights and all $p_i>0$, $\dot S-\beta\dot Q=-\frac{d}{dt}\sum_ip_i\ln(p_i/\pi_i)$: the entropy production is the rate of decrease of the relative entropy with respect to the Gibbs weights (from $\sum_i\dot p_i=0$ and $\ln\pi_i=-\beta E_i-\ln Z$).

All rates are taken to be positive, so every level is joined to every other; if the rates leave a level isolated, there are further cases of equality. That $-\beta\dot Q$ is the rate of change of the entropy of the reservoir is assumed. Detailed balance itself can be obtained, for a joint step of system and reservoir that is symmetric and conserves the total energy, with the reservoir in its Gibbs weights and uncorrelated with the system before the step (II.10.C02 (1)). Independence enters here through the absence of correlation before the step.

## Transport in finite models

**II.08.C03 (Conditional theorem, a contact between two reservoirs; formal).** *(Proof: Appendix M.8.)* *Conditions.* Both temperatures are positive and finite, and the gap and the couplings are positive; in general the sign of the current is that of $\beta_2-\beta_1$. A system of two levels with gap $\Delta$ in contact with reservoirs at $\beta_1$, $\beta_2$, with downward rates $b_1$, $b_2$ and upward rates $a_r=b_re^{-\beta_r\Delta}$, has a stationary state with

$$\dot Q_1=-\dot Q_2=\frac{\Delta\,b_1b_2\,(e^{-\beta_1\Delta}-e^{-\beta_2\Delta})}{a_1+a_2+b_1+b_2}.$$

The current runs from the hotter reservoir to the colder and vanishes exactly when $\beta_1=\beta_2$. At equal temperatures the conductance, the derivative of $\dot Q_1$ in $T_1$ at given $b_1$, $b_2$, is $G=\Delta^2b_1b_2\,e^{-\beta\Delta}\beta^2/(a_1+a_2+b_1+b_2)>0$. *(Formal: `two_level_heat_current`, `two_level_contact`, `two_level_heat_currents_opposite`; the conductance, `two_level_conductance`.)*

**II.08.C04 (Conditional theorem, diffusion along a chain; formal in part).** *(Proof: Appendix M.8.)* *Conditions.* Statement (3), on spreading, refers to the infinite lattice; statements (1) and (2) refer to a finite uniform chain between two reservoirs. Independent carriers hop between neighbouring sites of equal energy at the rate $k>0$; the mean occupations obey $\dot n_x=k\sum_{y\sim x}(n_y-n_x)$. Between two reservoir layers with occupations $n_L$, $n_R$ and $N$ layers between:

1. the profile $n_j=n_L+(n_R-n_L)\,j/(N+1)$ is stationary, it is the only stationary profile, and every initial profile relaxes to it;
2. the stationary current per site of a layer is $J=k\,(n_L-n_R)/(N+1)$: it is proportional to the difference and inversely proportional to the length. With spacing $s$ this is $-D$ times the gradient of the density $n/s$ along the chain, $D=ks^2$;
3. without reservoirs, on the simple cubic lattice of spacing $s$ in three dimensions, the mean square displacement of one carrier that starts at a site is $6Dt$.

*(Formal: `linear_profile_stationary`, `stationary_unique_ends`, `stationary_unique_graph`, `deviation_decays`, `chain_bound`; for (3), along one direction, the sum of $x^2$ times the rates of the weights, `mean_square_place_rate`. The lower bound of the Dirichlet form, `chain_dirichlet_bound`, and the decay of every deviation on the chain, `chain_deviation_decays`; in (3) the derivative of a mean as the sum of the reading times the rates, when these terms have a summable bound on an interval of times, `mean_derivative_is_sum_of_rates`, with it the derivative $2ks^2$ along one direction, `mean_square_place_derivative`, and the sum $6ks^2$ in three dimensions, `mean_square_place_rate_three_directions`. By hand, in (3): that the weights of a carrier that starts at one site have such a bound (Appendix M.8), and the insertion of the sum in three dimensions into the derivative.)*

The equation of the means is exact for independent carriers. For sites of equal energy, equal rates in the two directions express detailed balance; the absence of a current at equal occupations is assumed with them.

**II.08.C05 (Conditional theorem, the response to a force; formal in part).** *(Proof: Appendix M.8.)* For independent carriers on the sites $sj$, $j\in\mathbb Z$, of a line without ends, with energies $-Fsj$ and rates, the same at every site, in detailed balance at $\beta$, $k_r(F)=k_l(F)\,e^{\beta Fs}$, with $k_l$ continuous at $F=0$ and $k_l(0)=k$: the current at uniform occupation $n$ is $(k_r-k_l)\,n$, and to first order in the force the mean place of a carrier that starts at one site changes at the rate $\beta D\,F$. The mobility is $\beta D$, for every such choice of the two rates. *(Formal: `mobility_general_split`, `mobility_eq_beta_D`; the sum over the sites of the place times the rates of the weights, `mean_place_rate_summable`. The derivative of the mean place, when the terms of that sum have a summable bound on an interval of times, `mean_place_derivative`; the current at uniform occupation as the net number of hops across a link, `link_current_uniform_occupation`. By hand: that the weights of a carrier that starts at one site have such a bound, Appendix M.8.)*

Beyond the first order the drift depends on how the ratio is divided between the two rates. With at most one carrier at a site, and occupations that are independent from site to site with density $n$, the mobility per carrier becomes $\beta D(1-n)$ (this is stated without proof); independence enters here.

## An equation with collisions

**II.08.I01 (Input, independence of colliding carriers).** The mean number of pairs of carriers with labels $a$, $b$ is the product $f_af_b$ of the mean occupations. This is the only place in the equation below where independence is assumed. It is not derived.

**II.08.C06 (Conditional theorem; under II.08.I01; formal).** Carriers carry a label $a$ from a finite set with momentum $\mathbf p_a$ and energy $e_a$. Collisions take $(a,b)$ to $(c,d)$ at rates $w(ab\to cd)=w(cd\to ab)=w(ba\to dc)\ge0$ that vanish unless momentum and energy are conserved. For $f_a>0$ let

$$\dot f_a=C_a[f]=\sum_{b,c,d}w(ab\to cd)\,(f_cf_d-f_af_b).$$

1. For every function $\varphi$ of the label, $\sum_a\varphi_aC_a=\tfrac14\sum_{abcd}w\,(f_cf_d-f_af_b)(\varphi_a+\varphi_b-\varphi_c-\varphi_d)$. Hence the totals of the number, of each component of momentum and of the energy are constant.
2. $\frac{d}{dt}\sum_af_a\ln f_a\le0$, with equality exactly when $f_cf_d=f_af_b$ on every collision that occurs.
3. If the only functions conserved in every collision are the linear combinations of the constant one, the components of momentum and the energy, the occupations with zero rate in (2) are exactly $f_a=\exp(\alpha+\boldsymbol\gamma\cdot\mathbf p_a-\beta e_a)$, and two such occupations with equal totals are equal. For strictly positive occupations the rate in (2) is zero exactly when the occupation is stationary.

*Proof.* (1) Rename the summation indices by the three symmetries of $w$ and average the four forms. (2) Put $\varphi=\ln f$ in (1), noting $\sum_aC_a=0$: the rate is $-\tfrac14\sum w\,(f_cf_d-f_af_b)\ln\frac{f_cf_d}{f_af_b}\le0$, each term being of the form $(x-y)\ln(x/y)$. (3) Zero rate means that $\ln f$ is conserved in every collision and hence is such a combination. For uniqueness, if $f$, $f'$ of this form have equal totals then $\sum_a(f_a-f'_a)(\ln f_a-\ln f'_a)=0$, because $\ln f-\ln f'$ is a combination of functions whose totals agree; each term is non-negative, so $f=f'$. ∎ *(Formal: `collision_weak_form`, `collision_keeps`, `h_functional_rate`, `h_theorem`, `h_equality`, `equilibrium_unique`, `stationary_of_products_equal`; the occupations of zero rate in (3), for any finite set of conserved functions of which every conserved function is a combination, `zero_rate_iff_equilibrium_form`, and zero rate exactly for a stationary occupation, `zero_rate_iff_stationary`.)*

With the input II.08.I01 the direction of (2) follows from the symmetry of the rates alone; for rates that are not symmetric the statement is not proved. Under the condition of (3), the occupations of zero rate have the Gibbs form in the energy, which is characterized here from a dynamics and not from S3. That every solution converges to them is not proved (it is observed numerically in one model). They are mean occupations of labels of one carrier, not weights of the levels of a system. Multiplying all rates by $\lambda$ replaces the solution $f(t)$ by $f(\lambda t)$: every relaxation rate is proportional to the collision rate. Occupations that are positive at one time stay positive, and the solution exists, at all later times (by hand): while they are positive, each is at most the total number, which is constant, so $\dot f_a\ge-\Lambda f_a$ with a constant $\Lambda$ and $f_a(t)\ge f_a(0)\,e^{-\Lambda t}$. Statement (2) therefore holds along the whole solution.

**II.08.C07 (Conditional theorem, a diffusion coefficient with a prescribed reversal rate; formal in part).** *(Proof: Appendix M.8.)* A carrier with place $x$ and label $\sigma=\pm1$ has two transitions and no other: $(x,\sigma)\to(x+s\sigma,\sigma)$ at the rate $k$, and $(x,\sigma)\to(x,-\sigma)$ at the rate $\nu>0$. Half the asymptotic growth rate of its mean square displacement is

$$D=\frac{ks^2}{2}+\frac{k^2s^2}{2\nu}.$$

*(The derivation is confirmed numerically. Formal, the action of the generator on the two readings, the moments and the asymptotic rate: `reversal_generator`, `reversal_moments`, `reversal_late_rate`. The sums of the two readings times the rates of the weights on the line are the right sides of the two equations of the moments, `reversal_process_moment_rates`; such a sum is the derivative of the mean when its terms have a summable bound on an interval of times, `mean_derivative_is_sum_of_rates`. By hand: that the weights of a carrier that starts at one site have such a bound, Appendix M.8, and the insertion of the sums into the derivatives.)*

The second part is inversely proportional to the reversal rate; it expresses the persistence between reversals. The rate $\nu$ is prescribed here; it is not computed from the rates $w$ of II.08.C06.

**II.08.N01 (Numerical result, transport of momentum between layers).** In the model of II.08.C06 on a row of sites between two reservoirs with opposite mean momentum along the layers, the stationary flow of that momentum is the same across every link and runs from the layer with more of it to the layer with less. For small differences it is proportional to the difference between neighbouring inner sites, with one coefficient on every inner link and for two lengths. At the four collision rates computed, which span a factor of sixteen, the coefficient agrees within $0.02\,\%$ with the sum of a constant part and a part inversely proportional to the collision rate. *(Computed in floating point; Appendix R; the full data of the model, its collision rates and the criterion of stationarity are those of program P18.)*

This is a transport coefficient computed from collision rates in one model. No formula for it is derived.

## The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\partial_tf+\{f,H\}=0$ | no collisions, no exchange; $H$ of class $C^2$; the flow exists on the support of the density; at points for a density of class $C^1$ where the solution reaches back to the initial time, otherwise the weak sense |
| variance of a mean $=C_N/N^2$ | any state; $\sigma^2/N$ for uncorrelated terms of equal variance |
| $p_i=e^{-\beta E_i}/Z$ | finitely many levels; S2, S3; $U$ strictly between the extreme levels |
| $U=-\partial_\beta\ln Z$, $\partial_\beta U=-\mathrm{Var}(E)$ | finitely many levels; fixed levels |
| $\dot S-\beta\dot Q\ge0$ | jumps with positive rates in detailed balance |
| $J=k(n_L-n_R)/(N+1)$ | independent carriers; sites of equal energy; a finite uniform chain |
| mobility $\beta D$ | independent carriers; a line without ends; site energies $-Fsj$; rates in detailed balance; first order in $F$ |
| $\frac{d}{dt}\sum f\ln f\le0$ | II.08.I01; symmetric rates |

**Infinitely many levels.** The sums of Appendix A.8 (Equilibrium) then require convergence, and $Z(\beta)$ may exist only for some $\beta$ (I.13.T04). The statements here are restricted to finitely many levels.

**Units.** Entropy is measured in units of Boltzmann's constant, and $\beta$ in units of inverse energy.

## Conditions and open points of chapter 8

**Conditional.** The Gibbs weights depend on the entropy functional and the principle of its maximum (II.08.C01); relaxation and non-negative entropy production on detailed balance (II.08.C02); the contact, diffusion and mobility on their models (II.08.C03 to II.08.C05); the equation with collisions on independence of the colliding carriers (II.08.C06); and one diffusion coefficient on a prescribed reversal rate (II.08.C07).

**Where independence or equal weights enter.**
- Equal weights: in the reference measure of the entropy functional S2.
- Zero covariance of the terms and equal variances (independence gives the first): in the variance $\sigma^2/N$ (II.08.T03 (3)).
- Independence: in the absence of correlation between system and reservoir before a joint step (after II.08.C02); in the mean equations for hopping carriers, without and with a force (II.08.C04, II.08.C05); in the product $f_af_b$ (II.08.I01).

**Not shown.**
- A derivation of, or a formula for, transport coefficients in terms of the collision rates: the one coefficient computed is numerical (II.08.N01).
- Conduction of energy by collisions; carriers that move freely between collisions.
- The response of carriers that interact, or whose own source data enter the field equations.
- A derivation of the models of Appendix A.8 (Relaxation by exchange) and Appendix A.8 (An equation with collisions) from the two principles.
- Why the largest entropy selects the equilibrium: S3 is an input.
