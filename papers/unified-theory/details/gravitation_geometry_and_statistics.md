# Geometry and statistics of gravitation

**This chapter is partial.** The following is obtained: the two accounts of the mean force agree identically for the canonical preparation, which is a reformulation and no test; the dependence of the comparison on the preparation, with its size; the horizon route with its conditions; and one exercise of calibration that shows the linearity of a field equation and no more. The independent test — an entropy specified from conditions of exchange, compared with the geometry — is not carried out.

**Results used.** The chapter uses, from Paper II, free fall from the energy reading $N\varepsilon$ (II.03.T02), the field equation from the null source law (II.03.C01), the horizon route (II.03.C03), and the Gibbs family and the entropic part of a force (II.09.T03); and the criterion of chapter 2.

**The rule for this chapter:** an entropy obtained by integrating the force it is meant to predict establishes a reformulation only.

**Known results.** The horizon route is that of Jacobson (1995); the screen route (IV.05.X01) is that of Verlinde (2011). The observation that the force gives no independent calibration of the inputs of the screen route is stated here in the terms of this paper.

## The two accounts of the mean force

Bodies have the energy reading $N(\mathbf x)\,\varepsilon(\mathbf p)$ of Paper II. *Geometric account:* the force on a body is $-\varepsilon\,\nabla N$; over an ensemble, its mean. *Statistical account:* $\frac1\beta\nabla\ln z$, with $z=\sum_{\mathbf p}e^{-\beta N\varepsilon(\mathbf p)}$ the sum over the momentum states at a place.

**IV.05.T01 (Theorem, the two accounts agree for the canonical preparation; an identity; formal).** *Conditions.* For infinitely many momentum states the sum $z$ converges and may be differentiated term by term. Let $\beta\ne0$ be the same at every place and let the momentum states counted be the same set with the same measure at every place. For weights $e^{-\beta N\varepsilon}/z$: $\partial_N\ln z=-\beta\langle\varepsilon\rangle$, so

$$\frac1\beta\nabla\ln z=-\langle\varepsilon\rangle\,\nabla N,$$

at every place and for every $N$.

*Proof.* Differentiate the sum. ∎ *(Formal: `log_partition_rate`, `counting_force`; for infinitely many momentum states, under the condition named, the rate in $N$, `counted_force_any_states`, and the gradient in the place, `counted_force_gradient`.)*

The identity expresses one quantity in two ways. The energy $N\varepsilon$, whose gradient gives the force, is put into the weights; by the rule of the chapter the identity is a reformulation, not an independent recovery. Nothing is calibrated and nothing is tested.

The space is flat in this account and only the clock rate depends on the place (G1, G2); the static configuration of IV.01.T06, in which the radial length changes too, is not the background used. The differentiation is not tied to this case: for any energy $H(\mathbf x,\mathbf p)$, with $\mathbf p$ the canonical momentum, the set of momentum states and its measure independent of the place, and the sum convergent and differentiable term by term, $\frac1\beta\nabla\ln z=-\langle\nabla_{\mathbf x}H\rangle$ (by hand). This covers a factor of lengths that depends on the place.

**IV.05.T02 (Theorem, the entropic part of the mean force; formal).** At fixed $\beta$, with the place entering through $N$ and, for infinitely many momentum states, with $\sum_{\mathbf p}(1+\varepsilon^2)e^{-b\varepsilon}$ convergent for $b$ in an interval about $\beta N$ (so that the variance of $\varepsilon$ is finite and the sums may be differentiated term by term), the force splits as $f=-\nabla\mathcal E+T\nabla S$, where $\mathcal E$ is the mean energy, with

$$T\,\nabla S=-\beta N\,\mathrm{Var}(\varepsilon)\,\nabla N,$$

and the rest of the force is minus the gradient of the mean energy. For slow bodies with energy $E_0N+Nc_*^2p^2/2E_0$ and states counted per volume: $\ln z=-\beta E_0N-\tfrac32\ln N+\text{const}$, so $-\partial_N\mathcal E=-E_0$ and $T\,\partial_NS=-3/(2\beta N)$. The total mean force is $-\langle\varepsilon\rangle\nabla N$ with $\langle\varepsilon\rangle=E_0+3/(2\beta N)$: the part $-E_0\nabla N$ is due to the rest reading, and the part $-\tfrac3{2\beta N}\nabla N$ to the mean kinetic energy, which belongs to free fall as much as the first. In the split by $T\nabla S$ this second, thermal part is what is called entropic, and it is $3/(2\beta E_0N)$ times the first.

*Proof.* Apply II.09.T03 with $y=N$: $T\partial_yS=\beta^{-1}(\partial_y\ln z+\beta\partial_y\mathcal E)$, and $\partial_N\mathcal E=\langle\varepsilon\rangle-\beta N\mathrm{Var}(\varepsilon)$. The slow-body values follow from a Gaussian integral. ∎ *(Formal: `rate_slow_body`, `entropy_part_slow_body`, `mean_energy_response`, `counting_force`; the Gaussian integral and the logarithm, `slow_body_partition`; the rate $\partial_N\mathcal E$ for finitely many levels, `mean_energy_rate_in_background`, and for any measure of the momentum states under the condition of convergence named, `mean_energy_rate_measure`, by the differentiation under the sum, `moment_integral_hasDerivAt` (from the differentiated sums, `mean_energy_rate_any_states`), with the rate of $\ln z$, `counted_force_any_states`; the mean energy of the slow bodies with the values taken from it, `slow_body_mean_energy`; the algebra of the split, `entropic_part_from_rates`; the split itself, with the gradients in the place of $\ln z$, $\mathcal E$ and $S$ from their rates in $N$, `entropic_part_gradient`, and for finitely many levels from the gradient of $N$ alone, `entropic_part_gradient_finite_levels`.)*

So in this account the isothermal entropic expression $F=T\,\partial_xS$ does not give the force of free fall for slow bodies, $\beta E_0N\gg1$: the other work term accounts for nearly all of that force. In general $T\nabla S$ equals the mean force, where $\nabla N\ne0$, exactly when $\langle\varepsilon\rangle=\beta N\,\mathrm{Var}(\varepsilon)$; the condition is $\partial_N\mathcal E=0$, and it holds for every $\varepsilon$ homogeneous of positive degree $d$ in the momentum, on the whole momentum space of $n$ dimensions with its Lebesgue measure and convergent integrals, since then $z\propto(\beta N)^{-n/d}$ and $\mathcal E=n/(d\beta)$ does not depend on $N$; $\varepsilon=c_*|\mathbf p|$ in three dimensions is one case, and the entropic part is then the whole force. *(Formal, that the entropic part equals the mean force exactly under this condition: `entropic_part_whole_force_iff`; for homogeneous $\varepsilon$, the form of $z$ and the value of $\mathcal E$, `homogeneous_energy_partition`, `homogeneous_energy_mean`.)* A general entropic force is not automatically gravitation.

**IV.05.T03 (Theorem, the comparison depends on the preparation; formal).** *(Proof: Appendix M.5.)* For infinitely many momentum states let the sums converge as in IV.05.T02, for $b$ in an interval about $\beta N_A$. A beam in which all bodies have one momentum, matched, where a momentum with $\varepsilon=\langle\varepsilon\rangle_A$ is available, to the canonical mean force in a background $N_A$ with $\nabla N_A\ne0$, has in a background $N_B$ at the same $\beta$ a force whose difference from the canonical mean force there, beam minus canonical, is $(\langle\varepsilon\rangle_B-\langle\varepsilon\rangle_A)\,\nabla N_B$, which to first order in $N_B-N_A$ is $-\beta\,\mathrm{Var}_A(\varepsilon)\,(N_B-N_A)\,\nabla N_B$. Where $\mathrm{Var}(\varepsilon)>0$ and $\nabla N\ne0$ the variances of the force differ at once: zero for the beam, $\mathrm{Var}(\varepsilon)|\nabla N|^2$ for the canonical preparation. *(Checked also by program. Formal, for any measure of the momentum states: the matched beam and the first-order difference, `beam_differs_first_order_measure`, with the differentiation under the sum, `moment_integral_hasDerivAt`; the variance of the force, `force_variance_measure`, and that it is zero for the beam, `beam_variance_zero`; that the variance as mean square deviation is the difference of the moments that stands in the first-order term, `energy_variance_two_forms`, and for the canonical preparation as a probability measure, `canonical_energy_variance`. For finitely many levels: `mean_energy_response`, `force_variance`, `finite_levels_assembled`, `beam_differs_first_order`.)*

A beam is thus distinguished from the canonical preparation not by the mean force in one background but by the response of the mean force to a change of the background and by the variance of the force; for the canonical preparation the two accounts agree in every background.

## The inputs, traced

**IV.05.P01 (Proposition, the inputs of each account).**

| Input | Geometric account | Statistical accounts |
|---|---|---|
| source | a conserved symmetric array $T_{ab}$ (II.03, G4) | the energy enclosed by a screen, or the source of the clock rate |
| what couples | the null source law (G3), with a coupling constant | the weights $e^{-\beta N\varepsilon}$; or the heat crossing a horizon |
| contact | none | a reservoir at $\beta$ with which the bodies exchange energy; or local equilibrium of a horizon |
| temperature | none | $\beta$ of the reservoir; or a temperature $a/2\pi$ on local horizons |
| entropy | none | $-\sum p\ln p$ of the momentum states; or $\eta$ times the area of a horizon; or a count of degrees of freedom of a screen |
| what is derived | the trace term and one constant (II.03.C01); geodesic motion of a pressureless source (II.03.C02) | the mean force (IV.05.T01); the null source law to leading order (II.03.C03) |



The column on the geometric account lists the inputs of the metric account (II.03.C01, II.03.C02); of the geometric side the mean force of IV.05.T01 uses the clock rate alone, under G1 and G2.

Three statistical routes appear and must be distinguished: (i) the canonical ensemble of bodies in a clock rate (Appendix A.5 (The two accounts of the mean force)); (ii) the horizon route, which leads from a relation of heat and entropy on local horizons to the null source law (II.03.C03), has five inputs and is proved to leading order; (iii) the screen route, in which a number of degrees of freedom $4\pi r^2c^3/G\hbar$, equipartition and a gradient of entropy $2\pi k_Bmc/\hbar$ are the inputs and yield $GMm/r^2$.

**IV.05.X01 (Example: an entropy fitted to a force predicts nothing independently; formal).** In the screen route the product of the three inputs is the inverse-square force: $T\,dS/dx$ with $T$ from equipartition over the screen and $dS/dx$ as given. The constant $G$ enters through the count of degrees of freedom. The comparison with the force gives no independent calibration of the inputs: multiplying the count and the gradient of the entropy by one factor leaves the force unchanged. *(By substitution; formal: `verlinde_force`, `entropy_count_common_factor`; the temperature from equipartition, `equipartition_temperature`.)*

## A test by calibration, and what it shows

The test is designed as follows. One fixes a region, a frame, two probes and a time window; predicts the relative displacement from the geometry; specifies weights, conditions of exchange and an entropy independently; calibrates on one distribution of sources; and compares on another.

**IV.05.C01 (Conditional theorem, a rule of superposition calibrated on one source; to first order in the field; formal in part).** *The geometric side* here is the first-order static scalar equation with one constant of acceleration, $-\gamma\nabla f$; the geometry and the equations of motion of Paper II are not used. *Protocol:* two slow probes on a line through the centre of a static source; a short window $t$ (to second order in $t$); momenta of mean zero with the variance of the canonical state; reading: the separation after the window. *Calibration:* around one round body the acceleration of slow probes is read at four radii and a power law is fitted; to first order, the fit returns the exponent two and one constant. *Rule:* the contribution of a part is proportional to its strength, and contributions add. *Comparison:* on a uniform ball, outside and inside, and on two unequal bodies, the rule gives the solution of the first-order field equation, and the shift of the mean separation predicted by the rule is the one found from the geometric side.

*What this shows.* The three assumptions — the kernel $k/r^2$, proportionality, additivity — are together equivalent, for bounded sources of compact support and for finitely many point sources, to the linear equation, taken on the whole space in the sense of distributions, with that kernel as the gradient of its fundamental solution; with a kernel of another power the agreement fails. The content of the agreement is the linearity of the first-order equation and nothing more. Additivity over the parts of a source is postulated; it is not a consequence of statistical independence. No entropy derived from conditions of exchange enters. *(Proof: Appendix M.5. Formal: `mean_relative_displacement`, the separation to second order, and `additive_account_agrees_linear`, in which additivity is a hypothesis; that the rule is the linear equation is by hand. The comparison by program: relative difference at most $8.8\cdot10^{-4}$ outside the ball, the error of the quadrature, and $6.8\cdot10^{-3}$ at the point tested inside it; $9.4\cdot10^{-5}$ in the flux around two bodies; $1.8\cdot10^{-3}$ in the shift of the mean separation of the probes.)*

**IV.05.X02 (Counterexample: beyond first order the rule is not defined by the calibration; formal).** In a model, taken here as a mathematical example, with exact exterior gradient $K/\sqrt{r^4-K^2}$ for a round source of strength $K$, at $r^4>K^2$: the rule with the first-order kernel gives $K/r^2$, which is too small by the relative amount $K^2/2r^4$ at large $r$; and a source taken as $n$ equal calibrated parts at one place gives a value that depends on $n$ ($0.965$, $0.741$, $0.705$, $0.694$ for $n=1,2,4,100$ at $K=1$, $r=1.2$). *(Formal: `exact_exterior`, `kernel_shortfall`, `kernel_ratio`, `kernel_shortfall_asymptotic`, `gradient_not_additive` for two parts; the four values, `equal_parts_four_values`.)*

## The equivalence of the two accounts, as far as it is shown

**IV.05.P02 (Proposition, the kind of relation).** The geometric account and the canonical statistical account of the mean force are an *equality of selected readings* under shared inputs (the energy $N\varepsilon$; the preparation). They are two realizations of one form: in the terms of the first principle, two distinct actions on a state — take the mean of $-\varepsilon\nabla N$ over the bodies; take $\frac1\beta\nabla$ of the logarithm of the weighted number of momentum states — with equal outcomes on canonical states and in general different outcomes off them (IV.05.T03). No two-way equivalence is shown, nor is an independent recovery of the field equation by a statistical route.

## The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\frac1\beta\nabla\ln z=-\langle\varepsilon\rangle\nabla N$ | canonical weights at a place; energies $N\varepsilon$ |
| $T\nabla S=-\beta N\mathrm{Var}(\varepsilon)\nabla N$ | fixed $\beta$ |
| the null source law from horizons | the five inputs; leading order |
| the rule of superposition agrees | first order in the field; kernel of exponent two |

**The three kinds of statement distinguished.** *Mathematical lemmas:* IV.05.T01 to T03, C01, X01, X02; II.03.T01, C01, C03. *Model choices:* the energy reading $N\varepsilon$; the canonical preparation; the inputs of the horizon and of the screen route; the rule of superposition. *Observational evidence:* none is used or claimed (comparisons are in Appendix O of Papers II, III and IV).

## Conditions and open points of chapter 5

**Conditional.** The calibration exercise to first order is conditional (IV.05.C01).

**Representability alone.** This label (Appendix A.9) applies to the table of inputs (IV.05.P01) and to the kind of relation (IV.05.P02). A mapping identity does not establish a physical interpretation of gravitation.

**Not shown — the open part of this chapter.**
- The test itself: an entropy specified independently from conditions of exchange, with its weights, compared with the geometry of Paper II on a source other than the one used for calibration.
- A comparison of variances in which each account predicts a fluctuation of its own.
- A recovery of the field equation of II.03.C01 by a statistical route that does not put it in; the remainder of the horizon route.
- How matter determines the clock rate, and with it the relation between the two derivations of Paper II, chapter 3, from the clock rate and from the null source law: not treated in either paper (IV.09.Q01).
