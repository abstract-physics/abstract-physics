# Equilibrium thermodynamics

**Results used.** The chapter uses the Gibbs weights and the relations of the partition function (II.08.C01, II.08.T01). The statements on the Gibbs family restate I.13.T05 and I.13.T06; the criterion of I.16.T01 is used in II.09.X01.

**Premises of this chapter.**

- *(Q1) A differentiable finite Gibbs family.* Finitely many levels $E_i(y)$ depending differentiably on external parameters $y$, with the weights $p_i=e^{-\beta E_i}/Z$ of II.08.C01 at each $(\beta,y)$, $\beta>0$.
- *(Q2) Macroscopic variables.* $U=\sum_ip_iE_i$, $S=-\sum_ip_i\ln p_i$, $T=1/\beta$, and the parameters $y$. Entropy is in units of Boltzmann's constant.

The selection of the Gibbs weights is the input S3 of chapter 8; this chapter adds none.

**Known results.** The identities of this chapter are those of equilibrium thermodynamics derived from the canonical weights Gibbs (1902); a standard account is Callen (1985).

**II.09.D01 (Definition).** Along a differentiable path of states and levels, the *work done on the system* and the *heat absorbed* are

$$\delta W_{\rm on}=\sum_ip_i\,dE_i,\qquad\delta Q=\sum_iE_i\,dp_i .$$

The first is the change of the energy due to the change of the levels at fixed weights; the second is that due to the change of the weights at fixed levels. The *temperature* of a Gibbs state is $T=1/\beta$.

These are definitions. That a change of the levels is brought about by an external agent, and a change of the weights by exchange with a reservoir, is an assignment; the models of chapter 10 realize it.

**II.09.T01 (Theorem, the differential of the energy at equilibrium; formal).** *Conditions.* The temperature is defined on the Gibbs family; off it the equality $\delta Q=T\,dS$ is not asserted.

1. For any differentiable weights and levels, $dU=\delta W_{\rm on}+\delta Q$.
2. Along a Gibbs family, $\delta Q=T\,dS$. Hence
$$dU=\delta W_{\rm on}+T\,dS .$$

*Proof.* (1) The product rule on the finite sum $\sum_ip_iE_i$. (2) $dS=-\sum_i(\ln p_i+1)\,dp_i$. Since $\sum_idp_i=0$ and $\ln p_i=-\beta E_i-\ln Z$, this is $\beta\sum_iE_i\,dp_i$. ∎ *(Formal: `energy_differential_split`, `heat_term_is_T_dS`, `gibbs_entropy_rate`, `gibbs_energy_rate`, `rates_sum_zero`.)*

**Signs.** $\delta W_{\rm on}$ is positive when the agent raises the levels of occupied states; the work done *by* the system is its negative. $\delta Q$ is positive when weight moves to higher levels. Statement 1 holds for every path. Equilibrium enters in statement 2, which identifies the heat of a change through equilibrium states (reversible heat) with $T\,dS$. Off the Gibbs family the equality is not asserted (a temperature needs a reservoir there); chapter 10 gives the inequality.

**II.09.T02 (Theorem, the free energy and its derivatives; formal).** With $F=U-TS$:

$$F=-T\ln Z,\qquad dF=-S\,dT+\delta W_{\rm on},\qquad S=-\frac{\partial F}{\partial T},\qquad\frac{\partial F}{\partial y}=\Big\langle\frac{\partial E}{\partial y}\Big\rangle .$$

The generalized force conjugate to $y$ is $f=-\partial F/\partial y$.

*Proof.* $S=\beta U+\ln Z$ from $\ln p_i=-\beta E_i-\ln Z$, so $U-TS=-T\ln Z$. Then $dF=dU-T\,dS-S\,dT$ with II.09.T01. At fixed $T$, $\delta W_{\rm on}=\sum_ip_i\,\partial_yE_i\,dy$. ∎ *(Formal: `gibbs_free_energy`, `gibbs_entropy_eq`, `free_energy_temperature_derivative`, `log_partition_rate`; the total differential along a path on which temperature and levels change together, `free_energy_total_differential`.)*

**II.09.T03 (Theorem, the heat capacity and the response of the entropy; formal).** At fixed $y$:

$$\frac{\partial U}{\partial T}=\frac{\mathrm{Var}(E)}{T^2}\ \ge0,\qquad\frac{\partial S}{\partial\beta}=-\beta\,\mathrm{Var}(E),\qquad T\frac{\partial S}{\partial T}=\frac{\partial U}{\partial T}.$$

The entropic part of the force, $f_S=T\,\partial_yS$, satisfies $\partial_\beta(\beta f_S)=-\beta\,\partial_y\mathrm{Var}(E)$.

*Proof.* $\partial_\beta U=-\mathrm{Var}(E)$ is II.08.T01 and $\partial_T=-\beta^2\partial_\beta$. $S=\ln Z+\beta U$ gives $\partial_\beta S=-U+U+\beta\,\partial_\beta U$. For the last, $\beta f_S=\partial_y\ln Z+\beta\,\partial_yU$; differentiate in $\beta$, with $\partial_\beta\partial_y\ln Z=-\partial_yU$. ∎ *(Formal: `gibbs_energy_rate`, `gibbs_entropy_rate`, `gibbs_entropy_response`, `gibbs_entropic_force`, `finite_levels_assembled`, `variance_pos`, `temperature_derivative`; the second derivative of $\ln Z$, `log_partition_second_derivative`; the three displayed relations for finitely many levels, `heat_capacity_is_variance`, `gibbs_entropy_parameter_derivative`, `entropy_temperature_derivative`. The relation for $f_S$, for finitely many levels differentiable in $y$, with the interchange of $\partial_\beta$ and $\partial_y$, `entropic_force_of_levels`; for commuting derivations, `gibbs_entropic_force`.)*

The heat capacity is a variance and is not negative; the entropy of a Gibbs state increases with the temperature, strictly when the levels are not all equal.

**II.09.T04 (Theorem, temperature as a function of the energy; formal).** *(Proof: by II.08.T01: the mean energy decreases strictly in $\beta$.)* At fixed levels, not all equal, $U$ is a strictly decreasing function of $\beta$. The mean energy therefore fixes $\beta$, and with it the Gibbs state. *(Formal: `mean_energy_strictAnti`, `beta_of_mean_energy`.)*

For a Gibbs family with levels not all equal, the temperature is thus not an additional variable: it is a reading of the state, determined by the energy and the parameters.

**II.09.X01 (Example: off the Gibbs family the thermal readings do not close; formal).** On four levels $0,1,2,3$ the weights $(3,1,2,4)/10$ and $(1,3,4,2)/10$ are different and have the same mean energy and the same entropy. Under the driven step that exchanges the weights of the first two levels, no map of pairs gives the pair (mean energy, entropy) after the step from the pair before it, over all positive weights. On the Gibbs family of given levels, not all equal, the mean energy alone is one-to-one, and every map of the parameter $\beta$ to itself induces a map of the mean energy to itself. *(Formal: `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `gibbs_reading_induces_evolution`, `beta_of_mean_energy`.)*

This is the criterion of I.16.T01 applied to the passage from a state to its macroscopic variables: thermodynamic variables, which are not constant, close under every step only on a family for which they are complete; under a particular step, such as the identity, they can also close outside such a family.

## The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $dU=\delta W_{\rm on}+\delta Q$ | any differentiable weights and levels; finitely many levels |
| $\delta Q=T\,dS$ | along a Gibbs family |
| $F=-T\ln Z$; $S=-\partial_TF$; $f=-\partial_yF$ | a Gibbs family; $T>0$ |
| $\partial_TU=\mathrm{Var}(E)/T^2$ | fixed levels |

**Units.** With Boltzmann's constant restored, $S$ is multiplied by $k_B$ and $\beta=1/k_BT$.

**What is not a law here.** The relation $dU=\delta W_{\rm on}+T\,dS$ is an identity of a family of states. It does not say that a process passes through such states, nor how fast.

## Conditions and open points of chapter 9

**Conditional.** The decomposition of $dU$ into work and heat (II.09.T01 (1)) holds for any differentiable weights and levels. The other results are conditional on Q1: a finite system in Gibbs states.

**Representability alone.** This is the status of the names "work" and "heat" for the two terms (II.09.D01).

**Not shown.** Infinitely many levels, and phases, are not treated.
