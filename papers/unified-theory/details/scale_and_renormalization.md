# Scale and renormalization

**Results used.** The chapter uses aggregation and its order (I.03, I.17), the criterion for a reduced evolution (IV.02.T02) and for a scale action (I.16.T03), the two-mode model with its coupling (III.07.T02, III.10.T01) and the Gibbs weights (II.08.C01).

**Terms.** A *change of scale* from a finer to a coarser description is a map of the finer weights, or of the finer functional, to the coarser. An *effective parameter* is a parameter of the coarser description of the same form as one of the finer. A *flow* is a family of changes depending differentiably on the logarithm of the ratio of scales.

**Known results.** The Gaussian aggregation of IV.07.C01 and IV.07.C02 is the semigroup of Ornstein and Uhlenbeck with the equation of its covariance (Uhlenbeck and Ornstein (1930)), and the composition of IV.07.T01 is that of Chapman and Kolmogorov. The change of a coupling by summing over part of the variables is the block construction of Kadanoff (1966) and Wilson (1971); the chain of IV.07.C03, with $\tanh K'=\tanh^2K$, is the standard exactly soluble example, see Nelson and Fisher (1975). The flow of IV.07.C04 has the form of the one-loop flow of a gauge coupling, see Gross and Wilczek (1973) and Politzer (1973).

## Scale change as aggregation; composition

**IV.07.T01 (Theorem, two successive changes equal the direct change; formal).**

1. *Sums.* For maps $\pi_2:\Omega\to X$ and $\pi_3:X\to Z$ of finite sets: summing a function over the cells of $\pi_2$ and then over those of $\pi_3$ is summing over the cells of $\pi_3\circ\pi_2$.
2. *Functionals.* For kernels with positive entries between finite non-empty sets, with the change of a functional $S$ defined by $\mathscr R_T(S)=-\ln T(e^{-S})$: $\mathscr R_{T_{32}}\big(\mathscr R_{T_{21}}S\big)=\mathscr R_{T_{32}T_{21}}S$.
3. *Readings.* A reading that depends only on the coarsest description has the same weighted mean at every finer level, the weight of a cell being the sum of the weights in it. A product of two transported readings is in general not the transport of the product.

*Proof.* (1) Regroup the finite sum. (2) $e^{-\mathscr R_{T_{21}}S}=T_{21}e^{-S}$; apply $T_{32}$. (3) Apply the defining property of a conditional mean twice; for the last sentence, note that the conditional mean of a product is in general not the product of the conditional means. ∎ *(Formal: `tower_property`, `finite_rg_composition`, `coarse_reading_mean`, `transported_product_differs`, and with positive weights `transported_product_differs_positive`.)*

Hence a change of scale given as an aggregation composes by construction. It remains to be examined whether the *parameters* of a model of fixed form are carried to parameters of the same form, and whether these changes of parameters compose.

## Effective parameters that close

**IV.07.C01 (Conditional theorem, one parameter of a Gaussian weight; formal).** *(Proof: Appendix M.5.)* For the weight $e^{-kx^2/2}$ under the Gaussian aggregation with drift $c$ and diffusion $D\ge0$, the parameter $y=1/k$ obeys $y'=2cy+2D$, solved by

$$\Phi_s(y)=e^{2cs}y+\tfrac Dc\big(e^{2cs}-1\big)\quad(c\ne0),\qquad\Phi_s(y)=y+2Ds\quad(c=0).$$

Then $\Phi_u\circ\Phi_s=\Phi_{s+u}$. *Model:* a Gaussian weight under that aggregation. *Domain of scales:* $y>0$ and forward intervals $s,u\ge0$, a semigroup; on it $\Phi_s(y)>0$. For $D>0$ a backward interval is not an aggregation and can leave the domain: $c=D=1$, $s=-\tfrac12\ln2$, $y=\tfrac14$ gives a negative value. The rate exists at every scale of the domain, so in this case there is a flow. *(Formal: `parameter_step_composes`, `parameter_step_zero_drift`, `k_step_composes`, `k_step_is_inverse_form`, `parameter_step_pos`, `k_step_composes_on_domain`, `parameter_step_leaves_domain`; the solution of the rate equation, `parameter_step_solves`, `parameter_step_zero_drift_solves`; that the aggregation gives this change, `gaussian_aggregation`, with, for $c\ne0$, `gaussian_aggregation_parameter` and, for $c=0$, `gaussian_aggregation_zero_drift`.)*

**IV.07.C02 (Conditional theorem, several parameters without commutation; formal in part).** *(Proof: Appendix M.5.)* For a constant drift matrix, a symmetric positive semidefinite diffusion and a symmetric positive definite initial matrix, the change of $Y=K^{-1}$ over a forward interval is $Y\mapsto N(Y+Q)N^{\mathsf T}$ with $M$ the transport, $N=M^{-1}$ and $Q$ the accumulated noise; two successive changes are one change of this form with transport $M_sM_u$ and noise $Q_s+M_sQ_uM_s^{\mathsf T}$. No commutation of drift and diffusion is used. *(Formal, the composition of two changes of the stated form: `matrix_parameter_composes`, `transport_inverse_composes`. By hand: that the change of the model over a forward interval has this form, Appendix M.5.)*

**IV.07.C03 (Conditional theorem, a chain, changed by integer factors; formal).** *(Proof: Appendix M.5.)* For a chain of variables $\pm1$ with weight $e^{Kss'}$ for neighbours, $K$ real ($K>0$ for the continuation below): summing over the middle one of three gives a weight of the same form with $\tanh K'=\tanh^2K$; keeping every $b$-th variable gives $\tanh K_b=\tanh^bK$. So a change by $a$ followed by a change by $b$ is the direct change by $ab$.

The figure below shows the change of the coupling.

<!-- figure: decimation -->

*Where a flow exists.* Changes by integer factors alone define no derivative in the scale. Here, with $t=\tanh K$, a continuation exists: $t_l=t^{\,e^l}$, $0<t<1$, with $dt_l/dl=t_l\ln t_l$; if a continuation to every positive factor is required to exist, to compose and to be continuous, it is this one (the change by $1/n$ must invert the change by $n$, so the change by $p/q$ is $t\mapsto t^{p/q}$, and continuity gives the rest). The existence of changes by other than integer factors is an additional input. For $K<0$ there is no real continuation. *(Formal: `decimation_sum`, `decimation_parameter`, `decimation_tanh`, `chain_power`, `chain_power_parameter`, `decimation_composes`, `decimation_flow`, `chain_two_bonds`, `chain_parameter`; the uniqueness of the continuation, `chain_continuation_unique`. The value of $b$ bonds with the variables between the ends summed one after the other, `chainBondSum`, `chain_bond_sum`; the case $K<0$, `chain_no_continuation_negative`. The sum over all configurations of these variables, `chain_configuration_sum`. That the powers $t\mapsto t^{\,b}$, for every real factor $b=e^l>0$, map $(0,1)$ into itself, extend the integer factors, compose and are continuous in $b$, `chain_continuation_exists`; existence and uniqueness together, `chain_continuation_exists_unique`.)*

*Proof of the first step.* $\sum_{s_2=\pm1}e^{K(s_1s_2+s_2s_3)}=2\cosh\big(K(s_1+s_3)\big)$, which is $2\cosh2K$ for equal and $2$ for opposite neighbours: of the form $A\,e^{K's_1s_3}$ with $e^{2K'}=\cosh2K$. ∎

**IV.07.C04 (Conditional theorem, a truncated flow of a coupling; formal).** For the change $\mathcal T_r(g)=g/\sqrt{1+c\,g^2\ln r}$ of a coupling $g\ne0$ over a ratio $r>0$ of scales, on the domain $1+c\,g^2\ln r>0$ (the value $g=0$ is preserved; for two successive changes, both $1+c\,g^2\ln r_1>0$ and $1+c\,g^2\ln(r_1r_2)>0$): $1/\mathcal T_r(g)^2=1/g^2+c\ln r$, so the change over $r_1$ followed by $r_2$ is the change over $r_1r_2$. *(Formal: the first relation for every $g\ne0$, `truncated_flow_inverse_square`; the composition of the maps for every real $g$, `truncated_flow_composes`; for $g>0$ also the additivity of $c\ln r$ in $1/g^2$, `one_loop_composition`.)*

This is the solution of a rate equation truncated at its first term, $dg/d\ln r=-\tfrac c2g^3$; the statement is about that truncated equation, on the domain $1+c\,g^2\ln r>0$.

## Composition is necessary and not sufficient

**IV.07.X01 (Counterexample: a change that does not compose; a rule that composes and is not the change of scale of the model; formal).** (a) The change of first order in the interval, $k\mapsto(1-2s)k$, agrees with the exact change of IV.07.C01 at $c=1$, $D=0$ to first order and does not compose: two steps differ from the direct step by $4su\,k$. (b) For the chain, the rule $K\mapsto K/b$ composes but is not the change of the chain: for $K=1$ and the factor four it gives $0.25$ against $0.3501$. Every map $y\mapsto e^{as}(y+\kappa)-\kappa$ composes, whatever $a$ and $\kappa$. *(Formal: `truncated_step_defect`, `parameter_step_composes`; the two numbers, `chain_factor_four_values`; the agreement to first order in (a), with the bound $4s^2\lvert k\rvert$ of the difference for $\lvert2s\rvert\le1$, `truncated_step_first_order`.)*

Thus a change can fail the test of composition, and a rule that is not the change of scale of the model can pass it. The coefficients are fixed by the rate equation or by the aggregation itself. A shared law of composition, or a shared notation, does not show that two changes of scale are the same.

## An effective parameter that does not close

**IV.07.T02 (Theorem, the average over unobserved couplings composes; its coupling does not close; formal).** In the two-mode model the coupling enters the connected correlation through a phase $e^{-ig\theta}$.

1. The average over the couplings $g_0\pm d$ is $\cos(d\theta)$ times the phase of $g_0$.
2. Averaging over an independent spread $d_2$ and then over $d_1$ is the direct average over the four couplings, with the factor $\cos(d_1\theta)\cos(d_2\theta)$.
3. Where that factor has modulus below one, no single real coupling gives the averaged phase at that $\theta$.

*Proof.* The first statement is $\tfrac12(e^{-i(g_0+d)\theta}+e^{-i(g_0-d)\theta})=\cos(d\theta)e^{-ig_0\theta}$. Its repeated use gives the second. The third holds because a phase has modulus one. ∎ *(Formal: `two_stage_coupling_average`, `no_effective_coupling`, `average_over_two_couplings`; statement 3 for the factor of statement 2, `no_effective_coupling_two_spreads`; the phase in the connected correlation, `connected_value`.)*

Here the aggregation of the *readings* composes, and where the factor of the average has modulus below one there is no map of the *coupling* within the one-parameter family: the reading after aggregation is not that of the model with another coupling. A distribution of couplings, or the phase times the factor of (1), gives it; what fails is a description at the coarser scale by a model of the same form with changed parameters.

## Scale actions and aggregation

**IV.07.T03 (Theorem; restates I.16.T03; formal).** For a scale action $F(r)=\sum_kr^kP_k$ with finitely many distinct integral weights and complementary projections, over a field of characteristic zero, and a linear aggregation $A$: the kernel of $A$ is invariant under $F(r)$ for every non-zero ratio $r$ exactly when it is invariant under every projection $P_k$, and then, and only then, an induced scale action exists on the aggregated readings. The aggregation is a reduction in the strict sense when its kernel is not zero. *(Proof: Appendix M.5. Formal: `kernel_invariant_iff_projections`, `no_quotient_action`, `reduced_evolution_iff`; in any dimension `kernel_invariant_iff_projections_linear`, `laurent_module_coefficients_zero_on`, and for the induced map at each $r$, `induced_action_on_readings_iff`; that the induced maps are linear and form a scale action, `induced_scale_action`; the last sentence, `aggregation_not_injective_iff_kernel`.)*

This is the criterion of chapter 2 for the pair "act by a change of scale" and "aggregate". It decides when the two may be exchanged for a scale action of this form and a linear aggregation.

**IV.07.T04 (Theorem, an inversion inside a stated setting; formal).** *Conditions.* $\eta\ne0$. For a real matrix $M$ of size two and determinant one, a relative scale action, and $h>0$: $\det\big(h(M-1)\big)=h^2(2-\mathrm{Tr}\,M)$. For $M$ with trace $e^{\eta}+e^{-\eta}$ (eigenvalues $e^{\pm\eta}$) this is $-4h^2\sinh^2(\eta/2)$, and if $e^{2S}$ is its absolute value then $|\eta|=2\,\mathrm{arsinh}\big(e^S/2h\big)$: the parameter of the action is recovered in magnitude, not in sign, from the one arithmetic reading $S=\tfrac12\ln\lvert\det(h(M-1))\rvert$ and the given number $h$. *(Formal: `relative_action_matrix_determinant`, `relative_action_matrix_sinh`, `relative_action_inversion_abs`.)*

## The equations of chapter 7, with their domains and conditions

| Effective parameter | Model | Domain of scales | Composes | Flow |
|---|---|---|---|---|
| $y=1/k$ | a Gaussian weight under aggregation with drift and diffusion | $y>0$; forward intervals | yes | yes: $y'=2cy+2D$ |
| the matrix $K^{-1}$ | several variables, constant drift matrix | positive definite; forward intervals | yes | yes |
| $\tanh K$ | a chain with neighbour weights, $K$ real | integer factors; for $K>0$ any positive factor, with an added input | yes | with the added input: $dt_l/dl=t_l\ln t_l$ |
| $g$ | the truncated rate $-\tfrac c2g^3$ | $1+cg^2\ln r>0$ | yes | yes, by definition |
| a coupling under an average over unobserved couplings | the two-mode model | — | the readings: yes | no effective coupling exists where the factor of the average has modulus below one |

## Conditions and open points of chapter 7

**Conditional.** Effective parameters close and compose, each in its model and on its domain, for one Gaussian parameter (IV.07.C01), for several (IV.07.C02), for a chain (IV.07.C03) and for a truncated flow (IV.07.C04).

**The kind of relation.** Between descriptions at two scales the relation is a one-way reduction (an aggregation) where the aggregation is many to one, with an induced map of parameters only where the form of the model is preserved. Where the form is not preserved (IV.07.T02), the relation is an equality of aggregated readings with no reduced model of the same form.

**Not shown.**
- A renormalization map for the field models of Paper III, chapter 7: no such map is specified, and there is no pair of successive changes of resolution with a map of the coupling to test.
- A flow for those models; fixed points; exponents.
- Whether a given change by integer factors embeds in a continuous family; in general it need not.
- The relation of the weights of an abstract scale action to the parameters of these statistical models.
