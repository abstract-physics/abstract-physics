# Thermodynamic laws as laws of processes

**Scope.** An explanation of macroscopic irreversibility requires testable conditions, such as the discarding of correlations and the repeated application of a doubly stochastic mixing step. Concavity then ensures that the Shannon entropy does not decrease. On the premise P1 and the discarding of correlations the chapter builds finite models: reservoirs in Gibbs weights, steps that conserve the energy, and the statements on contact, work and low temperature. The models are not derived from the two principles. The claim is that, under these stated conditions, each law holds in the stated form. Nothing is claimed outside these conditions.

**Results used.** The chapter uses relaxation and entropy production under detailed balance (II.08.C02); the contact between two reservoirs (II.08.C03); and the equilibrium identity (II.09.T01). II.10.C02 and II.10.C06 restate parts of I.13.C01, and II.10.C05 uses I.13.T05.

**Premises of this chapter.**

- *(P1) A step.* Weights $w_{ab}\ge0$ on pairs of levels with all row sums and all column sums equal to one; the weights after the step are $q_b=\sum_ap_aw_{ab}$. A mixture of permutations of the levels is such a step. In II.10.C02 the kernel is written with the level after the step first, as the rates of chapter 8; since both sums are required, nothing depends on the order.
- *(P2) A reservoir.* A finite system in Gibbs weights at one number $\beta>0$, uncorrelated with the system before a step.
- *(P3) A joint step* of system and reservoir: a step in the sense of P1 on the pairs of levels that is symmetric and conserves the sum of the two energies.
- *(P4) Continuous exchange.* Jumps with positive rates in detailed balance at the reservoir's $\beta$, as in II.08.C02.

**Notation.** $F=-T\ln Z$. The words heat and work are used in two settings, which are kept apart. *Along a path* (II.09.D01, II.10.T01): heat is $\sum_iE_idp_i$ and work $\sum_ip_idE_i$. *In a step* (II.10.C03 to II.10.C05, II.10.C07): $Q$ is the energy the system receives from the reservoir, $Q=-\Delta E_R$, and $W=\Delta U_S-Q$ is the rest of the change of its energy, supplied by an outside agent; with no reservoir, $Q=0$ and $W$ is the whole change of energy. The two settings agree when the weights change only by exchange at fixed levels and the levels change only at fixed weights. A step that mixes the weights without a reservoir counts as work in the second setting and has no counterpart in the first.

**Known results.** The four statements correspond to the laws of thermodynamics, for which see Callen (1985); the first and the second law in the form of energy and entropy are in Clausius (1865); the limiting entropy (II.10.T03) corresponds to the heat theorem of Nernst (1906), and unattainability (II.10.C08 to II.10.C10) to Nernst (1912). That a step with row and column sums one does not lower the entropy (II.10.T02) is the classical result on doubly stochastic matrices (Hardy, Littlewood and Pólya (1934)); that no work is obtained from a Gibbs state by a cyclic change (II.10.C04) is the property known as passivity (Pusz and Woronowicz (1978); Lenard (1978)); the inequalities for a system and an initially uncorrelated reservoir in its Gibbs state (II.10.C05, II.10.C07) and bounds on reaching the lowest level with finite resources (II.10.C08, II.10.C09) are known in the literature on the thermodynamics of finite systems (Esposito, Lindenberg and Van den Broeck (2010); Reeb and Wolf (2014)). They are derived here in the finite models of this paper, each with the condition under which it holds, and are not claimed as new.

## Thermal contact (the zeroth law)

**II.10.C01 (Conditional theorem, a system between two reservoirs; under P4; formal).** A system with levels not all equal, in contact with two reservoirs at $\beta_1$, $\beta_2$, has in a stationary state

$$\dot Q_1+\dot Q_2=0,\qquad(\beta_2-\beta_1)\,\dot Q_1\ge0,\qquad\dot Q_1=0\ \text{exactly when}\ \beta_1=\beta_2 .$$

*Proof.* In a stationary state the energy and the entropy of the system are constant, so $\dot Q_1+\dot Q_2=0$ and, by II.10.C06 below, $0=\dot S\ge\beta_1\dot Q_1+\beta_2\dot Q_2=(\beta_1-\beta_2)\dot Q_1$. Equality forces the weights to be Gibbs weights at both $\beta_1$ and $\beta_2$, hence $\beta_1=\beta_2$ when the levels are not all equal. Conversely, at $\beta_1=\beta_2$ the stationary state is the Gibbs state, unique by II.08.C02 (3) for the summed rates, and in this state the current to each reservoir vanishes term by term. ∎ *(Formal: `stationary_no_heat_iff`, `stationary_heat_direction`, `two_level_contact`, `stationary_total`; the three conclusions for every stationary state, with the balance in its logarithmic form (II.08.C02), `two_reservoirs_stationary_state`, its weights being positive, `stationary_weights_positive`; the existence of a stationary state for positive rates, here the sums of the rates of the two reservoirs, `stationary_state_exists`.)*

Heat flows from the hotter reservoir to the colder, and the flow vanishes exactly at equal parameters. The implication from equal parameters to no flow is close to what is assumed, since each reservoir leaves its own Gibbs state stationary; the converse, from no flow to equal parameters, is the content.

**II.10.C02 (Conditional theorem, detailed balance from a joint step; two finite systems; under P2, P3; formal).** *Conditions.* Statement (3) concerns the equality of the parameters; a test by absence of flow is equivalent to it only for pairs of systems that can exchange energy.

1. The kernel of the system induced by a joint step, $M_{ij}=\sum_{r,s}T_{(i,s),(j,r)}\,e^{-\beta\varepsilon_r}/Z_R$, satisfies $M_{ij}e^{-\beta E_j}=M_{ji}e^{-\beta E_i}$. Here $T$ is the symmetric matrix of the joint step on pairs of a level of the system and a level of the reservoir, the pair after the step written first, $\varepsilon_r$ are the levels of the reservoir and $Z_R=\sum_re^{-\beta\varepsilon_r}$.
2. For two finite systems joined by such a step without a reservoir, a product of Gibbs weights at $\beta_A$, $\beta_B$ is unchanged if $\beta_A=\beta_B$; if the step moves energy between them at all, the product is unchanged only in this case, and otherwise energy passes to the colder system.
3. Equality of the parameter is an equivalence relation, so this rule of contact is transitive.

*Proof of (1).* The step is symmetric and vanishes unless $E_i+\varepsilon_s=E_j+\varepsilon_r$; on its support $e^{-\beta\varepsilon_r}e^{-\beta E_j}=e^{-\beta\varepsilon_s}e^{-\beta E_i}$. Sum over $r$, $s$. ∎ *(Formal: `reduced_kernel_detailed_balance`, for (1); `contact_of_two_systems`, for (2); `equal_parameter_equivalence`, for (3). Statement 2 is proved in Appendix M.8 and also tested by exact computation.)*

Detailed balance, the premise S4 of chapter 8, is thus derived here for the kernel of one step (the positive rates of S4 in continuous time are not derived). It is a consequence of the symmetry of the joint step, of the conservation of energy by the step, and of the reservoir being in Gibbs weights and uncorrelated with the system.

**What the zeroth law rests on, in the model.** The law rests on a reservoir characterized by one number, on levels that are not all equal, and on a step that does move energy between the two systems compared. On a collection of systems any two of which admit such a step, "no net exchange" is the equality of the parameter and hence an equivalence relation with one parameter, which is the temperature.

## The general exchange of energy (the first law)

**II.10.T01 (Theorem, heat and work along a process; an identity; formal).** With levels that change in time and weights that change by exchange, $\dot U=\dot Q+\dot W$ with $\dot Q=\sum_i\dot p_iE_i$ and $\dot W=\sum_ip_i\dot E_i$; with several reservoirs $\dot Q=\sum_r\dot Q_r$. This holds for any weights and levels, with or without detailed balance. *(II.09.T01 (1). Formal: `energy_differential_split`, `heat_rate_several_reservoirs`.)*

As a law of processes this is the product rule under the definitions. A model adds the assignment: exchange with a reservoir changes the weights, and driving changes the levels.

**II.10.C03 (Conditional theorem, the balance with the reservoir; under P2, P3; formal).** In a joint step at fixed levels the change of the mean energy of the system is exactly the energy lost by the reservoir: $\Delta U_S=-\Delta E_R=Q$, and $W=0$. *(The step conserves the sum of the energies.)* *(Formal, for finitely many joint levels: `joint_step_keeps_mean_energy`, `joint_mean_energy_split`, `joint_step_balance`.)*

Here the first law has content beyond an identity: it is the conservation of energy by the joint step, which is assumed in P3. In the model of P4 the energy of the reservoir is not represented, and no balance for the whole is proved there.

**II.10.C04 (Conditional theorem, the least work; under P1; formal).** Let the weights before a step be the Gibbs weights at $\beta>0$ for levels $E$, and let the levels after be $E'$. For every step,

$$W=\sum_bq_bE'_b-\sum_ap_aE_a\ \ge\ F'-F .$$

With the levels unchanged, $W\ge0$: a cyclic change extracts no work from a system in equilibrium at one temperature.

*Proof.* By Gibbs' inequality for $q$ relative to the Gibbs weights $p'$ of $E'$: $\sum_bq_bE'_b\ge F'+T\,S(q)$. A step with row and column sums one does not lower the entropy (II.10.T02 below), so $S(q)\ge S(p)$, and $\sum_ap_aE_a=F+T\,S(p)$. ∎ *(Formal: `work_lower_bound`, `no_work_at_one_temperature`.)*

For weights that are not Gibbs weights at $\beta$ the inequality can fail: work can be extracted from inverted weights with the levels unchanged (by hand).

**II.10.C05 (Conditional theorem, work with a reservoir; under P1, P2; formal).** For a system in any weights and a reservoir in Gibbs weights at $\beta$, uncorrelated, and any step in the sense of P1 on the pairs of levels, with the levels of the system changed from $E$ to $E'$:

$$\Delta S_S\ge\beta\,Q,\qquad W\ge\Delta\big(U_S-T\,S_S\big).$$

If the states of the reservoir also carry a number of quanta, with weights $e^{-\beta(\varepsilon-\mu n)}$, and the step conserves the total number, $W\ge\Delta(U_S-TS_S-\mu N_S)$. *Proof.* The joint step does not lower the joint entropy (II.10.T02), which at the uncorrelated beginning is $S_S+S_R$ and at the end is at most the sum of the entropies of the two parts; so $\Delta S_S+\Delta S_R\ge0$. By Gibbs' inequality for the reservoir, $\Delta S_R\le\beta\,\Delta E_R=-\beta Q$. Then $W=\Delta U_S-Q\ge\Delta U_S-T\Delta S_S$. With quanta, Gibbs' inequality reads $\Delta S_R\le\beta(\Delta E_R-\mu\,\Delta N_R)=\beta(-Q+\mu\,\Delta N_S)$, and the same step gives the second bound. ∎ *(Formal, the two inequalities in the finite model: `joint_step_entropy_heat_of_matrix`, from `entropy_subadditive`, `reservoir_gibbs_inequality`, `entropy_of_product`; `work_bound_of_heat_bound`; the case with exchange of quanta, `work_bound_with_quanta`.)*

## Non-negative production of entropy (the second law)

**II.10.T02 (Theorem, a step does not lower the entropy; formal).** Under P1, $S(q)\ge S(p)$.

*Proof.* $q_b=\sum_aw_{ab}p_a$ is, for each $b$, a mean of the $p_a$ with weights summing to one (the column sums). The function $-x\ln x$ is concave, so $-q_b\ln q_b\ge\sum_aw_{ab}(-p_a\ln p_a)$; sum over $b$ and use the row sums. ∎ *(Formal: `doubly_stochastic_entropy`.)*

**II.10.C06 (Conditional theorem, entropy production with exchange of heat; under P4; formal).** *(Proof: as for II.08.C02 (2), summed over the reservoirs.)* With several reservoirs, each with positive rates in detailed balance at its own $\beta_r$, for positive weights on finitely many levels,

$$\dot S-\sum_r\beta_r\,\dot Q_r\ \ge0,$$

with equality, for one reservoir, exactly at the Gibbs weights. With levels that move in time the inequality holds with detailed balance at the levels of each moment. *(II.08.C02. Formal: `entropy_production_nonneg`, `two_reservoir_entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`; the equality for one reservoir exactly at the Gibbs weights, `zero_production_iff_gibbs`; the logarithmic form of the balance, in which these declarations take it, `detailed_balance_log_form`; any finite number of reservoirs, `entropy_production_nonneg_reservoirs`; levels that move in time, `entropy_production_nonneg_moving_levels`.)*

**II.10.C07 (Conditional theorem, one joint step; under P2, P3; formal).** In one joint step $\Delta S_S-\beta Q\ge0$, and the entropy of the reservoir changes by at most $-\beta Q$.

*Proof.* As for II.10.C05, at fixed levels. ∎ *(Formal, for a step with row and column sums one on the joint levels: `joint_step_entropy_heat_of_matrix`.)*

**What the second law rests on, in the models.** Three assumptions are made, the third for continuous exchange only.

1. *The step has row and column sums one*: it leaves equal weights unchanged. A permutation of the levels is such a step and preserves the entropy; a proper mixture of permutations does not lower it (II.10.T02) and can raise it, as from $(1,0)$ to $(\tfrac12,\tfrac12)$. A step that is not a permutation is therefore already a first place where irreversibility enters: it represents an evolution whose details are not followed.
2. *Correlations are discarded*: the reservoir is uncorrelated with the system before each step. The inequality with a reservoir is for the entropy of the system together with $-\beta Q$, after the correlations created by the step are no longer followed. This is the second place where irreversibility enters. For steps that are permutations of the joint levels the excess is $\Delta S_S-\beta Q=I+D$ (not formalized; from the proof of II.10.C05 with the joint entropy constant): the correlation created by the step plus the departure of the reservoir from its Gibbs weights (item 3).
3. *The entropy of a reservoir changes by $-\beta_r\dot Q_r$*: an identification. For a finite reservoir with fixed levels and weights $r$, and $\pi$ its Gibbs weights at $\beta_r$, $\dot S_R=-\beta_r\dot Q_r-\frac{d}{dt}\sum_ir_i\ln(r_i/\pi_i)$, so it is exact when the last term vanishes, in particular for a reservoir that stays in its Gibbs weights. (Formal, for the rate of the relative entropy of positive weights: `relative_entropy_rate`; that $\dot Q_r=-\sum_i\dot r_iE_i$ for the levels $E_i$ of the reservoir is the convention of sign.)

With joint steps that are permutations and with the correlations retained, the joint entropy is constant and the step can be undone; the inequality for the system with $-\beta Q$ still holds, as the sum $I+D$ above. The second law is here a theorem about a description that omits either the details of a mixing step or the correlations with a reservoir, and its direction is the direction in which they are omitted. Whether that omission is always legitimate is not decided by the model.

**II.10.X01 (Example: where irreversibility enters; formal in part).** For the closed flow of chapter 5, $-\int f\ln f$ is constant (II.08.T02). For the same system read through a partition of its states into cells, the entropy of the weights of the cells does not decrease under a step that is a mixture of permutations of the cells, and it can increase. (For a flow to induce such a step on the cells it suffices that the cells are finitely many and of equal volume, that the flow carries their union onto itself, and that the density is uniform inside each cell before each step; this is assumed in the example and itself discards detail.) The increase of entropy belongs to the coarser reading. *(II.10.T02 with II.08.T02. Formal: `doubly_stochastic_entropy`, `entropy_permutation_invariant`, `shannon_point_mass`, `uniform_entropy`; a mixture of permutations is a step and does not lower the entropy, `mixture_of_permutations_is_step`; an instance of increase, from a point weight to equal weights, `uniform_step_point_to_equal`; the fractions of the cells carried into one another by a map that keeps the volume have row and column sums one, `flow_induces_step`. For a density uniform inside each cell these fractions give the weights after the map, `weights_after_flow`; every step with row and column sums one is a mixture of permutations, `step_is_mixture_of_permutations`, and the step to equal weights is the mean of the cyclic permutations, `uniform_step_is_mean_of_cyclic`; a map that keeps the volume keeps $-\int f\ln f$, `integral_of_density_constant`. By hand: that the closed flow keeps the volume, the cited theorem of Liouville.)*

## The limiting entropy and unattainability (the third law)

**II.10.T03 (Theorem, the limiting entropy; formal).** *(Proof: Appendix M.8.)* As $\beta\to\infty$ the Gibbs weight of every level above the lowest tends to zero, and the entropy of the Gibbs state tends to $\ln g_0$, with $g_0$ the multiplicity of the lowest level. *(Formal: `excited_weight_le`, `excited_weight_vanishes`; the limit of the entropy, `gibbs_entropy_tendsto_log_multiplicity`; the limit of each weight above the lowest level, `excited_weight_tendsto_zero`.)*

The limit is zero exactly when the lowest level is simple. This limit is a property of the Gibbs family of a finite system; no process is involved.

**II.10.C08 (Conditional theorem, the lowest level is not reached exactly; under P1, P2 with finite reservoirs; formal).** If every joint weight of system and reservoir is at least $m>0$ before a step, every joint weight is at least $m$ after it. Hence for a system with a level above the lowest, whose weights are all positive, and finite reservoirs in Gibbs weights at positive temperatures, no step, and no finite sequence of steps each with a fresh reservoir, brings the system exactly into its lowest level.

*Proof.* $q_b=\sum_aw_{ab}p_a\ge m\sum_aw_{ab}=m$, by the column sums. After a step every weight of the system is at least $m$ times the number of levels of the reservoir, so the joint weights with the next reservoir are again bounded from below. ∎ *(Formal: `weights_stay_bounded_below`, `lowest_level_not_reached`, `upper_levels_keep_weight`; the sequence of steps: every weight of the system stays positive, for reservoirs with positive weights whose sets of levels may differ from step to step, `system_weights_stay_positive_any_reservoirs`, and for one set of levels `system_weights_stay_positive`; for reservoirs in Gibbs weights and a lowest level that is simple, the weights are never those of that level alone, `lowest_level_not_reached_by_steps`.)*

**II.10.C09 (Conditional theorem, the cost of approaching the lowest level; under P1, P2; formal).** *(Proof: Appendix M.8.)* *Conditions.* The least weight of the system, the number of upper levels and $\epsilon$ are positive. With one reservoir at $\beta$, the weight above the lowest level after any step is at least $p^S_{\min}\,e^{-\beta(E^R_{\max}-E^R_{\min})}$ times the number of upper levels, $p^S_{\min}$ being the least weight of the system before the step. To bring the weight above the lowest level below $\epsilon$, the spread of the levels of the reservoir must be at least $T\ln(1/\epsilon)-T\ln\big(1/(n_{\rm up}\,p^S_{\min})\big)$, with $n_{\rm up}$ the number of upper levels. *(Formal: `reservoir_spread_bound`, `upper_levels_keep_weight`; the bound on the weight above the lowest level, `weight_above_lowest_after_step`; the spread that is needed, `reservoir_spread_needed`.)*

**II.10.C10 (Conditional theorem, unattainability and the limiting entropy; for families with one number of levels; formal).** *(Proof: Appendix M.8.)* Consider a family of sets of $n$ levels, none with all levels equal, and changes at constant entropy between its equilibrium states. If the multiplicity $g$ of the lowest level is the same for all members, a change at constant entropy from a positive temperature ends at a positive temperature. If $g$ is larger at the end, there is a positive starting temperature from which the change ends at the limit in which the temperature tends to zero. Hence, when changes between any two members are admitted in either direction, unattainability in this form is equivalent to the limiting entropy being the same along the family. Between two given members, the limit is reached from no positive starting temperature exactly when $g$ does not increase (if $g$ increases to $g'$, it is reached from the one starting temperature at which the entropy is $\ln g'$; from a higher entropy the change ends at a positive temperature, and from a lower one no equilibrium end state exists). *(Formal, the entropy strictly above $\ln g$: `gibbs_entropy_gt_log_ground`; its limit $\ln g$: `gibbs_entropy_tendsto_log_multiplicity`; the limit $\ln n$, the continuity and the strict monotonicity in the temperature: `gibbsEntropy_in_temperature`; the values at positive temperatures, which are exactly those between $\ln g$ and $\ln n$, each at one temperature: `gibbsEntropy_values`; the sentences of the statement: `constant_entropy_change_same_multiplicity`, `constant_entropy_change_reaches_limit`, `unattainability_iff_common_limiting_entropy`, `limit_reached_iff_multiplicity_increases`.)*

**What is and is not shown about the third law.** The claim of II.10.C08 and II.10.C09 is about the *weight above the lowest level*, not about a temperature of the system; it holds for finite reservoirs. A second statement is weaker than it appears and is recorded for that reason: with bounded rates an occupied level stays occupied at every finite time, $p_i(t)\ge p_i(0)e^{-\lambda_it}$ ($\lambda_i$ is a bound on the total rate out of the level $i$; the estimate is elementary, from $\dot p_i\ge-\lambda_ip_i$; formal: `positivity_kept'`). Temperature plays no part in this estimate. The estimate bounds the weight above the lowest level from below at every finite time, but not uniformly in time, and it is not a statement about the unattainability of a temperature.

## The equations of chapter 10, with their domains and conditions

| Law | Form proved | Conditions |
|---|---|---|
| zeroth | no heat exactly at equal $\beta$; heat to the colder; transitive | reservoirs in Gibbs weights at one number; levels not all equal; a step that moves energy between the systems compared |
| first | $\dot U=\dot Q+\dot W$ (identity); $Q=-\Delta E_R$; $W\ge F'-F$ | definitions; a joint step keeping the energy; a start in Gibbs weights; for the last, a step with row and column sums one |
| second | $\dot S-\sum_r\beta_r\dot Q_r\ge0$; $\Delta S_S\ge\beta Q$ | detailed balance, or a joint step with an uncorrelated reservoir |
| third | $S\to\ln g_0$; the lowest level not reached; the cost | a finite system with a level above the lowest and all weights positive before; finitely many steps, each with a fresh finite reservoir at a positive temperature |

**Restriction to equilibrium, stated explicitly.** Statement II.10.C04 starts from equilibrium. II.10.C10 is about the function $S(T,y)$ of equilibrium states. II.10.T03 concerns the Gibbs state, II.10.C02 (2) products of Gibbs states, II.10.C01 a stationary state, and II.10.C08 and II.10.C09 weights with positive support. The remaining statements hold for arbitrary weights of the system (positive weights in II.10.C06), with the reservoirs in equilibrium.

## Conditions and open points of chapter 10

**Conditional.** Each law holds in its model: thermal contact (II.10.C01, II.10.C02); the balance with a reservoir and the least work (II.10.C03 to II.10.C05); entropy production (II.10.C06, II.10.C07); the lowest level, its cost, and the equivalence with the limiting entropy (II.10.C08 to II.10.C10).

**Representability alone.** This is the status of the identification of $-\beta_r\dot Q_r$ with the rate of change of the entropy of a reservoir.

**Not shown.**
- A derivation of the models from the two principles. The models are added assumptions and are marked as such.
- Why correlations may be discarded: the place where irreversibility enters is named, not derived.
- Repeated contact with one reservoir; reservoirs of infinitely many levels; the time a step takes; a sharp bound in II.10.C09.
- Unattainability of a temperature, as distinct from the weight above the lowest level, beyond changes at constant entropy between equilibrium states (II.10.C10).
