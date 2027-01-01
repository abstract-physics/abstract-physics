# Measurement

**Results used.** The chapter uses states and density matrices in finite dimension (III.01.T01; Paper I, chapter 15, whose statements are restated here, each marked with its identifier in Paper I; the covariance, I.13.T01) and the spectral theorem (III.01.K01).

**Premises of this chapter.**

- *(R1) Finite dimension; the trace realization.* A state is a positive semidefinite matrix $\rho$ of trace one, and the mean of $Q$ is $\mathrm{Tr}(\rho Q)$. Where several copies or a second object occur (III.03.T02, III.03.C02), the space of the whole is the tensor product, premise T2 of chapter 4, and the reduction to a part is that of III.04.D01.
- *(R2) The correspondence of weight and probability* (input; the Born correspondence): the weight of an outcome is its probability, the limit of its relative frequency in many trials. The realization R1 already contains the rule that $\mathrm{Tr}(\rho Q)$ is the mean of $Q$, which is the same correspondence in the form of expectations; what R2 adds is the reading of a single weight as a probability. It is used only where a statement speaks of frequencies of outcomes, and each such use is named.
- *(R3) The change of a state at an outcome is an operation* of the form $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. It is a proposal, not a derived statement.

**Known results.** The correspondence between weights and frequencies (III.03.I01) is that of Born (1926). The projection update is that of Lüders (1951), which for non-degenerate outcomes agrees with that of von Neumann (1932); operations given by families of operators are treated in Kraus (1983).

## Preparation and readout

**III.03.D01 (Definition).** A *preparation* is a procedure that yields a state $\rho$. A *readout* with outcomes $j$ is a family of *effects* $E_j$, positive semidefinite matrices with $\sum_jE_j=1$; a *sharp* readout is one whose effects are self-adjoint projections. The *weight* of the outcome $j$ in the state $\rho$ is $p_j=\mathrm{Tr}(\rho E_j)$. The *expectation* of a self-adjoint $Q=\sum_jq_jP_j$ is $\mathrm{Tr}(\rho Q)=\sum_jq_j\,\mathrm{Tr}(\rho P_j)$.

## The theorems on weights

**III.03.T01 (Theorem, the weights of a finite complete readout; restates I.15.T01, to which item 3 is added; formal).**

1. *Positivity.* $\mathrm{Tr}(\rho E)\ge0$ for $\rho\ge0$, $E\ge0$.
2. *Normalization.* For a complete family, $\sum_j\mathrm{Tr}(\rho E_j)=\mathrm{Tr}\,\rho=1$.
3. For a vector state $\psi$ and a projection $P$, the weight is a squared norm: $\mathrm{Tr}(\psi\psi^\dagger P)=\lVert P\psi\rVert^2$; for an orthonormal basis $e_j$, $p_j=|\langle e_j,\psi\rangle|^2$. Among the functions $f$ of the squared norm the identity is the only one that is non-negative, additive and has $f(1)=1$.
4. Self-adjoint projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\ne a$.

*Proof.* (1) With $E=B^\dagger B$, $\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)$, the trace of a positive semidefinite matrix. (2) Linearity of the trace. (3) $\psi^\dagger P\psi=\psi^\dagger P^\dagger P\psi$. A non-negative additive $f$ is non-decreasing, and with $f(1)=1$ additivity gives $f(x)=x$ for rational $x$, hence for every $x$. (4) $P_b=P_b\big(\sum_aP_a\big)P_b=P_b+\sum_{a\ne b}P_bP_aP_b$; each term of the sum is positive semidefinite and they add to zero, so each vanishes, and $P_bP_aP_b=(P_aP_b)^\dagger(P_aP_b)$. ∎ *(Formal: `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `effect_weight_cyclic`; `trace_vecMulVec_mul`, `projection_weight_squared_norm`, `basis_weight_squared_overlap`, `weight_is_squared_norm`, for item 3; `complete_projections_orthogonal`.)*

Positivity uses the positivity of the state and of the effect. Normalization uses completeness and the trace of the state. The inner product enters in (3). None of the four items uses any interpretation of the weights.

## The correspondence with probability

**III.03.I01 (Input, the Born correspondence; restates I.15.I01).** The weight $p_j$ is the probability of the outcome $j$: its relative frequency in repeated trials on the same preparation.

**III.03.T02 (Theorem, repeated preparation; restates I.15.T02; formal).** Take $N$ copies of one normalized vector $\psi$ and an outcome with projection $P$, and put $p=\lVert P\psi\rVert^2$. Let $F_N$ be the mean of the $N$ projections, each acting on one copy. Then

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N},$$

and the squared norm of the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than $\delta>0$ is at most $p(1-p)/(N\delta^2)$.

*Proof.* The $N$ projections commute, each has mean $p$ and variance $p(1-p)$ in the product vector, and they are uncorrelated there; this is the variance of a mean of uncorrelated terms. The second statement is the inequality of Chebyshev for the joint labels of the $N$ projections. ∎ *(Formal: `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, for the sums; `frequency_deviation_norm` and `wrong_frequency_part_norm`, the two statements as norms in the product vector, a function of $N$ labels (`productVector`), with each projection acting on one copy (`actOnCopy`); `projection_parts`, that $\lVert P\psi\rVert^2=\langle\psi,P\psi\rangle$; `productVector_eq_sum_sectors` and `actOnCopy_sectorVector`, the parts of the product vector in which the outcome occurs on a given set of copies (`sectorVector`) and the frequency on each.)*

No probability is used. For $0<p<1$ the part with a wrong frequency has, at fixed tolerance, a squared norm that tends to zero with $N$ and is in general not zero at finite $N$. What must still be granted is a rule for small weights: for every fixed tolerance the frequency found lies within the tolerance of $p$ for all sufficiently large $N$; that is, the part with a wrong frequency, whose squared norm tends to zero, is not found in the limit. The rule is granted for this part and not for every part of small weight: each single sequence of outcomes also has a weight that tends to zero (for $0<p<1$), and one of them is found. The rule does not name the value of a probability, and it is more than a rule for the weight zero alone. For these preparations the rule is the correspondence of weight and frequency in another form: the input is separated from what is proved, the concentration of the weight, and is not removed; and the choice of the squared norm as the measure of what is negligible is itself where the correspondence enters. Statements of this kind are known (the frequency operator of Finkelstein (1963) and of Hartle (1968)). Moreover, the $N$ copies are prepared: the theorem does not obtain frequencies from the dynamics of one system. A derivation of the weight rule from wave dynamics alone is not claimed.

## The update after an outcome

**III.03.T03 (Theorem, the projection update; restates I.15.T03; formal).** *(Proof: as for I.15.T03 of Paper I.)* For a sharp complete readout $P_a$:

1. $P_a\rho P_a$ is positive semidefinite with trace $\mathrm{Tr}(P_a\rho)$; where that weight is not zero, $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ is a state;
2. a repetition of the same outcome changes nothing, $P_a\rho_aP_a=\rho_a$;
3. another outcome is excluded, $P_b\rho_aP_b=0$ for $b\ne a$;
4. $\sum_aP_a\rho P_a$ is a state: the update when the outcome is not selected.

*(Formal: `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes`.)*

**III.03.C01 (Conditional theorem, the update singled out; under R3 and two conditions; restates I.15.C01; formal).** *(Proof: Appendix M.5.)* Let an outcome with projection $P$ be described by an operation $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. If (i) its total weight is $\mathrm{Tr}(P\rho)$ for every state and (ii) it leaves unchanged every state for which the outcome is certain (that is, $P\rho P=\rho$; formal with the two conditions required of states only, `update_unique_of_states`), then it is $\rho\mapsto P\rho P$.

*Proof.* (i) is $\sum_aK_a^\dagger K_a=P$; for $P=0$ every $K_a=0$ and the claim holds. Otherwise $K_a^\dagger K_a\le P$ and $K_a=K_aP$. By (ii), for a unit vector $\psi$ in the range of $P$, $\sum_aK_a\psi\psi^\dagger K_a^\dagger=\psi\psi^\dagger$, so each $K_a\psi$ is a multiple of $\psi$. A linear map for which every vector of a subspace is an eigenvector is a multiple of the identity there: $K_aP=c_aP$, with $\sum_a|c_a|^2=1$ by (i). ∎ *(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`.)*

This is the rule of Lüders, which for a projection of rank one agrees with that of von Neumann. For a projection of rank at least two, repeatability and exclusion alone do not single it out: $\rho\mapsto\mathrm{Tr}(P\rho)\,\tau$, with $\tau$ a fixed state on the range of $P$, is an operation with the same weights that excludes the other outcomes and is unchanged when it is applied again *(formal: `constant_update_is_operation`, `constant_update_properties`; `constant_update_differs`, that it is not $\rho\mapsto P\rho P$ when two different states lie on the range of $P$, which is so, by hand, for rank at least two)*. For rank one they do, since the only state for which the outcome is certain is $P$, so that with the weights given the result is $\mathrm{Tr}(P\rho)\,P=P\rho P$; condition (ii) then says only that the state $P$ is unchanged. Condition (ii) is close to the rule itself — it asks that a certain outcome change nothing — and is stated as a condition for that reason.

**III.03.C02 (Conditional theorem, the update from a coupling and a reduction; formal).** Let each level $i$ of the system be accompanied by the level $c(i)$ of a second object, so that the joint matrix has the entries $\rho_{ij}$ at the labels $(i,c(i))$, $(j,c(j))$. The part of the joint matrix with second label $a$, reduced to the system, is $P_a\rho P_a$, with $P_a$ the projection on the levels with $c(i)=a$. *(Formal: `coupled_selective_update`.)*

Thus the update is what remains of the system when the second object is found with the label $a$. Here condition (ii) is not needed; the coupling is the input instead, and the finding of the second object with a label is again an outcome. The regress is not removed by this statement, and it is not claimed that it is. The update without selection needs no such step: the reduction of the whole coupled matrix to the system is $\sum_aP_a\rho P_a$ *(formal: `nonselective_reduction`)*.

**What is assumed in this chapter.** The chapter assumes one input: that the weight $\mathrm{Tr}(P\rho)$ of an outcome is a probability (R2). It enters only where weights are read as frequencies. For the update it assumes that the change at an outcome is an operation (R3), that the trace of the result is the weight (condition (i)), and that a certain outcome changes nothing (condition (ii)); or, in place of these, the coupling of III.03.C02. Given these, the form of the update is a theorem, in which R2 is not used.

## Two readings in time

**III.03.T04 (Theorem, the time average of the return amplitude; formal in part).** This statement is outside R1: it holds for a self-adjoint energy in any dimension, and in finite dimension the limit is never zero. For a self-adjoint energy and a unit vector $\psi$ with spectral measure $\mu_\psi$, a finite measure, the average over times $-T\le t\le T$ of $|\langle\psi,e^{-itH}\psi\rangle|^2$ (time in units with the action constant one) tends, as $T\to\infty$, to $\sum_\lambda\mu_\psi(\{\lambda\})^2$: the sum of the squared weights of the levels. It is zero exactly when $\psi$ has no weight on any level. *(Formal: `time_average_limit`, for the limit of the averaged kernel; for a finite measure on the line, `return_amplitude_double_integral`, `time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, the average of the squared amplitude and its limit as the mass of the diagonal; `diagonal_mass_zero_iff`, that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$ and is zero exactly when no single value has a weight. `diagonal_mass_eq_sum_sq`, that this integral is $\sum_\lambda\mu(\{\lambda\})^2$; `return_probability_average_tends_to_sum`, the limit as this sum; `sum_sq_atoms_pos_of_finite_support`, that the sum is positive for a non-zero measure carried by finitely many values. In finite dimension, for a self-adjoint matrix with the spectral measure `matrixSpectralMeasure`: `matrix_return_amplitude`, that the return amplitude is the amplitude of this measure; `matrixSpectralMeasure_carried`, that the measure is carried by the eigenvalues; `matrix_return_average_limit_pos`, the limit and that it is positive for $\psi\ne0$. In infinite dimension the spectral theorem is cited. The steps are these: $\lvert\langle\psi,e^{-itH}\psi\rangle\rvert^2=\iint e^{-it(\lambda-\lambda')}d\mu_\psi(\lambda)\,d\mu_\psi(\lambda')$ by the spectral theorem; its average over $[-T,T]$ has the kernel $\sin(T(\lambda-\lambda'))/(T(\lambda-\lambda'))$, bounded by one and tending to the indicator of the diagonal, so dominated convergence gives $\sum_\lambda\mu_\psi(\{\lambda\})^2$. This is the theorem of Wiener (Teschl (2009), Theorem 5.4).)*

A positive limit shows that the state has weight on levels; a zero limit shows that it has none. The limit does not distinguish the pure point type from the mixed type, and at a finite time the resolution in energy is expected to be of the order of the action constant over $T$ (an estimate, not proved here), so close levels or broadened lines alone cannot establish a continuous type.

**III.03.T05 (Theorem, the distance of a state from its evolved image; formal).** In finite dimension, for a self-adjoint $S$ and a unitary $U$: $\mathrm{Tr}\big[(S-USU^\dagger)^2\big]=2\,\mathrm{Tr}\,S^2-2\,\mathrm{Tr}(S\,USU^\dagger)$. For the projection of a unit vector $\psi$ this is $2-2|\langle\psi,U\psi\rangle|^2$; it does not depend on a phase of $U$. *(Formal: `projector_distance`; `projector_distance_rank_one`, the value for the projection of a unit vector; `conjugation_phase_independent`, `projector_distance_phase_independent`, the independence of a phase of $U$.)*

With $U=e^{-itH}$ the squared return amplitude of III.03.T04 is thus one minus half the squared distance between the prepared projection and its image at time $t$.

## The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $p_j=\mathrm{Tr}(\rho E_j)\ge0$, $\sum_jp_j=1$ | finite dimension; a complete family of effects |
| $p_j$ is a frequency | the input R2 |
| $\lVert(F_N-p)\psi^{\otimes N}\rVert^2=p(1-p)/N$ | $N$ prepared copies; no probability used |
| $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | a sharp readout; non-zero weight |
| the update is $P\rho P$ | R3 with conditions (i), (ii); or a coupling as in III.03.C02 |

**Readouts that are not sharp.** For effects that are not projections the weights are those of III.03.T01, but the update is not fixed by the effect: different families $K_a$ with $K_a^\dagger K_a=E_a$ can give different updates. Nothing is claimed for them.

## Conditions and open points of chapter 3

**Conditional.** Two statements are conditional: the update as the only operation with the given weight that leaves unchanged every state for which the outcome is certain (III.03.C01), and the update from a coupling (III.03.C02).

**Input.** The input is the Born correspondence (III.03.I01).

**Not shown.**
- The weight rule from wave dynamics alone; frequencies without prepared copies.
- Why the change at an outcome is an operation.
- Readouts in infinite dimension, beyond the projections of the cited spectral theorem.
- The update for readouts that are not sharp.
