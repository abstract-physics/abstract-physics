# Measurement and quantum statistics

**Original forms used.** Events are represented by self-adjoint idempotents, or by effects; probabilities are additive on orthogonal alternatives and independent of the context. This is an input of the theory and is not derived. In the trace realization chosen below, additivity and independence of the context hold by the form $\mathrm{Tr}(\rho E)$ of the weights; what remains as an input there is the reading of a weight as a probability (I.15.I01).

**Proven results taken from other chapters.** This chapter uses the definition of a state as a positive normalized functional (I.13.D01, I.13.T01), the inner product space of a state (I.14.T01), and the absence of a trace for a free particle on the whole of space (I.13.P01).

**Choices introduced in this chapter.** The chapter chooses the trace realization in finite dimension: a state is a positive semidefinite matrix $\rho$ of trace one, and $\omega(Q)=\mathrm{Tr}(\rho Q)$. All theorems of this chapter are stated in finite dimension, except I.15.T06, which is for a state on a unital complex algebra with an involution (I.13.D01).

**Notation.** $\omega$ is a positive normalized functional; $\rho$ its density matrix. $E_j$ are effects, $P_a$ projections, $K_a$ the operators of an operation. $\mathrm{tr}_2$ is the partial trace over the second factor of a product.

**Known results.** The correspondence of weights and frequencies is that of Born (1926); the argument of I.15.T02, by an operator of relative frequency on many copies, is that of Finkelstein (1963) and Hartle (1968), and the statement is not claimed as new; the characterization of the projection update by conditions on operations (I.15.C01) is close to results of the literature on measurement, for example Herbut (1969), and is likewise not claimed as new; the projection update is that of Lüders (1951), which for non-degenerate outcomes agrees with that of von Neumann (1932); operations are treated in Kraus (1983). The bound for commuting readings is that of Clauser et al. (1969), after Bell (1964), and the bound $2\sqrt2$ is that of Cirel'son (1980); the criterion of the partial transpose is due to Peres (1996) and Horodecki et al. (1996).

## Weights of outcomes

**I.15.D01 (Definition).** An *effect* is a positive semidefinite self-adjoint matrix $E$; in a complete family each effect is at most the identity. In the trace realization $\omega(Q)=\mathrm{Tr}(\rho Q)$, and the weight of an effect $E_j$ is $p_j=\omega(E_j)$. A family of effects is *complete* when $\sum_jE_j=1$ (a resolution of the identity). *(Formal, that in a complete family each effect is at most the identity: `effect_le_one`.)*

**I.15.T01 (Theorem; formal).** *(Proof: Appendix M.9.)* For a state $\rho$ on a space of finite dimension:

1. *Positivity.* For an effect $E\ge0$, $\mathrm{Tr}(\rho E)\ge0$; with $E=B^\dagger B$ it equals $\mathrm{Tr}(B\rho B^\dagger)$.
2. *Normalization.* The weights of a complete family add to $\mathrm{Tr}\,\rho=1$.
3. Self-adjoint projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\neq a$; this is a consequence, not a further condition.

*(Formal: `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `complete_projections_orthogonal`, `effect_weight_cyclic`.)*

The three conditions are separate. Positivity uses $\rho\ge0$ and $E\ge0$. Normalization uses completeness and the trace of $\rho$. Neither uses any interpretation of the weights.

## The probability reading is an input

**I.15.I01 (Input).** That the weight $p_j$ of an effect of a complete family is read as a probability, that is, as the relative frequency of the outcome in repeated trials, is the correspondence of weight and probability. It is an input of the theory and is not part of I.15.T01.

Without this input the following can be stated.

**I.15.T02 (Theorem; formal).** Take $N$ copies of one normalized state $\psi$ and an outcome with projection $P$, $p=\lVert P\psi\rVert^2$. Let $F_N$ be the mean of the $N$ projections, each acting on one copy. Then

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N},$$

and the squared norm of the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than $\delta>0$ is at most $p(1-p)/(N\delta^2)$. No reading of the weight as a probability is used.

*Proof.* The copies are independent, so the variance of the mean frequency is $p(1-p)/N$; the second statement is the inequality of Chebyshev. ∎

*(Formal: `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, for the sums; as norms in the product state, for every self-adjoint projection $P$, `frequency_deviation_norm` and `wrong_frequency_part_norm`, with $p=\lVert P\psi\rVert^2$, `projection_parts`, and with the parts of $\psi^{\otimes N}$ of definite frequency, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`; the same with the components written in an orthonormal basis in which $P$ is diagonal, `frequency_operator_norm_sq`, `wrong_frequency_part_norm_sq`.)*

For $0<p<1$ the part with a wrong frequency has, at fixed tolerance, a squared norm that tends to zero with $N$ and is in general not zero at finite $N$. What must still be assumed is therefore a rule for small weights, in the following asymptotic sense: for every fixed tolerance the frequency found lies within the tolerance of $p$ for all sufficiently large $N$, that is, the part with a wrong frequency, whose squared norm tends to zero, is not found in the limit. The rule is not assumed for every part of small weight, since each single sequence of outcomes also has a weight that tends to zero (for $0<p<1$), and one of them is found. For these preparations the assumption is the correspondence of weight and frequency in another form, and it is stronger than the rule for the weight zero. What is proved without it is the concentration of the weight; the input is separated from it and not removed. Moreover, the $N$ copies are prepared, not produced by the dynamics.

## The update after an outcome

**I.15.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $P_a$ be self-adjoint projections with $\sum_aP_a=1$.

1. Each $P_a\rho P_a$ is positive semidefinite with trace $\mathrm{Tr}(P_a\rho)$. So $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ is a state, where the weight is not zero.
2. A repetition of the same outcome changes nothing: $P_a\rho_aP_a=\rho_a$.
3. Another outcome is excluded: $P_b\rho_aP_b=0$ for $b\neq a$.
4. The mixture of the updates with their weights, $\sum_aP_a\rho P_a$, keeps positivity and trace; it is called the non-selective update.

*(Formal: `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes`.)*

**I.15.C01 (Conditional theorem; on two conditions proposed here; formal).** An *operation* $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ keeps positive semidefiniteness for any matrices $K_a$, and keeps the trace when $\sum_aK_a^\dagger K_a=1$. Let an outcome with projection $P$ be described by such an operation. If its total weight is $\mathrm{Tr}(P\rho)$ for every state, and it leaves unchanged every state for which the outcome is certain (that is, $P\rho P=\rho$; formal with the two conditions asked of states only, `update_unique_of_states`), then it is $\rho\mapsto P\rho P$.

*Proof.* The weight condition for every state is $\sum_aK_a^\dagger K_a=P$. If $P=0$, every $K_a=0$ and the claim holds. Otherwise $K_a^\dagger K_a\le P$ and $K_a=K_aP$. A vector state $\psi$ in the range of $P$ is left unchanged, $\sum_aK_a\psi\psi^\dagger K_a^\dagger=\psi\psi^\dagger$, so each $K_a\psi$ is a multiple of $\psi$; a linear map that has every vector of a subspace as an eigenvector is a multiple of the identity there, so $K_aP=c_aP$, with $\sum_a|c_a|^2=1$ from the weight. ∎

This is the projection rule of Lüders, which agrees with that of von Neumann for projections of rank one. The second condition is close to the rule itself: it requires that an outcome which is certain change nothing.

*(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`.)*

The update is thus derived from two conditions on operations. For a projection of rank at least two, repeatability and exclusion alone do not single it out, since other operations with the same weights also have these properties; for rank one they do (exclusion puts the output in the range of the projection, which for rank one is the projection itself). *(These two remarks are by hand.)* The conditions of the result are the statement that the change after an outcome *is* an operation and the two conditions on it; they are proposed here and not derived.

## Restriction to a subsystem

**I.15.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* With $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$:

1. *Local expectations are kept.* $\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big)$ for every operator $A$ on the first part.
2. $\mathrm{Tr}(\mathrm{tr}_2\rho)=\mathrm{Tr}\,\rho$, and the reduced matrix of a positive semidefinite matrix is positive semidefinite. The reduced matrix of a state is a state.
3. For a product, $\mathrm{tr}_2(A\otimes B)=\mathrm{Tr}(B)\,A$; the product of two states is a state.
4. The reduction of a joint unitary evolution of a product state is a state; it gives the reduced dynamics of a part in contact with another.

*(Formal: `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`, `reduced_dynamics_state`.)*

Restriction is neither an update nor a reading of weights as probabilities: it uses no outcome and no interpretation.

**I.15.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* *Product states have uncorrelated parts.* If $\varphi(X^*Y)=\overline{\varphi(X)}\,\varphi(Y)$ then $\Gamma(X,Y)=0$; in a product vector state, elements of the two parts have zero covariance. *Correlations of a composite can exceed the bound of classical models.* For self-adjoint $A_i$, $B_j$ with $A_i^2=B_j^2=I$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$: $C^2=4I-[A_1,A_2][B_1,B_2]$. $C$ is self-adjoint. If the $A_i$ commute, $C^2=4I$ and every state has $\lvert\varphi(C)\rvert\le2$, because $\varphi(C)^2\le\varphi(C^2)$. Without commutation, $\lvert\varphi(C)\rvert\le2\sqrt2$ for every state: the sum of squares $(\sqrt2A_1-(B_1+B_2))^2+(\sqrt2A_2-(B_1-B_2))^2=8-2\sqrt2\,C$ (formal: `two_pairs_sharp_identity`) has a non-negative mean, and so has the one with $-A_i$ in the place of $A_i$. In a $C^*$-algebra, moreover, $\lVert[A_1,A_2]\rVert\le2$ and $\lVert[B_1,B_2]\rVert\le2$ give $C^2\le8$. (Without self-adjointness the bound fails: for $A_1=A_2=\begin{pmatrix}1&4\\0&-1\end{pmatrix}$, $B_1=B_2=I$ and the state of the vector $(1,1)/\sqrt2$, $\varphi(C)=4$.) There is a state of two two-component systems with $\varphi(C)=14/5$: the vector $(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$ with $A_1=\sigma_z$, $A_2=\sigma_x$, $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$, for which $\varphi(A_1B_j)=4/5$ and $\varphi(A_2B_{1,2})=\pm3/5$. This is the inequality of Clauser, Horne, Shimony and Holt and its violation.

*(Formal: the first sentence, `cov_eq`; `prodState_cov`, `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`; `chsh_selfAdjoint`; the bound $2\sqrt2$ in every state from the identity of the two squares, `state_selfAdjoint_im`, `chsh_expectation_le`, `chsh_quantum_bound`. In a $C^*$-algebra, the norms of the commutators, `commutator_norm_le_two`, and $C^2\le8$, `chsh_square_le_eight`; the value $14/5$, `chsh_value_fourteen_fifths`, and with the properties of the $A_i$ and $B_j$, `chsh_state_value_exceeds_two`. The separate values of $\varphi(A_iB_j)$, `chsh_separate_values`; the example without self-adjointness, `chsh_bound_fails_without_selfadjointness`.)*

**I.15.T07 (Theorem; formal).** *(Proof: Appendix M.9.)* *A criterion of entanglement.* A pure state of two parts with coefficients $\psi_{ij}$ is a product exactly when all its two-by-two minors vanish, $\psi_{ij}\psi_{kl}=\psi_{il}\psi_{kj}$. For mixed states there is a necessary condition: a sum of products of positive matrices remains positive under transposition of one part. *(Formal: `product_iff_minors`, `separable_partialTranspose`.)*

## The shared part of classical and quantum statistics

**I.15.T08 (Theorem; formal).** *(Proof: Appendix M.9.)* If $Q$ and $\rho$ are diagonal in one orthonormal basis, with entries $q_i$ and $p_i$, then $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$. *(Formal: `shared_basis_expectation`.)*

**I.15.X01 (Counterexample; formal).** For the state $\mathrm{diag}(1,0)$ and the quantity with rows $(0,1)$ and $(1,0)$, which do not commute: $\mathrm{Tr}(\rho Q^2)=\sum_ip_i(Q^2)_{ii}=1$, while $\sum_ip_iQ_{ii}^2=0$: the diagonal entries of $Q$ in the eigenbasis of the state cannot be used as its values. (The weights of the eigenvalues of $Q$ itself, $\mathrm{Tr}(\rho E_q)$ with $E_q$ the spectral projection of $Q$ at the value $q$, do give every function of $Q$.) *(Formal: `noncommuting_expectation_example`; the remark in parentheses for polynomial functions of $Q$, `spectral_weights_read_polynomials`, and for every function of $Q$, which on the finitely many values of $Q$ agrees with a polynomial, `spectral_weights_read_functions`.)*

With $U=\omega(H)$ one has $dU=(d\omega)(H)+\omega(dH)$: the change of the weights and the change of the energy structure are separate terms. Reading them as heat and work needs further conditions, which are those of Paper II, chapters 9 and 10.

## The equations of chapter 15, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\omega(Q)=\mathrm{Tr}(\rho Q)$ | $\rho\ge0$, $\mathrm{Tr}\,\rho=1$; finite dimension |
| $p_j=\omega(E_j)\ge0$, $\sum_jp_j=1$ | $E_j\ge0$, $\sum_jE_j=1$ |
| $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | only where $\mathrm{Tr}(P_a\rho)>0$ |
| $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ keeps the trace | $\sum_aK_a^\dagger K_a=1$ |
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$ | a product of two spaces of finite dimension |
| $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$ | $\rho$ and $Q$ diagonal in one basis |

**Trace conditions.** In finite dimension every trace exists. In infinite dimension $e^{-\beta H}$ has a trace when $H$ has a complete orthonormal system of eigenvectors and the sum of $e^{-\beta E}$ over it converges; for a free particle on the whole of space it has none (I.13.P01). The Gibbs state of that particle is then not given by a density matrix, whereas other states, such as a normalized wave, are.

## Conditions and open points of chapter 15

**Conditional results.** The update is singled out under two conditions on operations (I.15.C01). Frequencies in repeated preparation follow from the product structure together with a rule for small weights (I.15.T02).

**Representability alone.** The trace realization represents a positive normalized functional in finite dimension. That weights are probabilities is an input (I.15.I01).

**Missing steps.**
- All statements are for finite dimension, apart from I.15.T06, which is for a state on an algebra with an involution.
- The correspondence of weight and probability is not derived. Frequencies are not derived from the dynamics alone.
- The two conditions that single out the update are proposals.
