# Composite systems and entanglement

**Results used.** The chapter uses the trace realization and operations (chapter 3), the ladder of two-valued labels (III.01.C03), the criterion of reduction (I.16.T01), and the statements of Paper I, chapter 15, which are restated here, each marked with its identifier in Paper I.

**Premises of this chapter.**

- *(T1) Finite dimension.*
- *(T2) Composition by the tensor product.* The space of a composite of two distinguishable systems is the tensor product of their spaces; an observable $A$ of the first part acts as $A\otimes1$. This is a selected realization; it encodes the condition that observables of different parts commute.

**Known results.** The decomposition behind III.04.T03 is that of Schmidt (1907). The criterion of the partial transpose (III.04.T04) is due to Peres (1996) and Horodecki et al. (1996). The bound of III.04.T05 is that of Clauser et al. (1969), after Bell (1964); the largest value for operators is that of Cirel'son (1980). Operations and the reduced dynamics are treated in Kraus (1983).

## Composition, pure and mixed states

**III.04.D01 (Definition).** A state of the composite is a positive semidefinite matrix $\rho$ of trace one on the product space. It is *pure* when $\rho=\psi\psi^\dagger$ for a unit vector, *mixed* otherwise; a *product* when $\rho=\rho_1\otimes\rho_2$; *separable* when it is a mixture $\sum_kw_k\,\sigma_k\otimes\tau_k$ of products of states with $w_k\ge0$, $\sum_kw_k=1$; *entangled* when it is not separable. The *reduced state* of the first part is $\mathrm{tr}_2\rho$, with $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$.

**III.04.T01 (Theorem, the restriction to a part; restates I.15.T05; formal).**

1. *Local expectations are kept:* $\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big)$ for every $A$ of the first part.
2. *Normalization and positivity:* $\mathrm{Tr}(\mathrm{tr}_2\rho)=\mathrm{Tr}\,\rho$, and $\mathrm{tr}_2\rho\ge0$ when $\rho\ge0$. The reduced matrix of a state is a state.
3. $\mathrm{tr}_2(A\otimes B)=\mathrm{Tr}(B)\,A$; the product of two states is a state.

*Proof.* Items (1) and (3) follow by writing out the sums. (2) $\mathrm{tr}_2\rho=\sum_kV_k\rho V_k^\dagger$ with $V_k$ the map that pairs the second factor with the basis vector $e_k$; each term is positive semidefinite. ∎ *(Formal: `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`.)*

The reduced state is the only matrix on the first part with property (1) for every $A$: two matrices with the same trace against every $A$ are equal *(formal, for their difference: `trace_pairing_separates`)*. Thus the restriction is forced by the requirement that it give the expectation of every observable of the part. It uses no outcome and no probability.

**III.04.X01 (Example: a pure whole with mixed parts; formal).** For $\psi=(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$ the reduced state of each part is $\tfrac12\cdot1$: the whole is pure and each part is mixed. *(Formal: `reduced_state_of_diagonal_pair`, `reduced_state_of_diagonal_pair_second`, the entries of the two reduced states; `diagonal_pair_unit_vector`, that $\psi$ is a unit vector; `half_identity_not_pure`, that $\tfrac12\cdot1$ is the projection of no vector.)*

## Entanglement

**III.04.T02 (Theorem, product states are uncorrelated; restates part of I.15.T06; formal).** *(Proof: as for I.15.T06 of Paper I.)* If a state satisfies $\varphi(X^*Y)=\overline{\varphi(X)}\varphi(Y)$ then $\Gamma(X,Y)=0$; in a product vector state, observables of the two parts have zero covariance. *(Formal: `prodState_cov`, `cov_eq`.)*

**III.04.T03 (Theorem, the criterion for pure states; restates I.15.T07; formal).** A vector of two parts with coefficients $\psi_{ij}$ is a product $a_ib_j$ exactly when all its two-by-two minors vanish, $\psi_{ij}\psi_{kl}=\psi_{il}\psi_{kj}$; that is, when the matrix of coefficients has rank at most one. This holds for any finite dimensions of the two parts.

*Proof.* For a product these minors vanish. Conversely, if $\psi\ne0$ choose $\psi_{kl}\ne0$ and put $a_i=\psi_{il}$, $b_j=\psi_{kj}/\psi_{kl}$. ∎ *(Formal: `QuantumTheory.product_iff_minors`, the minors; `product_iff_rank_le_one`, the rank.)*

For a pure state the criterion decides entanglement in the sense of III.04.D01, because a pure state is separable exactly when its vector is a product (by hand). Let $\psi\psi^\dagger=\sum_kw_k\,\sigma_k\otimes\tau_k$ with a unit vector $\psi$, and let $w_k>0$. For $v$ orthogonal to $\psi$ all terms of $\sum_kw_k\langle v,(\sigma_k\otimes\tau_k)v\rangle=0$ are non-negative, so $(\sigma_k\otimes\tau_k)v=0$; a state that vanishes on the complement of $\psi$ is $\psi\psi^\dagger$. Hence $\sigma_k\otimes\tau_k=\psi\psi^\dagger$ has rank one, both factors have rank one, and $\psi$ is a product. The converse is immediate.

**III.04.T04 (Theorem, a necessary condition for mixed states; formal).** If $\rho$ is separable, its transpose in the second factor is positive semidefinite. *Proof.* $\big(\sum_kw_k\sigma_k\otimes\tau_k\big)^{T_2}=\sum_kw_k\sigma_k\otimes\tau_k^{\mathsf T}$, and the transpose of a positive semidefinite matrix is positive semidefinite. ∎ *(Restates the second half of I.15.T07. Formal: `separable_partialTranspose`. This is the criterion of the partial transpose.)*

The condition is necessary. It is sufficient only in the smallest dimensions, a known result that is not used or proved here. Hence the criterion of this chapter is complete for pure states only.

**III.04.T05 (Theorem, the bounds $2$ and $2\sqrt2$ on a combination of four correlations; restates part of I.15.T06; formal).** Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Then $C^2=4-[A_1,A_2][B_1,B_2]$. If the $A_i$ commute, every state satisfies $|\varphi(C)|\le2$. In the state of III.04.X01 with $A_1=\sigma_z$, $A_2=\sigma_x$, $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$: $\varphi(C)=14/5$. From the same identity, since $\lVert[A_1,A_2]\rVert\le2$ and $\lVert[B_1,B_2]\rVert\le2$, $C^2\le8$, so $|\varphi(C)|\le2\sqrt2$ for every state (the identity $(\sqrt2A_1-(B_1+B_2))^2+(\sqrt2A_2-(B_1-B_2))^2=8-2\sqrt2\,C$ is formal: `two_pairs_sharp_identity`); the value is reached with $B_{1,2}=(\sigma_z\pm\sigma_x)/\sqrt2$, and $14/5$ lies below it.

*Proof.* Expand $C^2$ using $A_i^2=B_j^2=1$ and the commutation of the two parts. If $[A_1,A_2]=0$ then $C^2=4$ and $\varphi(C)^2\le\varphi(C^2)$. For the vector, $\varphi(\sigma_z\otimes\sigma_z)=\varphi(\sigma_x\otimes\sigma_x)=1$ and $\varphi(\sigma_z\otimes\sigma_x)=0$, so $\varphi(A_1B_j)=4/5$ and $\varphi(A_2B_{1,2})=\pm3/5$. ∎ *(Formal: `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`; `chsh_selfadjoint`, that $C$ is self-adjoint; `chsh_matrix_upper`, `chsh_matrix_bound`, the bound $2\sqrt2$ for $\mathrm{Re}\,\mathrm{Tr}(\rho C)$, from `two_pairs_sharp_identity`; `chsh_value_fourteen_fifths`, `chsh_value_attained`, the two values; `mean_of_selfadjoint_real`, `state_mean_selfadjoint_real`, that the mean of $C$ is real; `commutator_norm_le_two`, `chsh_square_norm_le`, `chsh_square_le_eight`, the norms of the commutators, $C^2\le8$ and $|\varphi(C)|^2\le8$ for every state. `fourteen_fifths_lt_two_sqrt_two`, that $14/5<2\sqrt2$.)*

This is the inequality of Clauser, Horne, Shimony and Holt. In a product vector state the mean of $C$ is $a_1(b_1+b_2)+a_2(b_1-b_2)$ with the means $a_i$, $b_j$ of modulus at most one (III.04.T02), which is at most two in modulus; by convexity the same holds for separable states *(formal: `product_state_mean`, `unit_observable_mean`, `product_state_chsh`, for every product of two states; `separable_state_chsh`, for the mixtures; `product_state_correlation_bound`, `separable_correlation_bound`, the bounds on the expressions)*. A value above two is therefore a witness of entanglement, and of the failure of any description in which the four readings have values together.

## A part in contact with another: open systems

**III.04.T06 (Theorem, operations and reduced dynamics; restates I.15.T05 (4) and, in its first part, I.15.C01; formal).** *(Proof: as for I.15.T05 of Paper I.)*

1. For any matrices $K_a$, $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ preserves positive semidefiniteness; it preserves the trace when $\sum_aK_a^\dagger K_a=1$.
2. For a unitary $U$ on the product space and states $\rho$, $\sigma$ of the two parts, $\mathrm{tr}_2\big(U(\rho\otimes\sigma)U^\dagger\big)$ is a state of the first part.

*(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `reduced_dynamics_state`.)*

The reduced evolution of (2) is of the form (1) when $\sigma$ is fixed: with $\sigma=\sum_ks_k|k\rangle\langle k|$, the operators are $K_{lk}=\sqrt{s_k}\,\langle l|U|k\rangle$, the partial matrix elements of $U$ in the second factor *(formal, in a basis in which $\sigma$ is diagonal: `reduced_dynamics_kraus`)*. It is in general not unitary and does not compose: the reduced state at a later time is not a function of the reduced state at an earlier one unless the fibres of the reduction are respected (I.16.T01). An *open system* in this paper is a part described in this way; its further laws need further conditions, which are those of chapter 9.

**III.04.T07 (Theorem, restriction compared with compression; formal).** The time is in units in which the action constant is one. For a self-adjoint $H$ and a self-adjoint projection $P$: if $P$ commutes with $H$, the part of the evolution on the range of $P$ is the evolution generated by $PHP$ there. If it does not, $e^{-itPHP}$ and $Pe^{-itH}P$ differ on the range of $P$ at some time: equality for all $t$ would give, at second order in $t$, $PH^2P=(PHP)^2$, that is $\lVert(1-P)HP\psi\rVert=0$ for all $\psi$, and $P$ would commute with $H$. The argument is for bounded $H$. *(Formal, for the powers and the second order: `compression_powers`, `compression_second_order`; for matrices, `compression_commutes_of_second_order`, that the equality at second order makes $P$ commute with $H$, and `compression_commutes_bounded`, the same for bounded operators; `compression_evolution_of_commute`, the first sentence for the exponentials; `compression_second_order_of_evolutions`, the second order from the equality at all $t$; `compression_differs_at_some_time`, that the two differ at some time when $P$ does not commute with $H$.)*

A subsystem in the sense of a reducing subspace keeps its own closed evolution; a subspace that is not reducing does not.

## Weights of total labels

**III.04.C01 (Conditional theorem; for systems carrying the labels of III.01.C03; formal).** For $N$ systems with generators $J^{(i)}$, those of different systems commuting (they act on different factors, T2), and $J=\sum_iJ^{(i)}$, the projection on a total label is a polynomial in the invariant $C=J^2$: for two candidate values $c_0\ne c_1$ with $(C-c_0)(C-c_1)=0$, $P_0=(C-c_1)/(c_0-c_1)$ is a projection on which $C$ has the value $c_0$. The weight of a total label in a state is constant under a common rotation of all the systems. For two two-component systems, $C$ has the values $0$ and $2$, and the weight of the total label one is $\tfrac34+\tfrac14\langle\boldsymbol\sigma^{(1)}\cdot\boldsymbol\sigma^{(2)}\rangle$. *(Formal: `interpolation_projector`, `common_rotation_keeps_weight`, `weight_rate`; `block_second_moment`, the expansion of $C$; `weight_two_spins`, the relation of the two weights to one averaged reading; `two_spin_invariant`, for two two-component systems, $C(C-2)=0$ and the projection on the label one; `total_label_projectors`, any finite number of candidate values; `invariant_commutes_generators`, `common_rotation_commutes_invariant`, that $C$ and every polynomial in it commute with the generators and with $e^{-i\theta\,u\cdot J}$. `total_generators_brackets`, that the total generators have the brackets of III.01.C03; `common_rotation_is_product`, that the product of the rotations of the single systems is $e^{-i\theta\,u\cdot J}$; `mean_constant_of_commute`, that the mean of a matrix commuting with $u\cdot J$ is unchanged by this rotation; `two_spin_values_occur`, that both values $0$ and $2$ occur; `two_spin_weight_in_state`, the mean of the projection in a state.)*

## The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$ | finite dimension; any state |
| product exactly when the two-by-two minors of the coefficients $\psi_{ij}$ vanish | pure states; any finite dimensions |
| the partial transpose of a separable state is positive | necessary only |
| $\lvert\varphi(C)\rvert\le2$ | commuting $A_1$, $A_2$; each $A_i$ commuting with each $B_j$; self-adjoint, squares one |
| the reduced dynamics is a state | a joint unitary evolution of a product state |

## Conditions and open points of chapter 4

**Conditional.** All statements are conditional on finite dimension and on composition by the tensor product. The statement on the weights of total labels is conditional, in addition, on the labels of III.01.C03 (III.04.C01).

**Not shown.**
- Infinite dimension.
- A necessary and sufficient criterion of entanglement for mixed states in arbitrary finite dimension (a negative eigenvalue of the partial transpose is sufficient, by III.04.T04).
- Laws for the reduced dynamics beyond its being a state: chapter 9.
- Identical systems: chapter 5.
