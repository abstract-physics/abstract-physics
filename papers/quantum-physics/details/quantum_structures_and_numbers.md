# Abstract quantum structures and numbers

**This chapter is partial.** What is supplied is the classification for commuting symmetric operators in finite dimension, the general form for one self-adjoint operator through a cited theorem, and particular cases. A general classification that places every kind of label — occupations, channels, topological labels — is not given.

**Results of Paper I restated here.** The chapter restates, with their proofs where short, the theorems of Paper I, chapter 14, with I.14.X01, and I.21.C01; each is marked with the identifier it has there.

**Premises of this chapter.**

- *(L1) An algebra with involution and a state.* Observables are elements of a complex algebra with an involution $x\mapsto x^*$; a state $\varphi$ is a linear functional with $\varphi(x^*x)\ge0$ and $\varphi(1)=1$. This is a selected realization.
- *(L2) Finite dimension*, for the theorems on joint labels. The algebra is then that of all matrices of one size, on which every state has the form $\varphi(Q)=\mathrm{Tr}(\rho Q)$ with exactly one positive semidefinite matrix $\rho$ of trace one; $\rho$ is also called the state. In infinite dimension the statements rest on the cited spectral theorem.

**Definitions.** In this paper a quantum number is not restricted to an integer attached to an individual particle. It may be a discrete spectral label, a continuous spectral parameter, a label of a representation, or an invariant of a quantum structure. Quantum numbers need not be intrinsic attributes of particles alone: the theory distinguishes those of matter, of spacetime, and of the coupling of the two.

**Known results.** The construction of the inner product space from a state is that of Gelfand and Naimark (1943) and Segal (1947). The spectral theorem (III.01.K01) is cited from Teschl (2009); see also Reed and Simon (1975, 1980). The decomposition into blocks and Schur's lemma (III.01.K02) are in Lang (2002). The ladder of III.01.C03 is the standard classification of the representations of the rotation algebra, and the vector of III.01.T06 is the vector of Bloch (1946).

## Where amplitudes, inner products and operators come from

**III.01.T01 (Theorem, the space of a state; restates I.14.T01; formal).** Under L1, with no norm assumed, there are a complete complex inner product space $\mathcal H_\varphi$ and a linear map $x\mapsto[x]$ of the algebra into it with dense image such that

$$\langle[x],[y]\rangle=\varphi(x^*y),\qquad\varphi(a)=\langle\Omega,[a]\rangle\ \text{with}\ \Omega=[1],\qquad\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle .$$

*Proof.* $(x,y)\mapsto\varphi(x^*y)$ is a positive semidefinite Hermitian form. By the Cauchy–Schwarz inequality its null vectors, those with $\varphi(x^*x)=0$, form a subspace; on the quotient the form is an inner product, and $\mathcal H_\varphi$ is the completion. The third relation is $\varphi(x^*ay)=\varphi((a^*x)^*y)$. ∎ *(Formal: `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left` and the statements of its module. This is the construction of Gelfand, Naimark and Segal.)*

Hence the inner product is not postulated: it is determined by the state. An *amplitude* is an inner product $\langle u,v\rangle$ of two vectors of this space; an *operator* is the action of an element $a$ on classes, $[y]\mapsto[ay]$. This is always well defined: for a null $y$, $\lVert[ay]\rVert^2=\langle[a^*ay],[y]\rangle\le\lVert[a^*ay]\rVert\,\lVert[y]\rVert=0$ *(formal: `action_well_defined`, `action_respects_classes`)*. Whether the operator is bounded depends on the algebra; for matrices it is. What is selected is L1; given L1, amplitudes, inner products and operators are constructed.

**III.01.D01 (Definition).** A *label* distinguishes reproducibly readable sectors of a specified compatible family of actions, that is, of actions that commute; such labels can serve as quantum numbers. A *scalar reading* returns a number on every state of its domain.

In finite dimension a label is a value attached to the range of a projection, and a mean $\mathrm{Tr}(\rho A)$ is a reading. The two differ in kind: a label names a sector; a reading has a value also on states that lie in no single sector.

## Joint labels, degeneracy and observability

**III.01.T02 (Theorem, joint labels of commuting operators; restates I.14.T02, I.14.T03; formal).** Under L2 let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ be self-adjoint, with distinct values $a_i$, distinct values $b_j$, and each family of projections complementary. If $A$ and $B$ commute:

1. every $P_i$ commutes with every $Q_j$, and the products $P_iQ_j$ are projections that annihilate one another and add to the identity; on the range of $P_iQ_j$ the operators have the values $a_i$, $b_j$;
2. *what is observable:* for a state $\rho$ the weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij}$ for every polynomial $p$: readings in $A$ and $B$ read these weights and nothing else;
3. *selection rule:* an operator commuting with $A$ and $B$ has no non-zero matrix element between different joint labels;
4. *conservation:* an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ leaves every weight unchanged;
5. *degeneracy and completeness:* the rank of $P_iQ_j$ is the degeneracy of the joint label; the family is complete when every non-zero $P_iQ_j$ has rank one, and then the joint label names the state up to a phase.

*Proof.* (1) $P_i$ is a polynomial in $A$, the Lagrange polynomial at $a_i$, and $Q_j$ one in $B$; polynomials in commuting operators commute. The rest is $P_iQ_jP_{i'}Q_{j'}=P_iP_{i'}Q_jQ_{j'}$. (2) Insert $1=\sum_{ij}P_iQ_j$; $\mathrm{Tr}(\rho P)\ge0$ for a projection. (3) $T$ commutes with the polynomials $P_i$, $Q_j$, so $P_iQ_jTP_{i'}Q_{j'}=TP_iQ_jP_{i'}Q_{j'}$. (4) $\mathrm{Tr}(U\rho U^{-1}P_iQ_j)=\mathrm{Tr}(\rho\,U^{-1}P_iQ_jU)$. (5) Two unit vectors in a range of dimension one differ by a phase. ∎ *(Formal: `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `different_labels_orthogonal`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `outcome_weight_nonneg`; `commutes_with_spectral_projection`, `spectral_projections_commute`, the commutations of item 1; `joint_projection_selfadjoint`, `joint_weights_sum_one`; `spectral_pow`, `joint_monomial`, `joint_monomial_expectation`, the mean of a monomial $A^rB^s$; `joint_polynomial`, `joint_polynomial_expectation`, the mean of a general polynomial; `operator_commutes_with_joint_projection`, that an operator commuting with $P_i$ and $Q_j$ commutes with $P_iQ_j$; `joint_eigenspace_is_range`, that a vector has the values $a_i$, $b_j$ exactly when $P_iQ_j$ leaves it unchanged, so that `complete_label_names_state_up_to_phase` applies to $P_iQ_j$ with the value one.)*

**III.01.X01 (Counterexample; restates I.14.X01; formal).** If $A$ and $B$ do not commute, joint labels do not resolve the space. Common eigenvectors may still exist on a proper subspace (formal: two matrices of size three that do not commute and share an eigenvector). For the two readings of one two-component system along directions that are neither parallel nor opposite, there is none: a common eigenvector would be annihilated by the commutator $2i\,M(u\times v)$, which is invertible. *(Formal: `noncommuting_with_joint_label`; `dirMatrix_bracket`, `dirMatrix_sq`, `cross_eq_zero_unit`, `no_common_eigenvector`, for the two-component system; `commute_of_spanning_common_eigenvectors`, `joint_labels_do_not_resolve`, the first sentence: operators with a spanning set of common eigenvectors commute.)*

## Continuous and mixed spectra

**III.01.T03 (Theorem, a label with continuous values; restates I.14.T04; formal).** For multiplication by the place on square-integrable functions of the line, no non-zero function is an eigenvector. What is read is a measurable set $M$ of values, with weight $\int_M|\psi|^2$. This weight is countably additive over disjoint sets, equals one for the whole line when $\lVert\psi\rVert=1$, and is zero for each single value.

*Proof.* If $x\,\psi(x)=c\,\psi(x)$ almost everywhere then $\psi=0$ almost everywhere off the point $c$, a null set, so $\psi=0$; the integral of $|\psi|^2$ over a set is countably additive and vanishes on null sets. ∎ *(Formal: `multiplication_no_eigenfunction`, `multiplication_ae`, `place_weight_properties`; `place_weight_whole_line`, that the weight of the whole line is one.)*

More generally, for multiplication by a real function $h$ on a $\sigma$-finite measure space, a number $a$ is an eigenvalue exactly when the level set $\{h=a\}$ has positive measure. *(Formal: `level_set_eigenfunction`, that a level set of positive measure gives an eigenfunction; `multiplication_no_eigenfunction_of_null_levels`, that there is none when every level set is null; `no_eigenfunction_of_null_level`, that $a$ is not an eigenvalue when the level set $\{h=a\}$ alone is null; `multiplication_eigenvalue_iff`, the criterion as stated, for a measurable $h$.)*

**III.01.K01 (Known result; cited).** A self-adjoint operator $H$ has a projection $E(B)$ for every measurable set $B$ of real values, additive over disjoint sets with $E(\mathbb R)=1$. The weight of $B$ in a unit vector $\psi$ is $\lVert E(B)\psi\rVert^2$. A value $\lambda$ has eigenvectors exactly when $E(\{\lambda\})\ne0$, and its multiplicity is the rank of that projection. *(The spectral theorem: Teschl, Theorem 3.7.)*

**III.01.T04 (Theorem, the three types and their exact criteria; restates I.14.T05 in items 2 and 3; formal in part).** Let $H$ be self-adjoint, $K$ the closed span of its eigenvectors and $P_K$ the projection on it.

1. For unit eigenvectors $e_i$ at pairwise different levels, $\sum_i|\langle e_i,\psi\rangle|^2\le\lVert\psi\rVert^2$: for a unit vector $\psi$ at most $n$ levels carry a weight of at least $1/n$, and only countably many carry any weight. (For a level of multiplicity greater than one, the weight is $\lVert P\psi\rVert^2$ with $P$ the projection on the level.)
2. The total weight of a unit vector on levels is $W(\psi)=\lVert P_K\psi\rVert^2$.
3. Define $H$ to be of *pure point* type when $K^\perp=0$ and of *pure continuous* type when $K=0$. Then, in terms of weights, the first holds exactly when every unit vector has $W=1$, the second exactly when every unit vector has $W=0$, and point and continuous parts coexist exactly when some unit vector has $0<W(\psi)<1$. These are the usual types, restated as conditions on a reading.

*(Formal: `atomic_weights_le`, `mixed_iff_partial_weight`, `all_weight_iff`, `no_weight_iff`, `heavy_levels_card`; `weighted_levels_countable`, that only countably many levels carry weight; the first and the last are formal for an operator defined on the whole space. For an unbounded $H$ item 1 is formal for an operator symmetric on its domain: `selfadjoint_symmetric_on_domain`, `eigenvectors_orthonormal_on_domain`, `atomic_weights_le_on_domain`, `heavy_levels_card_on_domain`, `weighted_levels_countable_on_domain`. `energy_type_criteria`, the three criteria of item 3 for $K$ the closed span of the eigenvectors of an operator with any domain. `point_weight_eq_sum`, that $\lVert P_K\psi\rVert^2$ is the sum of the weights, for an orthonormal family with closed span $K$. For a self-adjoint $H$ with its domain: `levelSpace`, `levelSpace_isClosed`, `levelSpace_hasOrthogonalProjection`, `levelSpaces_orthogonal`, that the eigenspaces are closed, have projections and are orthogonal for different levels; `selfadjoint_orthonormal_eigenvectors`, with `orthonormal_family_of_orthogonal_subspaces`, that the eigenvectors contain such a family, an orthonormal basis of each eigenspace being taken; `selfadjoint_level_weights_le` and `selfadjoint_level_weights_hasSum`, with `level_weights_hasSum`, that the weights $\lVert P\psi\rVert^2$ of levels of any multiplicity add to at most $\lVert\psi\rVert^2$ for finitely many levels and to $\lVert P_K\psi\rVert^2$ for all; `selfadjoint_heavy_levels_card`, `selfadjoint_weighted_levels_countable`, the two counts of item 1 for such levels. Cited, not formal: that the types of item 3 are the usual ones. That a vector of $K^\perp$ has a measure without atoms, and the further splitting of the continuous part, rest on III.01.K01.)*

**III.01.X02 (Example: the scale action leaves the type open; formal in part).** On square-integrable functions of $[0,1]$, with the scale action a multiple of the identity, three energies commute with it: $H_1e_n=n\,e_n$ on an orthonormal basis, purely discrete; $H_2\psi=x\psi$, purely continuous; $H_3$ equal to $-1$ on the first half and to $x$ on the second, mixed, with the level $-1$ of infinite multiplicity. For the unit vector $\sqrt3\,x$ the level $-1$ of $H_3$ carries the weight $\int_0^{1/2}3x^2dx=1/8$. *(Formal, for the unit vector and the weight $1/8$: `mixed_level_weight`.)*

Hence a scale action alone does not fix the spectral type of an energy; III.01.C02 shows the same for one instance of the second principle. A further datum decides the type; the next statements give two such data.

**III.01.C01 (Conditional theorem, finitely many levels below a threshold; formal for the count).** Let the space be an orthogonal sum of weight spaces with projections $P_k$, $\Pi_m=\sum_{|k|\le m}P_k$ of finite rank $d_m$. Let $H$ be the self-adjoint operator of a closed form $Q$ that is bounded below, and let $Q[\psi]\ge\sum_kw_k\lVert P_k\psi\rVert^2$ on the form domain, with $W_m=\inf\{w_k:|k|>m\}$. Then the number of levels of $H$ up to $E$, counted with multiplicity, is at most $d_m$ whenever $E<W_m$. If $W_m\to\infty$, the spectrum is purely discrete: the count, applied to the range of the spectral projection of $(-\infty,E]$, shows that this projection has finite rank for every $E$.

*Proof of the count.* Let $S$ be the span of the eigenvectors with levels up to $E$. They lie in the form domain, and those of different levels are orthogonal, so that $Q[\psi]=\langle\psi,H\psi\rangle\le E\lVert\psi\rVert^2$ on $S$. If $\psi\in S$ has $\Pi_m\psi=0$ then $Q[\psi]\ge W_m\lVert\psi\rVert^2>E\lVert\psi\rVert^2$ unless $\psi=0$. Hence $\Pi_m$ is injective on $S$, and $\dim S\le d_m$. ∎ *(Formal: `threshold_level_count`, `threshold_injective_on_low`. The step to spectral projections uses III.01.K01. This is a bound of the kind given by the min–max principle.)*

The cost $w_k$ is a constitutive input, for instance a stored energy quadratic in the weight, $w_k=\alpha k^2$. For the energy $\sum_kw_kP_k$ with a bounded cost $w_k$, such as $k^2/(1+k^2)$, and infinitely many non-zero weight spaces, infinitely many levels, counted with multiplicity, lie in one window: the conclusion depends on the cost and not on the scale action. *(Formal, as a statement on the numbers $w_k$: `bounded_cost_window_general`, for every bounded cost; `bounded_cost_window`, for $k^2/(1+k^2)$ on all integers $k$. `weighted_sum_level`: a vector of the weight space $j$ is an eigenvector of $\sum_kw_kP_k$ with the value $w_j$, for sums over finitely many weights; `weighted_infinite_sum_level`, the same for the infinite sum, which converges on such a vector.)*

**III.01.C02 (Conditional theorem, one identity, two spectra; the spectrum by a cited step; formal in part).** Let $A\psi=\psi'+\tanh x\,\psi$ and $A^*\phi=-\phi'+\tanh x\,\phi$. Then

$$A^*A=-\partial_x^2+1-2\,\mathrm{sech}^2x,\qquad AA^*=-\partial_x^2+1 .$$

Here $X=\tanh x$ satisfies $X'+X^2=1$: the second principle with a constant source. $A\psi=0$ has the square-integrable solution $\mathrm{sech}\,x$; $A^*\phi=0$ has none. Hence $AA^*$ has a purely continuous spectrum $[1,\infty)$ and no level, while $A^*A$ has one simple level at zero and the same continuous spectrum.

*Proof.* The two products follow from $\tanh'=\mathrm{sech}^2=1-\tanh^2$. $A\psi=0$ gives $\psi=C\,\mathrm{sech}\,x$; $A^*\phi=0$ gives $\phi=C\cosh x$. Since $\langle A^*A\psi,\psi\rangle=\lVert A\psi\rVert^2$, the kernel of $A^*A$ is that of $A$. $A(A^*A)=(AA^*)A$ carries the rest of the spectrum of one to the other. ∎ *(Formal: `factorization`, `partner_factorization`, for the general identity of the factorization; `hasDerivAt_tanh_real`, `tanh_sq_eq`, `factor_product_first`, `factor_product_second`, the two products at a point where the function is twice differentiable; `tanh_second_core_form`; `factor_kernel`, `sech_in_kernel`, the solutions of $A\psi=0$; `partner_kernel_trivial`, that $A^*\phi=0$ has no square-integrable solution other than zero. `sech_square_integrable`, that $\mathrm{sech}\,x$ is square-integrable; `kernel_of_product_is_kernel`, that the kernel of $A^*A$ is that of $A$, from $\langle A^*A\psi,\psi\rangle=\lVert A\psi\rVert^2$. That identity on the domain and the relation $A(A^*A)=(AA^*)A$ on the domains are by hand. The unitary equivalence on the complement of the bound state uses the polar decomposition of a closed operator, cited.)*

This is the known pair of partner operators obtained by exchanging two first-order factors (the transformation of Darboux (1882)). One generation identity gives a continuous spectrum in one order of the two factors and a mixed one in the other. The choice of the constant source and of which product is the energy are conditions of the model.

## Labels from a symmetry

**III.01.K02 (Known result; cited).** A family of operators on a complex space of finite dimension, closed under adjoints, decomposes the space into blocks $V_\lambda\otimes M_\lambda$, one for each class $\lambda$ of irreducible action that occurs. The *label of a representation* is $\lambda$; $\dim M_\lambda$ is its multiplicity. *(The decomposition of a completely reducible action; Schur's lemma.)*

**III.01.T05 (Theorem; restates I.14.T06; formal).** If a projection $P$ commutes with every operator of a family and $CP=cP$, every operator of the family maps the range of $P$ into itself and $C$ keeps the value $c$ there.

*Proof.* $TP=PT$ gives $T(Pv)=P(Tv)$, which is in the range of $P$, and $C\,TP=CP\,T=c\,PT=c\,TP$. ∎ *(Formal: `label_of_block`.)*

**III.01.C03 (Conditional theorem, the ladder; three generators with the bracket of rotations; formal in its identities).** *(Proof: Appendix M.4.)* Let $J_1,J_2,J_3$ be self-adjoint on a non-zero complex space of finite dimension, with $[J_1,J_2]=iJ_3$ and cyclically, acting irreducibly. Then there is an integer $n\ge0$ such that the values of $J_3$ are $s,s-1,\dots,-s$ with $s=n/2$, each once; the space has dimension $n+1$; and $J_1^2+J_2^2+J_3^2=s(s+1)$. Every $n\ge0$ occurs, and two such actions with the same $n$ are unitarily equivalent.

*Proof (outline).* With $J_\pm=J_1\pm iJ_2$: $[J_3,J_\pm]=\pm J_\pm$, so $J_\pm$ shift the value of $J_3$ by one. Take $v_0$ with the largest value $s$, so $J_+v_0=0$, and $v_k=J_-^kv_0$. Then $J_3v_k=(s-k)v_k$, $J_+v_k=k(2s-k+1)v_{k-1}$ and $\lVert v_{k+1}\rVert^2=(k+1)(2s-k)\lVert v_k\rVert^2$. In finite dimension some $v_{n+1}=0$ with $v_n\ne0$, which forces $2s=n$. The span of the $v_k$ is invariant, hence it is the whole space. *Existence:* for each $n$ define the three operators on a space with basis $v_0,\dots,v_n$ by these formulas and verify the brackets; take the $v_k$ orthogonal with $\lVert v_0\rVert=1$ and $\lVert v_{k+1}\rVert^2=(k+1)(n-k)\lVert v_k\rVert^2$, so that $J_+=J_-^*$ and the three $J_i$ are self-adjoint; an invariant subspace other than zero contains an eigenvector of $J_3$, hence some $v_k$, hence all of them, so the action is irreducible. *Uniqueness:* the map sending the normalized $v_k$ of one action to those of another is unitary and intertwines them, the coefficients being fixed by $n$. ∎ *(Formal: `ladder_bracket`, `ladder_weight_raise`, `ladder_weight_lower`, `ladder_quadratic_invariant`, `ladder_terminates`, `sum_sq_weights`: the identities of the coefficients. The argument from irreducibility, the restriction to the finite space, the self-adjointness and the irreducibility of the constructed action, and the unitary equivalence are by hand.)*

The label $s$ is a label of the representation. In the theory this is *abstract spin*: a representation of the bracket of three generators on an internal space. The relations contain no space, and they do not say which internal axis belongs to which direction of space; no axis, sense or direction in space is implied.

**III.01.T06 (Theorem, a discrete label with its continuous object; two components; formal).** *Conditions.* For a real vector $u$ with components in an oriented orthonormal basis let $M(u)=u_x\sigma_x+u_y\sigma_y+u_z\sigma_z$, the traceless self-adjoint two-by-two matrix of $u$, with $\sigma_x$, $\sigma_y$, $\sigma_z$ the three matrices of Pauli. Then $M(u)M(v)=(u\cdot v)\,1+i\,M(u\times v)$, so $S(u)=M(u)/2$ satisfies $[S(u),S(v)]=i\,S(u\times v)$; for a unit $u$ the readings of $M(u)$ are $+1$ and $-1$; $(1+M(u))/2$ is a projection of trace one in which the mean of $M(v)$ is $u\cdot v$; and every self-adjoint projection of trace one is $(1+M(u))/2$ for exactly one unit $u$. The projection thus determines the direction; the two weights of a reading along one fixed axis do not. *(Formal: `dirMatrix_mul`, `dirMatrix_bracket`; `direction_state`, that $(1+M(u))/2$ is a projection of trace one on which $M(u)$ reads $+1$, and `direction_state_minus` for $-1$; `state_hermitian`, that it is self-adjoint; `state_reading`, the mean; `state_of_vector_of_state`, `projection_vector_unit`, `vector_of_state_of_vector`, `dirMatrix_injective`, that every such projection arises from exactly one unit vector; `state_purity`, the purity of a state from the length of its vector; `turning_generator_bracket`, the same bracket for the generators of turnings of space. `axis_weights_do_not_fix_direction`, two unit vectors with the same component along an axis.)*

Thus, for this label, the discrete readings (two values) and a continuous object (a unit vector, read back from the means) coexist; on pure states the direction and the means of $M(v)$ for three independent $v$ determine each other (the two weights of a reading along one axis do not determine the direction). For other labels no continuous object is given here.

**III.01.C04 (Conditional theorem, the weights of a scale action; restates I.21.C01; formal).** *(Proof: as for I.21.C01 of Paper I.)* Let $F(r)=\sum_{k\in s}r^kP_k$ be a family of matrices over a field of characteristic zero, $s$ a finite set of integers, with $F(rt)=F(r)F(t)$ on an infinite set of non-zero ratios and $F(1)=1$. Here $r$ and $t$ range independently over that set; a projection is an idempotent, orthogonal when the ratios are real and the $F(r)$ are self-adjoint. Then the $P_k$ are complementary projections and the generator is $\sum_kkP_k$. The integrality of the exponents is part of the assumed form; the conclusion concerns the projections and the generator. *(Formal: `projections_of_composition_on`, `sum_projections_of_unit`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`; `scaleGenerator_is_derivative`, the generator as $r\,dF/dr$ at $r=1$, for real matrices, and `scaleGenerator_is_formal_derivative`, the same as the formal derivative over any field, where the exponents are first shifted to natural numbers; `scale_projections_selfadjoint`, that the projections are orthogonal when the ratios are real and the $F(r)$ are self-adjoint.)*

The weights $k$ are the labels of the representations of the scale action: quantum numbers of scale, in the theory's classification among those of spacetime.

## The additive label of a composite

**III.01.T07 (Theorem; formal).** If $Q_1u=q_1u$ and $Q_2v=q_2v$ then $(Q_1\otimes1+1\otimes Q_2)(u\otimes v)=(q_1+q_2)\,u\otimes v$. *(The proof is by substitution.)* *(Formal: `label_of_product`.)*

Charge-like labels of a composite add because the generator on a product is the sum of the generators.

## The equations of chapter 1, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$ | any algebra with involution and state |
| joint labels; $\langle p(A,B)\rangle=\sum p(a_i,b_j)w_{ij}$ | commuting self-adjoint operators; finite dimension |
| weight of a set of values $\lVert E(B)\psi\rVert^2$ | one self-adjoint operator; the cited theorem |
| the number of levels up to $E$ is at most $d_m$ for $E<W_m$ | a cost bounded below by the weights; finite rank of the low weights |
| values $s,\dots,-s$; $s(s+1)$ | an irreducible action of the bracket in finite dimension |

**Domains of operators.** In finite dimension every operator is defined everywhere. For the unbounded operators of Appendix A.1 (Continuous and mixed spectra) the domains are the usual ones: twice weakly differentiable functions for the two products of III.01.C02.

## Conditions and open points of chapter 1

**Conditional.** The following are conditional: finitely many levels below a threshold, on a cost (III.01.C01); a continuous and a mixed spectrum from one factorized action, in one model (III.01.C02); the ladder, on irreducibility in finite dimension (III.01.C03); and the projections and the generator of a scale action with integral exponents, on the composition law (III.01.C04).

**Representability alone.** The classes of quantum numbers — of matter, of spacetime, of coupling — are definitions; this chapter places the scale weights among them and derives nothing from the classification.

**Not shown.**
- A general classification of labels with each kind placed: occupations (chapter 5), channels, topological labels.
- Joint labels of commuting operators with continuous spectra, beyond the cited theorem.
- A continuous object for labels other than the two-valued one.
- Which representation, and of what size, a physical system carries: data, not deduced.
