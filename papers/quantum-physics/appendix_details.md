# Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

## A.0 Energy and momentum as readings of frequency and wave number

### The two principles and the bridge

- **A0.** Two distinct actions on one object have equivalent outcomes: $AG\doteq BG$, $A\ne B$.
- **A1.** $\mathcal L(X)+\mathcal R(X^2)=K$, with a source $K$ given independently.

**The bridge (I.02.T02).** If $D$ obeys the product rule and $DG=BG$, then $D^2G=(DB+B^2)G$, with no inverse of $G$. *Proof.* $D(BG)=D(B)G+B\,BG$. ∎

In this paper the bridge applies to the stationary amplitude, with source $(V-E)/b$, $b$ the kinetic coefficient of the equation, independent of the amplitude for a given $E$ (III.02.T10); the amplitude of the statistical route (III.02.T08); the generator of an evolution, $X=-iH/\hbar$, where the source is defined from $H$ and the relation organizes without predicting (III.07.T03); the factorized action of III.01.C02, with a constant source. The test of the theory is applied throughout: a source defined after the object supplies no prediction.

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

### Observables, readings, states

- An *observable* is an element of an algebra with involution; a *state* is a positive normalized linear functional on it; the *covariance* is $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ with $X_c=X-\varphi(X)$ (I.13.D01).
- A *reading* is a map from states to values, with a unit and a reference (I.08.D02). A *label* names a sector (III.01.D01).
- $|\Gamma(X,Y)|^2\le\Gamma(X,X)\Gamma(Y,Y)$: the form $\Gamma$ is positive semidefinite and Hermitian. This is used in III.02.T07.
- The covariance of sums is the sum of covariances; the variance of the mean of $N$ uncorrelated terms of variance $\sigma^2$ is $\sigma^2/N$ (I.13.T01). This is used in III.03.T02.

### Composition and aggregation

- Actions compose associatively wherever the composites are defined (I.01.T01). Actions on different members of a product commute (I.03.T02).
- If the evolution of a sum is the product of the evolutions of its terms at all times, the terms commute (I.03.T06); this is used in III.07.T04. *Proof.* $U(s+t)V(s+t)$ equals $U(s)V(s)U(t)V(t)$ and $U(s)U(t)V(s)V(t)$; cancel. ∎
- An evolution has a reduced evolution on a reading exactly when equal readings stay equal (I.16.T01). This is used in III.04.T06: a reduced dynamics need not compose.
- Marginals do not fix a joint reading (I.17.X01); the statement is restated as III.10.X01.

### Action functionals

A closed response on a linear space of histories is the differential of the functional given by its radial integral, and stationarity under variations with vanishing ends is the original equation (I.04.T06, I.05.T06). This construction is used for the scalar field (III.06.C01) and the gauge field (III.06.C03), where its steps are carried out for the response named there; the wave functional is given, and its variation is computed directly (III.02.C01).

### Spectra

The spectral theorem and the unitary group of a self-adjoint operator are cited (III.01.K01; Teschl (2009), Theorems 3.7 and 5.1). Everything proved in this paper about unbounded operators is either on an explicit domain (III.02.T07, III.07.T01) or reduces by a closed form to these two theorems (III.02.C02, III.07.C02); further cited theorems are used and are listed in Appendix L.1 (among them the polar decomposition, the min–max principle for the eigenvalues of forms, the passage from convergence of resolvents to convergence of groups, and the Fourier transform).

### The realizations selected in this paper

<!-- caption: Selected realizations, where they enter and what they are selected for -->

| Realization | Where | What it is selected for |
|---|---|---|
| an algebra with involution and a state; the space of the state | chapter 1 | amplitudes, inner products, operators |
| matrices of finite size with the trace | chapters 1 (joint labels), 3, 4, 8, 9 | weights, updates, restriction, entropy |
| square-integrable functions with multiplication and differentiation | chapters 1, 2 | continuous labels; the wave equation |
| the tensor product for distinguishable systems | chapters 3 (III.03.T02, III.03.C02), 4, 9 | composition |
| the symmetric and the antisymmetric sector; occupations | chapter 5 | identical systems |
| the space of all numbers of particles (the Fock space) with mode operators | chapters 5, 6, 7, 10 | a variable number; fields |
| a closed form and its self-adjoint operator | chapters 2, 7 | generators |

Each of these is a selection. Other realizations are not excluded, and none is deduced from the two principles.

The premises of a chapter are labelled by a letter and a number (L1, W1, R1, T1, X1, F1, N1, E1, H1, O1); these letters are not the classes in the identifiers of the statements, and a label refers to its own chapter unless another is named.

### Clocks, geometry, and the classical calibrations

- *Time.* There is one parameter of evolution; this is a selection under a condition (I.09.C01). For a process and a clock that are matched, the reading of time between two of its events and its reading of frequency in two descriptions related by the kinematic family satisfy $dt_2/\omega_2=dt_1/\omega_1$; here $\omega$ is the frequency of the pair $(\omega,\mathbf k)$ of the process in each description, not that of one oscillation seen by two clocks (II.02.C03).
- *Frequency and wave number* are the dual pair defined by a phase (II.02.T05; I.12.T02). In the hyperbolic branch of the kinematics $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (II.02.T05); this is the relation of the free field of III.06.C01.
- *The action constant* $a$ (also written $\hbar$) converts frequency and wave number into energy and momentum, $E=a\omega$, $\mathbf p=a\mathbf k$ (readings used in this paper; at rest they are those of I.08.D03). Mass is the reading $m=a^2/2b$ of the wave functional (III.02.C01). It is the inertia at rest $a/\omega''(0)$ of I.08.D03 for the branch $a\omega=b|\mathbf k|^2+V$, as $a\omega_0/c_*^2$ is for the branch $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (I.08.C01).
- *Classical mechanics as a calibration.* For $H=p^2/2m+V$ the classical equations are $\dot q=p/m$, $\dot p=-V'(q)$ (II.05.T01); the equations of the means in III.02.T05 are compared with them. The Hamilton–Jacobi equation $\partial_ts+(\partial_xs)^2/2m+V=0$ (II.04.T05) is what the phase equation of III.02.T08 becomes without its last term.
- *The classical field.* $\mathbf E=-\nabla\Phi-\partial_t\mathbf A_s$, $\mathbf B=\nabla\times\mathbf A_s$ (Paper II, chapter 6, premise E2; the two identities that follow are II.06.T02); the covariant derivative of III.06.T03 with one component has these as its field strength.
- *Classical statistics.* For weights on finitely many levels, the Gibbs weights are those of largest entropy at their mean energy (II.08.C01); a step with unit row and column sums does not lower the entropy (II.10.T02); the proof by concavity is given where it is used, in III.09.T02. Jumps with rates in detailed balance have non-negative entropy production (II.08.C02); the proof is given in III.09.C02.
- *Fields.* For commuting derivatives and a potential, the field strength satisfies the cyclic identity (I.07.T03); III.06.T03 gives the field strength as a commutator; the cyclic identity then follows from the Jacobi identity of the commutator.

No quantum–classical correspondence is claimed by these calibrations. The systematic comparison is the subject of Paper IV, chapter 3.

### The equations of chapter 0, with their domains and conditions

The equations and their domains are those of the chapters cited. The relation $E=a\omega$, $\mathbf p=a\mathbf k$ is the definition of the two readings energy and momentum, with the action constant $a$ as the constant of conversion; it asserts nothing to be proved and has no identifier.

### Conditions and open points of chapter 0

**What a reader needs from the other papers.** From Paper I the reader needs the longer proofs behind I.04.T06 and Paper I, chapter 9, and the proofs of I.15.T03, I.15.T05, I.15.T06 and I.21.C01, to which the chapters refer. From Paper II no proof is needed; the relations used are restated above, those of the two configurations (II.02.C04, II.03.T06, II.03.T07) where they are used, in Appendix A.6 (The free equations on a configuration of the spacetime–scale model), and the three arguments taken from it (the converse of stationarity, the entropy under a mixing step, entropy production under detailed balance) are given in the chapters where they are used.

**What is reserved.** The systematic relation of quantum and classical descriptions, the comparison with independent statistical laws, and maps between discrete and continuous descriptions are the subject of Paper IV.

## A.1 States, operators and quantum numbers

**This chapter is partial.** What is supplied is the classification for commuting symmetric operators in finite dimension, the general form for one self-adjoint operator through a cited theorem, and particular cases. A general classification that places every kind of label — occupations, channels, topological labels — is not given.

**Results of Paper I restated here.** The chapter restates, with their proofs where short, the theorems of Paper I, chapter 14, with I.14.X01, and I.21.C01; each is marked with the identifier it has there.

**Premises of this chapter.**

- *(L1) An algebra with involution and a state.* Observables are elements of a complex algebra with an involution $x\mapsto x^*$; a state $\varphi$ is a linear functional with $\varphi(x^*x)\ge0$ and $\varphi(1)=1$. This is a selected realization.
- *(L2) Finite dimension*, for the theorems on joint labels. The algebra is then that of all matrices of one size, on which every state has the form $\varphi(Q)=\mathrm{Tr}(\rho Q)$ with exactly one positive semidefinite matrix $\rho$ of trace one; $\rho$ is also called the state. In infinite dimension the statements rest on the cited spectral theorem.

**Definitions.** In this paper a quantum number is not restricted to an integer attached to an individual particle. It may be a discrete spectral label, a continuous spectral parameter, a label of a representation, or an invariant of a quantum structure. Quantum numbers need not be intrinsic attributes of particles alone: the theory distinguishes those of matter, of spacetime, and of the coupling of the two.

**Known results.** The construction of the inner product space from a state is that of Gelfand and Naimark (1943) and Segal (1947). The spectral theorem (III.01.K01) is cited from Teschl (2009); see also Reed and Simon (1975, 1980). The decomposition into blocks and Schur's lemma (III.01.K02) are in Lang (2002). The ladder of III.01.C03 is the standard classification of the representations of the rotation algebra, and the vector of III.01.T06 is the vector of Bloch (1946).

### Where amplitudes, inner products and operators come from

**III.01.T01 (Theorem, the space of a state; restates I.14.T01; formal).** Under L1, with no norm assumed, there are a complete complex inner product space $\mathcal H_\varphi$ and a linear map $x\mapsto[x]$ of the algebra into it with dense image such that

$$\langle[x],[y]\rangle=\varphi(x^*y),\qquad\varphi(a)=\langle\Omega,[a]\rangle\ \text{with}\ \Omega=[1],\qquad\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle .$$

*Proof.* $(x,y)\mapsto\varphi(x^*y)$ is a positive semidefinite Hermitian form. By the Cauchy–Schwarz inequality its null vectors, those with $\varphi(x^*x)=0$, form a subspace; on the quotient the form is an inner product, and $\mathcal H_\varphi$ is the completion. The third relation is $\varphi(x^*ay)=\varphi((a^*x)^*y)$. ∎ *(Formal: `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left` and the statements of its module. This is the construction of Gelfand, Naimark and Segal.)*

Hence the inner product is not postulated: it is determined by the state. An *amplitude* is an inner product $\langle u,v\rangle$ of two vectors of this space; an *operator* is the action of an element $a$ on classes, $[y]\mapsto[ay]$. This is always well defined: for a null $y$, $\lVert[ay]\rVert^2=\langle[a^*ay],[y]\rangle\le\lVert[a^*ay]\rVert\,\lVert[y]\rVert=0$ *(formal: `action_well_defined`, `action_respects_classes`)*. Whether the operator is bounded depends on the algebra; for matrices it is. What is selected is L1; given L1, amplitudes, inner products and operators are constructed.

**III.01.D01 (Definition).** A *label* distinguishes reproducibly readable sectors of a specified compatible family of actions, that is, of actions that commute; such labels can serve as quantum numbers. A *scalar reading* returns a number on every state of its domain.

In finite dimension a label is a value attached to the range of a projection, and a mean $\mathrm{Tr}(\rho A)$ is a reading. The two differ in kind: a label names a sector; a reading has a value also on states that lie in no single sector.

### Joint labels, degeneracy and observability

**III.01.T02 (Theorem, joint labels of commuting operators; restates I.14.T02, I.14.T03; formal).** Under L2 let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ be self-adjoint, with distinct values $a_i$, distinct values $b_j$, and each family of projections complementary. If $A$ and $B$ commute:

1. every $P_i$ commutes with every $Q_j$, and the products $P_iQ_j$ are projections that annihilate one another and add to the identity; on the range of $P_iQ_j$ the operators have the values $a_i$, $b_j$;
2. *what is observable:* for a state $\rho$ the weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij}$ for every polynomial $p$: readings in $A$ and $B$ read these weights and nothing else;
3. *selection rule:* an operator commuting with $A$ and $B$ has no non-zero matrix element between different joint labels;
4. *conservation:* an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ leaves every weight unchanged;
5. *degeneracy and completeness:* the rank of $P_iQ_j$ is the degeneracy of the joint label; the family is complete when every non-zero $P_iQ_j$ has rank one, and then the joint label names the state up to a phase.

*Proof.* (1) $P_i$ is a polynomial in $A$, the Lagrange polynomial at $a_i$, and $Q_j$ one in $B$; polynomials in commuting operators commute. The rest is $P_iQ_jP_{i'}Q_{j'}=P_iP_{i'}Q_jQ_{j'}$. (2) Insert $1=\sum_{ij}P_iQ_j$; $\mathrm{Tr}(\rho P)\ge0$ for a projection. (3) $T$ commutes with the polynomials $P_i$, $Q_j$, so $P_iQ_jTP_{i'}Q_{j'}=TP_iQ_jP_{i'}Q_{j'}$. (4) $\mathrm{Tr}(U\rho U^{-1}P_iQ_j)=\mathrm{Tr}(\rho\,U^{-1}P_iQ_jU)$. (5) Two unit vectors in a range of dimension one differ by a phase. ∎ *(Formal: `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `different_labels_orthogonal`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `outcome_weight_nonneg`; `commutes_with_spectral_projection`, `spectral_projections_commute`, the commutations of item 1; `joint_projection_selfadjoint`, `joint_weights_sum_one`; `spectral_pow`, `joint_monomial`, `joint_monomial_expectation`, the mean of a monomial $A^rB^s$; `joint_polynomial`, `joint_polynomial_expectation`, the mean of a general polynomial; `operator_commutes_with_joint_projection`, that an operator commuting with $P_i$ and $Q_j$ commutes with $P_iQ_j$; `joint_eigenspace_is_range`, that a vector has the values $a_i$, $b_j$ exactly when $P_iQ_j$ leaves it unchanged, so that `complete_label_names_state_up_to_phase` applies to $P_iQ_j$ with the value one.)*

**III.01.X01 (Counterexample; restates I.14.X01; formal).** If $A$ and $B$ do not commute, joint labels do not resolve the space. Common eigenvectors may still exist on a proper subspace (formal: two matrices of size three that do not commute and share an eigenvector). For the two readings of one two-component system along directions that are neither parallel nor opposite, there is none: a common eigenvector would be annihilated by the commutator $2i\,M(u\times v)$, which is invertible. *(Formal: `noncommuting_with_joint_label`; `dirMatrix_bracket`, `dirMatrix_sq`, `cross_eq_zero_unit`, `no_common_eigenvector`, for the two-component system; `commute_of_spanning_common_eigenvectors`, `joint_labels_do_not_resolve`, the first sentence: operators with a spanning set of common eigenvectors commute.)*

### Continuous and mixed spectra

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

### Labels from a symmetry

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

### The additive label of a composite

**III.01.T07 (Theorem; formal).** If $Q_1u=q_1u$ and $Q_2v=q_2v$ then $(Q_1\otimes1+1\otimes Q_2)(u\otimes v)=(q_1+q_2)\,u\otimes v$. *(The proof is by substitution.)* *(Formal: `label_of_product`.)*

Charge-like labels of a composite add because the generator on a product is the sum of the generators.

### The equations of chapter 1, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$ | any algebra with involution and state |
| joint labels; $\langle p(A,B)\rangle=\sum p(a_i,b_j)w_{ij}$ | commuting self-adjoint operators; finite dimension |
| weight of a set of values $\lVert E(B)\psi\rVert^2$ | one self-adjoint operator; the cited theorem |
| the number of levels up to $E$ is at most $d_m$ for $E<W_m$ | a cost bounded below by the weights; finite rank of the low weights |
| values $s,\dots,-s$; $s(s+1)$ | an irreducible action of the bracket in finite dimension |

**Domains of operators.** In finite dimension every operator is defined everywhere. For the unbounded operators of Appendix A.1 (Continuous and mixed spectra) the domains are the usual ones: twice weakly differentiable functions for the two products of III.01.C02.

### Conditions and open points of chapter 1

**Conditional.** The following are conditional: finitely many levels below a threshold, on a cost (III.01.C01); a continuous and a mixed spectrum from one factorized action, in one model (III.01.C02); the ladder, on irreducibility in finite dimension (III.01.C03); and the projections and the generator of a scale action with integral exponents, on the composition law (III.01.C04).

**Representability alone.** The classes of quantum numbers — of matter, of spacetime, of coupling — are definitions; this chapter places the scale weights among them and derives nothing from the classification.

**Not shown.**
- A general classification of labels with each kind placed: occupations (chapter 5), channels, topological labels.
- Joint labels of commuting operators with continuous spectra, beyond the cited theorem.
- A continuous object for labels other than the two-valued one.
- Which representation, and of what size, a physical system carries: data, not deduced.

## A.2 Wave mechanics

**Results used.** The chapter uses the space of a state and the covariance (III.01.T01; Paper I, chapter 13), the spectral theorem and joint labels (III.01.K01, III.01.T02), the stationarity of an action functional (as in I.05.T06, with the variation carried out here), and the bridge to the second principle (I.02.T02).

**Premises of this chapter.**

- *(W1) The wave functional.* For a complex function $\psi$ of place and time,
$$S_\psi=\int\Big[\frac{ia}{2}\big(\psi^*\partial_t\psi-\psi\,\partial_t\psi^*\big)-b\,|\nabla\psi|^2-V|\psi|^2\Big]d^dx\,dt,$$
with two real constants $a>0$, $b>0$ and a real function $V$. It is one added functional, a constitutive choice. No relation between frequency and wave number is assumed, and no velocity is used.
- *(W2) The operator realization.* Position and momentum as elements $Q$, $P$ of an algebra with $[Q,P]=ia$, and an energy $H=P^2/2m+V(Q)$.
- *(W3) The potential*, for the statements on domains: measurable and independent of time, with $0\le V\le v$ almost everywhere.

**Constants.** $a$ is the *action constant*; in established notation it is $\hbar$. $m=a^2/2b$. Whether $a$ is one constant for all systems, and what its value is, depends on a correspondence of measurement and parameter that has not been derived.

**Known results.** The stationary wave equation is that of Schrödinger (1926a) and the equation with time that of Schrödinger (1926b). The unitary group of a self-adjoint generator is the theorem of Stone (1932); self-adjointness with a potential is treated in Kato (1951) and Reed and Simon (1975, 1980). The equations of the means (III.02.T05) are those of Ehrenfest (1927); the uncertainty relation (III.02.T07) is that of Heisenberg (1927) in the form of Robertson (1929) and, with the term of the real part, Schrödinger (1930); the pair of statistical equations of III.02.T08 is the form of Madelung (1927).

### The wave equation

**III.02.C01 (Conditional theorem, the wave equation from the functional; under W1; formal in part).** *Conditions.* $\psi$ is once continuously differentiable in time and twice in space, and $V$ is continuous; for a measurable $V$ with $V$ and $V\lvert\psi\rvert^2$ locally integrable (then $V\psi$ is locally integrable too) and a wave with locally square-integrable first derivatives the equation holds in the weak sense, against smooth variations of compact support. $S_\psi$ is stationary under variations with vanishing boundary terms exactly when

$$ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi .$$

*Proof.* Treat $\psi^*$ and $\psi$ as independent. The change of the integrand under $\psi^*\to\psi^*+e$ is $e\,(ia\,\partial_t\psi+b\nabla^2\psi-V\psi)$ plus a time derivative and a divergence: for the first term, $\frac{ia}2(e\,\partial_t\psi-\psi\,\partial_te)=ia\,e\,\partial_t\psi-\partial_t(\frac{ia}2e\psi)$; for the second, $-b\nabla e\cdot\nabla\psi=b\,e\nabla^2\psi-b\nabla\cdot(e\nabla\psi)$. Conversely, if $\int e\,R=0$ for all smooth $e$ of compact support, with $R$ continuous, then $R=0$; independence of $\psi$ and $\psi^*$ means that both $e$ and $ie$ are used. ∎ *(Formal: `wave_action_variation`, `waveDensity_expansion`, `firstVariation_divergence_form`, `schrodinger_iff`, `mass_coefficient`, for values at a point; `wave_variations_determine_equation`, that $R=0$ when $\int e\,R=0$ for all $e$. The integral with its boundary terms, and the weak form for a measurable potential, are by hand.)*

With $a=\hbar$ and $b=\hbar^2/2m$ this is the Schrödinger equation of one scalar particle. It is an instance of the first principle: $ia\,\partial_t$ and $-b\,\nabla^2+V$ are two different actions on histories (on a history that does not depend on time the first gives zero, the second in general does not), and they agree exactly on the solutions.

**III.02.T02 (Theorem, the relation of frequency and wave number as a result; formal).** A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ with non-zero amplitude solves the equation with constant $V$ exactly when $a\omega=b|\mathbf k|^2+V$. With the readings $E=a\omega$, $\mathbf p=a\mathbf k$ and $V=0$: $E=|\mathbf p|^2/2m$. *(Formal: `mode_time_derivative`, `mode_space_derivative`, `mode_space_second_derivative`, `mode_solves_iff`, for the mode `planeMode` in any finite number of dimensions; `mode_dispersion`, `generators_on_mode`; `free_energy_momentum_general`, the last relation in any finite number of dimensions, and `free_energy_momentum`, in three; `free_mode_solves_iff`, that for $V=0$ a mode solves the equation exactly when $E=|\mathbf p|^2/2m$.)*

**III.02.T03 (Theorem, superposition; formal in part).** The equation is linear: sums and complex multiples of solutions are solutions. For $V=0$ every square-integrable initial function is a superposition $(2\pi)^{-d/2}\int\widehat\psi_0(\mathbf k)\,e^{i(\mathbf k\cdot\mathbf x-\omega(\mathbf k)t)}d\mathbf k$ of the modes of III.02.T02. *(Linearity is immediate; the second statement is the Fourier transform, cited. The integral converges in the mean, and for a general square-integrable $\psi_0$ the superposition is a solution in the weak sense, with all derivatives carried to the test function: the integrals over bounded sets of $\mathbf k$ are solutions and converge in the mean, uniformly in time.)* *(Formal, linearity: `wave_superposition_functions`, for functions with the derivatives of the equation, in any finite number of space dimensions; `schrodinger_superposition`, with the derivatives as values. The weak sense is by hand.)*

**III.02.T04 (Theorem, local conservation; formal).** Under W1, in which $a\ne0$ and $a$, $b$, $V$ are real, on solutions once continuously differentiable in time and twice in space,

$$\partial_t|\psi|^2+\nabla\cdot\mathbf j=0,\qquad\mathbf j=\frac{2b}{a}\,\mathrm{Im}\big(\psi^*\nabla\psi\big).$$

*Proof.* $ia\,\partial_t(\psi^*\psi)=\psi^*(-b\nabla^2\psi+V\psi)-\psi(-b\nabla^2\psi^*+V\psi^*)=-b\,\nabla\cdot(\psi^*\nabla\psi-\psi\nabla\psi^*)$. ∎ *(Formal: `local_conservation_functions`, the statement for functions in any finite number of space dimensions, with the derivatives of $|\psi|^2$ and of the components of $\mathbf j$; `schrodinger_continuity`, for derivations in one dimension; `flux_divergence`, `amplitude_conservation`, for values at a point.)*

### The operator and the conservation of the norm

**III.02.C02 (Conditional theorem, the operator and its domain; under W3; formal in its abstract steps, with the spectral theorem cited).** On square-integrable functions of $\mathbb R^d$ let $H_0=-b\nabla^2$. The form $q[\psi]=b\int|\mathbf k|^2|\widehat\psi|^2d\mathbf k+\int V|\psi|^2d\mathbf x$ is closed, non-negative and densely defined; the form domain is the Sobolev space of order one; its operator is $H=H_0+V$ on the domain of $H_0$ (Appendix M.2 with $B=V$), self-adjoint, non-negative, and the only self-adjoint operator that represents $q$. *(Formal, for a form given by a continuous map with dense range: `form_identity`, `ham_mem`, `ham_val`, `ham_domain_iff`, `H_selfadjoint`; `R_positive`, `H_nonneg`, `ham_inner_real`, `ham_nonneg`, the non-negativity; `operator_unique`; `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg`, the bounded non-negative term: the equivalence of the two form norms, the completeness of the new form space and the sum of the operators; `operator_of_sum`, `ham_of_sum`, the sum with that completeness as a hypothesis. That the free form is closed with the Sobolev space as its domain, that its operator is $H_0$, and that multiplication by $V$ is a bounded non-negative operator are by hand.)*

*Remark (by hand).* The lower bound $0\le V$ is not needed: for a real measurable $V$ with $-v_0\le V\le v$ apply the statement to $V+v_0$; the generator is self-adjoint on the same domain, bounded below by $-v_0$, and the evolution changes by the phase $e^{itv_0/a}$.

*Beyond bounded potentials (known; not derived here).* The statement is proved here for a bounded non-negative potential (W3). For potentials that are unbounded but small relative to $H_0$ — bounded relative to it with relative bound below one, which includes the Coulomb potential in three dimensions — the sum $H_0+V$ is self-adjoint on the domain of $H_0$ by the theorem of Kato and Rellich, the Coulomb case being due to Kato (1951); see Reed and Simon (1975, 1980), vol. II. The theorems of this chapter that use only self-adjointness of $H$ then hold unchanged; no statement of this paper depends on that extension.

**III.02.T01 (Theorem, norm preservation under unitary evolution; formal in part).**

1. If $H$ is a symmetric linear map on an inner product space and $ia\,\dot\psi=H\psi$, $ia\,\dot\phi=H\phi$, then $\frac{d}{dt}\langle\phi,\psi\rangle=0$.
2. Under W3, $U(t)=e^{-itH/a}$ is a strongly continuous unitary group; for $\psi_0$ in the domain of $H$ the history $U(t)\psi_0$ stays in the domain, is differentiable and solves the wave equation; and $\lVert U(t)\psi_0\rVert=\lVert\psi_0\rVert$ for every square-integrable $\psi_0$.

*Proof.* (1) $\frac{d}{dt}\langle\phi,\psi\rangle=\langle\dot\phi,\psi\rangle+\langle\phi,\dot\psi\rangle=\frac{1}{ia}\big(-\langle H\phi,\psi\rangle+\langle\phi,H\psi\rangle\big)=0$, where the first sign comes from the conjugate linearity in the first argument. (2) is the theorem on the unitary group of a self-adjoint operator, applied to III.02.C02. ∎ *(Formal: `inner_product_conserved`, `inner_product_conserved_symmetric`, `inner_product_constant` for (1), with `inner_rate_zero`, the algebraic step; `norm_conserved_with_potential`. The unitary group: Teschl, Theorem 5.1, cited.)*

The statement separates three things: the inner product (from the state, III.01.T01); the symmetry of the generator, which gives (1); and self-adjointness, which is more than symmetry and is what gives the unitary group, and with it a solution for every initial vector in the domain of $H$. Integrating III.02.T04 over space gives the same conservation when the flux of the current through large spheres tends to zero.

### Commutators, equations of motion and conservation

**III.02.T05 (Theorem, the commutation relations; formal).** *Conditions.* The means are those of a time-dependent state with $\dot\varphi_t(A)=\varphi_t(D_HA)$ on the algebra named; in the wave realization the means are assumed to exist and to be differentiable. In the wave realization, with $\hat p_j=-ia\,\partial_j$: $[\hat x_i,\hat p_j]=ia\,\delta_{ij}$, and coordinates commute among themselves, as do momenta. In an algebra with $[Q,P]=h$, $h$ commuting with $Q$ and $P$ (as a scalar does), and $H=cP^2+V(Q)$, $V$ a polynomial:

$$[Q,H]=2ch\,P,\qquad[P,H]=-h\,V'(Q).$$

With $D_HA=[A,H]/(ia)$, $h=ia$, $c=1/2m$: $D_HQ=P/m$ and $D_HP=-V'(Q)$; in any state the means obey $\frac{d}{dt}\langle Q\rangle=\langle P\rangle/m$, $\frac{d}{dt}\langle P\rangle=-\langle V'(Q)\rangle$.

*Proof.* $[Q,P^2]=[Q,P]P+P[Q,P]=2hP$; $[P,Q^{n+1}]=-(n+1)hQ^n$ by induction with the product rule of the commutator. ∎ *(Formal: `heisenberg_position`, `heisenberg_momentum_polynomial`, `ehrenfest_position`, `ehrenfest_momentum`, `canonical_sq`, `canonical_pow`, `canonical_polynomial` in an algebra with a scalar $h$; `canonical_pow_central`, `heisenberg_position_central`, `canonical_polynomial_central`, `heisenberg_momentum_central` for an element $h$ commuting with $Q$ and $P$; `canonical_commutator`, `commuting_pairs`, `commutator_H_x`, `commutator_H_p`, `ehrenfest_rates` for values at a point. In the wave realization, as statements on functions of any finite number of coordinates: `position_momentum_commutator_on_functions`, `coordinates_commute_on_functions`, `momenta_commute_on_functions`, the last for functions twice continuously differentiable at the point. `rate_of_position`, `rate_of_momentum`, the substitution $h=ia$, $c=1/2m$ in $D_H$; `equations_of_the_means`, the equations of the means, for a state at each time, where the rate of a mean enters by the condition above.)*

*The two sets of hypotheses.* The relations above are algebraic, for polynomial $V$; the evolution theorem III.02.C02 is for bounded $V$. A potential that satisfies both hypotheses is constant. For unbounded polynomial potentials — the oscillator, $V$ of degree two, is the main case — the algebraic relations hold but the evolution theorem proved here does not apply; the self-adjoint operator exists by the same form method for locally integrable $V\ge0$, a standard result that is cited and not proved here, and the equations of the means then hold on a suitable domain; neither is carried out in this paper.

These are the relations of Heisenberg and of Ehrenfest. The means obey the equations of chapter 5 of Paper II exactly when $\langle V'(Q)\rangle=V'(\langle Q\rangle)$, which holds for $V$ of degree at most two and not in general.

**III.02.T06 (Theorem, conservation; formal in part).** In a realization whose states separate the elements of the algebra (as for matrices), an observable $A$ without explicit dependence on time has a constant mean in every state exactly when $[A,H]=0$; for a self-adjoint unbounded $A$ the statement is: $U(t)$ keeps the domain of $A$ and every mean on it exactly when it keeps that domain and commutes with $A$ there (by polarization, the domain being dense). In particular the mean energy is constant. If $A$ commutes with $H$, the weights of its labels are constant (III.01.T02 (4)); for unbounded $A$ or $H$ this is read as: $U(t)$ keeps the domain of $A$ and commutes with $A$ there for every $t$, and then it commutes with the spectral projections of $A$. *(This follows from III.02.T05 with $D_H$ and is elementary.)* *(Formal: `pure_states_separate`, for the means in all vectors; `trace_pairing_separates`, for the pairing with all matrices; `mean_rate_pairing`, `constant_mean_iff_commute`, for matrices, the rate as a pairing and its vanishing for every matrix $\rho$; `matrix_states_separate`, `constant_mean_iff_commute_states`, `conserved_iff_commute_matrices`, for matrices, that the states separate and that the rate is zero in every state exactly when $[A,H]=0$; `mean_rate_derivative`, for matrices, the rate as the derivative of the mean; `conserved_iff_commute_of_separating`, the equivalence in every algebra whose states separate. `mean_constant_in_time_iff_commute`, for matrices, that the mean is constant in time in every state exactly when $[A,H]=0$; `mean_constant_of_commute`, for matrices, the constancy of the weights of the labels; `evolution_commutes_iff_generator_commutes`, in every complex Banach algebra, that an element commutes with the evolution at all times exactly when it commutes with the generator. `mean_constant_in_time_iff_commute_of_separating`, `mean_constant_in_time_iff_commute_states_separate`, that the mean is constant in time exactly when $[A,H]=0$, in every complex Banach algebra with a separating family of functionals, the states among them; `mean_constant_in_time_iff_commute_bounded`, the same for bounded operators on a Hilbert space of any dimension, $H$ self-adjoint, with the means in all vectors. By hand: the passage from the rate to a mean constant in time in an algebra without a complete norm, and unbounded $H$ or $A$, which need the unitary group of an unbounded operator.)*

### The uncertainty relation and its domain

**III.02.T07 (Theorem, the uncertainty relation; formal in part).**

1. *In a state.* For self-adjoint $X$, $Y$ of an algebra and a state $\varphi$, with $\Gamma$ the covariance: $\Gamma(X,X)\,\Gamma(Y,Y)\ge(\mathrm{Re}\,\Gamma(X,Y))^2+\tfrac14|\varphi([X,Y])|^2$. If $[X,Y]=i\kappa$ then $\Gamma(X,X)\Gamma(Y,Y)\ge\kappa^2/4$.
2. *On the common domain.* Let $D_j$ be the square-integrable $\psi$ with $x_j\psi$ and $k_j\widehat\psi$ square-integrable. For every $\psi\in D_j$, with no smoothness or decay assumed beyond this,
$$\langle x_j\psi,\hat p_j\psi\rangle-\langle\hat p_j\psi,x_j\psi\rangle=ia\,\lVert\psi\rVert^2,\qquad\lVert(x_j-\alpha)\psi\rVert\,\lVert(\hat p_j-\beta)\psi\rVert\ge\frac a2\lVert\psi\rVert^2$$
for all real $\alpha$, $\beta$.

*Proof.* (1) $\Gamma$ is a positive semidefinite Hermitian form, so $|\Gamma(X,Y)|^2\le\Gamma(X,X)\Gamma(Y,Y)$; its imaginary part is $\varphi([X,Y])/2i$. (2) Given the identity, $a\lVert\psi\rVert^2=|2\,\mathrm{Im}\langle(x_j-\alpha)\psi,(\hat p_j-\beta)\psi\rangle|\le2\lVert(x_j-\alpha)\psi\rVert\lVert(\hat p_j-\beta)\psi\rVert$. The identity holds for smooth functions of compact support by one integration by parts, and extends to $D_j$ because such functions are dense in $D_j$ for the norm $\lVert\psi\rVert+\lVert x_j\psi\rVert+\lVert\hat p_j\psi\rVert$ (cut off with $\chi(x/R)$: $\hat p_j(\chi\psi)=\chi\,\hat p_j\psi-iaR^{-1}(\partial_j\chi)\psi$, so the cut-off functions converge in this norm; then convolve with a smooth kernel, which converges for functions of compact support). ∎ *(Formal: `robertson_schrodinger`, `canonical_uncertainty`, `canonical_bound`, `centred_bound` for (1); `position_momentum_identity_domain`, `commutator_form`, `vector_uncertainty`, `uncertainty_with_means` for (2).)*

Statement 1 is the inequality of Robertson and Schrödinger. The domain matters: the algebraic relation $[Q,P]=ia$ cannot hold for matrices of finite size (take the trace), nor for bounded operators on any space (from $[Q,P^n]=n\,ia\,P^{n-1}$ one gets $n\,a\lVert P^{n-1}\rVert\le2\lVert Q\rVert\lVert P\rVert\lVert P^{n-1}\rVert$ for all $n$, where $P^{n-1}\ne0$; and if $P^{n-1}=0$ for some $n\ge2$ the same identity gives $P^{n-2}=0$, and so on down to $1=0$; this is the theorem of Wintner (1947) and Wielandt (1949); formal in every normed algebra: `canonical_pow`, `no_bounded_canonical_pair`). Hence (1) with a canonical pair has content only in realizations with unbounded operators, such as that of (2), where the commutation relation holds as an identity of forms on the domain $D_j$ and the bound is proved on all of that domain.

**III.02.T11 (Theorem, a rate of place determined exactly excludes a finite spread of place; formal in part).** In this statement $V$ denotes the rate of place, not the potential of W1 to W3. Let $Q$ and $P$ be symmetric, and let $\psi$ be a normalized vector of their common domain with $\langle Q\psi,P\psi\rangle-\langle P\psi,Q\psi\rangle=ia$, the relation $[Q,P]=ia$ as an identity of forms; then $\Delta Q\,\Delta P\ge a/2$, by the argument of III.02.T07 (2).

1. For a branch with inertia $m>0$ and the rate $V=P/m$: $\Delta Q\,\Delta V\ge a/(2m)$.
2. For the square-root branch $E(P)=\sqrt{\varepsilon_0^2+c_*^2P^2}$ with a constant $c_*>0$, a rest reading $\varepsilon_0>0$ and the group rate $V(P)=dE/dP=c_*^2P/E(P)$, in the representation of square-integrable amplitudes of the momentum, with $Q=ia\,\partial_P$ on those whose weak derivative is square-integrable (a domain that multiplication by $V$ keeps, $V$ and $V'$ being bounded):
$$V'(P)=\frac{c_*^2}{E}-\frac{c_*^4P^2}{E^3}=\frac{c_*^2\varepsilon_0^2}{E(P)^3},\qquad[Q,V(P)]=ia\,V'(P),\qquad\Delta Q\,\Delta V\ge\frac a2\Big\langle\frac{c_*^2\varepsilon_0^2}{E^3}\Big\rangle .$$
3. $V'(P)>0$ for every $P$, so the right side of (2) is positive for every state of the domain. If the momenta of a family of states lie in a bounded set $|P|\le P_{\max}$, then $\Delta Q\,\Delta V\ge(a/2)\,c_*^2\varepsilon_0^2/E(P_{\max})^3$, and along such states $\Delta V\to0$ forces $\Delta Q\to\infty$; this includes the states near the momentum zero. $V$ is strictly increasing in $P$, so a rate determined exactly is a momentum determined exactly: no normalized state has the rate of place exactly determined, in particular exactly zero, together with a finite spread of place.
4. If $U$ is a linear isometric correspondence of two state spaces that carries the observable, $A'U\psi=UA\psi$ for $\psi$ in the domain of $A$, then $\lVert A'U\psi-\alpha\,U\psi\rVert=\lVert A\psi-\alpha\,\psi\rVert$ for every such $\psi$ and every scalar $\alpha$: the spread of a carried observable in the carried state is that of the original, and the bounds above are kept when both observables are carried.

*Proof.* (1) $\Delta V=\Delta P/m$. (2) In the momentum representation $Q=ia\,\partial_P$, and $Q(V\varphi)-V(Q\varphi)=ia\,V'\varphi$ by the product rule, which holds for the weak derivative because $V$ is smooth and $V$, $V'$ are bounded; since $Q$ is symmetric on the domain, $\langle Q\psi,V\psi\rangle-\langle V\psi,Q\psi\rangle=ia\langle V'\rangle$, and the bound follows from this identity as in III.02.T07 (2). (3) $E(P)\le E(P_{\max})$ on the set. (4) $U$ is linear and keeps the norm. ∎ *(Formal: `rate_uncertainty`, `no_exact_rate`, `group_rate_derivative`, `rate_commutator`, `rate_derivative_lower_bound`, `carried_spread`, with `vector_uncertainty`; `group_rate_strictMono`, that $V$ is strictly increasing in $P$; by hand are, in (2), that multiplication by $V$ keeps the domain, the commutator on amplitudes with only a weak derivative, and the form of the commutator in the state, $\langle V'\rangle$, by an integration by parts, and in (3) the mean of the lower bound over the state and the conclusion on a normalized state from the strict monotonicity of $V$. Program R01.)*

Without the bound on the momenta the second statement of (3), that $\Delta V\to0$ forces $\Delta Q\to\infty$, fails: packets of one width at growing momenta keep $\Delta Q$ while $\Delta V$ falls, because $V'$ tends to zero. The statement is for a branch with a rest reading; its meaning for the definition of a frame is discussed in Paper IV, chapter 1.

### The statistical route

**III.02.T08 (Theorem, the two routes are equivalent; formal).** *Conditions.* Amplitude and phase are once continuously differentiable in time and twice in space where the amplitude is positive. Let $c$ be a real constant and $V$ a real function. Write $\psi=\rho\,e^{i\sigma}$ with real $\rho$, $\sigma$, and put

$$\mathcal C=\partial_t\rho+2c\,\partial_x\rho\,\partial_x\sigma+c\,\rho\,\partial_x^2\sigma,\qquad\mathcal H=\rho\,\partial_t\sigma+c\,\rho\,(\partial_x\sigma)^2+V\rho-c\,\partial_x^2\rho .$$

Then identically $i\,\partial_t\psi+c\,\partial_x^2\psi-V\psi=e^{i\sigma}(i\,\mathcal C-\mathcal H)$. Hence the wave equation holds exactly when $\mathcal C=0$ and $\mathcal H=0$. With $r=\rho^2$, $\sigma=s/a$, $c=b/a=a/2m$ and $V$ replaced by $V/a$ (the wave equation divided by $a$) these are

$$\partial_tr+\partial_x\Big(\frac{r\,\partial_xs}{m}\Big)=0,\qquad\partial_ts+\frac{(\partial_xs)^2}{2m}+V-\frac{a^2}{2m}\frac{\partial_x^2\rho}{\rho}=0 :$$

a continuity equation for a density and the Hamilton–Jacobi equation of II.04.T05 with one further term. The statement is in one space dimension, where $\psi\ne0$ and $\sigma$ is twice differentiable in $x$. *(Formal: `madelung`, `madelung_identity`, `continuity_density`, for derivations of a commutative ring; `madelung_identity_functions`, the identity for functions with derivatives in $x$ on the whole line; `amplitude_phase_parts`, `madelung_converse_pointwise`, `madelung_statistical_form`, in values at a point; `madelung_identity_on_region`, the identity and the equivalence for functions with derivatives in $x$ on an open set only, such as the region where the amplitude is positive; `madelung_statistical_functions`, the two displayed equations for functions, with the derivatives of $\rho^2$ and $\rho^2\partial_xs/m$ by the product rule.)*

This is the decomposition of Madelung. The further term is $-\frac{a^2}{2m}(\partial_xB+B^2)$ with $B=\partial_x\rho/\rho$; it is an instance of the second principle, $\mathcal L(X)+\mathcal R(X^2)=K$ with $X=B$, whose source $K=\frac{2m}{a^2}\big(\partial_ts+\frac{(\partial_xs)^2}{2m}+V\big)$ is given by the phase equation and depends on the phase, and so on the solution. The first equation is a statement about an ensemble; the second couples the phase to the shape of the density. Starting from the pair is the route from collective rules; starting from W1 is the route from one system. They give the same equation. The second equation of the pair already contains the term with $a^2$; the pair is the wave equation rewritten, not an independent derivation of it.

**III.02.T09 (Theorem, the kinetic term as two variances; formal in part).** At every point where $r>0$ and $r$ and $s$ are differentiable (almost every point of $\{r>0\}$ when $r$ and $s$ are locally absolutely continuous there), $a^2|\partial_x\psi|^2=r\,(\partial_xs)^2+\frac{a^2}4\frac{(\partial_xr)^2}{r}$. For an absolutely continuous density $r$ on the line with finite variance and finite $I_F$, where $I_F=\int(r')^2/r$ over the set $r>0$ ($r'=0$ almost everywhere where $r=0$), one has $\mathrm{Var}(Q)\cdot I_F\ge1$. This inequality follows from $1=-\int(x-\langle x\rangle)\,\partial_xr\,dx$ and the Cauchy–Schwarz inequality, which also gives $\int|x-\langle x\rangle|\,|r'|\,dx\le\sqrt{\mathrm{Var}(Q)\,I_F}$: the function $(x-\langle x\rangle)r$ is integrable with an integrable derivative, so it tends to zero at both ends and the integration by parts has no boundary term. It is the inequality of Cramér and Rao for a parameter of place. Suppose moreover that $s$ is locally absolutely continuous where $r>0$, with $\partial_xs$ square-integrable against $r$, so that $\psi$ is in the domain of $P$ and $\mathrm{Var}(P)=\mathrm{Var}_r(s')+a^2I_F/4$ (from $\langle P\rangle=\int r\,s'$ and $\langle P^2\rangle=\lVert P\psi\rVert^2=\int r\,s'^2+a^2I_F/4$, the second moment in the sense of the form; $\psi$ is continuous, vanishes where $r=0$, and is locally absolutely continuous on each interval of the set $r>0$, with a derivative that is square-integrable over all of them together, so it is locally absolutely continuous on the line, and its derivative vanishes almost everywhere where $r=0$). Then the bound $\mathrm{Var}(Q)\mathrm{Var}(P)\ge a^2/4$ follows. *(Formal: `kinetic_two_variances`, the pointwise identity, with `kinetic_decomposition`, `fisher_pointwise` for derivations; `cramer_rao`, the inequality in a state; `density_score_identity`, the identity $1=-\int(x-\langle x\rangle)\,\partial_xr\,dx$ for a density differentiable at every point, with $(x-\langle x\rangle)r$ and $(x-\langle x\rangle)\partial_xr$ integrable. That identity under the conditions stated here, the instance of the inequality for the density, the statement at almost every point, and the decomposition of $\mathrm{Var}(P)$ are by hand.)*

Thus, on the line and under the conditions of III.02.T09, the uncertainty relation follows in the statistical route from the inequality of Cramér and Rao for the density, with the same constant.

**III.02.T10 (Theorem, the stationary amplitude and the second principle; formal).** If $-b\,u''+Vu=Eu$ with $b\ne0$ and $u$ invertible, then $B=u'/u$ satisfies $B'+B^2=(V-E)/b$. *(Formal: `stationary_riccati`, for a derivation of a commutative ring; `stationary_riccati_pointwise`, at a point where $u$ is twice differentiable and not zero, with no condition on $V$ beyond its value there.)*

Here the source $K=(V-E)/b$ is given by the potential and a number $E$. For a given $E$ it is independent of $u$; for a bound state $E$ is itself restricted, by requiring $u$ to be square-integrable, to the levels of the energy, and in that sense the source is not given before the object.

### The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $ia\,\partial_t\psi=-b\nabla^2\psi+V\psi$ | W1; variations with vanishing boundary terms |
| $H=H_0+V$ self-adjoint on the domain of $H_0$ | $V$ measurable, $0\le V\le v$ |
| $\lVert\psi(t)\rVert=\lVert\psi_0\rVert$ | every square-integrable $\psi_0$, under W3 |
| $[\hat x_i,\hat p_j]=ia\,\delta_{ij}$ | on functions with the needed derivatives; for $i=j$ as a form on $D_j$ |
| $\Delta x_j\,\Delta p_j\ge a/2$ | every $\psi\in D_j$ with $\lVert\psi\rVert=1$ |
| $\Delta Q\,\Delta V\ge a/(2m)$; $\Delta Q\,\Delta V\ge\tfrac a2\langle c_*^2\varepsilon_0^2/E^3\rangle$ | $Q$, $P$ symmetric, $[Q,P]=ia$ as a form in a normalized state of the common domain; $m>0$; $c_*>0$, $\varepsilon_0>0$; for the second, the representation $Q=ia\,\partial_P$ on square-integrable amplitudes with a square-integrable weak derivative |
| amplitude and phase equations | one space dimension; where $\rho\ne0$ and $\sigma$ is twice differentiable in $x$ |

**Data and uniqueness.** An initial function in the domain of $H$ fixes the solution for all times; for initial functions in the form domain the solution in the weak form is the only one with values in the form domain that is continuous into the square-integrable functions (by the argument of Appendix M.10 for III.07.C02). The pair $(\rho,\sigma)$ is defined only where $\psi\ne0$, and $\sigma$ up to multiples of $2\pi$: the phase factor is single-valued around a loop exactly when the circulation of $s$ is $2\pi a\,n$ with $n$ an integer.

### Conditions and open points of chapter 2

**Conditional.** The wave equation is conditional on the functional W1 (III.02.C01); the operator and its unitary group are conditional on a bounded potential (III.02.C02).

**Representability alone.** This holds of the identification of $a$ with a universal constant.

**Not shown.**
- Unbounded potentials: the domain and self-adjointness are proved for bounded ones.
- The instantiation of the abstract formal statements to the operators of position and momentum in several dimensions is by hand, apart from their commutators on differentiable functions (III.02.T05).
- The functional W1 from the two principles: it is added.
- Several particles and spin: chapters 4, 5 and III.01.C03.

## A.3 Outcome weights and projection measurements

**Results used.** The chapter uses states and density matrices in finite dimension (III.01.T01; Paper I, chapter 15, whose statements are restated here, each marked with its identifier in Paper I; the covariance, I.13.T01) and the spectral theorem (III.01.K01).

**Premises of this chapter.**

- *(R1) Finite dimension; the trace realization.* A state is a positive semidefinite matrix $\rho$ of trace one, and the mean of $Q$ is $\mathrm{Tr}(\rho Q)$. Where several copies or a second object occur (III.03.T02, III.03.C02), the space of the whole is the tensor product, premise T2 of chapter 4, and the reduction to a part is that of III.04.D01.
- *(R2) The correspondence of weight and probability* (input; the Born correspondence): the weight of an outcome is its probability, the limit of its relative frequency in many trials. The realization R1 already contains the rule that $\mathrm{Tr}(\rho Q)$ is the mean of $Q$, which is the same correspondence in the form of expectations; what R2 adds is the reading of a single weight as a probability. It is used only where a statement speaks of frequencies of outcomes, and each such use is named.
- *(R3) The change of a state at an outcome is an operation* of the form $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. It is a proposal, not a derived statement.

**Known results.** The correspondence between weights and frequencies (III.03.I01) is that of Born (1926). The projection update is that of Lüders (1951), which for non-degenerate outcomes agrees with that of von Neumann (1932); operations given by families of operators are treated in Kraus (1983).

### Preparation and readout

**III.03.D01 (Definition).** A *preparation* is a procedure that yields a state $\rho$. A *readout* with outcomes $j$ is a family of *effects* $E_j$, positive semidefinite matrices with $\sum_jE_j=1$; a *sharp* readout is one whose effects are self-adjoint projections. The *weight* of the outcome $j$ in the state $\rho$ is $p_j=\mathrm{Tr}(\rho E_j)$. The *expectation* of a self-adjoint $Q=\sum_jq_jP_j$ is $\mathrm{Tr}(\rho Q)=\sum_jq_j\,\mathrm{Tr}(\rho P_j)$.

### The theorems on weights

**III.03.T01 (Theorem, the weights of a finite complete readout; restates I.15.T01, to which item 3 is added; formal).**

1. *Positivity.* $\mathrm{Tr}(\rho E)\ge0$ for $\rho\ge0$, $E\ge0$.
2. *Normalization.* For a complete family, $\sum_j\mathrm{Tr}(\rho E_j)=\mathrm{Tr}\,\rho=1$.
3. For a vector state $\psi$ and a projection $P$, the weight is a squared norm: $\mathrm{Tr}(\psi\psi^\dagger P)=\lVert P\psi\rVert^2$; for an orthonormal basis $e_j$, $p_j=|\langle e_j,\psi\rangle|^2$. Among the functions $f$ of the squared norm the identity is the only one that is non-negative, additive and has $f(1)=1$.
4. Self-adjoint projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\ne a$.

*Proof.* (1) With $E=B^\dagger B$, $\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)$, the trace of a positive semidefinite matrix. (2) Linearity of the trace. (3) $\psi^\dagger P\psi=\psi^\dagger P^\dagger P\psi$. A non-negative additive $f$ is non-decreasing, and with $f(1)=1$ additivity gives $f(x)=x$ for rational $x$, hence for every $x$. (4) $P_b=P_b\big(\sum_aP_a\big)P_b=P_b+\sum_{a\ne b}P_bP_aP_b$; each term of the sum is positive semidefinite and they add to zero, so each vanishes, and $P_bP_aP_b=(P_aP_b)^\dagger(P_aP_b)$. ∎ *(Formal: `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `effect_weight_cyclic`; `trace_vecMulVec_mul`, `projection_weight_squared_norm`, `basis_weight_squared_overlap`, `weight_is_squared_norm`, for item 3; `complete_projections_orthogonal`.)*

Positivity uses the positivity of the state and of the effect. Normalization uses completeness and the trace of the state. The inner product enters in (3). None of the four items uses any interpretation of the weights.

### The correspondence with probability

**III.03.I01 (Input, the Born correspondence; restates I.15.I01).** The weight $p_j$ is the probability of the outcome $j$: its relative frequency in repeated trials on the same preparation.

**III.03.T02 (Theorem, repeated preparation; restates I.15.T02; formal).** Take $N$ copies of one normalized vector $\psi$ and an outcome with projection $P$, and put $p=\lVert P\psi\rVert^2$. Let $F_N$ be the mean of the $N$ projections, each acting on one copy. Then

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N},$$

and the squared norm of the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than $\delta>0$ is at most $p(1-p)/(N\delta^2)$.

*Proof.* The $N$ projections commute, each has mean $p$ and variance $p(1-p)$ in the product vector, and they are uncorrelated there; this is the variance of a mean of uncorrelated terms. The second statement is the inequality of Chebyshev for the joint labels of the $N$ projections. ∎ *(Formal: `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, for the sums; `frequency_deviation_norm` and `wrong_frequency_part_norm`, the two statements as norms in the product vector, a function of $N$ labels (`productVector`), with each projection acting on one copy (`actOnCopy`); `projection_parts`, that $\lVert P\psi\rVert^2=\langle\psi,P\psi\rangle$; `productVector_eq_sum_sectors` and `actOnCopy_sectorVector`, the parts of the product vector in which the outcome occurs on a given set of copies (`sectorVector`) and the frequency on each.)*

No probability is used. For $0<p<1$ the part with a wrong frequency has, at fixed tolerance, a squared norm that tends to zero with $N$ and is in general not zero at finite $N$. What must still be granted is a rule for small weights: for every fixed tolerance the frequency found lies within the tolerance of $p$ for all sufficiently large $N$; that is, the part with a wrong frequency, whose squared norm tends to zero, is not found in the limit. The rule is granted for this part and not for every part of small weight: each single sequence of outcomes also has a weight that tends to zero (for $0<p<1$), and one of them is found. The rule does not name the value of a probability, and it is more than a rule for the weight zero alone. For these preparations the rule is the correspondence of weight and frequency in another form: the input is separated from what is proved, the concentration of the weight, and is not removed; and the choice of the squared norm as the measure of what is negligible is itself where the correspondence enters. Statements of this kind are known (the frequency operator of Finkelstein (1963) and of Hartle (1968)). Moreover, the $N$ copies are prepared: the theorem does not obtain frequencies from the dynamics of one system. A derivation of the weight rule from wave dynamics alone is not claimed.

### The update after an outcome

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

### Two readings in time

**III.03.T04 (Theorem, the time average of the return amplitude; formal in part).** This statement is outside R1: it holds for a self-adjoint energy in any dimension, and in finite dimension the limit is never zero. For a self-adjoint energy and a unit vector $\psi$ with spectral measure $\mu_\psi$, a finite measure, the average over times $-T\le t\le T$ of $|\langle\psi,e^{-itH}\psi\rangle|^2$ (time in units with the action constant one) tends, as $T\to\infty$, to $\sum_\lambda\mu_\psi(\{\lambda\})^2$: the sum of the squared weights of the levels. It is zero exactly when $\psi$ has no weight on any level. *(Formal: `time_average_limit`, for the limit of the averaged kernel; for a finite measure on the line, `return_amplitude_double_integral`, `time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, the average of the squared amplitude and its limit as the mass of the diagonal; `diagonal_mass_zero_iff`, that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$ and is zero exactly when no single value has a weight. `diagonal_mass_eq_sum_sq`, that this integral is $\sum_\lambda\mu(\{\lambda\})^2$; `return_probability_average_tends_to_sum`, the limit as this sum; `sum_sq_atoms_pos_of_finite_support`, that the sum is positive for a non-zero measure carried by finitely many values. In finite dimension, for a self-adjoint matrix with the spectral measure `matrixSpectralMeasure`: `matrix_return_amplitude`, that the return amplitude is the amplitude of this measure; `matrixSpectralMeasure_carried`, that the measure is carried by the eigenvalues; `matrix_return_average_limit_pos`, the limit and that it is positive for $\psi\ne0$. In infinite dimension the spectral theorem is cited. The steps are these: $\lvert\langle\psi,e^{-itH}\psi\rangle\rvert^2=\iint e^{-it(\lambda-\lambda')}d\mu_\psi(\lambda)\,d\mu_\psi(\lambda')$ by the spectral theorem; its average over $[-T,T]$ has the kernel $\sin(T(\lambda-\lambda'))/(T(\lambda-\lambda'))$, bounded by one and tending to the indicator of the diagonal, so dominated convergence gives $\sum_\lambda\mu_\psi(\{\lambda\})^2$. This is the theorem of Wiener (Teschl (2009), Theorem 5.4).)*

A positive limit shows that the state has weight on levels; a zero limit shows that it has none. The limit does not distinguish the pure point type from the mixed type, and at a finite time the resolution in energy is expected to be of the order of the action constant over $T$ (an estimate, not proved here), so close levels or broadened lines alone cannot establish a continuous type.

**III.03.T05 (Theorem, the distance of a state from its evolved image; formal).** In finite dimension, for a self-adjoint $S$ and a unitary $U$: $\mathrm{Tr}\big[(S-USU^\dagger)^2\big]=2\,\mathrm{Tr}\,S^2-2\,\mathrm{Tr}(S\,USU^\dagger)$. For the projection of a unit vector $\psi$ this is $2-2|\langle\psi,U\psi\rangle|^2$; it does not depend on a phase of $U$. *(Formal: `projector_distance`; `projector_distance_rank_one`, the value for the projection of a unit vector; `conjugation_phase_independent`, `projector_distance_phase_independent`, the independence of a phase of $U$.)*

With $U=e^{-itH}$ the squared return amplitude of III.03.T04 is thus one minus half the squared distance between the prepared projection and its image at time $t$.

### The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $p_j=\mathrm{Tr}(\rho E_j)\ge0$, $\sum_jp_j=1$ | finite dimension; a complete family of effects |
| $p_j$ is a frequency | the input R2 |
| $\lVert(F_N-p)\psi^{\otimes N}\rVert^2=p(1-p)/N$ | $N$ prepared copies; no probability used |
| $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | a sharp readout; non-zero weight |
| the update is $P\rho P$ | R3 with conditions (i), (ii); or a coupling as in III.03.C02 |

**Readouts that are not sharp.** For effects that are not projections the weights are those of III.03.T01, but the update is not fixed by the effect: different families $K_a$ with $K_a^\dagger K_a=E_a$ can give different updates. Nothing is claimed for them.

### Conditions and open points of chapter 3

**Conditional.** Two statements are conditional: the update as the only operation with the given weight that leaves unchanged every state for which the outcome is certain (III.03.C01), and the update from a coupling (III.03.C02).

**Input.** The input is the Born correspondence (III.03.I01).

**Not shown.**
- The weight rule from wave dynamics alone; frequencies without prepared copies.
- Why the change at an outcome is an operation.
- Readouts in infinite dimension, beyond the projections of the cited spectral theorem.
- The update for readouts that are not sharp.

## A.4 Composite systems and entanglement

**Results used.** The chapter uses the trace realization and operations (chapter 3), the ladder of two-valued labels (III.01.C03), the criterion of reduction (I.16.T01), and the statements of Paper I, chapter 15, which are restated here, each marked with its identifier in Paper I.

**Premises of this chapter.**

- *(T1) Finite dimension.*
- *(T2) Composition by the tensor product.* The space of a composite of two distinguishable systems is the tensor product of their spaces; an observable $A$ of the first part acts as $A\otimes1$. This is a selected realization; it encodes the condition that observables of different parts commute.

**Known results.** The decomposition behind III.04.T03 is that of Schmidt (1907). The criterion of the partial transpose (III.04.T04) is due to Peres (1996) and Horodecki et al. (1996). The bound of III.04.T05 is that of Clauser et al. (1969), after Bell (1964); the largest value for operators is that of Cirel'son (1980). Operations and the reduced dynamics are treated in Kraus (1983).

### Composition, pure and mixed states

**III.04.D01 (Definition).** A state of the composite is a positive semidefinite matrix $\rho$ of trace one on the product space. It is *pure* when $\rho=\psi\psi^\dagger$ for a unit vector, *mixed* otherwise; a *product* when $\rho=\rho_1\otimes\rho_2$; *separable* when it is a mixture $\sum_kw_k\,\sigma_k\otimes\tau_k$ of products of states with $w_k\ge0$, $\sum_kw_k=1$; *entangled* when it is not separable. The *reduced state* of the first part is $\mathrm{tr}_2\rho$, with $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$.

**III.04.T01 (Theorem, the restriction to a part; restates I.15.T05; formal).**

1. *Local expectations are kept:* $\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big)$ for every $A$ of the first part.
2. *Normalization and positivity:* $\mathrm{Tr}(\mathrm{tr}_2\rho)=\mathrm{Tr}\,\rho$, and $\mathrm{tr}_2\rho\ge0$ when $\rho\ge0$. The reduced matrix of a state is a state.
3. $\mathrm{tr}_2(A\otimes B)=\mathrm{Tr}(B)\,A$; the product of two states is a state.

*Proof.* Items (1) and (3) follow by writing out the sums. (2) $\mathrm{tr}_2\rho=\sum_kV_k\rho V_k^\dagger$ with $V_k$ the map that pairs the second factor with the basis vector $e_k$; each term is positive semidefinite. ∎ *(Formal: `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`.)*

The reduced state is the only matrix on the first part with property (1) for every $A$: two matrices with the same trace against every $A$ are equal *(formal, for their difference: `trace_pairing_separates`)*. Thus the restriction is forced by the requirement that it give the expectation of every observable of the part. It uses no outcome and no probability.

**III.04.X01 (Example: a pure whole with mixed parts; formal).** For $\psi=(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$ the reduced state of each part is $\tfrac12\cdot1$: the whole is pure and each part is mixed. *(Formal: `reduced_state_of_diagonal_pair`, `reduced_state_of_diagonal_pair_second`, the entries of the two reduced states; `diagonal_pair_unit_vector`, that $\psi$ is a unit vector; `half_identity_not_pure`, that $\tfrac12\cdot1$ is the projection of no vector.)*

### Entanglement

**III.04.T02 (Theorem, product states are uncorrelated; restates part of I.15.T06; formal).** *(Proof: as for I.15.T06 of Paper I.)* If a state satisfies $\varphi(X^*Y)=\overline{\varphi(X)}\varphi(Y)$ then $\Gamma(X,Y)=0$; in a product vector state, observables of the two parts have zero covariance. *(Formal: `prodState_cov`, `cov_eq`.)*

**III.04.T03 (Theorem, the criterion for pure states; restates I.15.T07; formal).** A vector of two parts with coefficients $\psi_{ij}$ is a product $a_ib_j$ exactly when all its two-by-two minors vanish, $\psi_{ij}\psi_{kl}=\psi_{il}\psi_{kj}$; that is, when the matrix of coefficients has rank at most one. This holds for any finite dimensions of the two parts.

*Proof.* For a product these minors vanish. Conversely, if $\psi\ne0$ choose $\psi_{kl}\ne0$ and put $a_i=\psi_{il}$, $b_j=\psi_{kj}/\psi_{kl}$. ∎ *(Formal: `QuantumTheory.product_iff_minors`, the minors; `product_iff_rank_le_one`, the rank.)*

For a pure state the criterion decides entanglement in the sense of III.04.D01, because a pure state is separable exactly when its vector is a product (by hand). Let $\psi\psi^\dagger=\sum_kw_k\,\sigma_k\otimes\tau_k$ with a unit vector $\psi$, and let $w_k>0$. For $v$ orthogonal to $\psi$ all terms of $\sum_kw_k\langle v,(\sigma_k\otimes\tau_k)v\rangle=0$ are non-negative, so $(\sigma_k\otimes\tau_k)v=0$; a state that vanishes on the complement of $\psi$ is $\psi\psi^\dagger$. Hence $\sigma_k\otimes\tau_k=\psi\psi^\dagger$ has rank one, both factors have rank one, and $\psi$ is a product. The converse is immediate.

**III.04.T04 (Theorem, a necessary condition for mixed states; formal).** If $\rho$ is separable, its transpose in the second factor is positive semidefinite. *Proof.* $\big(\sum_kw_k\sigma_k\otimes\tau_k\big)^{T_2}=\sum_kw_k\sigma_k\otimes\tau_k^{\mathsf T}$, and the transpose of a positive semidefinite matrix is positive semidefinite. ∎ *(Restates the second half of I.15.T07. Formal: `separable_partialTranspose`. This is the criterion of the partial transpose.)*

The condition is necessary. It is sufficient only in the smallest dimensions, a known result that is not used or proved here. Hence the criterion of this chapter is complete for pure states only.

**III.04.T05 (Theorem, the bounds $2$ and $2\sqrt2$ on a combination of four correlations; restates part of I.15.T06; formal).** Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Then $C^2=4-[A_1,A_2][B_1,B_2]$. If the $A_i$ commute, every state satisfies $|\varphi(C)|\le2$. In the state of III.04.X01 with $A_1=\sigma_z$, $A_2=\sigma_x$, $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$: $\varphi(C)=14/5$. From the same identity, since $\lVert[A_1,A_2]\rVert\le2$ and $\lVert[B_1,B_2]\rVert\le2$, $C^2\le8$, so $|\varphi(C)|\le2\sqrt2$ for every state (the identity $(\sqrt2A_1-(B_1+B_2))^2+(\sqrt2A_2-(B_1-B_2))^2=8-2\sqrt2\,C$ is formal: `two_pairs_sharp_identity`); the value is reached with $B_{1,2}=(\sigma_z\pm\sigma_x)/\sqrt2$, and $14/5$ lies below it.

*Proof.* Expand $C^2$ using $A_i^2=B_j^2=1$ and the commutation of the two parts. If $[A_1,A_2]=0$ then $C^2=4$ and $\varphi(C)^2\le\varphi(C^2)$. For the vector, $\varphi(\sigma_z\otimes\sigma_z)=\varphi(\sigma_x\otimes\sigma_x)=1$ and $\varphi(\sigma_z\otimes\sigma_x)=0$, so $\varphi(A_1B_j)=4/5$ and $\varphi(A_2B_{1,2})=\pm3/5$. ∎ *(Formal: `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`; `chsh_selfadjoint`, that $C$ is self-adjoint; `chsh_matrix_upper`, `chsh_matrix_bound`, the bound $2\sqrt2$ for $\mathrm{Re}\,\mathrm{Tr}(\rho C)$, from `two_pairs_sharp_identity`; `chsh_value_fourteen_fifths`, `chsh_value_attained`, the two values; `mean_of_selfadjoint_real`, `state_mean_selfadjoint_real`, that the mean of $C$ is real; `commutator_norm_le_two`, `chsh_square_norm_le`, `chsh_square_le_eight`, the norms of the commutators, $C^2\le8$ and $|\varphi(C)|^2\le8$ for every state. `fourteen_fifths_lt_two_sqrt_two`, that $14/5<2\sqrt2$.)*

This is the inequality of Clauser, Horne, Shimony and Holt. In a product vector state the mean of $C$ is $a_1(b_1+b_2)+a_2(b_1-b_2)$ with the means $a_i$, $b_j$ of modulus at most one (III.04.T02), which is at most two in modulus; by convexity the same holds for separable states *(formal: `product_state_mean`, `unit_observable_mean`, `product_state_chsh`, for every product of two states; `separable_state_chsh`, for the mixtures; `product_state_correlation_bound`, `separable_correlation_bound`, the bounds on the expressions)*. A value above two is therefore a witness of entanglement, and of the failure of any description in which the four readings have values together.

### A part in contact with another: open systems

**III.04.T06 (Theorem, operations and reduced dynamics; restates I.15.T05 (4) and, in its first part, I.15.C01; formal).** *(Proof: as for I.15.T05 of Paper I.)*

1. For any matrices $K_a$, $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ preserves positive semidefiniteness; it preserves the trace when $\sum_aK_a^\dagger K_a=1$.
2. For a unitary $U$ on the product space and states $\rho$, $\sigma$ of the two parts, $\mathrm{tr}_2\big(U(\rho\otimes\sigma)U^\dagger\big)$ is a state of the first part.

*(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `reduced_dynamics_state`.)*

The reduced evolution of (2) is of the form (1) when $\sigma$ is fixed: with $\sigma=\sum_ks_k|k\rangle\langle k|$, the operators are $K_{lk}=\sqrt{s_k}\,\langle l|U|k\rangle$, the partial matrix elements of $U$ in the second factor *(formal, in a basis in which $\sigma$ is diagonal: `reduced_dynamics_kraus`)*. It is in general not unitary and does not compose: the reduced state at a later time is not a function of the reduced state at an earlier one unless the fibres of the reduction are respected (I.16.T01). An *open system* in this paper is a part described in this way; its further laws need further conditions, which are those of chapter 9.

**III.04.T07 (Theorem, restriction compared with compression; formal).** The time is in units in which the action constant is one. For a self-adjoint $H$ and a self-adjoint projection $P$: if $P$ commutes with $H$, the part of the evolution on the range of $P$ is the evolution generated by $PHP$ there. If it does not, $e^{-itPHP}$ and $Pe^{-itH}P$ differ on the range of $P$ at some time: equality for all $t$ would give, at second order in $t$, $PH^2P=(PHP)^2$, that is $\lVert(1-P)HP\psi\rVert=0$ for all $\psi$, and $P$ would commute with $H$. The argument is for bounded $H$. *(Formal, for the powers and the second order: `compression_powers`, `compression_second_order`; for matrices, `compression_commutes_of_second_order`, that the equality at second order makes $P$ commute with $H$, and `compression_commutes_bounded`, the same for bounded operators; `compression_evolution_of_commute`, the first sentence for the exponentials; `compression_second_order_of_evolutions`, the second order from the equality at all $t$; `compression_differs_at_some_time`, that the two differ at some time when $P$ does not commute with $H$.)*

A subsystem in the sense of a reducing subspace keeps its own closed evolution; a subspace that is not reducing does not.

### Weights of total labels

**III.04.C01 (Conditional theorem; for systems carrying the labels of III.01.C03; formal).** For $N$ systems with generators $J^{(i)}$, those of different systems commuting (they act on different factors, T2), and $J=\sum_iJ^{(i)}$, the projection on a total label is a polynomial in the invariant $C=J^2$: for two candidate values $c_0\ne c_1$ with $(C-c_0)(C-c_1)=0$, $P_0=(C-c_1)/(c_0-c_1)$ is a projection on which $C$ has the value $c_0$. The weight of a total label in a state is constant under a common rotation of all the systems. For two two-component systems, $C$ has the values $0$ and $2$, and the weight of the total label one is $\tfrac34+\tfrac14\langle\boldsymbol\sigma^{(1)}\cdot\boldsymbol\sigma^{(2)}\rangle$. *(Formal: `interpolation_projector`, `common_rotation_keeps_weight`, `weight_rate`; `block_second_moment`, the expansion of $C$; `weight_two_spins`, the relation of the two weights to one averaged reading; `two_spin_invariant`, for two two-component systems, $C(C-2)=0$ and the projection on the label one; `total_label_projectors`, any finite number of candidate values; `invariant_commutes_generators`, `common_rotation_commutes_invariant`, that $C$ and every polynomial in it commute with the generators and with $e^{-i\theta\,u\cdot J}$. `total_generators_brackets`, that the total generators have the brackets of III.01.C03; `common_rotation_is_product`, that the product of the rotations of the single systems is $e^{-i\theta\,u\cdot J}$; `mean_constant_of_commute`, that the mean of a matrix commuting with $u\cdot J$ is unchanged by this rotation; `two_spin_values_occur`, that both values $0$ and $2$ occur; `two_spin_weight_in_state`, the mean of the projection in a state.)*

### The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$ | finite dimension; any state |
| product exactly when the two-by-two minors of the coefficients $\psi_{ij}$ vanish | pure states; any finite dimensions |
| the partial transpose of a separable state is positive | necessary only |
| $\lvert\varphi(C)\rvert\le2$ | commuting $A_1$, $A_2$; each $A_i$ commuting with each $B_j$; self-adjoint, squares one |
| the reduced dynamics is a state | a joint unitary evolution of a product state |

### Conditions and open points of chapter 4

**Conditional.** All statements are conditional on finite dimension and on composition by the tensor product. The statement on the weights of total labels is conditional, in addition, on the labels of III.01.C03 (III.04.C01).

**Not shown.**
- Infinite dimension.
- A necessary and sufficient criterion of entanglement for mixed states in arbitrary finite dimension (a negative eigenvalue of the partial transpose is sufficient, by III.04.T04).
- Laws for the reduced dynamics beyond its being a state: chapter 9.
- Identical systems: chapter 5.

## A.5 Exchange symmetry and exclusion

**Results used.** The chapter uses composition by the tensor product (chapter 4, T2) and joint labels (III.01.T02).

**Premises of this chapter.**

- *(X1) A state of $n$ identical systems* with one-particle labels in a set of $k$ modes is a function of $n$ labels (a vector of the $n$-fold tensor product).
- *(X2) Exchange keeps the ray.* Exchanging two systems of one kind multiplies the state by a number. This is a condition proposed here.
- *(X3) The sector of a kind of system* (input): which of the two sectors of III.05.T01 a kind of system occupies. It is not derived.

The systems with symmetric states are called bosons and those with antisymmetric states fermions; the two are treated separately throughout.

**Known results.** The two sectors and their occupation statistics are those of Bose (1924), Einstein (1924), Fermi (1926) and Dirac (1926); the operators on the sum of the sectors are those of Fock (1932). That two fermions do not occupy one mode is the rule of Pauli (1925).

### The two sectors

**III.05.T01 (Theorem, only two sectors under X2; formal).** In any representation of the permutations of $n$ objects, a non-zero vector that every exchange of two objects multiplies by a number is multiplied by $+1$ by all exchanges or by $-1$ by all.

*Proof.* An exchange squares to the identity, so its number is $\pm1$. Any two exchanges are conjugate by a permutation, and conjugation does not change the number by which a common eigenvector of all exchanges is multiplied: if $\tau'=\pi\tau\pi^{-1}$ and $\pi$ is a product of exchanges, $\pi v=\pm v$, so, by $\tau'v=\pi\tau\pi^{-1}v$, the vector is multiplied by the number of $\tau$. For a kind of system whose states form a linear space, both signs cannot occur: the sum of a symmetric and an antisymmetric vector is not multiplied by a number. ∎ *(Formal: `exchange_sector`.)*

Representations in which exchange does not keep the ray are excluded by X2. They are not shown to be impossible.

**III.05.T02 (Theorem, the occupancy rule of the antisymmetric sector; formal).** A function of $n$ labels that changes sign under the exchange of two of its arguments vanishes whenever those two labels are equal. In the antisymmetric sector no mode is occupied twice; in the symmetric sector there is no such restriction.

*Proof.* $f(\dots,i,\dots,i,\dots)=-f(\dots,i,\dots,i,\dots)$. ∎ *(Formal: `antisymmetric_vanishes_on_repeated`; for the symmetric sector, `symmetric_function_on_repeated`.)*

This is the exclusion principle of Pauli, here a theorem once the sector is chosen. The choice of sector for a kind of system is X3; the connection of that choice with the label of III.01.C03 is not derived.

**III.05.T03 (Theorem, the sizes of the two sectors; formal in part).** For $n$ systems in $k$ modes the symmetric sector has dimension $\binom{n+k-1}{n}$ and the antisymmetric sector $\binom kn$: the numbers of occupation patterns $(n_1,\dots,n_k)$ with total $n$, with occupations unrestricted or restricted to $0$ and $1$. *(Formal: `symmetric_sector_count`, `antisymmetric_sector_count`, the numbers of multisets and of sets; that these are the dimensions of the sectors is proved by hand.)*

Thus the *occupation numbers* $(n_1,\dots,n_k)$ together, where $n_j$ is the number of systems in the mode $j$, are a complete label of a basis of each sector: the symmetrized, or antisymmetrized, product vectors, one for each admitted pattern, are non-zero, have disjoint supports and span the sector. Identical systems are described by the number in each mode, not by an assignment of individual systems to modes.

### A variable number of particles: fermions

**III.05.T04 (Theorem, the operators of the antisymmetric sector; formal in part).** The antisymmetric sectors for all $n$ together are the exterior algebra of the space of modes. Let $b_i^\dagger$ be multiplication by the $i$-th basis vector and $b_i$ contraction with the $i$-th coordinate. Then, for any number of modes,

$$\{b_i,b_j^\dagger\}=\delta_{ij},\qquad\{b_i,b_j\}=0,\qquad\{b_i^\dagger,b_j^\dagger\}=0,\qquad(b_i^\dagger)^2=0 .$$

The number operators $N_j=b_j^\dagger b_j$ are commuting projections with the occupation $n_j\in\{0,1\}$ as their value.

*Proof.* Multiplication by a vector squares to zero in the exterior algebra, which gives the third and fourth relations; contraction is an antiderivation, $b_i(e_j\wedge x)=\delta_{ij}x-e_j\wedge b_ix$, which is the first; contractions anticommute. $N_j^2=b_j^\dagger(1-b_j^\dagger b_j)b_j=N_j$. ∎ *(Formal: `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`, `fock_create_twice`, `number_elements`; for two modes also `car_two_modes`; `number_values`, that a projection has no value other than $0$ and $1$; `number_selfadjoint`, that $b^\dagger b$ is self-adjoint where $b^\dagger$ is the adjoint of $b$; `number_value_is_occupation`, `fock_number_value`, that the value of $N_j$ on a product of basis vectors is the occupation. That multiplication is the adjoint of contraction, and the identification of the exterior algebra with antisymmetric functions are by hand.)*

### A variable number of particles: bosons

**III.05.T05 (Theorem, the operators of one symmetric mode and of several; formal).** On the space with basis $|n\rangle$, $n=0,1,2,\dots$, let $a|n\rangle=\sqrt n\,|n-1\rangle$ and $a^\dagger|n\rangle=\sqrt{n+1}\,|n+1\rangle$. Then $[a,a^\dagger]=1$ and $a^\dagger a|n\rangle=n|n\rangle$. For any finite number of modes there is a family $a_i$ with $[a_i,a_j^\dagger]=\delta_{ij}$ and $[a_i,a_j]=0$. *(Formal: `ccr_same`, `number_apply`, for the modes; `canonical_pair`, `exists_canonical_family`, `ccr_distinct`, `lower_commute`, for pairs with $[X_i,Y_j]=2i\,\delta_{ij}$; `lowerMode`, `raiseMode`, the operators for any number of modes, as maps on all functions of the occupations, those with finitely many non-zero components included, with `mode_number_apply`, `mode_commutator_same`, `mode_commutator_distinct`, and `exists_bosonic_family`, all the relations together.)*

These operators are unbounded: they are defined on vectors with finitely many non-zero components, and the relation $[a,a^\dagger]=1$ holds there. No such relation holds for bounded operators on any space (III.02.T07, the remark).

**III.05.T06 (Theorem, both sectors by one construction; formal in part).** On functions of $n$ labels put $(a_if)(x')=f(i,x')$ and $(a_j^\dagger g)(x)=\sum_m\varepsilon^m\,\delta(j,x_m)\,g(x\text{ without }x_m)$, positions counted from zero ($a_i$ is zero on functions of no labels), with $\varepsilon=+1$ in the symmetric and $-1$ in the antisymmetric sector. Then $a_j^\dagger$ maps the sector of $n-1$ labels into that of $n$, and

$$a_ia_j=\varepsilon\,a_ja_i,\qquad a_i^\dagger a_j^\dagger=\varepsilon\,a_j^\dagger a_i^\dagger,\qquad a_ia_j^\dagger-\varepsilon\,a_j^\dagger a_i=\delta_{ij}.$$

Here $a_j^\dagger$ is a notation: for the plain inner product of functions it is $n$ times the adjoint of $a_j$ on the sector of $n$ labels. *(Formal, the third relation on functions of at least one label and the first on a sector: `lower_raise`, `lower_lower`; for $\varepsilon=-1$ on the exterior algebra: `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`.)*

*Proof.* That $a_j^\dagger g$ lies in the sector: exchanging the positions $p$, $p+1$ exchanges the terms $m=p$ and $m=p+1$, with a factor $\varepsilon$, and the other terms acquire the factor $\varepsilon$ from $g$. The first relation is the symmetry of $f$ in its first two arguments; the second follows in the same way: removing two entries in the opposite order shifts one position by one, which gives the factor $\varepsilon$. For the third, $(a_ia_j^\dagger g)(x')=\sum_m\varepsilon^m\delta(j,x_m)g(\dots)$ over the positions of $(i,x')$: the term $m=0$ is $\delta_{ij}\,g(x')$, and the terms $m\ge1$ are $\varepsilon$ times those of $(a_j^\dagger a_ig)(x')$, the positions in $x'$ being shifted by one. ∎ *(Verified for both signs up to three modes and three particles by a program in exact arithmetic (Appendix R).)*

Thus the commutators of the bosonic operators and the anticommutators of the fermionic operators follow in the same way from the exchange symmetry and the given maps; the symmetry alone does not fix the normalization of the maps. With $a_i$ on functions of $n$ labels multiplied by $\sqrt n$, and $a_j^\dagger$ into functions of $n$ labels divided by $\sqrt n$, the two are adjoint to each other, the relations are kept, and for $\varepsilon=1$ they are the operators of III.05.T05.

### Occupation statistics

**III.05.T07 (Theorem, sums over occupations; formal).** For finitely many modes $a$ with ratios $0\le r_a<1$:

$$\sum_{(n_a)}\prod_ar_a^{n_a}=\prod_a\frac1{1-r_a};\qquad\text{with occupations restricted to }0,1:\ \prod_a(1+r_a),$$

the second with no condition on the $r_a$. For one mode with unrestricted occupation and weights $(1-r)r^n$: $\langle N\rangle=r/(1-r)$ and $\mathrm{Var}\,N=\langle N\rangle(1+\langle N\rangle)$. With occupation $0$ or $1$ and weights in the ratio $1:r$, $r\ge0$: $\langle N\rangle=r/(1+r)$ and $\mathrm{Var}\,N=\langle N\rangle(1-\langle N\rangle)$. With $r=e^{-x}$ the two means are $1/(e^x-1)$ and $1/(e^x+1)$. *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `mean_occupation`, `grand_fermi_occupation`, `occupation_exp`; `two_mode_free_closed`, the first sum for two modes; `restricted_occupation_sum`, the second sum; `bose_second_moment`, `bose_occupation_variance`, `fermi_occupation_variance`, the variances; `occupation_sum_product`, the first sum for any finite number of modes; `fermi_occupation_ratio`, the formulas for occupation $0$ or $1$ written in $r$.)*

The weights $r^n$ are those of chapter 8; here they are a given family. The two cases differ only in the range of the occupation.

### The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| occupations $0$ or $1$ | the antisymmetric sector |
| $\{b_i,b_j^\dagger\}=\delta_{ij}$ | the exterior algebra; any number of modes; bounded operators |
| $[a_i,a_j^\dagger]=\delta_{ij}$ | vectors with finitely many components; finitely many modes |
| $\sum\prod r_a^{n_a}=\prod(1-r_a)^{-1}$ | $0\le r_a<1$; finitely many modes |

**Infinitely many modes.** The sums and products then need convergence: the product is finite when $\sum_ar_a$ is. The operators are then those of the realizations of chapters 6, 7 and 10.

### Conditions and open points of chapter 5

**Input.** The input is the sector that a kind of system occupies (X3).

**Not shown.**
- The sector from another property of the system (a connection of the label of III.01.C03 with statistics).
- Sectors in which exchange does not keep the ray.
- The second relation of III.05.T06 for general $\varepsilon$, and that $a_j^\dagger$ keeps the sector, as formal statements; a formal proof of the identification of the exterior algebra with antisymmetric functions ($e_{i_1}\wedge\dots\wedge e_{i_n}\mapsto(n!)^{-1/2}\sum_\pi\mathrm{sgn}(\pi)\,e_{i_{\pi(1)}}\otimes\dots\otimes e_{i_{\pi(n)}}$).
- Interacting fermions: the interacting results of chapters 7 and 10 are for bosons only.

## A.6 Scalar and gauge fields

**Results used.** The chapter uses, for Appendix A.6 (The free equations on a configuration of the spacetime–scale model), the reduction to a configuration of the spacetime–scale model with its phase (I.11.T02, I.10.T01), the two configurations with their reciprocal law (II.03.T06, II.03.T07) and one constant for all directions (II.02.C04). It uses the operators of modes (III.05.T04, III.05.T05), the reconstruction of an action functional from a closed response (I.04.T06, I.05.T06), whose steps are carried out here for the responses F2 and F5, the identities of a field strength (I.07.T03), and, for comparison, the relation of the hyperbolic kinematics (II.02.T05) and the charged wave (II.07.C01).

**Premises of this chapter.** The premises are selected realizations.

- *(F1) Modes.* A field is expanded in mode functions $u_j$, with one pair of operators for each mode.
- *(F2) The scalar response.* $\alpha_\phi(v)=\int v\,\big(-(\Box+\mu^2)\phi\big)\,d^4x$, with $\Box=\partial_t^2-\nabla^2$ in units in which the characteristic constant is one.
- *(F3) The first-order relations.* Elements $\gamma^\mu$ of an algebra with $\gamma^\mu\gamma^\nu+\gamma^\nu\gamma^\mu=2\eta^{\mu\nu}$ with $\eta=\mathrm{diag}(1,-1,-1,-1)$, supplied, not derived.
- *(F4) A connection.* Elements $A_\mu$ of an algebra with commuting derivations $\partial_\mu$, and $D_\mu=\partial_\mu+A_\mu$ on fields; on a field strength, and on every quantity that transforms by conjugation, the variation of the connection included, $D_\mu F=\partial_\mu F+[A_\mu,F]$.
- *(F5) The linear constitutive response of the gauge field,* $F/g^2$, with a constant coupling $g\ne0$, and a symmetric, bilinear, non-degenerate pairing $\langle\cdot,\cdot\rangle$ of field strengths that is unchanged by conjugation, compatible with the derivations, $\partial_\mu\langle X,Y\rangle=\langle\partial_\mu X,Y\rangle+\langle X,\partial_\mu Y\rangle$, and whose sign is fixed by convention.

**Known results.** The field strength as a commutator of covariant derivatives and the quadratic gauge action (III.06.T03, III.06.C03) are those of Yang and Mills (1954); the equation of the free scalar field is that of Klein (1926) and Gordon (1926), and its first-order factorization that of Dirac (1928).

### Modes and field operators

**III.06.T01 (Theorem, the commutator of a field operator; formal in part).** *Conditions.* For finitely many modes the identity holds pointwise. For a complete orthonormal family the kernel is $\delta_{xy}$ on a space of sequences; on $L^2(\mathbb R^d)$ it is not a function and the statement is meant after smearing with test functions. For bosonic mode operators and $\Psi(x)=\sum_ju_j(x)\,a_j$:

$$[\Psi(x),\Psi^\dagger(y)]=\sum_ju_j(x)\,\overline{u_j(y)}=:K(x,y).$$

For orthonormal modes $K$ is Hermitian and reproduces itself under integration: it is the kernel of the projection on the span of the modes. *(Formal: `ccr_same`, `ccr_distinct`, `lower_commute`, `field_commutator_kernel`, `kernel_is_projection`, `kernel_hermitian`, `kernel_integral`, the commutator for two modes; the kernel for finitely many modes, for finite sums and for an integral; `field_commutator_finite`, the commutator for any finite number of modes; `kernel_projects_on_span`, `kernel_annihilates_orthogonal`, the projection on the span, on a finite set of points; `kernel_integral_apply`, `kernel_projects_on_span_integral`, `kernel_annihilates_orthogonal_integral`, the same for an integral. The statements for a complete family, on a space of sequences and after smearing, are by hand.)*

For a complete orthonormal family of modes on $L^2(\mathbb R^d)$ the kernel is that of the identity, which is not a function: the field at a point is then not an operator, and fields are smeared with test functions. Products of field operators are taken on the vectors with finitely many particles.

**III.06.T02 (Theorem, a cut-off of the occupations loses the commutator; formal).** With finitely many modes and occupations cut off at a finite value the operators are finite matrices, the commutator of any two has trace zero, and no commutator equals the identity. *(Formal: `cutoff_commutator_trace`, `commutator_trace_zero_ne_one`.)*

Hence unbounded occupations are needed for the bosonic relations. This is a condition on the representation; in this paper the occupations are unbounded.

### The free equation of second order

**III.06.C01 (Conditional theorem, the scalar action and its equation; under F2; formal in one step).** The response of F2 is symmetric on fields of compact support. Its radial integral is

$$S[\phi]=\tfrac12\int\big(\partial_\nu\phi\,\partial^\nu\phi-\mu^2\phi^2\big)\,d^4x,$$

and variations vanishing on the boundary give $(\Box+\mu^2)\phi=0$. A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ solves it exactly when $\omega^2=\mu^2+|\mathbf k|^2$.

*Proof.* Symmetry: $\int v\,\Box\phi=\int\phi\,\Box v$ by two integrations by parts. The radial integral of a linear symmetric response is half its value on the pair $(\phi,\phi)$: $S=\tfrac12\alpha_\phi(\phi)=-\tfrac12\int\phi(\Box+\mu^2)\phi$, and one integration by parts gives the displayed form. ∎ *(Formal: `wave_operator_symmetric`, one integration by parts in one direction; the symmetry, by integrating twice in each direction, and the remaining steps are proved by hand.)*

This is the Klein–Gordon equation. Its relation of frequency and wave number is that of II.02.T05 with $\omega_0=\mu$ and unit constant; this is the hyperbolic branch of the kinematics, which appears here as the equation of a free field.

### The free equation of first order

**III.06.C02 (Conditional theorem, the factorization; under F3; formal).** *Conditions.* The matrices are constant and commute with the derivatives, the mass is a constant scalar, and the fields are smooth, so that the partial derivatives commute. With $\Gamma=\gamma^\nu\partial_\nu$: $\Gamma^2=\Box$, and

$$(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2).$$

A solution of $(i\Gamma-\mu)\psi=0$ satisfies $(\Box+\mu^2)\psi=0$ in each component.

*Proof.* $\Gamma^2=\tfrac12(\gamma^\mu\gamma^\nu+\gamma^\nu\gamma^\mu)\partial_\mu\partial_\nu=\eta^{\mu\nu}\partial_\mu\partial_\nu$, since the derivatives commute. Expanding the product gives the second relation. ∎ *(Formal: `clifford_square`, `clifford_commuting`, `first_order_factorization`, `dirac_implies_second_order`; `first_order_solution_second_order`, the consequence for a solution, for linear operators with $\Gamma^2=\Box$ on a space of fields. `gamma_derivative_squared`, that $\Gamma$ formed with the partial derivatives of functions with several components (`gammaDerivative`) satisfies $\Gamma^2=\eta^{\mu\nu}\partial_\mu\partial_\nu$ on functions twice continuously differentiable at the point. For $\Gamma$ and $\Box$ as linear maps of the space of smooth functions with several components (`smoothFields`, `gammaOperator`, `boxOperator`), on which the partial derivatives commute: $\Gamma^2=\Box$, `gamma_operator_squared`; the factorization, `factorization_on_smooth_fields`; the consequence for a smooth solution, at every point, `smooth_first_order_solution_second_order`.)*

This is the factorization of Dirac. The converse fails: the second-order equation by itself selects neither the elements $\gamma^\mu$, nor the number of components, nor a first-order equation, nor a statistics. The relations F3 are supplied.

### Gauge structures

**III.06.T03 (Theorem, the field strength as a commutator; an identity; formal).** Under F4, for every $\psi$:

$$[D_\mu,D_\nu]\psi=F_{\mu\nu}\psi,\qquad F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu+[A_\mu,A_\nu].$$

Under a gauge transformation $D'_\mu=UD_\mu U^{-1}$: $F'_{\mu\nu}=UF_{\mu\nu}U^{-1}$.

*Proof.* Antisymmetrize

$$D_\mu D_\nu\psi=\partial_\mu\partial_\nu\psi+(\partial_\mu A_\nu)\psi+A_\nu\partial_\mu\psi+A_\mu\partial_\nu\psi+A_\mu A_\nu\psi .$$

$UD_\mu U^{-1}UD_\nu U^{-1}=UD_\mu D_\nu U^{-1}$. By the product rule $D'_\mu=\partial_\mu+A'_\mu$ with $A'_\mu=UA_\mu U^{-1}-(\partial_\mu U)U^{-1}$, so that $F'_{\mu\nu}$ is formed from $A'$ as $F_{\mu\nu}$ is from $A$; here $\partial_\mu\partial_\nu U=\partial_\nu\partial_\mu U$ is used, the derivations of F4 commuting. ∎ *(Formal: `curvature_from_commutator`, for $\psi$ in the algebra of the potentials; `curvature_from_commutator_module`, for fields with values in another space; `curvature_conjugation`, and `field_strength_gauge_transform`, that $[D'_\mu,D'_\nu]\psi=(UF_{\mu\nu}U^{-1})\psi$. `transformed_covariant_derivative`, that $D'_\mu=\partial_\mu+A'_\mu$; `field_strength_of_transformed_potential`, that the field strength formed from $A'$ is $UF_{\mu\nu}U^{-1}$, for derivations that commute on $U$.)*

These are identities: they hold for every connection, with no equation assumed. For commuting $A_\mu$ the last term vanishes and $F$ is the field strength of chapter 6 of Paper II, with its two identities. The covariant derivative of II.07.C01 is the case of one component.

**III.06.C03 (Conditional theorem, the quadratic gauge action and its equation; under F4, F5 and the conditions stated; formal in two steps).** *Conditions, for the variation and the equation.* The connection and its variations are smooth functions on a region of spacetime with values in the algebra, the indices are raised with the constant $\eta$ of F3, and the pairing is taken at each point. The integral $\int\partial_\mu h\,d^4x$ vanishes for every smooth scalar function $h$ of compact support, as it does for the coordinate derivatives; this does not follow from F4 and F5 for derivations in general. The invariance of the pairing is used in its infinitesimal form, $\langle[A,X],Y\rangle+\langle X,[A,Y]\rangle=0$. For the linear response $F/g^2$ the radial integral in the space of field strengths is $\langle F,F\rangle/2g^2$ for each independent component; the independent components are the pairs $\mu<\nu$, each counted twice in the sum over all $\mu$, $\nu$; hence

$$S=\frac1{4g^2}\int\langle F_{\mu\nu},F^{\mu\nu}\rangle\,d^4x .$$

With $\delta F_{\mu\nu}=D_\mu\delta A_\nu-D_\nu\delta A_\mu$ and one integration by parts, variations of compact support give $D_\mu F^{\mu\nu}=0$.

*Proof.* $\delta S=\tfrac1{g^2}\int\langle D_\mu\delta A_\nu,F^{\mu\nu}\rangle=-\tfrac1{g^2}\int\langle\delta A_\nu,D_\mu F^{\mu\nu}\rangle$, since $\partial_\mu\langle X,Y\rangle=\langle D_\mu X,Y\rangle+\langle X,D_\mu Y\rangle$ by the compatibility of the pairing with the derivations and its invariance, and the integral of the left side vanishes for $X$ of compact support; non-degeneracy gives the equation. ∎ *(Formal: `radial_density`, `density_pairs`. The variation and the equation are derived by hand.)*

This is the action of Yang and Mills with its equation. The equation is dynamical: it holds for stationary connections. The constitutive choice F5 has to be justified separately; the coupling $g$ is not identified with any coupling of the models of chapter 7.

### The free equations on a configuration of the spacetime–scale model

The free equations of Appendix A.6 (The free equation of second order) and Appendix A.6 (The free equation of first order) use the quadratic form $p_t^2-|\mathbf p|^2$ on phase covectors and a representation of its Clifford relations. Here the form is that of a configuration of the geometry with a scale dimension, the scale-dependent form of the deformation theory (Paper I, the part before chapter 10, and chapter 11), called here the spacetime–scale model. On a stationary configuration $s=f(x)$ with clock rate $N_f$ and spatial metric $q_f$ (I.11.T02), and with one constant $c_*>0$ for all directions (II.02.C04), put

$$G_f=c_*^2N_f^2\,dt^2-q_f,\qquad w_f=\sqrt{|\det G_f|},\qquad Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta .$$

The two configurations of II.03.T06 are used: the flat reference $s=0$ and the static family $s=f_m$, $f_m(r)=2\sqrt{2m(r-2m)}$, with $A=1-2m/r$, on which the square of the clock rate is $A$ and the spatial metric is $A^{-1}dr^2+r^2d\Omega^2$.

**III.06.C04 (Conditional theorem, the scalar equation on a configuration; under F2 with the form of the configuration; formal in part).** The functional $S_f[\phi]=\tfrac12\int w_f\big(G_f^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi-\mu^2\phi^2\big)$ is stationary at a field $\phi$ of class $C^2$, with $w_f$ and $G_f^{\alpha\beta}$ of class $C^1$, for variations of compact support exactly when

$$w_f^{-1}\partial_\alpha\big(w_fG_f^{\alpha\beta}\partial_\beta\phi\big)+\mu^2\phi=0 .$$

On $s=0$, in Cartesian coordinates, $w_f=c_*$ and the equation is $(c_*^{-2}\partial_t^2-\Delta+\mu^2)\phi=0$, which with $c_*=1$ is III.06.C01. On $s=f_m$ the form has the diagonal entries $c_*^2A$, $-A^{-1}$, $-r^2$, $-r^2\sin^2\vartheta$, $w_f=c_*r^2\sin\vartheta$ (in the chart $r>2m$, $0<\vartheta<\pi$), and

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0 .$$

*Proof.* $\delta S_f[v]=\int w_f\big(G_f^{\alpha\beta}\partial_\alpha v\,\partial_\beta\phi-\mu^2v\phi\big)=-\int v\,\big[\partial_\alpha(w_fG_f^{\alpha\beta}\partial_\beta\phi)+w_f\mu^2\phi\big]$, by integration by parts with the variation vanishing at the boundary. The two forms follow by substitution. ∎ *(Formal: `weighted_parts`, the step of variation in one variable; `static_density`, `static_form_reciprocal`, `static_scalar_coefficients`, the coefficients of the static form. The assembly in four variables is by hand. Program R01.)*

**III.06.C05 (Conditional theorem, the symbol of the first-order equation on a configuration; under F3; formal in part).** If $\gamma^a$ satisfy $\gamma^a\gamma^b+\gamma^b\gamma^a=2\eta^{ab}$ and $\gamma_f^\alpha=e_a{}^\alpha\gamma^a$ in a frame of $G_f$ (a diagonal frame suffices for the two configurations), then for every covector $p$

$$\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I .$$

On the static form, with the coframe $(c_*\sqrt A\,dt,\ dr/\sqrt A,\ r\,d\vartheta,\ r\sin\vartheta\,d\varphi)$, $Q_f(p)=p_t^2/(c_*^2A)-A\,p_r^2-p_\vartheta^2/r^2-p_\varphi^2/(r^2\sin^2\vartheta)$, the quadratic form of the scalar operator of III.06.C04, and the first-order equation with the connection of this coframe is

$$\Big[\frac{i\gamma^0}{c_*\sqrt A}\partial_t+i\gamma^1\sqrt A\Big(\partial_r+\frac1r+\frac{A'}{4A}\Big)+\frac{i\gamma^2}{r}\Big(\partial_\vartheta+\tfrac12\cot\vartheta\Big)+\frac{i\gamma^3}{r\sin\vartheta}\partial_\varphi-\mu\Big]\psi=0 .$$

The terms $1/r+A'/(4A)$ and $\tfrac12\cot\vartheta$, multiplied by the factors $\sqrt A$ and $1/r$ that stand before their brackets, are half the divergences of the radial and of the polar frame vector, $\tfrac12w_f^{-1}\partial_\mu(w_fe_a{}^\mu)$. The connection is the torsion-free metric connection, $de^a+\omega^a{}_b\wedge e^b=0$, with $\nabla_\mu=\partial_\mu+\tfrac14\omega_{bc\mu}\gamma^b\gamma^c$ on the components; its contraction $\tfrac14\gamma^a\omega_{bca}\gamma^b\gamma^c$ is half the divergence of each frame vector times its $\gamma^a$, together with a part totally antisymmetric in the three indices, and that part vanishes for a diagonal coframe, for which $e^a\wedge de^a=0$. On $s=0$, in the Cartesian frame and with $c_*=1$, the equation is III.06.C02. On each configuration the temporal and radial part of $Q_f$ is the form preserved by the dual of the reciprocal action of scale (II.03.T07): the form of the kinematic branch in the temporal and radial part, the principal symbol of the scalar equation up to its sign and the square of the Clifford symbol are one form.

*Proof.* $(\gamma_f^\alpha p_\alpha)^2=\tfrac12\{\gamma_f^\alpha,\gamma_f^\beta\}p_\alpha p_\beta=e_a{}^\alpha e_b{}^\beta\eta^{ab}p_\alpha p_\beta=G_f^{\alpha\beta}p_\alpha p_\beta$. ∎ *(Formal: `clifford_square`, `frame_clifford_square`, the symbol in a diagonal frame; `static_connection_coefficient`, the coefficient $A'/(4A)$. The equation with its connection terms is by hand. Program R01.)*

**III.06.T04 (Theorem, the phase factor of a scale mode on a configuration; formal).** For the phase $d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x-\kappa\,ds$ of the model (I.10.T01), a mode $e^{i\kappa s}$ restricted to a configuration carries the factor $e^{i\kappa f}$, and

$$\partial_\alpha\big(e^{i\kappa f}\phi\big)=e^{i\kappa f}\big(\partial_\alpha\phi+i\kappa\,\partial_\alpha f\,\phi\big).$$

*(Formal: `phase_factor_derivative`. Program R01.)* For one mode this is a change of phase; two modes compared coherently carry the relative factor $e^{i(\kappa_1-\kappa_2)f}$, which has no counterpart on the flat form.

The quadratic form and its Clifford representation, which the free equations use, are thus those of a configuration of the model, and the same construction gives the equations on the flat reference and on the static gravitational family. The discussion is in Paper IV, chapter 1.

### The equations of chapter 6, with their domains and conditions

| Relation | Kind | Domain and condition |
|---|---|---|
| $[\Psi(x),\Psi^\dagger(y)]=K(x,y)$ | identity of the representation | bosonic modes; finite-particle vectors |
| $(\Box+\mu^2)\phi=0$ | dynamics | F2; variations vanishing on the boundary |
| $(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2)$ | identity | F3 |
| $[D_\mu,D_\nu]=F_{\mu\nu}$; $F'=UFU^{-1}$ | identity | every connection |
| $D_\mu F^{\mu\nu}=0$ | dynamics | F4, F5 with the conditions of III.06.C03; no sources |
| the scalar and the first-order equation on a configuration (III.06.C04, III.06.C05) | dynamics | F2, F3 with the form of the configuration; for the first-order equation the torsion-free metric connection; on the static family $r>2m>0$ |

**Units.** The characteristic constant and the action constant are one in Appendix A.6 (Modes and field operators) to Appendix A.6 (Gauge structures), where $\mu$ is a frequency at rest; in Appendix A.6 (The free equations on a configuration of the spacetime–scale model) $c_*$ is written and $\mu$ is the frequency at rest divided by $c_*$.

### Conditions and open points of chapter 6

**Conditional.** The equations on a configuration of the spacetime–scale model are conditional on F2 and F3 with the form of the configuration, the first-order equation also on the choice of the torsion-free metric connection of the frame (III.06.C04, III.06.C05). The scalar action and its equation are conditional on the response F2 (III.06.C01), the factorization on the relations F3 (III.06.C02), and the quadratic gauge action with its equation on the response F5 and the conditions stated with it (III.06.C03).

**Representability alone.** Each of F1 to F5 is a selection; none is derived from the two principles.

**Not shown.**
- The quantized free field as operators on a space with infinitely many modes, with its domains: only the mode algebra and the kernel are given.
- The scalar action beyond one integration by parts, and the gauge equation, as formal statements.
- Sources for the gauge field; the coupling of the first-order field to a gauge connection.
- The relations F3 and the statistics of the first-order field from anything more basic.

## A.7 Bosons with contact interactions

**Results used.** The chapter uses the bosonic operators (III.05.T05), the closed form and its operator (III.02.C02, in its abstract steps), and the spectral theorem and the unitary group (III.01.K01; cited).

**Premises of this chapter.** The premises are the selected realizations stated below.

- *(N1) Two modes with addition energies.* The energy needed to add a particle to the mode $j$ depends on the occupations: $r_1(n,m)$, $r_2(n,m)$.
- *(N2) The cross response* $r_1=\epsilon_1+g_{12}m$, $r_2=\epsilon_2+g_{21}n$: a selection.
- *(N3) The phase rule* with the action constant $\hbar>0$: a selection.
- *(N4) The continuum data.* Dimension $d\ge1$; finitely many bosonic species; the one-particle energy $h_0=\epsilon+\kappa(-\Delta)^s$ with $\epsilon\ge0$, $\kappa>0$ and $s$ a positive integer; bounded non-negative contact terms in which up to $p$ particles meet at a point; and in each sector of $n$ particles a bounded non-negative self-adjoint collective term $B_n$.

**The spaces and the forms, written out.** The sector of $n$ particles is the space $\mathcal F_n$ of square-integrable functions of $n$ points of $\mathbb R^d$, with values in the internal indices of the species, symmetric under exchange of the particles; the full space is the sum of the sectors, with the sum of their inner products, and its vectors with finitely many non-zero components are the vectors with finitely many particles. For smooth $\psi\in\mathcal F_n$ (and by continuity on the form domain, III.07.C01) let $T_{r,n}\psi(x,Y)$ be $\psi$ with its first $r$ points set equal to $x$, $Y$ standing for the other $n-r$ points. The forms are

$$\begin{aligned}q_{0,n}[\psi]&=n\epsilon\lVert\psi\rVert^2+\kappa\sum_{j=1}^n\int|k_j|^{2s}|\widehat\psi(k)|^2dk,\\q_{r,n}[\psi]&=\binom nr\int dx\,dY\,\big\langle T_{r,n}\psi(x,Y),\,(W_r(x)\otimes I)\,T_{r,n}\psi(x,Y)\big\rangle,\end{aligned}$$

$$q_n=q_{0,n}+\sum_{r=2}^{\min(p,n)}q_{r,n},$$

with each $W_r$ a measurable, essentially bounded function whose values are positive semidefinite matrices on the internal indices of $r$ particles, and the form of the sector without particles equal to zero. The factor $\binom nr$ is the number of groups of $r$ particles: $r$ annihilations at a point $x$ applied to $\psi$ give $\sqrt{n!/(n-r)!}\,T_{r,n}\psi(x,Y)$. The smeared operators of chapter 10 are $(a(f)\psi)_{n-1}(Y)=\sqrt n\int\bar f(x)\,\psi_n(x,Y)\,dx$ and its adjoint on vectors with finitely many particles.

The results are for bosons. Nothing here is claimed for fermions.

**Known results.** The closed form and its unique self-adjoint generator (III.07.C02) are obtained by the representation theorem for closed non-negative forms (Reed and Simon (1975, 1980), vol. I, Theorem VIII.15); the unitary evolution is then given by the theorem of Stone (1932).

### Two modes

**III.07.T02 (Theorem, the energy from addition energies; formal).**

1. If the energy $E_{nm}$ depends on the occupations only, then $r_1(n,m)+r_2(n+1,m)=r_2(n,m)+r_1(n,m+1)$.
2. Conversely this closure is sufficient on non-negative occupations: the sum of the increments along any monotone path depends on its end point only.
3. Under N2 closure holds exactly when $g_{12}=g_{21}=:g$, and then, with $E_{00}=0$,
$$E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm,\qquad H=\epsilon_1N_1+\epsilon_2N_2+g\,N_1N_2 .$$
4. For $\epsilon_1,\epsilon_2,g\ge0$ the energy is non-negative; for $g<0$ it is unbounded below along $n=m$.

*Proof.* (1) Both sides are $E_{n+1,m+1}-E_{nm}$. (2) Two monotone paths with the same ends differ by a sequence of exchanges of two adjacent steps, each of which the closure leaves unchanged. (3) $\epsilon_1+g_{12}m+\epsilon_2+g_{21}(n+1)=\epsilon_2+g_{21}n+\epsilon_1+g_{12}(m+1)$ exactly when $g_{21}=g_{12}$; sum the increments along the path first in $n$, then in $m$. ∎ *(Formal: `endpoint_energy_gives_closure`, `closure_gives_endpoint_energy`, `closure_gives_reciprocity`, `energy_from_increments`, `energy_unbounded_below`, `path_independent`, `closure_iff_reciprocity`, `energy_unique_from_increments`, `energy_bounded_below`, `energy_formula`.)*

Closure is the condition of Paper I, chapter 4, that a response be the difference of a function, here in a discrete form. It holds also for $g=0$ and does not force a coupling.

**III.07.T01 (Theorem, the two-mode generator and its evolution; formal).** On the domain $\{c:\sum_{n,m}E_{nm}^2|c_{nm}|^2<\infty\}$ the diagonal operator $H$ is self-adjoint. $U(t)|n,m\rangle=e^{-iE_{nm}t/\hbar}|n,m\rangle$ satisfies $U(t+s)=U(t)U(s)$, preserves $\sum|c_{nm}|^2$, is strongly continuous, and on the domain $i\hbar\,\dot c=Hc$ at every time.

*Proof.* A multiplication operator by a real sequence on its maximal domain is self-adjoint: it is symmetric, and if $\sum_{n,m}\bar d_{nm}E_{nm}c_{nm}$ is bounded by a multiple of $\lVert c\rVert$ for all $c$ of finite support then $E\,d$ is square-summable. The rest is read from the phases. ∎ *(Formal: `diagonal_selfadjoint`, `phase_group_law`, `phase_norm`, `phase_strongly_continuous`, `phase_equation_every_time`, on components; as statements on $U(t)$ (`diagonalEvolution`) on square-summable sequences, with the constant $\hbar$: `diagonalEvolution_add`, `diagonalEvolution_zero`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`, the group law, the norm and the continuity at every time; `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt`, that $U(t)$ keeps the domain, commutes with $H$ there, and gives the equation at every time.)*

**III.07.T03 (Theorem, the two principles in the model; formal).** The first principle is realized by two different actions on histories, $i\hbar\,\partial_t$ and $H$, agreeing on the solutions. With $X=-iH/\hbar$, which does not depend on the time ($X'=0$), on the domain of $H^2$: $X'+X^2=-H^2/\hbar^2$. *(Formal: `distinct_actions`, for the fact that the two actions are different; `quadratic_relation_on_domain`, the relation $X^2=-H^2/\hbar^2$ on the domain of $H^2$, for the constant $X$.)*

The source $-H^2/\hbar^2$ is here defined from the generator; by the test stated in Appendix A.0 this is a remark on form, which by itself predicts nothing.

### The continuum: contact terms

The figure below gives the least order admitted by the criterion. It illustrates the statement that follows.

<!-- figure: contact_criterion -->

**III.07.C01 (Conditional theorem, the criterion $2s>d(p-1)$; under N4 without collective terms; formal in its inequalities).** *Conditions.* $T_{r,n}$ is defined on smooth rapidly decreasing symmetric functions and extended by continuity (Appendix M.3 and M.10); it is not defined on arbitrary square-integrable functions. For $2\le r\le\min(p,n)$ and $2s>d(r-1)$ there is a constant $C_{n,r}$ with

$$\lVert T_{r,n}\psi\rVert^2\le C_{n,r}\big(\lVert\psi\rVert^2+q_{0,n}[\psi]\big),$$

where $q_{0,n}$ is the form of the free energy. Hence for $2s>d(p-1)$ the form $q_n$ with contact terms is closed and non-negative on the form domain of $q_{0,n}$, its norm is equivalent to that of the symmetric Sobolev space of order $s$, and smooth symmetric functions of compact support are dense.

*Proof (the steps).* The set where $r$ points of $\mathbb R^d$ coincide is a subspace of codimension $c=d(r-1)$. The Fourier transform of the restriction to it is the integral of $\widehat\psi$ over the $c$ transverse frequencies $\xi$. By the weighted Cauchy–Schwarz inequality, $|\int f\,d\xi|^2\le\int w^{-1}d\xi\cdot\int w|f|^2d\xi$ with $w=(1+|\xi|^2)^s$, and $\int_{\mathbb R^c}(1+|\xi|^2)^{-s}d\xi<\infty$ exactly when $2s>c$. For integer $s\ge1$ the comparison $(1+\sum_ja_j)^s\le(n+1)^{s-1}(1+\sum_ja_j^s)$ relates the weight to the free form. ∎ *(Formal: `weighted_cauchy_schwarz`, `weight_integrable_iff`, `weight_comparison`, `weight_comparison_lower`. The Fourier transform of the restriction, the extension by continuity, the density of smooth functions and the assembly on the sectors are carried out by hand in Appendix M.3 and M.10, since Mathlib has no space of symmetric functions of several points.)*

*Remark.* The comparison $(1+\sum_ja_j)^s\le(n+1)^{s-1}(1+\sum_ja_j^s)$ is the convexity of $t\mapsto t^s$ and holds for every real $s\ge1$ *(formal: `weight_comparison_real`)*; the other steps do not use that $s$ is an integer, so the estimate holds with N4 read for real $s\ge1$ (by hand).

**III.07.X01 (Example: where the criterion places the cases; formal in part).** For $d=1$, $p=2$, $s=1$ one has $c=1<2$, and the case satisfies the criterion. For $d=3$, $p=2$ the criterion $2s>3$ requires, for integer $s$, that $s\ge2$: a kinetic term of fourth order in the derivatives. For $d=2$, $p=2$, $s=1$ one has $c=2s$, and the integral diverges logarithmically. The contact of two particles in three dimensions with a second-order kinetic term is outside what is proved. *(Formal, for the three cases: `weight_integrable_iff`, `cases_of_the_criterion`, `criterion_cases`, `border_integral_log`.)*

### The generator and the evolution on the full space

**III.07.C02 (Conditional theorem, the contact branch; under N4; the abstract steps formal, the spectral theorem cited).** For $2s>d(p-1)$:

1. the sum over sectors $q=\bigoplus_nq_n$ is a densely defined, closed, non-negative form;
2. there is exactly one self-adjoint non-negative $H$ with this form, and it maps each sector into itself (the form is a sum over sectors, so the conservation of the number of particles is built into the model, not derived);
3. $U(t)=e^{-itH/\hbar}$ is a strongly continuous unitary group; it solves $i\hbar\dot\psi=H\psi$ on the domain and in the weak form on the form domain; solutions are unique among functions with values in the form domain that are continuous in the norm of the space (Appendix M.10; for $v$ in the domain of $H$ the difference quotient of $U(t)v$ converges in norm and $q(U(t)v,\phi)=\langle HU(t)v,\phi\rangle$).

*(Formal: `form_identity`, `ham_mem`, `ham_val`, `operator_unique`, `H_selfadjoint`, `R_positive`, `H_nonneg`, `ham_inner_real`, `ham_nonneg`, for the passage from a closed form to its operator; `strong_unique`, for differentiable solutions with values in the domain. The sum over sectors, the invariance of each sector and the weak form are by hand. The unitary group is given by the cited theorem. Proof: Appendix M.2 and M.10.)*

### Local and collective terms together

**III.07.C03 (Conditional theorem, coexistence; under the hypotheses of III.07.C02, with the collective terms of N4; formal in its abstract steps).** With $\widetilde q_n=q_n+\langle\psi,B_n\psi\rangle$:

1. $\lVert\psi\rVert^2+q_n[\psi]\le\lVert\psi\rVert^2+\widetilde q_n[\psi]\le(1+\lVert B_n\rVert)\big(\lVert\psi\rVert^2+q_n[\psi]\big)$: the form norms are equivalent in each sector;
2. $\widetilde q$ has a unique self-adjoint operator $\widetilde H$, with the same domain as $H$ in each sector and $\widetilde H_n=H_n+B_n$;
3. statements 1 to 3 of III.07.C02 hold for $\widetilde q$, $\widetilde H$, $\widetilde U$.

No commutation relation between $H_n$ and $B_n$ is used. *(Proof: Appendix M.2 and M.10. Formal: `form_norms_comparable`, `form_norms_equivalent`, the equivalence of the form norms; `new_form_space_complete`, `ham_of_sum_nonneg`, the completeness of the new form space and the sum of the operators; `operator_of_sum`, `ham_of_sum`, the sum with that completeness as a hypothesis; `form_identity`, `operator_unique`. The use on the sectors, the sum over sectors and item 3 are by hand.)*

The bounds $\lVert B_n\rVert$ may grow with $n$; nothing uniform in $n$ is used, and the full domain of $\widetilde q$ may be smaller than that of $q$.

**III.07.T04 (Theorem, the two terms need not commute; formal).** For bounded $A$, $B$: if $e^{t(A+B)}=e^{tA}e^{tB}$ for all $t$, then $AB=BA$. *(Formal: `factorization_forces_commuting` for bounded $A$, $B$; `product_group_forces_commuting` for the groups.)* For the unbounded local term the statement is used in its form for unitary groups: if $\widetilde U(t)=U(t)W(t)$ for all $t$ with $U$, $W$ the groups of the two terms, then $U(t)$ and $W(s)$ commute for all $s$, $t$.

Hence, when the evolutions of the local and the collective term do not commute, the evolution of their sum is not at all times the product of their evolutions: applying one evolution after the other does not give the evolution of the sum. Neither term is required in every system; some $B_n$ may vanish.

### The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$ self-adjoint | two modes; the maximal domain |
| $\lVert T_{r,n}\psi\rVert^2\le C(\lVert\psi\rVert^2+q_{0,n}[\psi])$ | $2s>d(r-1)$ |
| unique self-adjoint $H$; unitary $U(t)$ | $2s>d(p-1)$; bounded non-negative contact terms; bosons |
| $\widetilde H_n=H_n+B_n$ | $B_n$ bounded, non-negative, self-adjoint, in each sector |

**Evidence by kind of model.** *Finite dimension:* none of this chapter. *Finite modes:* Appendix A.7 (Two modes), formal. *Continuum:* Appendix A.7 (The continuum: contact terms) to Appendix A.7 (Local and collective terms together), by hand on the sectors, with the inequalities and the abstract steps formal and the spectral theorem cited.

### Conditions and open points of chapter 7

**Conditional.** Three results are conditional: the control of the contact terms for $2s>d(p-1)$ (III.07.C01); the generator and the evolution of the contact branch (III.07.C02); and the coexistence with collective terms (III.07.C03).

**Not shown.**
- The case $2s\le d(p-1)$, which includes two-particle contact in three dimensions with a second-order kinetic term.
- Fermions with interaction.
- Collective terms that are unbounded in a sector or not bounded below.
- A formal statement of the continuum on spaces of symmetric functions.
- Whether the contact and the collective terms of N4 follow from the two principles: they are data.

## A.8 Gibbs states and occupation numbers

**Results used.** The chapter uses density matrices and the trace (chapters 3, 4), the two sectors and their occupations (III.05.T02, III.05.T07), and the generators of chapter 7.

**Premises of this chapter.**

- *(E1) The equilibrium state* of an energy $H$ at $\beta$ is $\rho_\beta=e^{-\beta H}/Z$, $Z=\mathrm{Tr}\,e^{-\beta H}$, where the trace is finite. That equilibrium is described by this state is an input: in finite dimension and for $T>0$ it is the state of least free energy (III.08.T01), and hence of largest entropy among the states with its mean energy.
- *(E2) The sector* of identical systems (input X3 of chapter 5).
- *(E3) Exchange of quanta* with a reservoir at a chemical potential $\mu$, for the statements that contain $\mu$: the equilibrium weights are then $e^{-\beta(H-\mu N)}$, an input of the same standing as E1.

**Known results.** The equilibrium state and its least free energy are standard (von Neumann (1932), Ruelle (1969)); the inequality behind them is that of Klein (1931), and the bounds of III.08.T06 are those of Peierls (1938) and of Bogoliubov, for which see Ruelle (1969). The relation of III.08.T02 is the condition of Kubo (1957) and Martin and Schwinger (1959), in the form studied by Haag, Hugenholtz and Winnink (1967); see Bratteli and Robinson (1987, 1997). The occupation distributions of III.08.C01 are those of Bose (1924), Einstein (1924), Fermi (1926) and Dirac (1926).

### The equilibrium state in finite dimension

**III.08.T01 (Theorem, the equilibrium state: normalization and the free energy; formal).** In finite dimension, for a self-adjoint $H$ and real $\beta$ with $T=1/\beta>0$:

1. $\rho_\beta$ is positive semidefinite with trace one;
2. for every state $\rho$, $\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ge-T\ln Z$, with equality exactly for $\rho=\rho_\beta$; here $\mathrm{Tr}(\rho\ln\rho)=\sum_ap_a\ln p_a$ over the eigenvalues of $\rho$, with $0\ln0=0$.

*Proof.* (1) $e^{-\beta H}$ is positive definite. (2) Let $p_a$, $|a\rangle$ be the eigenvalues and eigenvectors of $\rho$ and $E_b$, $|b\rangle$ those of $H$, and $w_{ab}=|\langle a|b\rangle|^2$: non-negative, with unit row and column sums. Then $\mathrm{Tr}(\rho H)=\sum_{ab}p_aw_{ab}E_b$. With $q_b=e^{-\beta E_b}/Z$, the inequality of Klein in spectral form, $\sum_ap_a\ln p_a-\sum_{ab}p_aw_{ab}\ln q_b\ge\sum_ap_a-\sum_bq_b=0$, gives the claim after inserting $\ln q_b=-\beta E_b-\ln Z$. Equality in the inequality of Klein forces $p_a=q_b$ wherever $w_{ab}\ne0$, which is $\rho=\rho_\beta$. ∎ *(Formal: `gibbs_state`, item 1; `free_energy_minimum_matrix`, the inequality for matrices, and `gibbs_free_energy_value`, the equality for $\rho_\beta$; their steps `klein_spectral`, `gibbs_minimizes_general`, `trace_spectral`, `unitary_row_sum`, `unitary_col_sum`, `gibbs_spectral`, `diag_weights`, `entropy_diagonal`, `klein_matrix`, `eigenvalues_sum_of_trace_one`, `partition_trace_spectral`; `free_energy_minimum_iff`, item 2 as stated, with `klein_term` and `free_energy_equality_only_gibbs`, that equality holds only for $\rho_\beta$.)*

The state $\rho$ need not commute with $H$. Where it does not, the squared overlaps $w_{ab}$ of the two eigenbases enter; that is the content of the quantum statement beyond the classical one (II.08.C01), in which $w$ is the identity.

**III.08.T02 (Theorem, a relation that characterizes the equilibrium state; formal).** For an additive $\tau$ with $\tau(XY)=\tau(YX)$ and an invertible $E$: $\tau\big(E\,A\,(EBE^{-1})\big)=\tau(E\,B\,A)$. With $E=e^{-\beta H}$ and $\alpha_t(B)=e^{itH}Be^{-itH}$ (time in units with the action constant one) this is $\varphi_\beta\big(A\,\alpha_{t+i\beta}(B)\big)=\varphi_\beta\big(\alpha_t(B)\,A\big)$. Conversely, in finite dimension, a state $\rho$ with $\mathrm{Tr}(\rho\,A\,EBE^{-1})=\mathrm{Tr}(\rho\,BA)$ for all $A$, $B$ satisfies $EBE^{-1}\rho=\rho B$ for all $B$, so $E^{-1}\rho$ commutes with every matrix and $\rho\propto E$. *(Formal: `kms_relation`; `kms_converse`, the converse; `shifted_evolution`, that $\alpha_{t+i\beta}(B)=E\,\alpha_t(B)E^{-1}$ for $E=e^{-\beta H}$; `kms_gibbs_instance`, `kms_gibbs_matrix`, the relation for this $E$, the second in the state $\varphi_\beta$ of matrices. This is the condition of Kubo, Martin and Schwinger.)*

**III.08.T03 (Theorem, two covariances of one state; formal).** For a density matrix with positive eigenvalues $p_a$ and a self-adjoint $A$ with centred part $A_c$, $0\le\int_0^1\mathrm{Tr}(\rho^{1-u}A_c\rho^uA_c)\,du\le\mathrm{Tr}(\rho A_c^2)$. *Proof.* In the eigenbasis of $\rho$ the left side is $\sum_{ab}|(A_c)_{ab}|^2\,(p_a-p_b)/(\ln p_a-\ln p_b)$ (the quotient read as $p_a$ where $p_a=p_b$) and the right side is $\sum_{ab}|(A_c)_{ab}|^2\,(p_a+p_b)/2$; the logarithmic mean of two positive numbers is at most their arithmetic mean. ∎ *(Formal: `logMean_le_arith`, `integral_interpolation`, for $p_a\ne p_b$; `interpolation_equal_levels`, for $p_a=p_b$; `bkm_le`. For a state that is diagonal in the chosen basis: `covariance_expansion`, the expansion of both traces; `interpolation_integral_bounds`, the bounds of each term; `two_covariances_inequality`, both inequalities. `two_covariances_inequality_general`, both inequalities as stated, for a self-adjoint $\rho$ with positive eigenvalues in any basis and every self-adjoint $A$, with $\rho^u$ formed from the eigenvalues in an orthonormal basis of eigenvectors (`statePower`).)*

For $\rho=e^{-\beta H}/Z$ with $\beta>0$, the left side times $\beta$ is known to be the response of the mean of $A$, its derivative at $\lambda=0$ in the equilibrium state of the energy $H-\lambda A$ (not proved here); the right side is the fluctuation of $A$. The two sides agree when $A$ commutes with $\rho$. With this reading, therefore, the response divided by $\beta$ is at most the fluctuation, with equality when $A$ commutes with $\rho$.

### The trace and its conditions

**III.08.T04 (Theorem, free modes; formal).** *(Proof: Appendix M.7.)* For $\beta>0$ and one bosonic mode with spacing $\epsilon>0$: $Z=(1-e^{-\beta\epsilon})^{-1}$; with spacing zero or negative the sum over occupations diverges. For finitely many modes $Z$ is the product of the one-mode functions. For infinitely many modes with $\epsilon_j>0$ the product $\prod_j(1-e^{-\beta\epsilon_j})^{-1}$ is finite when the one-particle sum $\sum_je^{-\beta\epsilon_j}$ is finite. *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `occupation_sum_product`, the product for finitely many modes; `infinite_modes_multipliable`, the convergence for infinitely many modes when the $e^{-\beta\epsilon_j}$ are bounded by one number below one; `modes_product_finite_only_if`, the converse, that the product is finite only when the one-particle sum is. `summable_weights_bounded_below_one`, that a finite one-particle sum gives such a bound; `free_modes_product_of_one_particle_sum`, the convergence as stated.)*

**III.08.T05 (Theorem, two modes with coupling: convergence and differentiability; formal in part).** *(Proof: Appendix M.6 and M.7.)* For $E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$ with $\epsilon_1,\epsilon_2>0$, $g\ge0$ and $\beta>0$: $Z(\beta)=\sum_{n,m}e^{-\beta E_{nm}}$ converges, $Z\le\big((1-e^{-\beta\epsilon_1})(1-e^{-\beta\epsilon_2})\big)^{-1}$ with equality for $g=0$, and $Z$ is differentiable, with $U=-\partial_\beta\ln Z$ for the mean energy $U=\sum_{n,m}E_{nm}e^{-\beta E_{nm}}/Z$. All moments converge locally uniformly in $\beta>0$, so $-\partial_\beta U$ is the variance of the energy. *(Formal: `two_mode_partition_summable`, `two_mode_partition_le_closed`, `two_mode_partition_hasDerivAt`, `two_mode_free_closed`; `two_mode_energy_from_log`, $U=-\partial_\beta\ln Z$. The moments, the higher derivatives and the variance are treated by hand.)*

**III.08.P01 (Proposition, no trace for a free particle on the whole of space; a density instead; formal in part).** *Conditions.* $\beta>0$, $d\ge1$, $\kappa>0$ and $s>0$. The formulas are for one internal component and chemical potential zero; for $\nu$ components multiply by $\nu$, and with a chemical potential $\mu<\epsilon$ replace $\epsilon$ by $\epsilon-\mu$ in the grand partition function. For $h_0=\epsilon+\kappa(-\Delta)^s$ on the whole of $\mathbb R^d$, $e^{-\beta h_0}$ has no trace. On a periodic box of side $L$ the one-particle trace $Z_1(L)$ is finite and $Z_1(L)/L^d\to(2\pi)^{-d}\int e^{-\beta(\epsilon+\kappa|k|^{2s})}dk$. For free bosons with $\epsilon>0$ the quantity that has a density is the logarithm of the grand partition function: $\ln\Xi/L^d\to-(2\pi)^{-d}\int\ln\big(1-e^{-\beta(\epsilon+\kappa|k|^{2s})}\big)dk$. *(Formal: `multiplication_no_eigenfunction_of_null_levels`, that a multiplication with null level sets has no eigenfunction; `dispersion_level_set_null`, that the level sets of $\epsilon+\kappa|k|^{2s}$ are null. `boltzmann_dispersion_level_set_null`, `boltzmann_dispersion_no_eigenfunction`, the same for $e^{-\beta(\epsilon+\kappa|k|^{2s})}$, that its level sets are null and that multiplication by it has no eigenfunction. The Fourier transform and the densities are by hand; the facts on compact operators are cited.)* *(Proof: Appendix M.10.)*

Hence, for the free particle on the whole of space, the trace does not exist; a periodic box and the limit of densities are used here. The limit of a large box for the interacting model is not treated.

### The two occupation distributions

The figure below shows the two distributions with the dilute form. It illustrates the statement that follows.

<!-- figure: occupation_laws -->

**III.08.C01 (Conditional theorem, the distributions of Bose and of Fermi; under E1 to E3; formal).** *Conditions.* The energy of $n$ quanta in the mode is $n\epsilon$, and the mode does not interact with other modes. Let a mode of energy $\epsilon$ exchange energy and quanta with a reservoir at $\beta>0$ and chemical potential $\mu$, and put $x=\beta(\epsilon-\mu)$.

1. *Bosons* (occupations $0,1,2,\dots$): the sum over occupations converges exactly when $\mu<\epsilon$; then it is $(1-e^{-x})^{-1}$, the mean occupation is $1/(e^x-1)$ and its variance $\langle N\rangle(1+\langle N\rangle)$. For finitely many modes all sums converge exactly when $\mu$ lies below the lowest level.
2. *Fermions* (occupations $0,1$): the sum is $1+e^{-x}$ and the mean occupation $1/(e^x+1)$, with variance $\langle N\rangle(1-\langle N\rangle)$, for every $\mu$.
3. For a finite system with states of energy $E_i$ and number $N_i$ and $\Xi(\mu)=\sum_ie^{-\beta(E_i-\mu N_i)}$: $\partial_\mu\ln\Xi=\beta\langle N\rangle$ and $\partial_\mu^2\ln\Xi=\beta^2\mathrm{Var}(N)$.

*Proof.* Items (1) and (2) follow from geometric sums and their derivatives in $x$. (3) Differentiate the finite sum. ∎ *(Formal: `mean_occupation`, `occupation_exp`, `grand_mode_summable_iff`, `grand_bose_all_modes`, `grand_log_deriv`, `grand_bose_mode`, `grand_bose_occupation`, `grand_fermi_occupation`; `fermi_occupation_variance`; `bose_second_moment`, `bose_occupation_variance`, for the weights $(1-r)r^n$; `bose_occupation_variance_exp`, the bosonic mean and variance for the weights $(1-e^{-x})e^{-xn}$; `fermi_occupation_sum`, the sum for fermions; `grand_log_second_deriv`.)*

The two laws differ only in the range of the occupation, which is the theorem III.05.T02 for fermions and the absence of a restriction for bosons. Hence, for modes without interaction and given E1 and E3, the distributions follow from the exchange symmetry of the sector; the sector itself is the input E2.

**III.08.C02 (Conditional theorem, detailed balance for the exchange of quanta with a reservoir; formal).** Let system and reservoir take a joint step with a symmetric kernel that keeps the total energy and the total number, where the reservoir has the weights $e^{-\beta(\varepsilon-\mu n)}$ and is uncorrelated with the system before the step. Then the kernel of the system is in detailed balance for the weights $e^{-\beta(E-\mu N)}$. If the step keeps the energy but not the number, the balance can fail for $\mu\ne0$ (one mode with states of energy $0$ and $\epsilon$ and numbers $0$ and $1$; a reservoir with two states of energies $0$ and $\epsilon$ and number $0$, with weights $1$ and $e^{-\beta\epsilon}$; the symmetric exchange of $(1,r_0)$ with $(0,r_1)$: for a non-zero rate of this exchange the reduced rates are in the ratio $e^{-\beta\epsilon}$, and for $\beta\ne0$ balance for $e^{-\beta(E-\mu N)}$ would need $\mu=0$). *Proof.* On the allowed steps, which keep $E-\mu N$ of the whole, the product of the weights of the system and of the reservoir before equals that after; use the symmetry of the kernel and sum over the states of the reservoir. ∎ *(Formal: `reduced_kernel_grand_balance`; for the example, `balance_fails_without_number_conservation`, that its kernel is symmetric and keeps the energy and that the balance holds exactly when $\mu=0$, and `balance_without_number_iff`, the same for the two reduced rates.)*

Two finite systems at one $\beta>0$ joined by such a step keep the product of their weights when $\mu_A=\mu_B$; otherwise the mean number moves toward the system of lower potential, strictly when a step that changes the numbers has positive weight; single steps occur in both directions. (Pair a step $x\to y$ with its reverse: with $d$ the change of the number of $A$, $p_y/p_x=e^{\beta(\mu_A-\mu_B)d}$ and the pair contributes $K_{yx}(p_x-p_y)d$ to the mean change, which has the sign of $-(\mu_A-\mu_B)$.) *(Proved by hand and checked by a program in exact arithmetic, Appendix R.)*

### With an interaction

**III.08.T06 (Theorem, bounds for the partition function with interaction; finite dimension; formal).** Let $H$ and $H_0$ be self-adjoint in finite dimension. For every real $\beta$, $\sum_be^{-\beta\langle b|H|b\rangle}\le\mathrm{Tr}\,e^{-\beta H}$ in any orthonormal basis. If $H\ge H_0$ and $\beta\ge0$ then $Z\le Z_0$. If $H=H_0+V$ then $Z\ge Z_0\,e^{-\beta\langle V\rangle_0}$, where the mean is taken in the equilibrium state of $H_0$. Hence, for $V\ge0$ and $\beta>0$: $F_0\le F\le F_0+\langle V\rangle_0$. *Proof.* For the first inequality, $e^{-\beta x}$ is convex, and $\langle b|e^{-\beta H}|b\rangle$ is its mean in the spectral weights of $b$ (the inequality of Jensen). In the eigenbasis of $H$: $Z=\sum_be^{-\beta\langle b|H|b\rangle}\le\sum_be^{-\beta\langle b|H_0|b\rangle}\le Z_0$. In the eigenbasis of $H_0$: $Z\ge\sum_be^{-\beta E^0_b-\beta V_{bb}}\ge Z_0e^{-\beta\langle V\rangle_0}$, by Jensen again. ∎ *(Formal: `partition_le_of_energy_ge`, `partition_lower`, `diagonal_sum_le`, with eigenvalues and overlap weights; `free_energy_bounds`, the bounds on $F$ from those on $Z$; for matrices, `diagonal_partition_le_trace`, `partition_le_of_matrix_ge`, `partition_lower_matrix`, `free_energy_bounds_matrix`, the four statements in order. These are the inequalities of Peierls and of Bogoliubov.)*

**III.08.C03 (Conditional theorem, the interacting model on a periodic box; under the conditions of III.07.C02 or III.07.C03; formal in part).** On a periodic box the estimate of III.07.C01 holds with the sum $\sum_\xi(1+|\xi|^2)^{-s}$ over the frequencies of the box in place of the integral; the sum is finite under the same condition. For $2s>d(p-1)$, with non-negative contact terms and a bounded non-negative collective term in each sector:

1. in each sector of $n$ particles the eigenvalues of $H_n$ are at least the free ones of the same rank; for $\beta>0$, $e^{-\beta H_n}$ has a trace with $Z_n\le Z_n^0\le(Z_1^0)^n$, and all moments are finite, locally uniformly in $\beta$;
2. $\Xi(\beta,\mu)=\sum_ne^{\beta\mu n}Z_n\le\Xi_0(\beta,\mu)$, finite for every $\mu$ below $\epsilon$, the lowest level of the free one-particle operator (a collective term in the one-particle sector does not raise this threshold; the range is the one guaranteed, and collective terms in the higher sectors can make the sum finite for larger $\mu$); the mean number is $\beta^{-1}\partial_\mu\ln\Xi$.

*(Proof: Appendix M.10. The min–max principle for the eigenvalues of forms is cited. Formal, for the two comparisons of sums of weights: `partition_le_of_levels_ge`, `symmetric_sector_le_power`.)*

**III.08.X01 (Example: the occupation laws do not carry over; formal in part).** The two laws of III.08.C01 are for free modes. For free bosonic modes with mean occupations $n_1$, $n_2$: $\ln(1+1/n_1)-\ln(1+1/n_2)=\beta(\epsilon_1-\epsilon_2)$, whatever $\mu$. In the two-mode model with coupling $g$, with $z_j=e^{-\beta(\epsilon_j-\mu)}$ and $q=e^{-\beta g}$, to first order in the $z_j$
$$\ln\Big(1+\frac1{n_1}\Big)-\ln\Big(1+\frac1{n_2}\Big)=\beta(\epsilon_1-\epsilon_2)+(1-q)(z_2-z_1),$$
where the added term vanishes for $g=0$ or $\epsilon_1=\epsilon_2$. For $\beta,g>0$, $\epsilon_1\ne\epsilon_2$ and every $\mu$ below the levels, where the sums converge, the left side is not $\beta(\epsilon_1-\epsilon_2)$, and it depends on $\mu$. *Proof.* Put $R_j=n_j/(z_j(1+n_j))$; the left side is exactly $\beta(\epsilon_1-\epsilon_2)+\ln(R_2/R_1)$. Summing first over the occupation of the first mode gives $R_1=\sum_mq^mw_m/\sum_mw_m$ with $w_m=z_2^m(1-z_1q^m)^{-2}$, and $R_2$ is the same mean of $q^m$ with the weights $w'_m=z_1^m(1-z_2q^m)^{-2}$. For $z_1>z_2$ the quotient $w_m/w'_m$ is strictly decreasing in $m$, as $q^m$ is, so $R_1>R_2$; for $z_1<z_2$ the inequality is reversed. Hence $\ln(R_2/R_1)\ne0$. It tends to zero as $\mu\to-\infty$, since then $R_1,R_2\to1$, so it is not constant in $\mu$. ∎

For $\beta=1$, $\epsilon_1=1$, $\epsilon_2=1.5$, $g=0.5$: direct summation gives the rounded values $-0.5029$, $-0.5082$, $-0.5251$ at $\mu=-3,-2,-1$, against $-0.5$ for free modes. *(The expansion is derived by hand, and the values are obtained by direct summation. Formal, for the relation of a free mode: `free_occupation_log`.)*

No closed formula for the occupations with interaction is given.

### Occupations in a window of energy

**III.08.T07 (Theorem, counting for independent modes; formal).** For modes with positive costs $\epsilon_j$, integer occupations $n_j\ge0$ and total cost $\sum_j\epsilon_jn_j$: with $J_E=\{j:\epsilon_j\le E\}$ finite, the number of occupation patterns of cost at most $E$ is at most $\prod_{j\in J_E}\big(1+\lfloor E/\epsilon_j\rfloor\big)$. Conversely an infinite $J_E$ gives infinitely many single excitations in the window. *(Formal: `occupation_count_bound`, `occupation_count_finite`, for finitely many modes; `occupation_count_bound_finite_window`, `occupation_finite_of_finite_window`, the bound and the finiteness for any set of modes with $J_E$ finite; `single_excitations_infinite`.)*

Hence, for independent modes, a partition function can exist only if every window holds finitely many modes. The condition is necessary and not sufficient: levels $\epsilon_j=\ln j$, $j\ge2$, have finitely many in every window, and $\sum_je^{-\beta\epsilon_j}$ diverges for $\beta\le1$ *(formal: `log_levels_partition_diverges`)*. No occupation law follows from the count.

### The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\rho_\beta=e^{-\beta H}/Z$; least free energy | finite dimension; $T>0$ |
| $Z=\prod_j(1-e^{-\beta\epsilon_j})^{-1}$ | free bosonic modes; $\epsilon_j>0$; $\sum_je^{-\beta\epsilon_j}<\infty$ |
| $U=-\partial_\beta\ln Z$, $\mathrm{Var}(E)=-\partial_\beta U$ | where all moments converge locally uniformly: finite dimension; the two-mode model; a sector on a box |
| $\langle N\rangle=1/(e^x\mp1)$ | free modes; exchange of quanta; $\mu<\epsilon$ for bosons |
| $Z_n\le Z_n^0$; $\Xi\le\Xi_0$ | repulsive terms; a periodic box; $2s>d(p-1)$; $\mu<\epsilon$ |

**Evidence by kind of model.** *Finite dimension:* III.08.T01, T02, T03, T06, C02, formal. *Independent or coupled modes:* III.08.T04, C01, T07, formal; T05, X01, formal in part. *Continuum:* III.08.P01, III.08.C03, by hand with parts formal.

### Conditions and open points of chapter 8

**Conditional.** The following are conditional: the two occupation distributions, on the equilibrium weights and the exchange of quanta (III.08.C01); detailed balance from a joint step (III.08.C02); and the results for the interacting model on a box (III.08.C03).

**Not shown.**
- The limit of a large box with interaction.
- An attractive interaction.
- A formula for the occupations with interaction.
- Why equilibrium is the state of least free energy: E1 is an input.
- Condensation, and phases.

## A.9 Entropy under quantum operations

**Results used.** The chapter uses density matrices, operations and reduced dynamics (III.04.T06), and the equilibrium state (III.08.T01). The classical statements of Paper II, chapter 10, are restated where they are used: a step with unit row and column sums does not lower the entropy (II.10.T02).

**Premises of this chapter.**

- *(H1) Finite dimension.*
- *(H2) The entropy* of a state is $S(\rho)=-\mathrm{Tr}(\rho\ln\rho)=-\sum_i\lambda_i\ln\lambda_i$ over its eigenvalues, with $0\ln0=0$.
- *(H3) Closed evolution* is $\rho\mapsto U\rho U^\dagger$ with a unitary $U$ (chapter 2); *open evolution* is an operation $\rho\mapsto\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=1$.
- *(H4) A reservoir:* a second system in its equilibrium state at $\beta$, uncorrelated with the system at the beginning.

**Known results.** Operations that preserve the identity (unital operations) and the monotonicity of the entropy under them are standard (see Kraus (1983) for operations); evolutions with rates in detailed balance belong to the theory of dynamical semigroups (Lindblad (1976); Gorini, Kossakowski and Sudarshan (1976)). The converse in III.09.T02 is elementary and is included for completeness. The identity and the inequality of III.09.C01 for a system and an initially uncorrelated reservoir in equilibrium are known (Esposito, Lindenberg and Van den Broeck (2010); Reeb and Wolf (2014)).

### Closed evolution

**III.09.T01 (Theorem, the spectrum is invariant under unitary conjugation; consequences for the entropy; formal).** For a unitary $U$:

1. $U\rho U^\dagger$ has the same characteristic polynomial as $\rho$, hence the same eigenvalues with multiplicities, and $\mathrm{Tr}\big((U\rho U^\dagger)^k\big)=\mathrm{Tr}(\rho^k)$ for every $k$;
2. every function of the spectrum is unchanged, in particular the entropy: $S(U\rho U^\dagger)=S(\rho)$;
3. if $U$ commutes with $H$, the mean energy $\mathrm{Tr}(H\rho)$ is unchanged.

*Proof.* $\det(z-U\rho U^\dagger)=\det\big(U(z-\rho)U^\dagger\big)=\det(z-\rho)$. The entropy is a symmetric function of the eigenvalues; zero eigenvalues contribute nothing. $\mathrm{Tr}(HU\rho U^\dagger)=\mathrm{Tr}(U^\dagger HU\rho)$. ∎ *(Formal: `unitary_conj_charpoly`, `unitary_conj_trace_pow`, `entropy_unitary`, `energy_kept`, `entropy_eigenvalues`.)*

Thus closed evolution produces no entropy, whatever the energy is and however it depends on time. In an evolution generated by an energy that changes in time the mean energy can change, and this change is work only (remark after III.09.D01).

**III.09.D01 (Definition, heat and work of a quantum state).** For a path of states and energies, with the mean energy $U=\mathrm{Tr}(\rho H)$, $\dot U=\mathrm{Tr}(\dot\rho H)+\mathrm{Tr}(\rho\dot H)$; the first term is the rate of *heat* and the second the rate of *work on the system*. In a joint step with a reservoir, $Q=-\Delta E_R$ is the energy lost by the reservoir, and $W=\Delta U_S-Q$, with $U_S=\mathrm{Tr}(\rho_SH_S)$ the mean energy of the system, $\rho_S$ its state and $H_S$ its energy. The two settings are different and are not mixed: III.09.C02 uses the first, III.09.C01 the second.

In a closed evolution generated by $H(t)$ itself, $\mathrm{Tr}(\dot\rho H)=\mathrm{Tr}([H,\rho]H)/(i\hbar)=0$: the change of energy is work only. *(Formal: `energy_rate_product_rule`, the product rule for $\dot U$; `closed_evolution_no_heat`, `closed_evolution_heat_rate_zero`.)* The definitions are those of Paper II, chapter 9, with the trace in place of the sum; they are definitions, not results.

**III.09.X01 (Example: with moving levels the weights of the levels can change in a closed evolution; formal).** For a classical family of levels without jumps the weights are constant (Paper II). For a closed quantum evolution the entropy is constant by III.09.T01, while the diagonal of the state in the eigenbasis of the *changed* energy in general differs from that of the initial state: for a sudden change of the energy the weights are $\sum_ap_a|\langle a|b'\rangle|^2$, with $a$ the eigenvectors of $\rho$ and $b'$ the vectors of an eigenbasis of the changed energy. The entropy of these weights of the basis vectors is at least $S(\rho)$, because the matrix $|\langle a|b'\rangle|^2$ is doubly stochastic, and can be larger; the weights of degenerate levels taken together can have a smaller entropy. *(Formal: `sudden_change_weights`, the new weights; `entropy_of_spectral_weights`, $S(\rho)$ from the $p_a$; `unitary_weights_doubly_stochastic`, `sudden_change_entropy`, the inequality; `sudden_change_entropy_larger`, an instance where the entropy is larger. For the last remark, `grouped_levels_entropy`, that the entropy of the weights of the levels is at most that of the weights of the states, and smaller when two states of one level have positive weights; `degenerate_level_entropy_smaller`, an instance supplied in the formal part: two states of weight $\tfrac12$ in one level, with entropy zero for the level against $\ln2$ for the state.)*

### Open evolution: which operations do not lower the entropy

**III.09.T02 (Theorem, operations that preserve the identity; an exact condition; formal).** Let $\Phi(\rho)=\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=1$, the $K_i$ being square matrices of one finite dimension.

1. If also $\sum_iK_iK_i^\dagger=1$ (the uniform state is unchanged), then $S(\Phi(\rho))\ge S(\rho)$ for every state $\rho$. No commutation of $\rho$ with the energy, or of the operation with anything, is assumed.
2. Conversely, in finite dimension, an operation that preserves the trace and lowers the entropy of no state preserves the identity.

*Proof.* (1) Let $\rho=V\,\mathrm{diag}(\lambda)\,V^\dagger$ and $\Phi(\rho)=W\,\mathrm{diag}(\mu)\,W^\dagger$. Then $\mu=D\lambda$ with $D_{jk}=\sum_i|(W^\dagger K_iV)_{jk}|^2$, which has non-negative entries and, by the two conditions, unit row and column sums. With $\eta(x)=-x\ln x$, concave: $S(D\lambda)=\sum_j\eta\big(\sum_kD_{jk}\lambda_k\big)\ge\sum_{jk}D_{jk}\,\eta(\lambda_k)=S(\lambda)$. (2) If the identity is not preserved, the uniform state goes to another state, whose entropy is below the largest value. ∎ *(Formal: `unital_entropy_matrix`, with `doubly_stochastic_entropy`, for (1); `entropy_nondecreasing_keeps_identity` for (2).)*

Mixtures of closed evolutions, and the removal of the off-diagonal entries in any basis, are such operations. The decay of the upper of two levels is not such an operation, and it lowers the entropy of the uniform state *(formal: `decay_lowers_entropy`)*.

**III.09.T03 (Theorem, energy under such operations; formal).** If every $K_i$ commutes with the energy, the mean energy is kept. Commuting with the evolution generated by the energy is not enough: raising and lowering with equal weights commutes with it and changes the mean energy. *(Formal: `energy_kept_of_commute`; `energy_not_kept_counterexample`, the counterexample on two levels, for every unitary diagonal in the energy.)*

### Exchange with a reservoir at a temperature

**III.09.C01 (Conditional theorem, one contact with an uncorrelated reservoir; under H4; formal).** Let the system be in any state $\rho$, and a reservoir in its equilibrium state $\gamma=e^{-\beta H_R}/Z_R$; let the two be uncorrelated, and let them undergo any joint closed evolution. With $\Delta S_S$ the change of the entropy of the system and $\Delta E_R$ the change of the mean energy of the reservoir,

$$\Delta S_S+\beta\,\Delta E_R\ \ge0,$$

for every $\rho$, commuting with the energy or not. With $Q=-\Delta E_R$: $\Delta S_S\ge\beta Q$, and with $W=\Delta U_S-Q$, where $U_S=\mathrm{Tr}(\rho_SH_S)$ is the mean energy of the system in its state $\rho_S$ for its energy $H_S$: $W\ge\Delta(U_S-TS_S)$ for $T=1/\beta>0$.

*Proof.* The joint entropy is unchanged (III.09.T01) and at the beginning equals $S(\rho)+S(\gamma)$. At the end, with $\tau'$ the joint state and $\rho'_S$, $\rho'_R$ its restrictions, $S(\tau')\le S(\rho'_S)+S(\rho'_R)$, since the entropy is subadditive. Hence $\Delta S_S+\Delta S_R\ge0$. By the inequality of Klein applied to the reservoir (Appendix M.8, for any real $\beta$), $S(\rho'_R)-S(\gamma)\le\beta\big(\mathrm{Tr}(H_R\rho'_R)-\mathrm{Tr}(H_R\gamma)\big)=\beta\Delta E_R$. ∎ *(Formal: `reservoir_inequality`; `reservoir_work_bound`, with `work_bound_of_heat_bound`, the bound on work; `entropy_product_state`, the entropy of the state at the beginning.)*

Exactly, $\Delta S_S+\beta\Delta E_R$ is the mutual information created between the two plus the relative entropy of the final state of the reservoir with respect to its equilibrium state. It is zero exactly when the final state is a product with the reservoir in equilibrium. *(The identity is that of Appendix M.8. Formal, with the relative entropy written as $\beta\Delta E_R-\Delta S_R$: `reservoir_quantity_decomposition`. By hand: that this is $\mathrm{Tr}\,\rho'_R(\ln\rho'_R-\ln\gamma)$, and the second sentence, which is the case of equality in the inequality of Klein.)*

**III.09.X02 (Counterexample: the inequality is not a law of monotone increase in time; formal in part).** Consider two two-level systems, a pure state of the first, and the exchange of the two parts as the joint evolution. After one application the quantity $\Delta S_S+\beta\Delta E_R$ is $-\langle\psi|\ln\gamma|\psi\rangle=-\sum_i\lvert c_i\rvert^2\ln p_i>0$, with $\psi$ the pure state, $c_i$ its components in the eigenbasis of the energy of the reservoir and $p_i$ the Gibbs weights of the reservoir state $\gamma$; after two applications the state has returned and the quantity is zero. Between two later moments the quantity can fall, because the premises no longer hold: in this example the state after one exchange is a product, and what fails is that the reservoir is no longer in equilibrium; in general the state is also correlated. *(Formal: `exchange_returns`, `exchange_quantity_positive`, `exchange_quantity_positive_mean`, that the exchange of a pair applied twice is the identity and that the mean of $-\ln p_i$ is positive. For two equal systems of any finite dimension, with the exchange as a unitary matrix (`exchangeMatrix`, `exchange_unitary_involution`): `exchange_conj_apply`, `exchange_product`, its action on joint states; `gibbs_entropy_value`, the entropy of $\gamma$; `exchange_quantity_after_one`, `exchange_quantity_after_one_pos`, the quantity after one application and its sign, for a reservoir with at least two states; `exchange_quantity_after_two`, the value zero after two. `reservoir_after_exchange_not_equilibrium`, `pure_state_ne_gibbs`, that the state after one exchange is a product and that the pure state of the reservoir is then not an equilibrium state for any $\beta$ and any self-adjoint energy, for at least two states. By hand: the remark on correlations.)*

Thus III.09.C01 is a statement about a total change from an uncorrelated initial state. For repeated steps, each with a fresh uncorrelated reservoir, the inequalities add. What the proof uses at the beginning of each step is a reservoir that is both uncorrelated with the system and in equilibrium.

**III.09.C02 (Conditional theorem, populations with rates in detailed balance; formal).** Let the density matrix be diagonal in a basis of eigenvectors of the energy, with positive weights $p_j$ (the energies $E_j$ may repeat) that change by jumps with rates $W_{ij}$ from level $j$ to level $i$. Let the rates be positive between every two levels and in detailed balance at $\beta$, $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$, and put $\dot Q=\sum_i\dot p_iE_i$. Then $\dot S-\beta\dot Q\ge0$, with equality exactly at the equilibrium weights. *Proof.* With $J_{ij}=W_{ij}p_j-W_{ji}p_i$: $\dot S-\beta\dot Q=\tfrac12\sum_{ij}J_{ij}\ln\frac{W_{ij}p_j}{W_{ji}p_i}$, a sum of terms $(x-y)\ln(x/y)\ge0$, zero only when every $J_{ij}=0$. ∎ *(Formal: `entropy_production_is_rate`, that $\dot S-\beta\dot Q=\sum_{ij}J_{ij}(-\ln p_i-\beta E_i)$, and `entropy_production_displayed_form`, that this is the sum displayed; `entropy_production_nonneg`, `currents_vanish`, `entropy_production_eq_zero_iff`; `vanishing_currents_equilibrium`, that vanishing currents give the equilibrium weights, with the balance in logarithmic form; `population_balance_log_form`, that form from the balance as displayed; `currents_vanish_at_equilibrium`; `population_entropy_production`, the inequality with its case of equality, and `population_rate_inequality`, $\dot S-\beta\dot Q\ge0$ as a derivative, both from the balance as displayed. The numbers $W_{ii}$, which do not enter the currents, are taken positive in the formal statements.)*

*Remark (by hand).* The inequality holds for non-negative rates in detailed balance; that the rates are positive between every two levels is used only for the case of equality, for which it is enough that the levels are connected by positive rates.

This is a law for a state that stays diagonal in the energy. A rate inequality in continuous time for a general density matrix is not proved here.

### Which open processes imply an inequality

<!-- caption: Processes, their inequalities and the condition of each -->

| Process | Inequality | Condition | Statement |
|---|---|---|---|
| closed evolution | $\Delta S=0$ | unitary | III.09.T01 |
| an operation that preserves trace and identity | $\Delta S\ge0$ | exactly that condition | III.09.T02 |
| one contact with a reservoir in equilibrium | $\Delta S_S\ge\beta Q$ | uncorrelated at the beginning | III.09.C01 |
| repeated contacts, each with a fresh reservoir | the sum of the above | each beginning uncorrelated, with the reservoir in equilibrium | III.09.C01 |
| jumps between levels in detailed balance | $\dot S\ge\beta\dot Q$ | state diagonal in the energy; positive rates | III.09.C02 |
| a general operation that preserves the trace | none | — | the decay of a level lowers the entropy |
| continued contact with one reservoir | none proved | — | III.09.X02 |

### The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $S(U\rho U^\dagger)=S(\rho)$ | finite dimension; any unitary |
| $S(\Phi(\rho))\ge S(\rho)$ | $\Phi$ preserves trace and identity |
| $\Delta S_S+\beta\Delta E_R\ge0$ | one joint closed evolution from an uncorrelated beginning; reservoir in equilibrium; any real $\beta$ |
| $W\ge\Delta(U_S-TS_S)$ | the same, $T>0$; $W=\Delta U_S-Q$ as defined (it is the change of the total energy when the interaction energy is the same at the two ends) |

**Infinite dimension.** The entropy then needs the convergence of $-\sum_i\lambda_i\ln\lambda_i$, and a normalized state must be of trace class; neither is treated. Zero eigenvalues contribute nothing to the entropy, by the convention $0\ln0=0$.

### Conditions and open points of chapter 9

**Conditional.** The following are conditional: the inequality for one contact with a reservoir, with the bound on work (III.09.C01), and the rate inequality for populations (III.09.C02).

**Representability alone.** This holds of the names heat and work for the two terms of the change of energy (III.09.D01).

**Not shown.**
- A rate inequality in continuous time for density matrices.
- Repeated contact with one and the same reservoir.
- Operations that preserve an equilibrium state other than the uniform one, in general.
- Infinite dimension.
- Why the beginning of a contact is uncorrelated.

## A.10 Contact and collective couplings read from correlations

**Results used.** The chapter uses the generators and evolutions of chapter 7 (III.07.T01, III.07.C02, III.07.C03) and the mode operators (chapter 5).

**Premises of this chapter.** Each premise is fixed before a correlation is defined.

- *(O1) The preparation:* a vector with finitely many particles, or a mixture $\rho$ with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$, where $\mathcal N$ is the number of particles.
- *(O2) The evolution:* one generator $H$ of chapter 7, the same for both routes.
- *(O3) The insertions and their order:* smeared operators $B_j\in\{a(f_j),a^\dagger(f_j)\}$ at times $t_1\ge\dots\ge t_m$, in that order.

The agreement proved below is agreement *inside one shared model*: both routes use O1 to O3. A comparison with a statistical law that is given independently is the subject of Paper IV, chapter 4.

### Two modes

**III.10.T01 (Theorem, two-mode correlations by both routes; formal).** For $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$, with $\theta=t/\hbar$ and, as preparation, the state without quanta $|0,0\rangle$ (the number readings are zero in it, and so is the reading of $H$ as written, in which the constants $\tfrac12\epsilon_j$ are omitted; the mean square of a mode coordinate is not zero, IV.03.T04 and the remark after IV.03.X02):

1. $[H,a_1]=-(\epsilon_1+gN_2)\,a_1$, so $a_1(t)=e^{-i\theta(\epsilon_1+gN_2)}a_1$; likewise for the other mode.
2. *Direct route:* $C_j(t)=\langle a_j(t)a_j^\dagger\rangle=e^{-i\theta\epsilon_j}$ and $D(t)=\langle(a_1a_2)(t)\,a_2^\dagger a_1^\dagger\rangle=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, the product $a_1a_2$ evolved as a whole.
3. *Spectral route:* for $B=a_j$ or $a_1a_2$, $\langle B(t)B^\dagger\rangle=\sum_{n,m}|\langle n,m|B^\dagger|0,0\rangle|^2e^{-i\theta(E_{nm}-E_{00})}$, with the same values.
4. The connected four-point function, defined here as $D_c=D-C_1C_2$, is $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}\big(e^{-ig\theta}-1\big)$.

*Proof.* (1) $N_1a_1=a_1(N_1-1)$ and $N_2$ commutes with $a_1$. (2) Apply (1) to the state without quanta, where $N_2=0$ for $C_1$ and where $a_2^\dagger a_1^\dagger|0,0\rangle=|1,1\rangle$ has the energy $\epsilon_1+\epsilon_2+g$. (3) Insert the eigenvectors of $H$. ∎ *(Formal: `comm_energy_lower`, `two_point_value`, `four_point_value`, `two_routes`, `connected_unique`, `lower_evolved`, `phase_ratio`, `connected_value`, `lower₂_evolved`, `two_point_value₂`, `heis_comp`.)*

For this preparation the single-mode functions do not contain $g$; the interaction is seen in the function of the pair, and its connected part $D_c$ vanishes when $g\theta$ is a multiple of $2\pi$. *Numerical check:* the values $\hbar=1$, $\epsilon_1=2$, $\epsilon_2=3$, $g=1$, $t=\pi$ give $C_1=1$, $C_2=-1$, $D=1$, $D_c=2$.

**III.10.X01 (Counterexample: marginals do not fix the joint reading; restates I.17.X01; formal).** The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ have the same single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ by $e^{-i\theta\epsilon_1}(e^{-ig\theta}-1)/2$, which is not zero unless $g\theta$ is a multiple of $2\pi$. *(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`.)*

### Every finite order in the continuum

**III.10.C01 (Conditional theorem, smeared correlations exist; under O1 to O3 and the conditions of III.07.C02 or III.07.C03; formal in part).** For a square-integrable $f$ and a vector $\psi_n$ with $n$ particles, $\lVert a(f)\psi_n\rVert\le\sqrt n\,\lVert f\rVert\lVert\psi_n\rVert$ and $\lVert a^\dagger(f)\psi_n\rVert\le\sqrt{n+1}\,\lVert f\rVert\lVert\psi_n\rVert$. Hence for a vector with at most $N$ particles and $B_j(t_j)=U(-t_j)B_jU(t_j)$:

$$\lVert B_1(t_1)\cdots B_m(t_m)\psi\rVert\le\sqrt{\frac{(N+m)!}{N!}}\ \prod_j\lVert f_j\rVert\ \lVert\psi\rVert,$$

and every correlation of finite order at a fixed order of the insertions exists. *(Proof: Appendix M.10.)*

*Proof.* The evolution conserves the number of particles (III.07.C02 (2)) and is unitary, and each insertion raises the bound on the number by at most one. The insertions act from the right, so $B_j(t_j)$ acts on a vector with at most $N+m-j$ particles and multiplies the norm by at most $\sqrt{N+m-j+1}\,\lVert f_j\rVert$; the product over $j$ is the bound. ∎

Here $a(f)=\int\bar f(x)\,a(x)\,dx$ removes a particle with the function $f$ and $a^\dagger(f)$ is its adjoint on vectors with finitely many particles, the space of all numbers of particles carrying the sum of the inner products of the sectors. The statement is for vector preparations; for a mixture with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$ it follows by summing. *(Formal: `lower_bound_sector`, `raise_bound_sector`, for the operators of one of two modes on a sector; `insertions_product_bound`, the product bound from the bounds of the single insertions; `insertion_at_time_bound`, that the evolution keeps such a bound; `smeared_lowering_bound`, the inequality behind the bound of $a(f)$ in the continuum, without the factor $\sqrt n$; `mixture_correlation_bound`, for mixtures of finitely many vectors with one common bound. The operators $a(f)$, $a^\dagger(f)$ on symmetric functions, the bound of $a^\dagger(f)$ and general mixtures are by hand.)*

**III.10.C02 (Conditional theorem, the two routes agree at every finite order; the same conditions; formal in part).** Let the *direct route* be $C=\langle\psi,U(-t_1)B_1U(t_1-t_2)B_2\cdots B_mU(t_m)\psi\rangle$. Let the *spectral route* replace each $U(t)$ by $U_\Lambda(t)=\sum_je^{-ite_j/\hbar}P_H(I_j)$, a sum over finitely many disjoint bins $I_j$ that cover $[0,\Lambda]$, with representatives $e_j\in I_j$; the mesh is the greatest width of a bin. Then

$$\lVert(U_\Lambda(t)-U(t))\xi\rVert\le\frac{|t|\cdot\mathrm{mesh}}{\hbar}\lVert\xi\rVert+\lVert P_H((\Lambda,\infty))\xi\rVert,$$

and as the mesh tends to zero and $\Lambda$ to infinity the value of the spectral route converges to that of the direct route. The connected moments of every order, defined from the moments by the usual recursion with the blocks kept in the original order, agree as well. *(Proof: Appendix M.10.)*

*Proof.* On a bin, $|e^{-ite/\hbar}-e^{-ite_j/\hbar}|\le|t|\,\mathrm{mesh}/\hbar$; above $\Lambda$ the spectral route has no contribution. Replace the factors $U$ one at a time; each replacement acts on a vector bounded by III.10.C01, and a product of strongly convergent, uniformly bounded factors converges strongly. The connected moments are polynomials in the moments. ∎ *(Formal: `strong_mul`, `cfc_strong`, `evolution_strong`, `connected_unique`, `binned_phase_error`, for the abstract chain; the sectors are treated by hand.)*

No absolute convergence of a multiple series is used, and the joint weights of the spectral route may be complex. What is proved is agreement of each correlation of fixed finite order under the shared premises. That all joint weights of two descriptions are equivalent is a separate and stronger claim, which is not made here.

**III.10.C03 (Conditional theorem, finite-mode calculations converge; under the conditions of III.10.C01; formal in part).** Let $V_M$ be an increasing sequence of finite-dimensional one-particle spaces with dense union in the form domain, $H_M$ the operator of the form restricted to the corresponding subspace of a sector, and $U_M$ its evolution. Then $(1+H_M)^{-1}P_M\to(1+H)^{-1}$ strongly, $U_M(t)P_M\to U(t)$ strongly for each $t$, and every correlation of fixed finite order computed with $U_M$ and with the test functions projected onto $V_M$ converges to that of the continuum, for a preparation that lies in $V_M$ for large $M$ or is replaced by its projections. *(Formal: `resolvent_is_form_projection`, `powers_converge_strongly`, `isometries_converge_from_dense`, `cfc_strong`, `evolution_strong`; the sectors are treated by hand. Proof: Appendix M.10.)*

No lattice is used. A calculation with finitely many modes is thus an approximation of the continuum at each fixed order; it is a separate statement from the arguments in infinite dimension, and neither is extrapolated to the other.

### From the continuum to two modes, and what could be observed

**III.10.T02 (Theorem, compression to two modes; the limit of the two-mode phase; formal in part).** *Conditions.* $u$ and $v$ are unit vectors in the form domain of $h_0$, and the contact term between the two species is the only contact term; for the last statement, that no mode is multiplied by a number under the free evolution at all times, the space is the whole of $\mathbb R^d$, $d\ge1$, and $h_0=\epsilon+\kappa(-\Delta)^s$ with $\kappa\ne0$, $s>0$. On the span of the normalized vectors $(a_1^\dagger(u))^n(a_2^\dagger(v))^m\Omega/\sqrt{n!\,m!}$, with $\Omega$ the vector without particles, the form of III.07.C02 with a contact weight $w$ between the two species is diagonal with the values $\epsilon_un+\epsilon_vm+g_{\rm eff}nm$, where

$$\epsilon_u=q_{0,1}[u]\ \ (\text{the free form; }\langle u,h_0u\rangle\text{ when }u\text{ is in the domain of }h_0),\qquad g_{\rm eff}=\int w\,|u|^2|v|^2\,dx .$$

(On the normalized vector $\chi_{nm}$ of the span, $a_1(x)a_2(x)\chi_{nm}=\sqrt{nm}\,u(x)v(x)\,\chi_{n-1,m-1}$, so the contact form $\int w\,\lVert a_1(x)a_2(x)\psi\rVert^2dx$ gives $nm\int w|u|^2|v|^2$; the free form gives $n\epsilon_u+m\epsilon_v$; between different $(n,m)$ both forms vanish, because they keep the number of each species.) But no non-zero square-integrable mode is kept up to a factor by the free evolution at all times; so this span is not invariant under the evolution, and the full evolution read on the span does not have the phase of III.10.T01 at all times; that phase is the one of the evolution generated by the compressed form. (If $\langle\chi,U(t)\chi\rangle=e^{-it\epsilon_u/\hbar}$ held for the unit vector $\chi=a_1^\dagger(u)\Omega$ at all times, the modulus would be one, and by the case of equality in the Cauchy–Schwarz inequality $U(t)\chi$ would be a multiple of $\chi$ at all times; in the sector of one particle $U(t)$ is the free evolution, which keeps no mode in this way.) *(Formal: `compression_iff_commutes`, `invariant_mode_on_level_set`, `no_invariant_single_mode`; the passage from the level sets of $\epsilon+\kappa|k|^{2s}$ to spheres, `dispersion_level_sets_spheres`; that these level sets are null, `dispersion_level_set_null`; and, in the variable of the Fourier transform, that no non-zero amplitude is kept, `no_mode_kept_by_free_evolution`. The restricted form, the Fourier transform, and the conclusion on the full evolution read on the span are by hand.)*

**III.10.T03 (Theorem, the initial slope of the connected signal; formal in its numbers).** *Conditions.* $2s>d$; the contact term is that of a bounded weight $w\ge0$ between the two species; the only collective term is $\gamma N_1N_2$ with $\gamma\ge0$; $u$ and $v$ are unit vectors in the form domain of $h_0$. For $\Phi=a_1^\dagger(u)a_2^\dagger(v)\Omega$ and the full dynamics, $D_c(t)=\langle\Phi,U(t)\Phi\rangle-\langle u,e^{-ith_0/\hbar}u\rangle\langle v,e^{-ith_0/\hbar}v\rangle$ is differentiable at $t=0$ with

$$i\hbar\,D_c'(0)=\gamma+\int w\,|u|^2|v|^2\,dx,$$

where $\gamma$ is the strength of the collective term $\gamma N_1N_2$. For $d=1$ and Gaussian packets $u(x)=(\pi\sigma^2)^{-1/4}e^{-x^2/2\sigma^2}$ and $v=u(\cdot-\ell)$, whose densities have variance $\sigma^2/2$, and a constant weight $w_0$: $S(\ell):=i\hbar D_c'(0)=\gamma+L\,e^{-\ell^2/2\sigma^2}$ with $L=w_0/(\sqrt{2\pi}\sigma)$.

*Proof.* $\langle\Phi,U(t)\Phi\rangle=\int e^{-ite/\hbar}d\mu_\Phi(e)$ with $\int e\,d\mu_\Phi=\widetilde q[\Phi]<\infty$, so $i\hbar$ times the derivative at zero is $\widetilde q[\Phi]$; the same holds for the two factors without contact, and the difference of the forms is the stated sum. ∎ *(Formal: `gaussian_overlap`, `slope_every_distance`, `slope_at_nought`. That the slope is the stated sum is proved by hand; the spectral measure is a hypothesis in the formal part.)*

Only the first order in $t$ is established. Finite second moments of the energy in the states concerned are sufficient for a remainder of second order; cancellations in the difference can give it under weaker conditions.

**III.10.T04 (Theorem, separating the two contributions; formal).** With $r_j=e^{-\ell_j^2/2\sigma^2}$ at two distances, $r_1\ne r_2$:

$$L=\frac{S(\ell_1)-S(\ell_2)}{r_1-r_2},\qquad\gamma=\frac{r_1S(\ell_2)-r_2S(\ell_1)}{r_1-r_2}.$$

One reading $S=\gamma+Lr>0$ is given by different pairs $(\gamma,L)$; two distances determine both, and a third tests the model. With $L=\gamma>0$ at $\ell=2\sigma$ the ratio $S(\ell)/S(0)$ is $(1+e^{-2})/2\approx0.568$; a contact term alone gives $e^{-2}\approx0.135$; a collective term alone gives $1$. *(Formal: `two_distances`, `one_distance_undetermined`, `three_ratios`; `ratio_decimal_values`, that $e^{-2}$ lies between $0.135$ and $0.136$ and $(1+e^{-2})/2$ between $0.567$ and $0.568$. `one_reading_many_pairs`, that every reading $S>0$ is given by different pairs of non-negative numbers; `ratio_rounded_values`, the two values to three decimals. `three_ratios` is for terms of strength one; `three_ratios_any_strength`, the three ratios for every positive strength; `overlap_ratio_at_two_sigma`, that $r=e^{-2}$ at $\ell=2\sigma$; `three_ratios_at_two_sigma`, the three values there.)*

These are predictions of the model, not observations. They assume a collective term exactly independent of the distance, a constant contact weight, and packets of known shape; a further term $K(\ell)$ changes the value read for $\gamma$ by $(r_1K(\ell_2)-r_2K(\ell_1))/(r_1-r_2)$ *(formal: `further_term_bias`)*, so that a local term of finite range can be read in part as collective. How $D_c$ could be read in an experiment that does not read phases between sectors of different particle number is not treated here.

### The equations of chapter 10, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}(e^{-ig\theta}-1)$ | two modes; prepared in the state without quanta; the stated order |
| the bound $\sqrt{(N+m)!/N!}\prod\lVert f_j\rVert$ | at most $N$ particles; smeared insertions |
| spectral route $\to$ direct route as the mesh $\to0$ and $\Lambda\to\infty$ | each fixed finite order; shared O1 to O3 under the conditions of III.07.C02 or III.07.C03, for which $H\ge0$ |
| $i\hbar D_c'(0)=\gamma+\int w\lvert u\rvert^2\lvert v\rvert^2$ | the conditions of III.10.T03: $2s>d$, unit modes in the form domain of $h_0$, no interaction but the contact weight $w\ge0$ between the species and $\gamma N_1N_2$, $\gamma\ge0$; first order in $t$ at $t=0$ |

**Evidence by kind of model.** *Finite modes:* Appendix A.10 (Two modes), formal; Appendix A.10 (From the continuum to two modes, and what could be observed), formal in part, with the full dynamics of III.10.T03 in the continuum. *Continuum:* Appendix A.10 (Every finite order in the continuum), by hand on the sectors with the abstract chain formal. *Parameters of the worked case:* $d=1$, $s=1$, constant $w_0$, Gaussian packets; with $w_0=\sigma=\hbar=\kappa=1$ and $\epsilon=0$ the overlaps at $\ell=0,1,2$ are $0.3989$, $0.2420$, $0.0540$.

### Conditions and open points of chapter 10

**Conditional.** The existence of smeared correlations of every finite order (III.10.C01), the agreement of the two routes (III.10.C02) and the convergence of finite-mode calculations (III.10.C03) are all proved under the conditions of chapter 7 and the shared premises O1 to O3.

**Not shown.**
- Agreement with a statistical law given independently: Paper IV, chapter 4.
- Equivalence of all joint weights.
- Correlations of infinite order, generating functions, or bounds uniform in the order.
- Statements on signalling: none of locality of support, commutation at equal times and collective coupling decides it alone, and no claim is made.
- The remainder of the initial slope.
