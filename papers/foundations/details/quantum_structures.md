# Abstract quantum structures: amplitudes, operators, spectra, labels

**Original forms used.** An *abstract quantum characteristic* of a quantum structure is a discrete spectral label, a continuous spectral parameter, a representation label or an invariant. Such labels need not belong to particles alone: they may characterize general abstract objects, fields and structures of action. Note that $Q u=q u$ covers eigenvectors only.

**Proven results taken from other chapters.** This chapter uses states and covariance (I.13.D01, I.13.T01), readings (I.01.D04, I.08.D01), and the preservation of a solution set by commuting maps (I.04.T02).

**Choices introduced in this chapter.** The algebra and the state are a selected realization; they are not derived from the two principles. Propositions on joint labels are proved in finite dimension; beyond it the spectral theorem is cited. An amplitude is defined here as an inner product of two vectors of the space of a state.

**Notation.** $\varphi$ is a state on an algebra $\mathfrak A$ with involution, $\mathcal H_\varphi$ its space, $[x]$ the class of $x$, and $\Omega=[1]$. $P_i$, $Q_j$ are projections. $E(B)$ is the spectral projection of a set $B$ of values.

**Known results.** The construction of an inner product space from a state is that of Gelfand and Naimark (1943) and Segal (1947). The spectral theorem and the unitary group of a self-adjoint operator are cited from Teschl (2009); that every strongly continuous unitary group has a self-adjoint generator is the theorem of Stone (1932), and the direct statement used here is in Teschl (2009). The decomposition into blocks and Schur's lemma are in Lang (2002).

## The inner product space of a state; amplitudes

**I.14.T01 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $\varphi$ be a state on a unital complex algebra with involution; no norm is assumed. There are a complete complex inner product space $\mathcal H_\varphi$ and a linear map $x\mapsto[x]$ of the algebra into it such that

1. $\langle[x],[y]\rangle=\varphi(x^*y)$;
2. with $\Omega=[1]$: $\lVert\Omega\rVert=1$ and $\varphi(a)=\langle\Omega,[a]\rangle$;
3. the classes $[x]$ are dense;
4. $\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle$.

*(Formal: `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left`, with the statements of the same module.)*

A state thus determines its own inner product, and no Hilbert space is postulated beforehand. Amplitudes and operator domains are therefore defined before composition.

**I.14.D01 (Definition).** An *amplitude* is an inner product $\langle u,v\rangle$ of two vectors of that space.

## Labels and readings

**I.14.D02 (Definition).** A *label* distinguishes reproducibly readable sectors of a specified compatible family of actions. It may be a discrete spectral label, a continuous spectral parameter, a representation label or an invariant. A *reading* is a map $q_a=O_a(G,J)$ on the solutions of a relation (I.08.D01).

In finite dimension a label is a value attached to the range of a projection, and the mean $\mathrm{Tr}(\rho A)$ is one reading. The two are different in kind: a label names a sector, whereas a reading assigns a number to every state, including states that lie in no single sector.

## Joint labels of commuting operators

**I.14.T02 (Theorem; formal).** Let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ with the $a_i$ pairwise distinct, the $b_j$ pairwise distinct, and each family of projections satisfying $P_iP_{i'}=\delta_{ii'}P_i$ and $\sum_iP_i=1$.

1. Every $P_i$ commutes with every $Q_j$ exactly when $A$ and $B$ commute.
2. In that case the products $P_iQ_j$ are projections, annihilate one another and add to the identity; on the range of $P_iQ_j$ the operators have the values $a_i$ and $b_j$.

A *joint label* is a pair $(a_i,b_j)$ with $P_iQ_j\neq0$; the rank of $P_iQ_j$ is its *degeneracy*.

*Proof.* (1) Each $P_i$ is a polynomial in $A$, the Lagrange polynomial at $a_i$, and each $Q_j$ one in $B$; polynomials in commuting operators commute. Conversely, $A$ and $B$ are linear combinations of the projections. (2) $P_iQ_jP_{i'}Q_{j'}=P_iP_{i'}Q_jQ_{j'}$, and $\sum_{ij}P_iQ_j=1$; on the range of $P_iQ_j$, $A=a_i$ and $B=b_j$. ∎ *(Formal: `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, with the commutation of the projections as hypothesis; that hypothesis is (1), `projections_commute_iff_operators_commute`, from `commutes_with_projections`.)*

**I.14.T03 (Theorem; formal).** For self-adjoint commuting $A$, $B$ as above and a state $\rho$:

1. *Dependence on the weights.* The weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and for every polynomial $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij}$. The mean of such a polynomial depends on the state only through the weights of the joint labels.
2. *Sharp readings.* A state carried by one joint projection reads $a_i$ and $b_j$ without spread.
3. *Selection rule.* An operator $T$ commuting with $A$ and $B$ satisfies $(P_iQ_j)\,T\,(P_{i'}Q_{j'})=0$ for different joint labels.
4. *Conservation.* An evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ keeps every weight $w_{ij}$.
5. *Completeness.* The family is complete when every non-zero $P_iQ_j$ has rank one; then the joint label names the state up to a phase.

*Proof.* (1) Insert $1=\sum_{ij}P_iQ_j$; $\mathrm{Tr}(\rho P)\ge0$ for a projection $P$ and a state $\rho$. (2) In such a state one weight equals one and the others vanish. (3) $T$ commutes with the polynomials $P_i$, $Q_j$, so $P_iQ_jTP_{i'}Q_{j'}=TP_iQ_jP_{i'}Q_{j'}=0$. (4) $\mathrm{Tr}(U\rho U^{-1}P_iQ_j)=\mathrm{Tr}(\rho\,U^{-1}P_iQ_jU)$. (5) Two unit vectors of a range of dimension one differ by a phase. ∎ *(Formal: `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `joint_projection_reads_first`, `joint_projection_reads_second`, `outcome_weight_nonneg`; the step from commutation with $A$, $B$ to commutation with the projections, `commutes_with_projections`. That the weights add to one, `joint_weights_sum`; a general polynomial, `joint_weights_read_polynomials`; the absence of spread, `sharp_reading_no_spread`; that an operator commuting with every $P_i$ and $Q_j$ commutes with $P_iQ_j$ (used in (4)), `commutes_with_joint_projection`; that $P_iQ_j$ is self-adjoint (used in (1)), `joint_projection_selfadjoint`; that a vector has the values $a_i$, $b_j$ exactly when $P_iQ_j$ leaves it unchanged, `joint_eigenspace_is_range`, so that `complete_label_names_state_up_to_phase` applies in (5) to the operator $P_iQ_j$ with the value one, whose eigenspace is the range of $P_iQ_j$ (`joint_projection_idem`).)*

**I.14.X01 (Counterexample; formal).** *(Proof: Appendix M.9.)* If $A$ and $B$ do not commute, the joint labels do not resolve the whole space. Common eigenvectors may still exist on a proper subspace; for the two readings of one two-component system along directions that are neither parallel nor opposite there are none. *(Formal: that maps whose common eigenvectors span the space commute, `commute_of_common_eigenvectors_span`; the shared eigenvector, `noncommuting_with_joint_label`; the two directions, `no_common_eigenvector_of_directions`.)*

## Continuous and mixed spectra

**I.14.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* On the square-integrable functions of the line, the operator of multiplication by the coordinate has no non-zero eigenvector. What is read is a set of values. For a unit vector $\psi$ the weight of a measurable set $B$ is $\int_B\lvert\psi\rvert^2$; it is additive over disjoint measurable sets and equals one for the whole line, and every single value has weight zero.

*(Formal: `multiplication_no_eigenfunction`, `multiplication_ae`; the weights of measurable sets, `weights_of_sets`.)*

This makes precise the remark that $Qu=qu$ covers eigenvectors only.

**I.14.X02 (Example, a mixed spectrum; formal in part).** The operator of multiplication by $\min(x,0)$ has the value zero with the weight $\int_{x>0}\lvert\psi\rvert^2$; this value has eigenvectors, and its multiplicity is infinite. Below zero the values are continuous. *(Formal, the eigenfunctions of the value zero and that no other value has one: `min_zero_eigenfunction`, `min_zero_eigen_support`, `min_zero_no_other_value`; infinitely many eigenfunctions of the value zero, linearly independent as functions, `min_zero_infinite_multiplicity`, and as elements of the space, where functions equal almost everywhere are identified, `min_zero_multiplicity_in_L2`; the weight $\int_{x>0}\lvert\psi\rvert^2$ as that of the projection on the closed span of the eigenvectors, `min_zero_weight_of_level_zero`. By hand, from the cited spectral theorem I.14.K01: that this is the spectral projection of the value zero, and the continuous values.)*

**I.14.K01 (Known result; cited).** A self-adjoint operator has a projection $E(B)$ for every measurable set $B$ of values. The weight of $B$ in the state $\psi$ is $\lVert E(B)\psi\rVert^2$; it is additive over disjoint sets and equals one for the whole line. A single value $\lambda$ has eigenvectors exactly when $E(\{\lambda\})\neq0$, and its multiplicity is the rank of that projection. *(The spectral theorem: Teschl (2009), Theorem 3.7.)* For two self-adjoint operators that commute strongly there is one projection-valued measure on the plane; the weights of measurable sets of joint values and the calculus of bounded functions are those of I.14.T03 with sums replaced by integrals; expectations of unbounded functions need integrability, and multiplicity in a continuous spectrum needs a separate theorem. *(Cited; not proved here.)*

**I.14.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* For a unit vector $\psi$ and a self-adjoint energy, with $K$ the closed span of the eigenvectors and $P_K$ its projection: the weight on levels is $\lVert P_K\psi\rVert^2$; the state is of *pure point* type when it is one, *continuous* when it is zero, *mixed* otherwise. An energy is of pure point type when the orthogonal complement of $K$ is zero, of continuous type when $K$ is zero, and mixed otherwise; equivalently, when every unit vector has weight one, when every one has weight zero, or when some unit vector has a weight strictly between. A scale action that commutes with the energy leaves the type open: on one space on which the scale action is a multiple of the identity there are energies of all three types.

*(Formal: the three criteria for $K$ the closed span of the eigenvectors of an operator with any domain, `energy_type_criteria`; for a closed subspace, `mixed_iff_partial_weight`, `all_weight_iff`, `no_weight_iff`; `atomic_weights_le` for an operator defined on the whole space. Of the last statement: `zero_energy_pure_point`, `scalar_scale_action_commutes`; for the multiplications by $x$ and by $\min(x,0)$ on the square-integrable functions of the line, with their domains (`multiplicationDomain`, `multiplicationOperator`), that the first is of continuous type, `multiplication_by_coordinate_continuous_type`, from `no_eigenvector_continuous_type`, and the second of mixed type, `multiplication_by_min_zero_mixed_type`; that the multiplication by any real measurable function, with this domain (`multiplicationPMap`), is densely defined and self-adjoint, `multiplication_domain_dense`, `multiplication_isSelfAdjoint`, and so are the three energies, `coordinate_and_min_zero_multiplications_selfAdjoint`.)*

## Symmetry and labels of representations

**I.14.K02 (Known result; cited).** Let a family of operators on a complex space of finite dimension be closed under adjoints. Then the space is the orthogonal sum of isotypic blocks $V_\lambda\otimes M_\lambda$, one for each class $\lambda$ of irreducible action that occurs. The *label of a representation* is the class $\lambda$; $\dim V_\lambda$ is the size of the carrier and $\dim M_\lambda$ the multiplicity. The family acts on $V_\lambda$, and the operators commuting with the family act on $M_\lambda$ alone. *(The decomposition of a completely reducible action and Schur's lemma; cited, not proved here.)*

**I.14.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* If $P$ is a projection commuting with every operator of a family and $CP=cP$, then every operator of the family maps the range of $P$ into itself and $C$ keeps the value $c$ there. The value $c$ labels the whole range of $P$, of whatever dimension; for $P$ the projection on an isotypic block this is the whole block. *(Formal: `label_of_block`.)*

**I.14.X03 (Example; formal in part).** *(Proof: Appendix M.9.)* The value of an invariant is a label of the representation only as far as it separates the blocks, and an invariant built from the action itself, such as the quadratic invariant, never separates the copies inside one block. For three two-component systems the quadratic invariant has the value $\tfrac{15}{4}$ on a block of dimension four and $\tfrac34$ on a block of dimension four made of two copies; a further operator that commutes with the whole action separates the two copies. *(Formal: the first sentence, for a block $V\otimes M$ of finite dimension on which the action is by operators $A\otimes1$, `built_from_action_acts_on_carrier`, `invariant_does_not_separate_copies`; $s_i\cdot s_j=\tfrac12P_{ij}-\tfrac14$, `spin_product_is_exchange`, and the invariant of three systems (`siteSpin`, `totalSpin`), `total_spin_square_is_quadInv`; the two values, `quadInv_symmetric`, `quadInv_mixed`; that every permutation of the systems commutes with the whole action, `total_spin_commutes_with_permutations`, and with the invariant, `exchange_commutes_with_quadInv`; that where the invariant is $\tfrac34$ the block is the direct sum of the parts on which one exchange is $1$ and $-1$, each kept by the action and not zero, `mixed_block_is_two_copies`, `exchange_separates_copies`; the dimension four of the two blocks (`invariantBlock`), `symmetric_block_dimension`, `mixed_block_dimension`, confirmed also by program; the dimension two of each part (`mixedPart`), `mixed_part_plus_dimension`, `mixed_part_minus_dimension`; that the two parts carry the same action, `copies_carry_same_action`; that no line in the block with the value $\tfrac34$ is kept by the action, `no_line_kept_in_mixed_block`. By hand: that each part, having dimension two, is therefore irreducible, and that the action on the block with the value $\tfrac{15}4$ is irreducible.)*

## Foundations for composition, many bodies, fields and exchange

The following foundations are named here and developed where they are used.

- *Composition.* For two systems the product space, the additive generator on it, and the restriction to a subsystem are the subject of chapter 15. If $Q_1u=q_1u$ and $Q_2v=q_2v$ then $(Q_1\otimes I+I\otimes Q_2)(u\otimes v)=(q_1+q_2)\,u\otimes v$.
- *Exchange.* A state of $n$ identical systems is a function of $n$ labels. If it changes sign under the exchange of two arguments it vanishes whenever those labels are equal: in the antisymmetric sector no mode is occupied twice. In the symmetric sector there is no such restriction. Which sector holds is a choice between the two and is not derived here; sectors other than these two are not considered. *(Formal: `exchange_sector`.)*
- *Operators of the two sectors.* The lowering and raising operators of one mode satisfy $[a,a^\dagger]=1$ in the symmetric sector, and for two modes of the antisymmetric sector the anticommutation relations hold. *(Formal: `ccr_same`, `car_two_modes`.)*
- *Fields.* A field of operators is an indexed family (chapter 7) of such operators; its domains are those of the realizations (Paper III, chapters 6, 7 and 10).

## The equations of chapter 14, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$ | any state on an algebra with involution |
| $Qu=qu$ | eigenvectors only; a continuous label has none |
| weight of a set $B$: $\lVert E(B)\psi\rVert^2$ | a self-adjoint operator (cited spectral theorem) |
| joint labels $(a_i,b_j)$ with $P_iQ_j\ne0$ | commuting diagonalizable operators with distinct values; finite dimension |
| $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)w_{ij}$ | self-adjoint commuting $A$, $B$; a state $\rho$ |
| $(P_iQ_j)T(P_{i'}Q_{j'})=0$ for different labels | $T$ commuting with $A$ and $B$ |

## Conditions and open points of chapter 14

**Conditional results.** The statements on joint labels hold in finite dimension. Beyond it they rest on the cited spectral theorem (I.14.K01). The decomposition into blocks is the cited I.14.K02.

**Representability alone.** The choice of the algebra and of the state is a selected realization. Nothing here derives that a physical system is described by a state on an algebra of operators.

**Missing steps.**
- Joint continuous spectra are cited only.
- Operator domains are specified in the realizations (Paper III, chapters 2 and 7), not here.
- Which of the two sectors of exchange holds is a choice and is not derived.
- Which quantum labels of matter, of spacetime and of their coupling exist, and how many are independent, are not fixed in advance by the theory and are not determined here.
