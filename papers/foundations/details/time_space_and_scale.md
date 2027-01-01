# Temporal accumulation, spatial directions and relative scale

**Starting point.** The two principles do not select a dimension. The chapter gives three selection results and one matrix realization. The count of directions prescribes neither $n=2$ nor a number of dimensions; the selections are choices added to the two principles.

**Proven results taken from other chapters.** This chapter uses the two principles and their countermodels (I.02.X01), which show that no geometry follows from the two principles alone; composable evolution (I.06.T01); and the ratio of a reading (I.03.T07).

**Choices introduced in this chapter.** Each of the following is a choice added to the two principles, and none is derived:

1. histories are totally comparable: the forward increments form a closed, pointed, total set in a real space of finite dimension;
2. the ordinary directions carry a non-zero alternating bilinear operation with values among the directions, equivariant under all rotations;
3. the actions generate one full complex matrix block;
4. the traceless directions of that block are read as positions, and its central weight is independently measurable.

**Notation.** $E$ is a real space of history readings and $C\subseteq E$ its set of forward increments. $a_j$ are local vectors; $R=\sum_ja_ja_j^\dagger$ their aggregate; $r=\sqrt{\mathrm{Tr}(R^2)}$; $Q=R/r$; $s=\ln(r/r_*)$ with $r_*$ a reference; $x$ the traceless part of $Q$.

**Known results.** That a continuous additive function is of first degree (behind I.09.T01, and behind the power laws of chapter 8) is the classical result on Cauchy's functional equation (Aczél (1966)). Theorem S (I.09.C03) is Schur's lemma for a self-adjoint element that commutes with an irreducible set (Lang (2002)). That a rotation-equivariant alternating product of directions exists only in three dimensions and is there a multiple of the cross product (I.09.C02) is a classical fact. The last two are used here, each under its stated condition, to select a number of directions; the first fixes the form of the reading of scale.

## The forms alone select no dimension

**I.09.X01 (Example; formal).** For every $m$ the pair $A=I$, $B=\mathrm{diag}(1,\dots,1,2)$ of size $m+1$, acting on column vectors, has a solution space of $AG=BG$ of dimension $m$, and its projector satisfies the second principle with $\mathcal L=I$, $\mathcal R=-I$, $K=0$. The two principles do not select a dimension. *(Formal, the solution space and its dimension: `no_dimension_selected`, `no_dimension_selected_dim`; the projector, `solution_projector_second_form`.)*

Whatever selects a dimension must therefore be a further condition. The three conditional theorems below name three such conditions.

## Time: complete comparability

**I.09.C01 (Conditional theorem T; formal).** *(Proof: Appendix M.3.)* Let $E$ be a non-zero real normed space of finite dimension with a closed set $C$ such that $C\cap(-C)=\{0\}$ and $C\cup(-C)=E$. Then $E$ has dimension exactly one.

*(Formal: `theorem_T_finrank`.)*

*Reading.* If every two histories can be compared, one being a forward increment of the other, and the forward increments form a closed pointed set, then the readings of history form a line: there is one direction of accumulation. This is the sense in which time is *temporal accumulation*.

**I.09.X02 (Counterexamples; the limits of the condition; formal).** Without closedness the lexicographic order of the plane is a counterexample: a total pointed set of forward increments in dimension two. If the order is only partial, the forward set need not be total: an orthant of dimension two or more is closed and pointed. *(Formal: `lexicographic_cone`; the orthant, `orthant_closed_pointed_not_total`.)*

**I.09.T01 (Theorem; formal).** *(Proof: Appendix M.6.)* A continuous additive reading of positive dilations is a multiple of the logarithm: if $f(rq)=f(r)+f(q)$ on the positive numbers and $f$ is continuous, then $f(r)=c\ln r$. Two continuous additive strictly increasing calibrations of one history direction differ by a positive factor. *(Formal: `additive_reading_is_log`, `calibration_unique_up_to_scale`.)*

Along the one direction of accumulation the reading is thus fixed up to its unit. A clock rate that depends on position has no potential that is independent of position, and the elapsed reading between the same endpoints depends on the path. *Proof, for a rate $N(t,\mathbf x)$ of class $C^1$ and histories that admit local spatial variations with fixed endpoints.* For $\mathbf x_\epsilon=\mathbf x+\epsilon\mathbf v$, with $\mathbf v$ zero at the endpoints, the derivative of $\int N(t,\mathbf x_\epsilon)\,dt$ at $\epsilon=0$ is $\int\nabla N\cdot\mathbf v\,dt$, which is positive for a history that passes at an interior time a place where $\nabla N\ne0$, with $\mathbf v=\chi(t)\nabla N$ and a function $\chi\ge0$, not identically zero, supported near that time. ∎ *(By hand.)*

## Space: an equivariant alternating operation

**I.09.C02 (Conditional theorem X; formal).** *(Proof: Appendix M.4.)* Let $d$ be any natural number and $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ bilinear, with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$. Then $d=3$, and there is $\gamma\neq0$ with $B(u,v)=\gamma\,u\times v$. Conversely the cross product satisfies the conditions.

*(Formal: `theorem_X`; the converse, `cross_equivariant`, `cross_alternating_nonzero`, the cross product being bilinear by its definition.)*

*Reading.* If two ordinary directions combine, antisymmetrically and equivariantly under rotations, into a third direction of the same kind, there are three such directions.

**I.09.X03 (Example, the limits of the condition; formal).** If the output is a bivector, such operations exist in every dimension at least two. If reflections are admitted and the output is polar, the operation vanishes. The number three is selected by the requirement that the output be again a direction, with equivariance under proper rotations. *(Formal: the bivector $uv^{\mathsf T}-vu^{\mathsf T}$, `bivector_operation_exists`; with reflections admitted, `equivariant_under_reflections_is_zero`; that an odd bilinear map is zero, `odd_bilinear_is_zero`; the number three is I.09.C02.)*

Of all rotations, the proof of I.09.C02 uses only the diagonal matrices with two entries $-1$ and one cyclic permutation of the axes; the conclusion holds already when equivariance is required for these alone. *(By hand; the formal statement assumes equivariance under all rotations.)*

## Scale: one central direction

**I.09.C03 (Conditional theorem S; formal).** *(Proof: Appendix M.5.)* Let $S$ be a set of complex $n\times n$ matrices, $n\ge1$, with no common invariant subspace other than zero and the whole space. A self-adjoint matrix that commutes with every matrix of $S$ is a real multiple of the identity.

*(Formal: `theorem_S_irreducible`.)*

*Reading.* In one full matrix block there is exactly one self-adjoint central direction. It is the direction of *relative scale*: the overall factor, which the normalized state does not see. When the actions generate a direct sum of $k$ full matrix blocks, the centre has $k$ such directions, so that one independent scale is the case of a single block.

## One realization: positive matrices

**I.09.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. *Positivity of the aggregate.* For local vectors forming the columns of $V$, the aggregate $R=VV^{\mathsf T}$ is positive semidefinite, and positive definite exactly when the columns span. Conversely every positive semidefinite real matrix is such an aggregate. The same holds for complex vectors and complex positive semidefinite matrices, with the conjugate transpose in place of the transpose; so do statements 2 and 3.
2. *The reading of scale and its inverse.* With $r=\sqrt{\mathrm{Tr}\,R^2}$, $Q=R/r$, $s=\ln(r/r_*)$ and $x$ the traceless part of $Q$: for traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$,
$$Q(x)=x+\sqrt{\frac{1-\mathrm{Tr}\,x^2}{n}}\;I$$
has $\mathrm{Tr}\,Q^2=1$ and traceless part $x$. So $(x,s)\mapsto R=r_*e^{s}Q(x)$ inverts the readings on the aggregates $R\ne0$: the central part of $R/r$ is positive because its trace is, which fixes the sign of the root, and $Q(x)$ is positive semidefinite exactly when the least eigenvalue of $x$ is at least $-\sqrt{(1-\mathrm{Tr}\,x^2)/n}$ (for $n=2$ and $x=\mathrm{diag}(0.6,-0.6)$ the bound on the trace holds and positivity fails).
3. *The scale acts alone.* $a_j\mapsto e^{u/2}a_j$ gives $s\mapsto s+u$ at fixed $Q$.

*(Formal, for real matrices: `aggregate_positive_iff`, `aggregate_factor_exists`, `model_inverse`, `aggregate_posSemidef`; `transpose_kernel_trivial_iff_columns_span`, `aggregate_positive_iff_columns_span` for the columns; `model_readings_inverted` for the sign of the root and the inversion; `model_reading_not_positive` for the example; `shifted_posSemidef_iff_eigenvalues` for the criterion by the least eigenvalue of $x$; `scale_acts_alone` for (3). For complex matrices: `complex_aggregate_posSemidef`, `complex_aggregate_posDef_iff_columns_span`, `complex_aggregate_factor_exists` for (1); `model_form_complex`, `model_readings_inverted_complex`, `shifted_posSemidef_iff_eigenvalues_general` for (2); `scale_acts_alone_complex` for (3).)*

**I.09.P01 (Proposition; the domain of the inverse; formal).** *(Proof: Appendix M.9.)* For traceless self-adjoint $x$ put $\lvert x\rvert^2=\mathrm{Tr}\,x^2$. For $n=2$ the eigenvalues of $Q(x)$ are $(w\pm\lvert x\rvert)/\sqrt2$ with $w=\sqrt{1-\lvert x\rvert^2}$, and $Q(x)$ is positive definite exactly for $\lvert x\rvert^2<\tfrac12$ and positive semidefinite exactly for $\lvert x\rvert^2\le\tfrac12$: the domain of the inverse on the aggregates is the closed ball, a rank-one aggregate lying on its boundary. For $n=3$ the domain is not a ball: for $x=\mathrm{diag}(2,-1,-1)/\sqrt{10}$, with $|x|^2=\tfrac35$, the added multiple of the identity is $\sqrt{2/15}$, which lies between $1/\sqrt{10}$ and $2/\sqrt{10}$, so $Q(x)$ is positive definite and $Q(-x)$ has a negative eigenvalue. *(Formal, for two components: the eigenvalues for real symmetric $x$, `model_eigenvalues_two`, and for complex self-adjoint $x$, `model_eigenvalues_two_complex`, `traceless_selfAdjoint_two_form`; for both, the definite and the semidefinite case as statements on the matrix, and the aggregate of one vector on the boundary, `model_domain_two_matrix`, with the criterion `shifted_posDef_iff_eigenvalues_general`; also `model_domain_two`, `model_posSemidef_two_iff`. For three components: the example, `model_domain_three_not_ball`; that the domain is not a ball about any centre, closed or open, among real symmetric $x$, `model_domain_three_not_any_ball`, and among complex self-adjoint $x$, `model_domain_three_not_any_complex_ball`.)*

The figure shows the two eigenvalues for two components.

<!-- figure: positivity_domain -->

**The count.** The count is made for *complex* self-adjoint matrices, the block of condition 3: the traceless self-adjoint complex matrices of size $n$ form a real space of dimension $n^2-1$, which is three exactly for $n=2$. (Real symmetric traceless matrices of size two form a space of dimension only two; the real case of I.09.T02 does not give the count.) For $n=2$ they obey the relations of the cross product and are fully equivariant; for $n=3$ there are eight directions without full equivariance. With one direction of history (I.09.C01), three traceless directions and one central direction, the local model has $1+3+1$ directions. *(Formal, for $n=2$: the dimension three, `directions_dimension_three`; the bracket, `dirMatrix_bracket`, `bracket_operation_on_directions`; its equivariance, `bracket_operation_equivariant`. By hand: the dimension $n^2-1$ for other $n$, and the statement on $n=3$.)*

**I.09.P02 (Proposition, one system that meets the three hypotheses together; formal).** Take as the system the pairs of a real number and a complex matrix of size two, $\mathbb R\times M_2(\mathbb C)$, with the following structures.

1. *History.* The reading space is $\mathbb R$ with the forward increments $[0,\infty)$, a closed, pointed and total set. The hypothesis of Theorem T (I.09.C01) holds, and its conclusion, dimension one, is seen directly.
2. *Directions.* The traceless self-adjoint matrices, $X=\sum_ix_i\sigma_i$ with real $x$ and $\sigma_1,\sigma_2,\sigma_3$ the Pauli matrices, form a real space of dimension three with the inner product $\tfrac12\mathrm{Tr}(XY)$; since $\mathrm{Tr}\,X^2=2\sum_ix_i^2$, the bound $\mathrm{Tr}\,x^2\le\tfrac12$ of I.09.P01 is $\sum_ix_i^2\le\tfrac14$ in these coordinates. The operation $B(X,Y)=[X,Y]/2i$ takes values in the same space, is bilinear and alternating, is not zero, and satisfies $B(UXU^\dagger,UYU^\dagger)=U\,B(X,Y)\,U^\dagger$ for every unitary $U$ of determinant one; conjugation by such $U$ gives every rotation of the three coordinates (the rotation by the angle $\theta$ about a unit vector $n$ is that of $U=\cos\tfrac\theta2-i\sin\tfrac\theta2\,n\cdot\sigma$). The hypothesis of Theorem X (I.09.C02) holds. In coordinates $B$ is the cross product: $[\sigma_i,\sigma_j]/2i=\epsilon_{ijk}\sigma_k$.
3. *One block.* The three matrices $\sigma_i$ have no common invariant subspace other than zero and the whole space: a common invariant line would be spanned by a common eigenvector of $\sigma_1$ and $\sigma_3$, and there is none. The hypothesis of Theorem S (I.09.C03) holds; its conclusion is that the self-adjoint matrices commuting with the block are the real multiples of the identity, which form one central direction.
4. *Readings.* A positive form $Q$ of the block with $\mathrm{Tr}\,Q^2=1$ has the traceless part $x$ and is recovered from it by the inverse reading of I.09.T02; the size $r$ of an aggregate gives $s=\ln(r/r_*)$.

In this one system the three hypotheses thus hold together, with one direction of history, three traceless directions and one central direction. The direction of history is a separate factor: it is not obtained from the matrices, and nothing in the block relates it to them. That the traceless directions are positions, the central weight a scale and the real factor a clock are identifications; they are used in no step of the three proofs. *(Formal. Item 1: `history_half_line`. Item 2: that the $U$ displayed is unitary of determinant one and gives the rotation by $\theta$ about $n$, `axis_angle_conjugation_is_rotation`; that every rotation of three coordinates has an axis and an angle, `rotation_has_axis`, `rotation_has_axis_and_angle`, and so is given by such a conjugation, `every_rotation_is_conjugation`; the other clauses, `dirMatrix_selfAdjoint_traceless`, `traceless_selfAdjoint_is_direction`, `directions_dimension_three`, `directions_inner_product`, `bracket_operation_on_directions`, `bracket_operation_equivariant`, `cross_product_meets_hypothesis_X`, from `cross_equivariant`, `dirMatrix_bracket`. Item 3: `direction_matrices_irreducible`, `block_central_direction`, from `theorem_S_irreducible`, `central_element_is_scalar`, `central_selfadjoint_real`. Item 4: `block_reading_recovered`.)*

**I.09.T03 (Theorem; the four conclusions joined; formal).** *(Proof: this is the conjunction of I.09.C01, I.09.C02, I.09.C03 and I.09.T02 (2).)* The four conclusions are joined in one statement. A non-zero space of history readings (real, normed, of finite dimension) with a closed pointed total set of forward increments has dimension one; a non-zero alternating bilinear operation on $\mathbb R^d$, equivariant under rotations, forces $d=3$ and the cross product; a self-adjoint central element of an irreducible set of matrices is a real multiple of the identity; a real traceless reading $x$ with $\mathrm{Tr}\,x^2\le1$ in a block of size $m$ is the traceless part of the form $Q(x)=x+\sqrt{(1-\mathrm{Tr}\,x^2)/m}\cdot1$, which has $\mathrm{Tr}\,Q^2=1$ (the form with the opposite sign of the central part has the same two properties; where $Q(x)$ is positive is the separate statement I.09.P01). The four spaces and sizes are not related in this statement: it is a conjunction of four theorems, and it does not assert that one system meets the four hypotheses together. *(Formal: `common_generation`. The logarithmic reading of dilations is the separate statement I.09.T01.)*

That one system, the block together with a real factor for history (I.09.P02), satisfies the hypotheses of the three selection theorems together is formal item by item; this is not part of the formal statement I.09.T03.

## The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dim E=1$ | $E\ne0$ of finite dimension; forward increments closed, pointed, total |
| $d=3$, $B=\gamma\,u\times v$ | $B$ bilinear, alternating, non-zero, equivariant under all rotations, with values in $\mathbb R^d$ |
| $Z=cI$, $c$ real | $Z$ self-adjoint, commuting with an irreducible set of matrices |
| $R=\sum_ja_ja_j^\dagger$; $r=\sqrt{\mathrm{Tr}\,R^2}$; $s=\ln(r/r_*)$ | $R\ne0$ positive semidefinite; a reference $r_*>0$ |
| $Q(x)=x+\sqrt{(1-\mathrm{Tr}\,x^2)/n}\,I$ | traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$; for $n=2$ positive semidefinite exactly for $\lvert x\rvert^2\le\tfrac12$, definite for $\lvert x\rvert^2<\tfrac12$ |

## Conditions and open points of chapter 9

**Conditional results.** One direction of time follows from complete comparability (I.09.C01), three ordinary directions follow from an equivariant alternating operation with values among the directions (I.09.C02), and one direction of scale follows from a single irreducible block (I.09.C03). Each condition is a choice added to the two principles; none is a consequence of the two principles (I.09.X01).

**Representability alone.** The positive matrix realization gives the readings of position and of scale in one block; the direction of history is not in the matrices, and I.09.T03 joins four theorems on spaces that it does not relate. One system that meets the hypotheses of the three selection theorems together is given in I.09.P02; it is formal item by item.

**Missing steps.**
- No reason for the three conditions is given; the theorems state what follows from them.
- Other dimensions remain possible under other conditions (I.09.X02, I.09.X03).
