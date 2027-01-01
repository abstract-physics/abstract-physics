# Width, the plane and planar realization

**Results used.** ATG.11.T02; ATG.12.T05.

**Choices introduced in this chapter.** (i) Directions $\Omega$ with actions on positions and directions and readings $\ell_\omega$ with $\ell_{R\omega}(Rx)=\ell_\omega(x)$. (ii) The range of the readings as the directional width. (iii) From ATG.13.T01 on: the Euclidean plane, C2.

**Notation.** $b_S(\omega)=\max_{x\in S}\ell_\omega(x)-\min_{x\in S}\ell_\omega(x)$; $W_c(S)=c\,M(b_S)$; $d_{ij}$ a symmetric array of distances with zero diagonal; $B_{ij}=\tfrac12(d_{i0}^2+d_{j0}^2-d_{ij}^2)$.

**Known results.** Cauchy's formula for the mean width of a convex body is classical, see Schneider (2014). The criterion of ATG.13.T02 is that of Schoenberg (1935) and of Young and Householder (1938). The existence of a compatible spectrum on the plane is ATG.13.K01.

## A weight from directional widths

**ATG.13.D01 (Definition, the candidate weight).** For a non-empty finite set $S$ of sites, invertible actions, readings that are bounded in the direction and an invariant mean $M$ of ATG.11.T02 on bounded functions of the directions, $W_c(S)=c\,M(b_S)$ with $c>0$.

Since $b_{RS}(R\omega)=b_S(\omega)$, $W_c(RS)=W_c(S)$; a single site has weight zero; the weight does not decrease under inclusion. *(Formal: `dirWidth_bounded`, `dirWidth_image`, `candidate_weight_consequences`, for a mean that keeps the order, vanishes on zero and is unchanged by the action.)* The readings and the range are choices: the symmetry also allows the diameter. On the unit equilateral triangle the mean width, with the coefficient $c=\pi/2$ of ATG.13.T01, gives $3/2$ and the diameter gives $1$ (by hand; program Q01).

## The plane

**ATG.13.T01 (Theorem, the planar coefficient and the half-perimeter; formal in part).** In the Euclidean plane with $\ell_n(x)=n\cdot x$ for unit vectors $n=(\cos\theta,\sin\theta)$: the rotation-invariant mean on continuous functions of the direction is unique; a segment of length $d$ has mean width $2d/\pi$, so that the weight of a segment is its length exactly for $c=\pi/2$; and then

$$
W(S)=\tfrac14\int_0^{2\pi}b_S(n)\,d\theta=\tfrac12\,\mathrm{per}(\mathrm{conv}\,S),
$$

a segment counted twice in the perimeter and a single site as zero. *(Formal: `segment_width_integral`, the integral of $|\cos\theta|$ over a turn, which gives the mean width and the weight of a segment. Program Q01.)*

*Proof.* Averaging a continuous function over $N$ equally spaced rotations converges uniformly to the normalized integral and keeps any invariant mean, which gives uniqueness. The width of a segment in the direction at angle $\theta$ to it is $d|\cos\theta|$, with mean $2d/\pi$. The total variation of the projection of the boundary of a convex polygon is twice its width and is the sum of the projected lengths of its edges; an edge of length $d$ contributes $\int_0^{2\pi}d|\cos\theta|\,d\theta=4d$. ∎

This determines the coefficient. It does not give the evaluations.

**ATG.13.K01 (Known result, a compatible spectrum on the plane).** OpenAI (2026a), Theorem 1.1 (first part), from its Proposition 3.1, Theorem 4.2 and Theorem 5.8: there are compatible spectral functionals $H$ on complex tensors placed at the non-empty finite sets of points of the Euclidean plane, with $H(D_I(d))=\Delta(I)\log d$ (the form of ATG.12.T05), where $\Delta(I)$ is the half-perimeter of ATG.13.T01; on a support of width zero $H$ is zero on every non-zero tensor. By the same theorem, on a support $S$ with $\Delta(S)>0$ each $H$ has the form $\Delta(S)\log\varphi_S$ with an evaluation $\varphi_S$ in the sense of chapter 12, so that $H$ adds on products, does not increase under restriction and obeys the law of block sums with the width $\Delta(S)$. *Compatible* means that adjoining or deleting trivial factors at further points leaves $H$ unchanged; a choice of such functionals on all finite sets is a *planar spectral system*. The scope note of the formal library in the repository of the source says that its verified statements do not cover the general tensor bounds of this work; it is not verified here.

In the source, the existence for all finite sets at once follows from a spectral plane, the scalar extension and the normalization by compactness: for finitely many sets one extension on their union restricts to each by padding; the values of ordinary characters on non-zero tensors lie between one and the rank, a product of compact intervals; compatibility is closed. The formulas of chapter 12 alone do not give this existence.

## Planar realization of pairwise distances

**ATG.13.T02 (Theorem, the criterion of planar realization; formal).** Let $d_{ij}\ge0$ be symmetric with zero diagonal on the sites $0,\dots,m$. (1) If the sites are points of a Euclidean space with these distances, then $B_{ij}=(x_i-x_0)\cdot(x_j-x_0)$. (2) If vectors $y_1,\dots,y_m$ have $y_i\cdot y_j=B_{ij}$, then with $y_0=0$ they have the distances $d_{ij}$. (3) Hence an exact realization in the plane exists exactly when $B$ is positive semidefinite of rank at most two. *(Formal: `gram_of_points`, `distances_of_gram`, for (1) and (2); `planar_gram_iff`, the factorization $B=XX^{\mathsf T}$, and `planar_realization_iff`, for (3).)*

The plane is thus a condition that can fail. The square here is that of the Euclidean distance; it is not the square of A1. Under $d\mapsto rd$, $B\mapsto r^2B$ and $W\mapsto rW$; a rotation or reflection $Q$ leaves $B$ unchanged, so the pair readings do not fix orientation or handedness.

**ATG.13.X01 (Example, three and four sites at mutual distance one; formal).** Three sites: $B$ has the diagonal $1$ and the other entries $1/2$, eigenvalues $3/2$ and $1/2$: planar. Four sites: eigenvalues $2,1/2,1/2$, rank three: no placement in a space of dimension at most two keeps the distances. *(Formal: `no_four_unit_points`, `independent_of_unit_gram`, `three_unit_points_gram`; `unit_distance_array_eigenvalues`, the eigenvalues and the rank; `unit_distance_array_posSemidef`, `three_unit_sites_planar`, that three sites are planar, by ATG.13.T02 (3). Program Q01.)*

## The equations of chapter 13, with their domains and conditions

| Relation | Domain |
|---|---|
| $W(S)=\tfrac12\mathrm{per}(\mathrm{conv}\,S)$ | the Euclidean plane, $c=\pi/2$ |
| $B_{ij}=\tfrac12(d_{i0}^2+d_{j0}^2-d_{ij}^2)$ positive semidefinite of rank $\le2$ | exact planar realization |
| $H(D_I(d))=\Delta(I)\log d$ | cited: C2 |

## Conditions and open points of chapter 13

**Conditional results.** Everything that uses evaluations on many sites of the plane is conditional on ATG.13.K01.

**Representability alone.** A table of distances that fails the criterion can still be drawn in a plane, without the claim that the drawing keeps the distances.

**Missing steps.** The symmetry under rotations selects neither the dimension nor the width; the plane and the half-perimeter are a specialization.
