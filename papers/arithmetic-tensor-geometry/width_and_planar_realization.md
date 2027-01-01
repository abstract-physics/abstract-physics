# Planar weight and convex perimeter

*Topical paper, chapter 13.*

## 1. The weight of a set of sites

$$W(S)=\tfrac14\int_0^{2\pi}b_S(n)\,d\theta=\tfrac12\,\mathrm{per}(\mathrm{conv}\,S) . \qquad\text{(ATG.13.T01)}$$

$S$ is a non-empty finite set of sites in the Euclidean plane, $n=(\cos\theta,\sin\theta)$ a unit vector, and $b_S(n)=\max_{x\in S}n\cdot x-\min_{x\in S}n\cdot x$ the width of $S$ in the direction $n$; a segment is counted twice in the perimeter and a single site as zero. The weight is $c\,M(b_S)$, with the width chosen as the reading and $M$ the rotation-invariant mean over the directions, which is unique on continuous functions. A segment of length $d$ has the mean width $2d/\pi$, so that its weight is its length exactly for $c=\pi/2$. The perimeter follows from the edges of the convex hull, each of which contributes

$$\int_0^{2\pi}d\,|\cos\theta|\,d\theta=4d$$

to the total variation of the projection of the boundary, which is twice the width.

## 2. Shared labels and distances in the plane

On complex tensors placed at the finite sets of points of the plane (condition C2) there are compatible spectral functionals $H$ with

$$H(D_I(d))=\Delta(I)\log d ,$$

$\Delta(I)$ the half-perimeter; this is the cited theorem ATG.13.K01 of OpenAI (2026a), not verified here, and the form of ATG.12.T05.

Symmetric distances $d_{ij}\ge0$ with zero diagonal on the sites $0,\dots,m$ have an exact realization in the plane, sites at the distance zero coinciding, exactly when (ATG.13.T02)

$$B_{ij}=\tfrac12\big(d_{i0}^2+d_{j0}^2-d_{ij}^2\big)$$

is positive semidefinite of rank at most two, $B$ being the array of the products $(x_i-x_0)\cdot(x_j-x_0)$.

Appendix A.13 gives the proofs, the source of the cited existence, and the example of three and four sites at mutual distance one (ATG.13.X01).
