# One direction of time, three of space, one of scale

*Paper I, chapter 9.*

## 1. Three conditions that select the directions

$$\dim E=1;\qquad d=3,\ \ B(u,v)=\gamma\,u\times v;\qquad Z=cI . \qquad\text{(I.09.C01, I.09.C02, I.09.C03)}$$

The two principles select no dimension (I.09.X01). Each of the three conclusions follows from a further condition, a choice added to the two principles.

For time: $E$ is a non-zero real normed space of finite dimension, the readings of history, and its set $C$ of forward increments is closed, pointed, $C\cap(-C)=\{0\}$, and total, $C\cup(-C)=E$. When every two histories can be compared in this way, their readings form a line: there is one direction of accumulation.

For space: $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ is bilinear, with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$; then $d=3$ and $\gamma\neq0$. When two ordinary directions combine, antisymmetrically and equivariantly under rotations, into a third direction of the same kind, there are three such directions.

For scale: $Z$ is a self-adjoint matrix that commutes with every matrix of a set of complex $n\times n$ matrices with no common invariant subspace other than zero and the whole space; $c$ is real. One full matrix block has exactly one self-adjoint central direction, the direction of relative scale: the overall factor, which the normalized state does not see. A direct sum of $k$ full blocks has $k$ such directions.

## 2. One system with the three conditions together

In $\mathbb R\times M_2(\mathbb C)$ the three hypotheses hold together (I.09.P02). The real factor carries the forward increments $[0,\infty)$. The traceless self-adjoint matrices $X=\sum_ix_i\sigma_i$, with the Pauli matrices $\sigma_i$, form a real space of dimension three, on which the operation $B(X,Y)=[X,Y]/2i$ is the cross product,

$$[\sigma_i,\sigma_j]/2i=\sum_k\epsilon_{ijk}\sigma_k ,$$

equivariant under conjugation by unitaries of determinant one, which gives every rotation. The three $\sigma_i$ have no common invariant subspace, so the self-adjoint matrices commuting with the block are the real multiples of the identity. The traceless self-adjoint complex matrices of size $n$ form a real space of dimension $n^2-1$, which is three exactly for $n=2$: the local model has $1+3+1$ directions. The direction of history is a separate factor and is not obtained from the matrices. That the traceless directions are positions, the central weight a scale and the real factor a clock are identifications, used in no step of the proofs.

## 3. Position and scale in positive matrices

Local vectors $a_j$ have the positive semidefinite aggregate $R=\sum_ja_ja_j^\dagger$, with the readings $r=\sqrt{\mathrm{Tr}\,R^2}$, $Q=R/r$, $s=\ln(r/r_*)$ for $R\neq0$ and a reference $r_*>0$, and $x$ the traceless part of $Q$. The logarithm is, up to a factor, the only continuous additive reading of positive dilations (I.09.T01). For traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$ (I.09.T02),

$$Q(x)=x+\sqrt{\frac{1-\mathrm{Tr}\,x^2}{n}}\;I,\qquad R=r_*e^{s}Q(x) ;$$

$Q(x)$ has $\mathrm{Tr}\,Q^2=1$ and traceless part $x$, so that $(x,s)\mapsto R$ inverts the readings on the aggregates $R\neq0$. The bound on the trace does not ensure that $R$ is an aggregate: $Q(x)$ is positive semidefinite exactly when the least eigenvalue of $x$ is at least $-\sqrt{(1-\mathrm{Tr}\,x^2)/n}$. A common dilation of the vectors changes the scale alone: $a_j\mapsto e^{u/2}a_j$ gives $s\mapsto s+u$ at fixed $Q$.

Appendix A.9 gives the proofs, the limits of the conditions on time and on space (I.09.X02, I.09.X03), and the domain on which $Q(x)$ is positive (I.09.P01).
