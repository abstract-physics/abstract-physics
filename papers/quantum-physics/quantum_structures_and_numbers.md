# States, operators and quantum numbers

*Paper III, chapter 1.*

## 1. The inner product of a state

$$\langle[x],[y]\rangle=\varphi(x^*y),\qquad \varphi(a)=\langle\Omega,[a]\rangle,\quad \Omega=[1],\qquad \langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle . \qquad\text{(III.01.T01)}$$

Here $x$, $y$, $a$ are elements of a complex algebra with an involution $x\mapsto x^*$; $\varphi$ is a state, a linear functional with $\varphi(x^*x)\ge0$ and $\varphi(1)=1$; and $x\mapsto[x]$ is a linear map with dense image into a complex Hilbert space $\mathcal H_\varphi$. The algebra with its state is the selected realization; no norm on the algebra is assumed, and the statement restates I.14.T01.

The space is built from the state. The form $(x,y)\mapsto\varphi(x^*y)$ is Hermitian and positive semidefinite; by the Cauchy–Schwarz inequality its null vectors, those with $\varphi(x^*x)=0$, form a subspace; on the quotient the form is an inner product, and $\mathcal H_\varphi$ is the completion. The third relation is

$$\varphi(x^*ay)=\varphi\big((a^*x)^*y\big).$$

The inner product is therefore not postulated: it is determined by the state. An amplitude is an inner product $\langle u,v\rangle$ of two vectors of this space, and an operator is the action $[y]\mapsto[ay]$ of an element on the classes, which are dense in the space. It is well defined: for a null $y$, $\lVert[ay]\rVert^2=\langle[a^*ay],[y]\rangle=0$ by the Cauchy–Schwarz inequality.

## 2. Quantum numbers of commuting operators

A label distinguishes reproducibly readable sectors of a family of actions that commute, and such labels serve as quantum numbers (III.01.D01). In finite dimension, for commuting self-adjoint $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ where the values in each family are distinct and the projections in each family are mutually orthogonal and add to the identity, the products $P_iQ_j$ are projections that add to the identity, and for a state $\varphi(Q)=\mathrm{Tr}(\rho Q)$, with $\rho$ a positive semidefinite matrix of trace one, and every polynomial $p$ (III.01.T02)

$$w_{ij}=\mathrm{Tr}(\rho P_iQ_j),\qquad \langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij} .$$

The means of polynomials in $A$ and $B$ depend on the state only through these weights; an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ leaves every weight unchanged. If $A$ and $B$ do not commute, their common eigenvectors do not span the space (III.01.X01). The position operator on the line has no square-integrable eigenfunction; a reading refers to a measurable set $M$ of values, with the weight $\int_M|\psi|^2$ (III.01.T03).

## 3. Abstract spin

Three self-adjoint operators on a non-zero complex space of finite dimension, with $[J_1,J_2]=iJ_3$ and cyclically, acting irreducibly, satisfy, for some integer $n\ge0$ and with $s=n/2$ (III.01.C03)

$$J_3:\ s,\ s-1,\ \dots,\ -s\ \ \text{each once},\qquad J_1^2+J_2^2+J_3^2=s(s+1) .$$

The label $s$ is a label of the representation, on an internal space: the relations do not refer to space, and no axis, sense or direction in space is implied.

Appendix A.1 gives the conditions and proofs, continuous and mixed spectra (III.01.T04), the bound on the number of levels below a threshold (III.01.C01), the weights of a scale action (III.01.C04) and the additive label of a composite (III.01.T07).
