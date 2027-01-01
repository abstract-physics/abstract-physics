# Amplitudes and joint quantum numbers

*Paper I, chapter 14.*

## 1. The inner product of a state

$$\langle[x],[y]\rangle=\varphi(x^*y) . \qquad\text{(I.14.T01)}$$

$\varphi$ is a state on a unital complex algebra with involution (I.13.D01), with no norm assumed; $x\mapsto[x]$ is a linear map of the algebra into a complete complex inner product space $\mathcal H_\varphi$, in which the classes $[x]$ are dense; two elements have one class exactly when $\varphi((x-y)^*(x-y))=0$. The algebra and the state are a selected realization, not derived from the two principles. With $\Omega=[1]$,

$$\lVert\Omega\rVert=1,\qquad\varphi(a)=\langle\Omega,[a]\rangle,\qquad\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle .$$

A state determines its own inner product, and no Hilbert space is postulated beforehand. An amplitude is an inner product $\langle u,v\rangle$ of two vectors of that space (I.14.D01).

## 2. Joint labels of commuting operators

A label distinguishes reproducibly readable sectors of a compatible family of actions (I.14.D02); in finite dimension it is a value attached to the range of a projection. Let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$, the $a_i$ pairwise distinct, the $b_j$ pairwise distinct, each family of projections with $P_iP_{i'}=\delta_{ii'}P_i$ and $\sum_iP_i=1$. Then (I.14.T02)

$$AB=BA\iff P_iQ_j=Q_jP_i\ \text{for all } i,j ,$$

since each $P_i$ is a polynomial in $A$ and each $Q_j$ one in $B$. In that case the products $P_iQ_j$ are projections that annihilate one another and add to the identity, and on the range of $P_iQ_j$ the operators have the values $a_i$ and $b_j$. A joint label, or joint quantum number, is a pair $(a_i,b_j)$ with $P_iQ_j\neq0$; the rank of $P_iQ_j$ is its degeneracy. If $A$ and $B$ do not commute, their joint labels do not resolve the whole space (I.14.X01).

## 3. Weights of the joint labels

For self-adjoint commuting $A$, $B$ as above and a state given by a density matrix $\rho$, the weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and for every polynomial $p$ (I.14.T03)

$$\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij} ,$$

by inserting $1=\sum_{ij}P_iQ_j$. The mean of a polynomial in the two operators depends on the state only through the weights of the joint labels. A label names a sector; a reading assigns a number to every state, including states that lie in no single sector. An operator $T$ commuting with $A$ and $B$ obeys the selection rule $(P_iQ_j)\,T\,(P_{i'}Q_{j'})=0$ for different joint labels, and an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ keeps every weight $w_{ij}$.

These statements are proved in finite dimension. For the coordinate on the line, acting by multiplication on the square-integrable functions, no single value has an eigenvector (I.14.T04): weights belong to sets of values, by the cited spectral theorem (I.14.K01). The label of a representation is the class of an isotypic block (I.14.K02).

Appendix A.14 gives the proofs, complete families of labels (I.14.T03), the three spectral types of an energy operator (I.14.T05), and the foundations of composition, fields and exchange.
