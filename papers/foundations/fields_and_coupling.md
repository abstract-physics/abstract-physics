# Field strength and the conservation of its source

*Paper I, chapter 7.*

## 1. The conserved source of an antisymmetric field strength

$$J_j=\sum_iD_iF_{ij},\quad F_{ji}=-F_{ij}\ \Longrightarrow\ \sum_jD_jJ_j=0 . \qquad\text{(I.07.T03)}$$

The indices range over a finite set; the $D_i$ are commuting additive maps; $F$ is the field strength, an antisymmetric array with values in an abelian group without 2-torsion; $J$ is its source. Field strengths of this kind are the electromagnetic realization, a choice. One line gives the result:

$$\sum_jD_jJ_j=\sum_{i,j}D_jD_iF_{ij}=0 ,$$

the finite contraction of a symmetric array, $D_jD_i=D_iD_j$, with an antisymmetric one.

A field strength that comes from a potential, $F_{ij}=D_iP_j-D_jP_i$, obeys the homogeneous relations identically (I.07.T03, second part),

$$D_iF_{jk}+D_jF_{ki}+D_kF_{ij}=0 ,$$

the six terms cancelling in pairs by commutation.

In this realization the conservation of the source is a consequence of the antisymmetry of the field strength. At the level of the foundation it remains a hypothesis on the interaction: a reading $Q$ is conserved by an evolution $U_{b,a}$ when $Q\circ U_{b,a}=Q$ (I.07.D02), and a reading can be conserved by a non-zero sum of two interactions and by neither of the two (I.07.X01).

## 2. Transformations of the index and of the values

A field is a family $x\mapsto G_x$ on an index set $X$, with $G_x$ in a set of values $M_x$; a source is a second family that enters a relation together with the field, and an interaction is an action with several inputs (I.07.D01). The index is not a position until a realization makes it one (chapter 9). A bijection $\tau$ of the index acts by $(\tau G)_x=G_{\tau^{-1}x}$, a family of maps $g_x$ of the values by $(gG)_x=g_x(G_x)$, and a pair by $(\tau,g)G=g(\tau G)$. With the types of values the same along each orbit of $\tau$, pairs compose as a semidirect product (I.07.T01):

$$(\tau,g)(\tau',g')=(\tau\tau',\ g\,(\tau\cdot g')),\qquad(\tau\cdot g)_x=g_{\tau^{-1}x} ,$$

because $\tau(gG)=(\tau\cdot g)(\tau G)$. A transformation of the values that depends on the index is the abstract form of a gauge transformation.

## 3. The sum of two interactions

Two interactions can stand in one relation without commuting. If the evolution of a sum is the product of the two evolutions at all parameters, all three being one-parameter groups in one additive parameter, the two evolutions commute (I.07.T02). When they do not commute, the evolution of the sum is not obtained by composing the separate evolutions, and the sum must be given a meaning of its own. One realization does this. For a closed, non-negative, densely defined form $q$ with self-adjoint operator $H$, $q(v,u)=\langle v,Hu\rangle$ for $v$ in the form domain and $u$ in the domain of $H$, and a bounded non-negative self-adjoint operator $B$, the form $q+\langle\cdot,B\,\cdot\rangle$ is closed on the same domain and its operator is (I.07.C01)

$$\tilde H=H+B$$

on the domain of $H$. No commutation relation between $H$ and $B$ is used; the argument needs one term bounded and does not define the sum of two unbounded terms.

Appendix A.7 gives the proofs, the condition under which transformations of the index and of the values commute (I.07.T01), and the counterexample to conservation by parts (I.07.X01).
