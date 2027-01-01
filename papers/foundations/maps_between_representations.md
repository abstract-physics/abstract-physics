# Maps that keep evolution and readings

*Paper I, chapter 18.*

## 1. Compatible maps and equal readings

$$F\,U_t=V_t\,F,\quad O_1=O_2\,F\qquad\Longrightarrow\qquad O_1\,U_t=O_2\,V_t\,F . \qquad\text{(I.18.T01)}$$

$F:Z_1\to Z_2$ is a map between the states of two representations, $U_t$ and $V_t$ are their evolutions, and $O_1$, $O_2$ are their readouts, with values in one set; the two conditions hold for every state of $Z_1$ and every admissible $t$. The first condition is compatibility, the second the preservation of the readout, and nothing else is used:

$$O_1(U_tx)=O_2(F\,U_tx)=O_2(V_t\,Fx) .$$

The converse fails. On pairs of bits, with $F$ and $U$ the identity, $V$ the flip of the second bit and both readouts the first bit, the readings agree after every number of steps while $F\,U\neq V\,F$ (I.18.X01): the evolutions differ in a component that is not read. A compatible map need not be invertible either (I.18.X02). Agreement of readings, compatibility and invertibility are three separate claims, and agreement found in an example does not show that a compatible map exists.

If $F$ is a bijection and both conditions hold, then $F^{-1}V_t=U_tF^{-1}$ and $O_2=O_1F^{-1}$, and the two representations carry the same information for these readouts. A compatible map that is injective and not onto has no two-sided inverse. A map that is onto and identifies states is a quotient when $U_t$ respects its fibres, which is exactly when $V_t$ exists (I.16.T01); when it identifies states that the evolution later separates, information is lost and no compatible $V_t$ exists.

## 2. Compression to a subspace

For a unitary $U$ and a closed subspace $K$ with orthogonal projection $P_K$, the compression keeps norms on $K$ in both directions of time exactly when (I.18.T02)

$$P_K\,U=U\,P_K .$$

Otherwise some vector of the subspace leaves it in at least one direction of time: the lost part of a vector $v$ has the norm $\lVert(1-P_K)Uv\rVert$, with $U^{-1}$ in place of $U$ for the backward direction.

Appendix A.18 gives the proofs, the two counterexamples in full (I.18.X01, I.18.X02), the weighted mean as a map (I.18.T03), and an example of each kind of map.
