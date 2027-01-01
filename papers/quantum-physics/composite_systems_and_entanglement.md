# Composite systems and entanglement

*Paper III, chapter 4.*

## 1. The state of a part

$$\mathrm{Tr}\big((A\otimes1)\,\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big) . \qquad\text{(III.04.T01)}$$

In finite dimension the space of a composite of two distinguishable systems is the tensor product of their spaces, and an observable $A$ of the first part acts as $A\otimes1$; this is the selected realization, and it encodes that observables of different parts commute. A state $\rho$ of the composite is a positive semidefinite matrix of trace one on the product space, and $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$ is the reduced state of the first part (III.04.D01). The relation, which restates I.15.T05, follows by writing out the sums, and

$$\mathrm{tr}_2\rho=\sum_kV_k\,\rho\,V_k^\dagger ,$$

with $V_k$ the map that pairs the second factor with the basis vector $e_k$, shows that the reduced matrix of a state is a state. It is the only matrix on the first part that satisfies the first relation for every $A$: the reduced state is determined by the expectations of the observables of the part, and its definition uses no outcome and no probability.

## 2. Product vectors and entangled vectors

A state is separable when it is a mixture of products of states, and entangled when it is not. A vector of two parts with coefficients $\psi_{ij}$ is a product $a_ib_j$ exactly when its matrix of coefficients has rank at most one, that is, when for all $i$, $j$, $k$, $l$ (III.04.T03)

$$\psi_{ij}\,\psi_{kl}=\psi_{il}\,\psi_{kj} ,$$

for any finite dimensions of the two parts; a pure state is separable exactly when its vector is a product.

## 3. Correlations of two parts

Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Expansion gives (III.04.T05)

$$C^2=4-[A_1,A_2]\,[B_1,B_2] ,$$

so that, with $\varphi(C)=\mathrm{Tr}(\rho C)$, $|\varphi(C)|\le2$ in every state when the $A_i$ commute, and $|\varphi(C)|\le2\sqrt2$ in every state without that condition, since each commutator has norm at most two. The larger bound is reached in the state of $\psi=(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$, whose parts are both mixed, with $A_1=\sigma_z$, $A_2=\sigma_x$ on the first part and $B_{1,2}=(\sigma_z\pm\sigma_x)/\sqrt2$ on the second.

When the $A_i$ act on the first part and the $B_j$ on the second, their means $a_i$, $b_j$ in a product state have modulus at most one, and $|a_1(b_1+b_2)+a_2(b_1-b_2)|\le|b_1+b_2|+|b_1-b_2|\le2$; mixtures keep the bound. A value above two is therefore a witness of entanglement, and of the failure of any description that assigns values jointly to the four readings.

Appendix A.4 gives the conditions and proofs, the partial transpose of a separable state (III.04.T04), the reduced dynamics of a part (III.04.T06) and the weights of total labels (III.04.C01).
