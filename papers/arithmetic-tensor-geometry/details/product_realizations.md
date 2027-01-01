# Product realizations of the two principles

**Original forms used.** A0 and A1 (I.02.F01, I.02.F02).

**Results used.** The bridge (I.02.T02); the example I.02.X01.

**Choices introduced in this chapter.** (i) The sequence module $\mathcal B^{\mathbb N_0}$ with the shift and the left multiplication. (ii) In A1, $\mathcal L=0$, $\mathcal R=\mathrm{id}$ and the source $K=X^2$. (iii) The free tensor algebra $\bigoplus_{n\ge0}V^{\otimes n}$ as $\mathcal B$. These are choices of a realization; the forms do not prescribe them.

**Notation.** $(AG)_n=G_{n+1}$; $(B_XG)_n=XG_n$; $G_0=1$. The index $n$ counts compositions; it is not a time and imposes no discreteness of space or time.

**Known results.** The tensor algebra and the isomorphism that regroups a power of a tensor product by its factors are standard, see Lang (2002).

## What the two principles do not give

**ATG.01.X01 (Counterexample, both principles, with no non-zero value that adds on products; formal).** Take the model of I.02.X01: $A(g)=g$, $B(g)=g^2$, $X=g$, $\mathcal L(X)=X$, $\mathcal R(Y)=-Y$, $K=0$ over the reals. The common solutions are exactly $0$ and $1$. On an element with $x^2=x$ every real evaluation $P$ with $P(xy)=P(x)+P(y)$ vanishes, because $P(x)=2P(x)$. A shared bit of positive weight (chapter 12) has the value $W\log2>0$; the multiplication of this model therefore cannot carry such an evaluation. The symbol $1$ here is the number one. *(Formal: `idempotent_solutions`, `additive_evaluation_vanishes`.)*

## The general product realization

**ATG.01.T01 (Theorem, the second-order relation of a product realization; restates I.02.T02; formal).** Let $\mathcal B$ be an associative algebra, $M$ a left module, $D$ a derivation of $\mathcal B$ and $\nabla$ an additive map of $M$ with $\nabla(bG)=D(b)G+b\nabla G$. If $\nabla G=XG$, then $\nabla^2G=(D(X)+X^2)G$. With $\mathcal L=D$, $\mathcal R=\mathrm{id}$ in A1 and $D(X)+X^2=K$ this is $\nabla^2G=KG$. No inverse of $G$ is used. Conversely, from the first-order relation and $\nabla^2G=KG$ one obtains only $(D(X)+X^2-K)G=0$; equality of the coefficients needs a cancellation. *(Formal: `bridge`, `bridge_source`, `second_derivative_of_first_order`; `bridge_converse`, for the converse, and `bridge_converse_not_equal`, an instance in which the coefficients differ.)*

## A joint realization that generates all powers

**ATG.01.D01 (Definition, the realization by shift and left multiplication).** For a unital associative algebra $\mathcal B\ne0$ and $X\in\mathcal B$, on the sequences $M=\mathcal B^{\mathbb N_0}$: $(AG)_n=G_{n+1}$ and $(B_XG)_n=XG_n$.

**ATG.01.T02 (Theorem, the first principle fixes the powers; formal).** (1) $A\ne B_X$. (2) $AG=B_XG$ with $G_0=1$ holds exactly for $G_n=X^n$. (3) On that solution $G_{n+2}=X^2G_n$; with the source $K=X^2$: $G_{2j}=K^j$, $G_{2j+1}=K^jX$. *(Formal: `shift_ne_leftMul`, `powers_of_agreement`, `agreement_iff_powers`, `two_step`, `two_step_even_odd`.)*

*Proof.* (1) The sequence $U=(0,1,0,\dots)$ has $(AU)_0=1$ and $(B_XU)_0=0$. (2) The relation is $G_{n+1}=XG_n$; induction. (3) Two steps. ∎

The shift satisfies the hypothesis of ATG.01.T01 with $D=0$, since $A(bG)=bA(G)$. In this realization A1 holds by the choice of the source: A0 already fixes the sequence, and A1 expresses its compatibility at the second order. A source prescribed in advance restricts the realization to the $X$ with $X^2=K$.

**ATG.01.T03 (Theorem, the two-step relation needs two initial values; formal).** If $G_{n+2}=X^2G_n$ for all $n$, $G_0=1$ and $G_1=X$, then $G_n=X^n$. Without the second initial value the odd terms are not determined: over the reals with $X=1$ the sequences $(1,1,1,\dots)$ and $(1,5,1,5,\dots)$ both satisfy the relation. *(Formal: `two_step_converse`, `two_step_needs_second_value`.)*

## From separate linearity to the powers of a tensor

Under C1 let $V=\bigotimes_{x\in S}V_x$ for a finite set $S$ of sites, and let $\mathcal B=\bigoplus_{n\ge0}V^{\otimes n}$ with $V^{\otimes0}=k$ and the product $(u,v)\mapsto u\otimes v$. The direct sum here grades by the degree; it is not the block sum of chapter 12, which labels every site by a common index.

**ATG.01.T04 (Theorem, the term of index $n$ is the $n$-th power at every site; formal).** For $X=T\in V$ the solution of ATG.01.T02 has $G_n=T^{\otimes n}$, and the regrouping

$$
\rho_n:\Big(\bigotimes_{x\in S}V_x\Big)^{\otimes n}\ \xrightarrow{\ \cong\ }\ \bigotimes_{x\in S}V_x^{\otimes n}
$$

which exchanges the order "copy first" with the order "site first" on pure tensors, gives $\rho_n(G_n)=\rho_n(T^{\otimes n})$, the $n$-th power of $T$ as a tensor on the sites, with the space $V_x^{\otimes n}$ at the site $x$. For local linear maps $f_x$: $\rho_n\big((\bigotimes_xf_x)^{\otimes n}G_n\big)=(\bigotimes_xf_x^{\otimes n})\rho_n(G_n)$, so that a local restriction commutes with repetition. *(Formal, in coordinates: `tensorPow_succ`, `regroup`, `regroup_power`, `restrict_power`; in the tensor space: `coefficients_of_tensor_power`, the coefficients of the tensor of $n$ copies, and `coefficients_of_restriction`, those of a restriction by local linear maps; `regroupTensor`, $\rho_n$ as a linear isomorphism of the two tensor spaces, with a basis at each site as in C1; `regroupTensor_coefficients`, that it permutes the coefficients; `regroupTensor_pure` and `regroupTensor_unique`, that it exchanges the two orders on pure tensors and is the only linear map that does, so that it does not depend on the bases; `regroupTensor_power`, the coefficients of $\rho_n(T^{\otimes n})$; `regroupTensor_restriction`, the last equation, for every element of the $n$-fold tensor space.)*

*Proof.* $\rho_n$ is the linear map that permutes the factors of pure tensors; the inverse permutation gives its inverse; pure tensors span. Both sides of the second equation agree on pure tensors. In coordinates, a tensor is the family of its coefficients on the multi-indices; the coefficient of the $n$-th power at $n$ multi-indices is the product of the coefficients; the regrouping is the bijection of the index sets that exchanges the two orders; and the restriction of each copy has, as its matrix of coefficients, the product over the sites of the matrices of the local maps on all copies. ∎

For mixed products one applies successive left multiplications in the order wished, or takes a block sum and projects a power onto the word wished. Each format has its own realization: no single $G$ is required to solve different source equations. The regrouping permutes the coordinates of the basis, so it keeps the divisibility of coefficients, the largest absolute value of a coefficient and the Euclidean norm; the estimates of chapters 14 and 15 for powers therefore apply to this realization unchanged. *(Formal: `regroup_keeps_coefficients`, `regroup_keeps_sizes`.)*

**ATG.01.T05 (Theorem, the stepwise test for an existing realization; formal).** Let an existing realization have elements $g_n$ and readings $\rho_n$ with values in a monoid. Then $\rho_0(g_0)=1$ and $\rho_{n+1}(g_{n+1})=T\rho_n(g_n)$ for all $n$ hold exactly when $\rho_n(g_n)=T^n$ for all $n$. *(Formal: `stepwise_test_iff`, `stepwise_test`.)*

Only the terms that are reached enter the test; no isomorphism of the whole algebra is needed for the powers alone. Results on local maps and block sums are transferred only when the reading is also compatible with those operations; the free construction has this property, an arbitrary existing realization need not.

**ATG.01.X02 (Example, two sites; formal).** With $V_x=\mathbb Q^2$ at two sites at unit separation and $T=e_1\otimes e_1+e_2\otimes e_2$ the terms of degree $0$ to $3$ are, as matrices, the identities of size $1,2,4,8$; their ranks $2^n$ give the logarithmic value $n\log2$ (chapter 12). Replacing the identity by $\mathrm{diag}(1,2)$ leaves the rank unchanged, while chapter 2 gives it a positive loss at the prime two: both realizations satisfy the two principles, with equal ranks in every degree and different losses, so that the two principles and the rank do not determine the arithmetic reading. *(Formal: `identity_kronecker`, `rank_identity`, `rank_identity_block`; `diagonal_power_rank`, the terms of every degree as matrices of size $2^n$ and their ranks; `loss_of_diag_one_two`, the losses of the two matrices. Program Q01.)*

## The equations of chapter 1, with their domains and conditions

| Relation | Domain |
|---|---|
| $G_{n+1}=XG_n$, $G_0=1$ $\iff$ $G_n=X^n$ | any monoid |
| $G_{n+2}=KG_n$, $K=X^2$ | on that solution |
| $G_n=T^{\otimes n}$, regrouped by site to $\rho_n(G_n)$ | C1; the free tensor algebra |

## Conditions and open points of chapter 1

**Conditional results.** None.

**Representability alone.** For every tensor $T$ that C1 admits there is a realization of both principles whose terms are the powers of $T$. This is the existence of a realization. It does not give an arbitrary existing system of the theory such a representation, and one solution covers only the terms it generates.

**Missing steps.** The two principles alone do not give a non-zero value that adds on products (ATG.01.X01).
