# The main theorem: realized, cited, conditional

**Results used.** Chapters 1 and 2 and 11 to 15 for the theorem; the tables also assemble chapters 3 to 10 and 17.

**Choices introduced in this chapter.** None.

**Known results.** Those of ATG.12.K01, ATG.13.K01, ATG.02.K01, ATG.14.K01, ATG.14.K02, ATG.14.K03 and ATG.15.K01.

**ATG.16.C01 (Conditional theorem, realization and transfer; formal in part).** (1) *Realization.* For every tensor $T$ admitted by C1 there is a joint realization of A0 and A1, with A1 for the source $K=T^2$, whose term of index $n$ is the $n$-th tensor power of $T$, regrouped by site. (2) *Planar part, under C2, on ATG.13.K01 and ATG.15.K01, and with the bounds of $K_L$ and $K_G$ assumed in ATG.15.C01, for every power.* For $T=Y$ a product of shared labels with supports $I_\nu$ and alphabets $d_\nu$, and approximants $Z_n$ as in ATG.15.C02,

$$
\mathcal P(\rho_n(G_n))=n\sum_\nu\Delta(I_\nu)\log_2d_\nu,\qquad\liminf_{n\to\infty}\frac{\mathcal P(Z_n)}n\ge\sum_\nu\Delta(I_\nu)\log_2d_\nu .
$$

(3) *Arithmetic part, under C3 and on ATG.14.K03, for $T$ non-zero and integral.* With $U_n=\rho_n(G_n)$: $H(U_n)=nH(T)$, $P_\lambda(U_n)=nP_\lambda(T)$, $h_\infty(U_n)=nh_\infty(T)$, and

$$
0\le\frac1n\sum_p\mathbb E_{\lambda,p}\big[H(U_n)-P_\lambda(U_n)\big]\le\lambda h_\infty(T)
$$

with the same laws for all $T$, all $n\ge1$ and all $\lambda>0$. *(Formal: `powers_of_agreement`, `regroup_power`, `nat_log_law`, `two_error_from_D`, `asymptotic_lower_bound`, `additive_on_powers`; `regroup_keeps_coefficients`, `regroup_keeps_sizes`, that the regrouping keeps the sizes of the coefficients; `euclidean_norm_tensor_power`, `euclidean_norm_tensor_product`, that the Euclidean norm multiplies at each embedding; `coefficients_of_tensor_power`, that the coefficients are those of the tensor of $n$ copies; `regroupTensor`, `regroupTensor_coefficients`, `regroupTensor_power`, the regrouping by sites as a linear isomorphism of the tensor spaces (ATG.01.T04); the cited theorems are conditions. By hand: that $\mathcal P$ and $\log_2D$ add on the powers of $Y$ (ATG.15.C02).)*

*Proof.* (1) ATG.01.T02 and ATG.01.T04. The regrouping permutes the basis, so divisibility, largest absolute value and Euclidean norm of the coefficients are unchanged. (2) ATG.13.K01 gives the evaluations; ATG.12.T05 the value of each shared label from its support and alphabet; ATG.15.C01 and ATG.15.C02 the estimate and its limit. (3) The first two equalities are the additivity on products; the third is the multiplicativity of the Euclidean norm under tensor products at each embedding; the inequality is ATG.14.K03 for $U_n$, divided by $n$. ∎

**The quantifiers.** Taking $n=1$ returns the comparison for an arbitrary admissible $T$, because ATG.01.T02 constructs a realization for each $T$. One realization covers only the terms it generates. The theorem therefore does not say that one solution of the two principles satisfies the comparison for all tensors, and it does not say that every system of the theory has these structures. This is the first of the two directions of "Statements, verification and the role of AI"; the second, from a physical system to an encoding, is the subject of chapter 17.

**What is not among the premises.** No premise of the main theorem imposes a relation between two extreme labels, $0G=\infty G$ (see ATG.03.X01), a physical periodicity, a group of rotations, an invariant probability given beforehand or a particular formula of aggregation. The two-error inequality and the adelic comparison are not consequences of the two principles: they enter parts (2) and (3) as cited theorems, and part (1) does not use them. The analysis of means in chapter 11 is an independent test; it is not an assumption of existence in the proof.

**ATG.16.P01 (Proposition, the kind of every part; a table assembled from the statements it cites).**

<!-- caption: The kind of every part of the paper -->

| Part | Proved here | Cited | Conditional |
|---|---|---|---|
| the main theorem | ATG.16.C01, part (1) | ATG.13.K01, ATG.15.K01, ATG.14.K03 | ATG.16.C01, parts (2) and (3) |
| the powers from the two principles | ATG.01.T01 to ATG.01.T05 | — | — |
| invariant aggregates and means | ATG.11.T01 to ATG.11.T04 | — | — |
| tensor space, descent, evaluations at two sites | ATG.12.T01, ATG.12.T02 | ATG.12.K01 | — |
| logarithmic law, soft maximum and its change of scale, shared labels | ATG.12.T03 to ATG.12.T05, ATG.14.T03 | — | — |
| block sums from grouping | ATG.12.T06 (the argument of the cited work) | — | — |
| the planar coefficient; planar realization of distances | ATG.13.T01, ATG.13.T02 | — | — |
| evaluations on all finite sets of the plane | — | ATG.13.K01 | — |
| balance of scalars, finiteness test, aggregation of coefficients | ATG.02.T01, ATG.02.T02, ATG.02.T04 | — | — |
| product formula of a number field | ATG.02.T03 | ATG.02.K01 | — |
| integer matrices | ATG.02.T05 (the proof; the inequality is in the cited work) | — | — |
| no simultaneous lowering of the cost | — | ATG.14.K01 | — |
| local envelopes; the first global inequality | ATG.14.T01 (for the cited functional; the argument of the cited work) | ATG.14.K01 | ATG.14.C01 (the argument of the cited work) |
| common probability laws | ATG.14.T02 (its hypothesis on the envelope is ATG.14.K02; the argument of sufficiency is that of the cited work) | ATG.14.K02 | — |
| bound of the finite losses | — | ATG.14.K03 | ATG.14.C02 |
| the two-error estimate and its limit | ATG.15.T01 | ATG.15.K01 | ATG.15.C01, ATG.15.C02 |
| transfer to a physical system; the gap | ATG.17.T01, ATG.17.T02 (the sign of the gap on ATG.14.K03) | ATG.14.K03 | — |
| recurrence, monotone quantities, the level curve, returns that differ | ATG.03.T01 to ATG.03.T03, ATG.03.T06, ATG.03.T07, ATG.03.T09 to ATG.03.T11 | — | — |
| scale | — | ATG.14.K03 | ATG.03.C02, ATG.03.C03 |
| stores, mass and energy, entropy, the two-channel model | — | — | ATG.03.C01, ATG.03.C04 to ATG.03.C07 |
| the unobserved part of a cycle | — | ATG.13.K01, ATG.14.K03 | ATG.03.C08 |
| electromagnetism, loops, charge, several cycles | ATG.04.T01 to ATG.04.T06 | — | ATG.04.C01 to ATG.04.C09 |
| superconductivity | ATG.05.T01, ATG.05.T02, ATG.05.T03, ATG.05.T04, ATG.05.T05 (on S1 and S2) | — | ATG.05.C01 to ATG.05.C05 |
| formation and temperature | ATG.06.T01 (on E and K), ATG.06.T02, ATG.06.T03 (on DF), ATG.06.T04 (on LM and E) | — | ATG.06.C01 to ATG.06.C04 |
| turns, labels and the scale | ATG.07.T01 to ATG.07.T04 | — | ATG.07.C01 |
| light | ATG.08.T01 to ATG.08.T04 | — | ATG.08.C01 to ATG.08.C04 |
| charge and conversion | ATG.09.T01 to ATG.09.T04 | — | ATG.09.C01 to ATG.09.C06 |
| light in materials | ATG.10.T01 to ATG.10.T09 | — | ATG.10.C01 to ATG.10.C06 |
| examples and counterexamples | ATG.01.X01, ATG.01.X02, ATG.11.X01, ATG.13.X01, ATG.02.X01 to ATG.02.X03, ATG.17.X01 to ATG.17.X03, ATG.03.X01 to ATG.03.X03, ATG.05.X01 | — | — |

Definitions (class D) and the assembled tables and lists (class P) are not listed.

**ATG.16.P02 (Proposition, what each layer gives and what it needs; a table assembled from the statements it cites).**

<!-- caption: What each layer of structure gives and what it needs -->

| Layer | What is proved from it | What it needs |
|---|---|---|
| actions | invariant aggregates factor through the quotient (ATG.11.T01) | a set with designated self-maps; for a numerical aggregate, a rule of aggregation compatible with them |
| averaging | the exact criterion for an invariant mean (ATG.11.T02); it does not in general keep products (ATG.11.T04) | bounded real observations, positivity, linearity |
| tensors | the laws of sums, products and restrictions (ATG.12.T03 to ATG.12.T06) | condition C1 and an evaluation, or the hypotheses of ATG.12.T06 on the value; for an evaluation on many sites, ATG.13.K01 |
| geometry | mean width, half-perimeter, value of a shared label (ATG.13.T01, ATG.12.T05) | directional readings and the specialization to the plane |
| arithmetic | the balance of scalars, integer matrices (ATG.02.T01, ATG.02.T05) | the product formula and local norms (ATG.02.T03); for tensors on more than two sites, the cited comparison and compactness (ATG.14.K01 to ATG.14.K03) |

**What carries the argument.** In the cited proofs, and in the statements of chapters 12 and 14 that are proved here, three ingredients do the work: independent composition that can be repeated, local operations that are restricted, and global constraints that are feasible together. Independent repetition turns a restriction on one copy into an asymptotic cost (ATG.12.T06, ATG.14.T01). Feasibility in every non-negative mixed direction of finitely many tests is equivalent to the feasibility of all the targets under common laws (ATG.14.T02); feasibility of each test alone is not enough. Rotations alone supply a symmetry of directions; averaging over them does not in general keep products (ATG.11.T04), and neither step is obtained from them here. The proof of ATG.16.C01 uses these steps only through the cited theorems.

**What the two principles supply and what they do not.** They supply an exact realization of a common action, of repeated generation and of the compatibility of two steps. If $RX\ne X$ and $F(RX)=F(X)$, then with a common object $G$ and $c(X,G)=F(X)$ one has an instance of A0; conversely one pair of equal outcomes gives no full action, no invariant mean, no tensor product and no valuation. The claim that the two principles force one arithmetic geometry is excluded by ATG.01.X01, ATG.11.T04 and ATG.02.X01. The geometric and the arithmetic bounds rest on the theory of spectra and of heights of the cited works.

## The equations of chapter 16, with their domains and conditions

| Relation | Domain |
|---|---|
| $G_n=T^{\otimes n}$, regrouped by site to $\rho_n(G_n)$ | C1 |
| the lower limit of $\mathcal P(Z_n)/n$ | C1, C2, the cited planar theorems |
| the bound by $\lambda h_\infty(T)$ per copy | C1, C3, the cited comparison |

## Conditions and open points of chapter 16

**Conditional results.** Parts (2) and (3) of ATG.16.C01.

**Representability alone.** The theorem concerns a family of realizations that can be constructed. It is not a statement about every realization.

**Missing steps.** No uniqueness of this foundation and no weakest system of conditions is claimed; the necessity statements and counterexamples of chapters 1, 2, 11 and 13 concern the steps they name.
