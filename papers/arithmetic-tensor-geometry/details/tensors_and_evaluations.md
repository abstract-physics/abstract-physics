# Composition, tensors and numerical evaluations

**Results used.** I.01.D05, I.03.T02; chapter 4 of Paper III for the choice of the tensor composition in the quantum branch.

**Choices introduced in this chapter.** (i) C1. (ii) The readings kept: every multilinear reading (the full tensor space) or a family of them (a quotient). (iii) A real evaluation that is monotone under restriction. The weight $W$ of a set of sites is not determined in this chapter.

**Notation.** $T\oplus U$ is the block sum: the summands are labelled by one index, the same at every site. $T\otimes U$ is the product of independent composition. $(\bigotimes_xf_x)T$ is a restriction. $\mathrm{soft}_w(a_j)=w\log\sum_je^{a_j/w}$. $h(t)=-\sum_it_i\log t_i$. Logarithms are natural in this chapter.

**Known results.** The universal property of the tensor product (ATG.12.K01) is standard, see Lang (2002). The additive monotone solutions of the functional equation of Cauchy are classical. The soft maximum with its variational form is the variational principle of Gibbs, see Jaynes (1957). The argument by types of repeated blocks follows Section A8 of OpenAI (2026b), and the method of types is that of Csiszár and Körner (2011).

## The tensor space and local maps

**ATG.12.D01 (Definition, the objects of C1).** For finitely many sites $x\in S$ with spaces $V_x$: the *tensor space* $V=\bigotimes_xV_x$; a *restriction* $(\bigotimes_xf_x)T$ by local linear maps; the *block sum* of tensors $T_j$, formed with inclusions $\iota_{xj}$ and readouts $\pi_{xi}$ at every site with $\pi_{xi}\iota_{xj}=\delta_{ij}$ and $\sum_j\iota_{xj}\pi_{xj}=1$, by inserting $T_j$ with the same $j$ at every site and adding. A *placed tensor* is a tensor whose sites are points of a space; its *legs* are its factors at the sites. A *shared label* of $d$ values on a set $I$ of sites is $D_I(d)=\sum_{j\le d}\bigotimes_{x\in I}e_j$; for $d=2$ it is a *shared bit*, and a shared label on two sites is a *wire*. A tensor is *integral* when its coefficients are algebraic integers.

**ATG.12.K01 (Known result, universality).** Every bilinear map of $V\times W$ factors uniquely through $V\otimes W$, the free vector space on the pairs modulo the relations of linearity in each argument. Consequently, if every scalar multilinear reading factors uniquely through a linear representation that is spanned by the images of a multilinear map of pure combinations, that representation is the tensor space; keeping fewer readings allows a smaller quotient.

A label that is readable at one site only does not give the block sum: the projection at every site must recover $T_j$. C1 thus joins the locality of I.03.T02, the multilinearity of the realization and labels readable at every site.

**ATG.12.T01 (Theorem, descent of a local map to a quotient of readings; formal).** Let $\mathcal F$ be the family of linear readings kept and $N=\bigcap_{f\in\mathcal F}\ker f$ the differences that no reading sees, with $q:V\to V/N$. A linear map $U$ has a map $\bar U$ with $qU=\bar Uq$ exactly when $U(N)\subseteq N$, and $\bar U$ is then unique. If all local linear maps are available, a non-zero subspace of a fixed format that all of them keep is the whole space, so that a non-zero quotient compatible with every local map is faithful. *(Formal: `descends_iff`; `descends_iff_between_formats`, for a map between two formats; `invariant_under_local_maps`, for the last part, with tensors given by their coefficients in bases at the sites; `coefficients_of_restriction`, that these coefficients and the matrices of the local maps represent the tensor space with its restrictions.)*

*Proof of the last part.* Take a non-zero coefficient of a non-zero element; local matrix units send exactly that coefficient to any vector of the product basis. ∎

This is the form in state space of the third strength of I.01.D05, used again in chapter 17.

## Evaluations

An *evaluation* $\varphi$ is non-negative, has $\varphi(0)=0$, $\varphi(1)=1$, is additive on block sums and multiplicative on products, and does not increase under restriction. It is required on supports of at least two sites. At one site any two non-zero tensors are restrictions of each other, so that no function has all these properties there; the geometric functional $H$ is zero on every non-zero tensor at one site, and the law of block sums is there the maximum, the case of width zero. Whether an evaluation exists on a given class of tensors is a question of feasibility: with one unknown $z_T\ge0$ for each class of tensors modulo mutual restriction, an evaluation is a real solution of $z_0=0$, $z_1=1$, $z_{T\oplus U}=z_T+z_U$, $z_{T\otimes U}=z_Tz_U$ with $z_{T'}\le z_T$ for every restriction $T'$ of $T$. This reformulation does not establish existence; the existence on the plane is cited in chapter 13.

**ATG.12.T02 (Theorem, two sites: the rank; formal).** At two sites tensors are matrices, and the rank is an evaluation; it is the only one. *(Formal: `rank_restriction_le`, `rank_identity`, `rank_identity_block`, `rank_normal_form`, over the rational numbers; `rank_block_sum`, `rank_kronecker_product`, for square matrices; `rank_block_sum_rectangular`, `rank_kronecker_product_rectangular`, for matrices of any shape over any field; `mutual_restriction_with_identity`, `rank_eq_of_mutual_restriction`, the normal form over any field; `rank_only_evaluation`, the uniqueness; `rank_restriction_le_any_field`, that the rank does not increase under restriction, for matrices of any shape over any field; `rank_unit_and_zero_any_field`, the rank of the unit and of a zero matrix. Program Q01.)*

*Proof.* Invertible row and column operations are restrictions in both directions and bring a matrix to an identity block of size $r$ with zeros, which inclusions and projections remove. The identity block is a block sum of $r$ units, so $\varphi=r$. The rank adds on block sums, multiplies under the Kronecker product and does not increase under multiplication from the left and the right. ∎

## The logarithmic law

**ATG.12.T03 (Theorem, the logarithmic law; formal).** An additive non-decreasing function of the reals is $g(x)=g(1)x$; no continuity is assumed. A non-decreasing function on the positive reals with $g(xy)=g(x)+g(y)$ is $g(x)=w\log x$ with $w=g(e)\ge0$. *(Formal: `additive_monotone_linear`, `log_law`.)*

Hence $H=w\log\varphi$ is the additive monotone scale of an evaluation: $H(T\otimes U)=H(T)+H(U)$ and

$$
H\Big(\bigoplus_jT_j\Big)=w\log\sum_je^{H(T_j)/w}=\mathrm{soft}_w\big(H(T_j)\big).
$$

The second relation is the *law of block sums*. Up to $w$ the scale is the only one: let $g$ be non-decreasing on the values of $\varphi$ with $g(xy)=g(x)+g(y)$. These values contain every positive integer $d$, the value of a block sum of $d$ units, and with two values their product. On the integers $g(d)=w\log d$ by ATG.12.T05. For another value $x>0$ and each $n\ge1$ there is an integer $k\ge1$ with $k\le x^n<k+1$ if $x\ge1$, and with $1\le kx^n<2$ if $x<1$; by monotonicity $|g(x)-w\log x|\le\frac{w\log2}n$, hence $g(x)=w\log x$ (by hand).

**ATG.12.T04 (Theorem, the soft maximum; formal).** For $w>0$ and $m$ terms: (1) $\max_ja_j\le\mathrm{soft}_w(a_j)\le\max_ja_j+w\log m$; (2) $\lambda\,\mathrm{soft}_{w/\lambda}(a_j)=\mathrm{soft}_w(\lambda a_j)$ for $\lambda>0$ (and for $\lambda<0$ with the formula read at a negative width); (3) for weights $t_i\ge0$ of total one, $\sum_it_ia_i+w\,h(t)\le\mathrm{soft}_w(a_j)$, with equality at $t_i=e^{a_i/w}/\sum_je^{a_j/w}$. *(Formal: `soft_ge_max`, `soft_le_max_add`, `soft_scale`, `soft_variational`, `soft_variational_eq`.)*

By (1) the soft maximum tends to the maximum as the width tends to zero. This limit makes the law at width zero compatible with the others; it does not derive the valuations of chapter 2 from evaluations of positive width.

**ATG.12.T05 (Theorem, shared labels; formal).** Let $f(d)$ be the value of a shared label of $d$ values on a fixed support. If $f$ is non-decreasing and $f(de)=f(d)+f(e)$ for all positive integers, then $f(d)=w\log d$ with $w=f(2)/\log2\ge0$. *(Formal: `nat_log_law`.)*

*Proof.* For each $n$ let $k$ be the integer with $2^k\le d^n<2^{k+1}$. Then $kf(2)\le nf(d)\le(k+1)f(2)$ and $k\log2\le n\log d\le(k+1)\log2$, so $|f(d)-w\log d|\le f(2)/n$ for every $n$. ∎

The hypotheses hold for shared labels: $D_S(d)\otimes D_S(e)\cong D_S(de)$, and a label projects onto a smaller alphabet. *(Formal, for the coefficients on at least one site: `sharedLabel_eq`, `sharedLabel_product`, `sharedLabel_projection`; that the value of an evaluation has therefore the two properties of $f$, and the values displayed below, by hand.)* On its own support $I$ the label $D_I(d)$ is a block sum of $d$ units. If, in addition, trivial factors at further sites leave $H$ unchanged, then with $W(I)$ for the constant $w$ of the support,

$$
H(D_I(d))=W(I)\log d,\qquad H\Big(\bigotimes_\nu D_{I_\nu}(d_\nu)\Big)=\sum_\nu W(I_\nu)\log d_\nu .
$$

## The law of block sums without assuming it

**ATG.12.T06 (Theorem, the law of block sums from repetition and grouping; the argument is that of OpenAI (2026b), Section A8; formal in part).** Let $P$ add on independent products, be unchanged by local permutations, relabellings and padding by zeros, and not increase under block projections; let the value of an ordinary sum of $k$ terms exceed the largest value of a term by at most $C\log k$. Then for non-zero $T_i$

$$
P\Big(\bigoplus_{i=1}^mT_i\Big)=\max_{t_i\ge0,\ \sum t_i=1}\Big\{\sum_it_iP(T_i)+w\,h(t)\Big\}=\mathrm{soft}_w\big(P(T_i)\big),
$$

with the $w$ of ATG.12.T05; for $w=0$ the soft maximum is read as the maximum. *(Formal: `nat_log_law`, `soft_variational`, `soft_variational_eq`, for the constant and for the value of the maximum; the grouping is by hand, Appendix M.1. Program Q01.)*

*Proof.* Group $T^{\otimes n}$ by the numbers $\nu_i$ of occurrences of each block. The common labels of the blocks allow the words of one type to be reordered locally, so that each group is equivalent to $D_S(n!/\prod_i\nu_i!)\otimes\bigotimes_iT_i^{\otimes\nu_i}$. There are at most $(n+1)^m$ types, so that $\max_\nu P(B_\nu)\le nP(T)\le\max_\nu P(B_\nu)+o(n)$, the lower bound by projection. With $t_i=\nu_i/n$ the logarithm of the multinomial coefficient is $n\,h(t)+O(m\log(n+1))$, uniformly (Appendix M.1), and the frequencies become dense. The value of the maximum is ATG.12.T04 (3). ∎

So a weak control of the cost of grouping gives the exact law of addition; the additivity on independent products and the existence of an evaluation remain premises. Independent repetition is what turns a restriction on one copy into an asymptotic cost.

## The equations of chapter 12, with their domains and conditions

| Relation | Domain |
|---|---|
| $H(T\otimes U)=H(T)+H(U)$ | an evaluation, $H=w\log\varphi$ |
| $H(\bigoplus_jT_j)=\mathrm{soft}_w(H(T_j))$ | the same; or the hypotheses of ATG.12.T06 |
| $H(D_I(d))=W(I)\log d$ | shared labels on their support |
| $\varphi=\mathrm{rank}$ | two sites |

## Conditions and open points of chapter 12

**Conditional results.** None in this chapter; the existence of evaluations on many sites is cited in chapter 13.

**Representability alone.** The tensor space represents independent composition under C1. Commuting local operations alone do not give it.

**Missing steps.** The weights $W(I)$ and the compatibility of the evaluations across placements are not determined here.
