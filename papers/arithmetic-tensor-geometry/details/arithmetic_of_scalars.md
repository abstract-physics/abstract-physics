# The arithmetic of scalars

**Results used.** I.21.T04 (the logarithm of a ratio as a sum over the primes, behind ATG.02.T01); I.20.X01 and ATG.14.K03 (in ATG.02.X03); I.03.D01, I.03.P01 and I.21.C01 (in ATG.02.X02); chapters 1 and 12 for repetition.

**Choices introduced in this chapter.** (i) C3. (ii) The loss at a prime counts the depth in the powers of a prime ideal; the global reading is a determinant. (iii) The calibration of the loss of the rational prime $p$ to $\log p$. (iv) At the infinite places the Euclidean norm of the coefficients. The theory does not prescribe these for every observable.

**Notation.** $v_p(m)$ the exponent of $p$ in $m$; $|m|_p=p^{-v_p(m)}$; for a place $v$ above $p$: $r_v$ the depth, $e_v=r_v(p)$, $p^{f_v}$ the size of the residue field, $n_v=e_vf_v/d$ with $d=[K:\mathbb Q]$; for an infinite place $n_v=[K_v:\mathbb R]/d$, with the usual absolute value, so that a real embedding has the weight $1/d$ and a pair of conjugate complex embeddings $2/d$. $\lambda>0$ the arithmetic scale.

**Known results.** Rings of integers of number fields are Dedekind domains, with unique factorization of ideals, the theorem of the units and the finiteness of the class group (ATG.02.K01), see Neukirch (1999). The Smith normal form and Hadamard's inequality are standard, see Newman (1972) and Horn and Johnson (2013).

## The balance over the integers

**ATG.02.T01 (Theorem, the balance and its characterization; formal).** For a positive integer $m$ and a scale $\lambda$: $\sum_p\lambda v_p(m)\log p=\lambda\log m$. Conversely, if coefficients $c_p$ at the primes satisfy $\sum_pv_p(m)c_p=\lambda\log m$ for every positive integer $m$, then $c_p=\lambda\log p$. *(Formal: `scalar_balance`, `scalar_characterization`.)*

**ATG.02.X03 (Example, one zero and different slopes; formal).** For a positive integer $m$ the loss at the prime $p$ is $\lambda v_p(m)\log p$ (ATG.02.T01), of first degree in the scale. As the scale tends to zero the losses of each positive integer tend to zero, and the slopes $v_p(m)\log p$ differ: $12$ has the slopes $2\log2$ and $\log3$, and $18$ has $\log2$ and $2\log3$. The slopes at all primes determine the integer. The common zero is a zero of a reading in the sense of I.20.X01: the integers are distinguished by the derivative of the reading with respect to the scale. For integral tensors the slope is the first-order loss of the cited corollary (ATG.14.K03, stated in chapter 14). The integer $0$ is divisible by every prime to every order; the statements cited are for non-zero tensors, and no loss is assigned to it here. *(Formal: `losses_common_zero`, `slopes_determine`, `same_zero_different_slopes`.)*

**ATG.02.X01 (Counterexample, the normalization is a separate input; formal in part).** Replace the absolute value at two by its square. It is still multiplicative and non-archimedean; directions, rotations, the local rings and the multiplicative laws are unchanged. For $m=2$, $\lambda=1$ the sum is $2\log2$ against $\log2$. *(Formal: `changed_normalization`; `squared_absolute_value_at_two`, for the changed absolute value and its local ring; that directions, rotations and the multiplicative laws are unchanged, by hand.)*

## One test of finiteness

**ATG.02.T02 (Theorem, the finiteness test; formal).** For finitely many elements $a_1,\dots,a_s$ of a commutative ring, the ring $\mathbb Z[a_1,\dots,a_s]$ is finitely generated as a module over the integers exactly when every $a_i$ is a root of a monic polynomial with integer coefficients. *(Formal: `finitely_generated_iff_integral`.)*

The counts themselves come from repetition: distinguishable blocks count as $m+n$, independent choices as $mn$ (chapters 1 and 12); formal differences give the integers and fractions the rationals, provided $n\cdot1\ne0$ for all positive $n$. A1 does not say that every element satisfies a monic quadratic equation over the integers: arbitrary monic recurrences are needed.

**ATG.02.K01 (Known result, Dedekind theory).** Let $R$ be an integral domain of characteristic zero that is generated as a ring by finitely many elements integral over the integers (condition C3; ATG.02.T02). Then $K=\mathbb Q\otimes R$ is a number field, and its ring of integers $\mathcal O_K$ has unique factorization of ideals, discrete valuation rings at the non-zero prime ideals, units of the rank given by the theorem of Dirichlet and a finite class group.

At a maximal ideal $\mathfrak p$ the multiplication by $a$ on the residue field fails to be invertible exactly when $a\in\mathfrak p$; the depth $r_{\mathfrak p}(a)=\max\{j:a\in\mathfrak p^j\}$ extends to fractions and satisfies $r_v(xy)=r_v(x)+r_v(y)$, $r_v(x+y)\ge\min(r_v(x),r_v(y))$. An additive loss that depends only on the depth and vanishes on units is $c_vr_v$; calibrating the loss of $p$ to $\log p$ forces $c_v=\log p/e_v$ and $|x|_v=p^{-r_v(x)/e_v}$ (by hand). Neither a prime nor a valuation was assumed beforehand. Two tests of coefficients from different sources can be compared only after their fields are embedded in one algebraic closure; separate choices of conjugates need not agree.

## The product formula from two counts

**ATG.02.T03 (Theorem, the product formula, with ATG.02.K01; formal in part).** For $x\ne0$ in a number field, $\sum_vn_v\log|x|_v=0$, the sum over all places with the weights $n_v$. *(Formal: `number_field_product_formula`, the product formula of the library. Program Q02.)*

*Proof.* For integral $a\ne0$ the quotient $\mathcal O_K/a\mathcal O_K$ is counted twice. By the factorization of ideals and the Chinese remainder theorem each layer at $v$ has $p^{f_v}$ elements, so the size is $\prod_vp^{f_vr_v(a)}$. As the index of a lattice it is $|\det M_a|=\prod_\sigma|\sigma(a)|$, the product over the embeddings. Take logarithms, divide by $d$, and pass to quotients. Setting $a=p$ gives $\sum_{v\mid p}e_vf_v=d$. ∎

The weights above one prime add to one; the weights over all primes do not form one probability law. *Check:* in $\mathbb Z[i]$, $a=1+i$ has determinant two; $2=-i(1+i)^2$, so the place above two has $e=2$, $f=1$, absolute value $2^{-1/2}$, and the complex absolute value is $\sqrt2$.

## The boundary

**ATG.02.X02 (Example, where the construction stops; formal in part).** (1) Let $K=\mathbb Q(t)$, with the order of vanishing at $t=0$ as depth $v$. The shift and the left multiplications of chapter 1 are defined on the sequences in $K$. On a finite family of elements of $K$, the multiplication of one member by a fixed element, the others being unchanged, is a local action (I.03.D01); the weighted mean $\sum_iw_iG_i$ exists for positive rational weights of total one, which is the weighted aggregation of I.03.P01 with rational weights; and the substitutions $(F(r)f)(t)=f(rt)$, $r\in\mathbb Q^\times$, form a scale action that keeps the depth, with $F(r)t^k=r^kt^k$, so that on every space spanned by finitely many monomials $t^k$, $k\in\mathbb Z$, it has the integral weights $k$ as in I.21.C01 (on the whole of $K$ it has no decomposition into weights). For $\lambda>0$ the loss $\lambda v$ adds on products and is not zero, being $\lambda$ on $t$; yet every non-zero rational integer has depth zero and is a unit of the ring of the elements of non-negative depth: no rational prime need have a positive loss. (2) The additive group of $\mathbb Z[1/2]$ has rank one and is not finitely generated: a finite list has a common denominator $2^m$ and does not generate $2^{-(m+1)}$. The two principles do not force that the additive group of the ring of the scalars is finitely generated: with $X=1/2$ and $G(n)=X^n$ both hold in the realization of chapter 1, and the ring generated is $\mathbb Z[1/2]$. A reading with finitely many decimals does not show that a value is an algebraic integer: $1/2=0.5$ is not one, by (2) and ATG.02.T02. *(Formal: `dyadic_not_finitely_generated`, `dyadic_not_generated_by_finite`, `dyadic_rank_one`, for (2); `rational_functions_no_prime_of_positive_depth`, for (1), that every non-zero rational integer is a unit of depth zero; `rational_functions_four_structures`, for (1): the shift and the left multiplications on sequences; the depth, which adds on products and is on a sum at least the smaller depth; the least depth of finitely many coefficients, as in ATG.02.T04; and the loss $\lambda$ times the depth, which adds on products and vanishes on the non-zero rational integers. By hand: the local action on one member, the weighted mean with rational weights, the substitutions with their weights, and the last two sentences of (2). Program Q02.)*

**ATG.02.T04 (Theorem, the two aggregations of coefficients; formal).** At a finite place, for coefficients $a_i$ that are not all zero, the least size $|b|_v$ of a non-zero scalar $b$ with every $a_i/b$ in the local ring is $\max_i|a_i|_v$. At an infinite place, a norm on the coordinates that is homogeneous, has the value one on a basis vector and is unchanged by every unitary map is $\sqrt{\sum_i|a_i|^2}$. *(Formal: `denominator_size`, `least_denominator_size`, for the first sentence; `unitary_invariant_size`, for the second.)*

*Proof.* The $a_i/b$ are all integral exactly when $|b|_v\ge|a_i|_v$ for all $i$. A unitary map carries a vector onto a multiple of the first basis vector. ∎

Unitary invariance is a further condition on the representation; permutations and compatibility with products also allow the other norms $\ell^q$. Raising all absolute values, finite and infinite, to one power $0<s<1$ rescales the logarithms and the balance together and keeps the triangle inequalities: a reference unit is needed to fix the common scale.

## The scalar and the tensor

For a non-zero coefficient $a$ of a tensor $T$, $F_v(T)\ge|a|_v$ and the product formula give $\sum_vn_v\log F_v(T)\ge0$. This is the non-negativity of a height. It says nothing about approximants of lower cost; that is the content of the obstruction cited in chapter 14.

## Integer matrices

**ATG.02.T05 (Theorem, the comparison for integer matrices; the inequality is stated in OpenAI (2026c), the proof here is direct; formal in part).** Let $T$ be a non-zero integer matrix of rank $r$ at two sites of weight one (unit separation), with invariant factors $d_1,\dots,d_r$. With $H(T)=\log r$ and $P_{p,\lambda}(T)=\log\sum_j|d_j|_p^\lambda$:

$$
0\le H-P_{p,\lambda}\le-\frac\lambda r\sum_j\log|d_j|_p,\qquad\sum_p\big(H(T)-P_{p,\lambda}(T)\big)\le\frac\lambda r\log\prod_jd_j\le\lambda\log\|T\|_F .
$$

*(Formal: `mean_log_le_log_mean`, `local_loss_bound`, `matrix_comparison_diagonal`, for the two upper bounds in the invariant factors; `local_loss_nonneg`, for the lower bound. By hand: the reduction to the Smith normal form and Hadamard's inequality. Program Q02.)*

*Proof.* Unimodular maps and their inverses are integral at every prime, so the local values are those of the Smith normal form. The first inequality is that of the arithmetic and geometric means; summing over the primes uses ATG.02.T01. The product $\prod_jd_j$ is the greatest common divisor of the minors of order $r$, one of which is not zero and is at most $\|T\|_F^r$ by Hadamard's inequality. ∎

*Check:* $T=\mathrm{diag}(1,2)$, $\lambda=1$: only the prime two contributes, $\log(4/3)<\tfrac12\log5$; the entries have no common divisor, so the content alone misses this loss. Tensors on more sites have no such normal form.

## The equations of chapter 2, with their domains and conditions

| Relation | Domain |
|---|---|
| $\sum_p\lambda v_p(m)\log p=\lambda\log m$ | positive integers |
| $\mathbb Z[a_1,\dots,a_s]$ finitely generated $\iff$ all $a_i$ integral | commutative rings |
| $\sum_vn_v\log\lvert x\rvert_v=0$ | number fields |
| $\sum_p(H-P_{p,\lambda})\le\lambda\log\lVert T\rVert_F$ | integer matrices |

## Conditions and open points of chapter 2

**Conditional results.** None.

**Representability alone.** C3 is a condition of eligibility of the coefficients. Normalization, placement and norms are separate choices.

**Missing steps.** The scalar balance does not give the comparison for tensors on more than two sites (Appendix A.2 (The scalar and the tensor) and the remark after ATG.02.T05).
