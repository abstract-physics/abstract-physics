# The two-error estimate

**Results used.** ATG.12.T03, ATG.12.T04, ATG.13.K01.

**Choices introduced in this chapter.** C2. Logarithms are binary in this chapter. $\mathcal P$ is the pointwise supremum of the logarithmic values of the compatible planar spectral systems of ATG.13.K01.

**Notation.** $Y$ a product of shared labels on $S$; $Y=Z+G+L$ with the entries of $Z$ in $2^{-b}\mathbb Z$ and those of $G$ in $2^q\mathbb Z$, $b\ge0$ and $q\ge1$ integers; $D_Y$ the number of entries of $Y$; $\alpha=\log_2(1+3\|L\|_F/\|Y\|_F)$, $\beta=b/(b+q)$, $\alpha+\beta<1$; $h_2(p)=-\sum_ip_i\log_2p_i$; $\Delta(S)$ the half-perimeter; $d=\mathcal P(Y)-\mathcal P(Z)$; $K_A=\max(0,\mathcal P(A)-\mathcal P(Y))$. $p_L$, $p_G$ are fractions of occurrences of the two errors and $p_Z=1-p_L-p_G$ that of the main term.

**Known results.** ATG.15.K01.

**ATG.15.K01 (Known result, the inequality (D)).** OpenAI (2026a), Sections 7 and 8, with its Lemma 7.1 (boundary flux), Lemma 8.2 (testing an upper bound by wires) and Theorem 8.1: with $\theta=1-\alpha-\beta$,

$$
\theta d\le\alpha K_L+\beta K_G+\Delta(S)\,h_2(\theta,\alpha,\beta).
\tag{D}
$$

The proof in the source tiles a box with copies of the tensor joined by checks of parity, computes the flux of the ideal boundary, removes the terms with many occurrences of $L$ by signed permutations and those with many occurrences of $G$ by their divisibility, and compares the cost of what remains with the flux. The two estimates explain $\alpha$ and $\beta$. Directional averaging alone gives no control of a precision modulo a power of two. The steps are restated in Appendix C.3.

**ATG.15.T01 (Theorem, the monotonicity used in the reduction; formal).** For $p_L,p_G>0$ with $p_Z=1-p_L-p_G>0$, and by continuity for $p_L,p_G\ge0$, the function $h_2(p)/p_Z$ does not decrease in $p_L$ or in $p_G$:

$$
\frac{\partial}{\partial p_L}\frac{h_2(p)}{p_Z}=\frac{-(1-p_G)\log_2p_L-p_G\log_2p_G}{p_Z^2}\ge0 .
$$

Hence, if (D) fails strictly at $(\alpha,\beta)$, it fails by a uniform margin for all $p_L\le\ell$, $p_G\le u$ with $\ell>\alpha$, $u>\beta$ close enough: divide (D) by $p_Z$; since $K_L,K_G\ge0$, each term on the right does not decrease in the two fractions. *(Formal: `entropy_ratio_deriv`, `entropy_ratio_deriv_nonneg`, `entropy_ratio_monotone`, the last with the boundary included; `margin_for_D`, the uniform margin for (D), these in natural logarithms; `entropyBits_eq`, that the base two changes $h_2$ by a constant positive factor only; `margin_for_D_base_two`, the uniform margin for (D) with $h_2$ to the base two.)*

*Proof.* $\partial_{p_L}h_2=\log_2p_Z-\log_2p_L$; then $p_Z\,\partial_{p_L}h_2+h_2=-(p_Z+p_L)\log_2p_L-p_G\log_2p_G$. Both terms are non-negative. ∎

**ATG.15.C01 (Conditional theorem, the two-error estimate, on (D); formal in part).** If (D) holds and the two correction terms satisfy $K_L,K_G\le\mathrm{diam}(S)\log_2D_Y$, as they do in the source, then

$$
(1-\alpha-\beta)\big(\mathcal P(Y)-\mathcal P(Z)\big)\le(\alpha+\beta)\,\mathrm{diam}(S)\log_2D_Y+\Delta(S)\log_23 .
$$

*(Formal: `two_error_from_D`, `entropy_le_log_card`.)*

*Proof.* The bound of $K_L$ and $K_G$ is that of the source: moving all legs to one point of $S$ costs at most $\mathrm{diam}(S)\log_2D_Y$, and non-zero tensors at one point have the value zero. The entropy of three classes is at most $\log_23$. ∎

This is equation (1.1) of OpenAI (2026a).

**ATG.15.C02 (Conditional theorem, the consequence for powers; it is the corollary on the lower bound per copy of OpenAI (2026a), with the same proof; formal in part).** Let $Y$ be fixed and $Z_n$ approximate $Y^{\otimes n}$ with $\alpha_n\to0$ and $\beta_n\to0$. If the estimate of ATG.15.C01 holds for every $n$, then for every $\varepsilon>0$, $\mathcal P(Z_n)/n\ge\mathcal P(Y)-\varepsilon$ for all large $n$. If $Z_n$ is an ordinary sum of $m_n=2^{o(n)}$ restrictions of products of wires, one of them costs at least $n\mathcal P(Y)-o(n)$. *(Formal: `asymptotic_lower_bound`; `additive_on_powers`, the value of a power for a value that adds on products. That $\mathcal P$ and $\log_2D$ so add, and the last sentence, by hand.)*

*Proof.* $\log_2D_{Y^{\otimes n}}=n\log_2D_Y$ and $\mathcal P(Y^{\otimes n})=n\mathcal P(Y)$; divide by $n$. For the last part, the sum is a restriction of the block sum of its terms, whose value, for each compatible functional before the supremum is taken, is at most the largest cost plus $\Delta(S)\log_2m_n$ by the law of block sums of chapter 12 (after ATG.12.T03) and ATG.12.T04 (1). ∎

## The equations of chapter 15, with their domains and conditions

| Relation | Kind | Domain |
|---|---|---|
| (D) | cited | products of shared labels in the plane, $\alpha+\beta<1$ |
| the two-error estimate | conditional on (D) | the same |
| $\liminf_n\mathcal P(Z_n)/n\ge\mathcal P(Y)$ | conditional on the estimate | both error fractions tending to zero |

## Conditions and open points of chapter 15

**Conditional results.** ATG.15.C01 and ATG.15.C02, on ATG.15.K01.

**Representability alone.** The cost bounded here is that of the approximation class of the cited work: sums of restrictions of products of wires.

**Missing steps.** The proof of (D) is that of the source and is not verified here.
