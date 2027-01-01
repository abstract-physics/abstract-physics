# Simultaneous comparison for tensors

**Results used.** ATG.12.T04, ATG.12.T06, ATG.02.X03, ATG.02.T05 (in ATG.14.K03).

**Choices introduced in this chapter.** C3 with a totally imaginary number field $K$; at the finite places the largest absolute value of a coefficient and at the infinite places the Euclidean norm, both written $F_v(T)$; the weights $n_v$; the height at infinity $h_\infty(T)=\frac1{[K:\mathbb Q]}\sum_{\sigma}\log\|\sigma T\|_F$.

**Notation.** In the logarithmic estimates of chapters 14 and 15 the zero tensor has $H=\mathcal P=-\infty$ and $\log0=-\infty$, $e^{-\infty}=0$; zero summands may be omitted, and no difference of two infinite values is formed. $H$ is the geometric functional: the homogeneous minimal modular spectral functional of OpenAI (2026b), Lemma A.5. From the source it is used that $H$ adds on products, is non-negative on non-zero tensors, and that an ordinary sum of $M$ terms has $H$ at most the largest $H$ of a term plus $W(S)\log M$. $c_v(U)=H(U)+\log F_v(U)$. Logarithms are natural.

**Known results.** ATG.14.K01, ATG.14.K02 and ATG.14.K03 state the cited theorems. The lemma on subadditive sequences is that of Fekete (1923); the separation of convex sets is standard, see Rudin (1991).

## The obstruction

**ATG.14.K01 (Known result, the height estimate).** OpenAI (2026b), Lemma A.6, with its Definition A.2, Lemmas A.3 to A.5, A.7, A.8 and Corollary A.9. Let $T\ne0$ be a placed tensor over $K$ and $\Sigma$ a finite set of places that contains the infinite places and those above two and outside which $T$ is integral. If $\delta>0$ and $\sum_{v\in\Sigma}n_va_v<0$, then for all large $m$ there are no decompositions

$$
T^{\otimes m}=E_v+Z_v,\qquad H(Z_v)\le m(H(T)-\delta),\qquad\log F_v(E_v)\le ma_v\qquad(v\in\Sigma)
\tag{H}
$$

at all $v\in\Sigma$ together. The scope note of the formal library in the repository of the source says that its verified statements do not cover the adelic comparison of this work; it is not verified here.

The proof in the source makes the error small at all places by a unit (the theorem of the units and the finiteness of the class group, beyond the product formula), separates the two savings by a comparison of blocks on a square of the plane, and joins the local simulations by a lifting with random rounding and the Chinese remainder theorem. Geometry of spectra, number theory and properties of local maps are all used; the two principles and the product formula do not supply this mechanism. The steps are restated in Appendix C.1, as a guide and not as a result of this paper.

## Local envelopes

For a finite placement $S$ put $w=W(S)+1$ and

$$
r_v(T)=\inf_{T=\sum_iU_i}w\log\sum_ie^{c_v(U_i)/w},\qquad p_v(T)=\lim_{m\to\infty}\frac{r_v(T^{\otimes m})}m .
$$

**ATG.14.T01 (Theorem, the envelope, for the cited functional $H$ with the three properties named in the Notation; the construction and the argument are those of OpenAI (2026b), Section A7; formal in part).** $r_v$ is subadditive on products, $\log F_v(T)\le r_v(T)\le c_v(T)$, and the limit $p_v$ exists, with the same bounds and $p_v(T^{\otimes m})=mp_v(T)$. Moreover $T^{\otimes m}$ has decompositions into $e^{o(m)}$ terms each of cost at most $mp_v(T)+o(m)$. *(Formal: `envelope_limit`, the existence of the limit of a subadditive sequence; the rest by hand, Appendix M.2.)*

*Proof.* The product of two decompositions is a decomposition, and the soft maximum of the costs of the products is the sum of the two soft maxima, which gives subadditivity; the triangle inequality, $H\ge0$ on non-zero tensors and $w\ge1$ give the bounds; Fekete's lemma gives the limit. For the short decompositions raise a nearly optimal decomposition of one power to higher powers and group the words by type as in ATG.12.T06: in a type of $M$ terms of equal cost the addition raises $H$ by at most $W(S)\log M$ and the logarithm of the norm by at most $\log M$, and the number of types is polynomial. ∎

**ATG.14.C01 (Conditional theorem, the first global inequality, on ATG.14.K01; the argument is that of OpenAI (2026b), Section A8; formal in part).** For every non-zero $T$ over $K$: $\sum_vn_v\big(p_v(T)-H(T)\big)\ge0$.

*(Formal: `exists_margin`, the choice of the margin; the grouping, the contradiction with (H) and the passage to all places by hand.)*

*Proof.* Suppose the sum over an admissible finite $\Sigma$ is negative, and choose $\delta>0$ so small that it stays negative when $3\delta$ is added to each term. In a short decomposition at $v$ collect the terms with $H(U_i)<m(H(T)-2\delta)$ into $Z_v$ and the others into $E_v$. Since the logarithm of the number of terms is $o(m)$, $H(Z_v)\le m(H(T)-2\delta)+o(m)$ and $\log F_v(E_v)\le m(p_v(T)-H(T)+2\delta)+o(m)$. With $a_v=p_v(T)-H(T)+3\delta$ this contradicts (H). So the sum over every admissible finite $\Sigma$ is non-negative. At a place outside $\Sigma$ the tensor is integral, so that $p_v(T)\le c_v(T)\le H(T)$ and the term is non-positive: the sums over growing sets $\Sigma$ decrease to the sum over all places, which is therefore non-negative. ∎

## Additive evaluations and shared bits

**ATG.14.K02 (Known result, two lemmas on the envelope).** OpenAI (2026b), Lemma A.10: on every finite set of points $p_v$ is the pointwise maximum of a compact family $C_v$ of admissible local functionals, each additive on products. Lemma A.11: if $T\ne0$ contains $k$ shared bits as factors, then at scale one

$$
\sum_vn_v\big(p_v(T)-H(T)\big)\ge\tfrac12k\log2 .
\tag{B}
$$

The factor one half comes from the squared norms at infinity: random flips of a bit halve the expected squared norm at each check.

## The exact criterion for common laws

**ATG.14.T02 (Theorem, the criterion for common probability laws; the argument of sufficiency is that of the simultaneous selection of OpenAI (2026b), Section A8, after OpenAI (2026a), Corollary 8.4; formal in part).** Fix a finite set $\Sigma$ of places containing the infinite ones, finitely many non-zero tests $T_i$ on one common finite set of points, and targets $b_i$. Suppose that at each place $C_v$ is a non-empty compact space of evaluations $P$, that $P\mapsto P(T_i)$ is continuous on $C_v$ for each test, that the evaluations and $H$ add on independent products, and that $p_v$ is the maximum over $C_v$ (for the envelope of ATG.14.T01 this last property is ATG.14.K02). Probability laws $\mu_v$ on $C_v$, the same for all $i$, with $\sum_{\Sigma}n_v\mathbb E_{\mu_v}[P(T_i)-H(T_i)]\ge b_i$ for every $i$ exist exactly when, for all non-negative integers $m_i$,

$$
\sum_{v\in\Sigma}n_v\Big[p_v\Big(\bigotimes_iT_i^{\otimes m_i}\Big)-\sum_im_iH(T_i)\Big]\ge\sum_im_ib_i .
\tag{C}
$$

*(Formal: `common_laws_iff`, the criterion for the vectors of expected values: for compact convex sets of such vectors, one vector at each place meets all targets exactly when, in every non-negative direction, some choice meets the weighted target; `common_point_of_support`, the step of separation. The passage from laws to these vectors, and from integer multiplicities to real directions, is by hand. Program Q02.)*

*Proof.* Necessity: the evaluations add on products, and a maximum is at least an expectation. Sufficiency: the vectors of expected values minus targets that are attainable form a compact convex set $\mathcal K$ of finite dimension, since each local law gives a point of the convex hull of the vectors of its evaluations. Its support function in a direction $m$ of non-negative integers is the left side of (C) minus the right, because each place may take its maximum separately on the same mixed product and the maximum is $p_v$ by hypothesis. By homogeneity, density and continuity it is non-negative in every non-negative real direction. If $\mathcal K$ missed the non-negative orthant, a strict separation would give a non-negative direction with negative support function. ∎

*The route of the source to (A) of Appendix A.14 (The inequality of a number field).* The rest of this subsection applies the cited lemmas (ATG.14.K02) and ATG.12.T06 to the cited functionals; it describes how the source reaches (A) and is not a result of this paper. The sets $\Sigma$ are those that contain the infinite places and outside which every test is integral. With $b_i=k_i\log2/2$, (B) applied to the mixed products gives (C) on such a set, the places left out contributing non-positive terms. Passing to the union of the finitely many sets of places adds only non-positive terms, so that each constraint for the union implies the one for its own set. The finite intersection property in the compact product of the spaces of laws then gives one family of laws for all tests. No invariant probability is assumed beforehand: the laws are produced by the criterion. Feasibility on all mixed products is equivalent to the feasibility of all the targets under common laws; feasibility of each test alone is not enough. For one shared bit the norm is one at the finite places and $\sqrt2$ at infinity, so the upper bounds meet the lower bound $\log2/2$ exactly; every difference between the two sides has expectation zero, and the evaluations are forced on the support. ATG.12.T06 then gives the parameter of block sums $W(S)$ at the finite places and $W(S)+\lambda/2$ at infinity at scale $\lambda$.

## The inequality of a number field

**ATG.14.C02 (Conditional theorem, from the comparison to the bound of the finite losses, on (A), which ATG.14.K03 gives; formal).** Suppose a geometric value $H(T)$ and expected local values $\mathbb EP_v(T)$ satisfy

$$
P_v(T)\le H(T)+\log F_v(T)\ \text{ at every place},\qquad\sum_vn_v\big(\mathbb EP_v(T)-H(T)\big)\ge0 .
\tag{A}
$$

Then for a non-zero tensor of algebraic integers

$$
0\le\sum_{v\nmid\infty}n_v\big(H-\mathbb EP_v\big)\le\sum_{v\mid\infty}n_v\big(\mathbb EP_v-H\big)\le h_\infty(T).
$$

*(Formal: `local_bound_at_integral_place`; `expected_local_bound`, the expectation of the first part of (A); `finite_loss_bound`, for finitely many finite places; `finite_loss_bound_all_places`, for all finite places, with (A) as hypothesis.)*

*Proof.* At the finite places $F_v(T)\le1$, so $P_v\le H$. Separate the finite from the infinite terms of the second part of (A). The sum over all finite places is the supremum of its partial sums, which are sums of non-negative terms. ∎

Without the second part of (A) the separate upper bounds give no bound on the sum of the finite losses.

**ATG.14.K03 (Known result, all algebraic numbers and every scale).** OpenAI (2026b), Theorem A.1, gives for one number field, at every scale $\lambda>0$, the two inequalities (A) with $\lambda\log F_v(T)$ in the place of $\log F_v(T)$; (A) is the case of scale one. OpenAI (2026c), Theorem 1.3: there are one geometric tensor functional $H$ over $\overline{\mathbb Q}$ and, for each prime $p$, one probability law on pairs of a place above $p$ and a local functional at scale one, such that for every non-zero integral placed tensor and every $\lambda>0$

$$
P_\lambda(T)\le H(T),\qquad\sum_p\mathbb E_{\lambda,p}\big[H(T)-P_\lambda(T)\big]\le\lambda h_\infty(T),
$$

with $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$. A *sample* is one such pair of a place and a local functional. By Definition 1.2 of the same work a tensor functional adds on products, combines block sums on $S$ by $\mathrm{soft}_{W(S)}$, so that a shared label of $d$ values on $S$ has the value $W(S)\log d$, and has on a scalar minus the value of its valuation: the geometric functional uses the trivial valuation and a local one $-\lambda\log|\cdot|_v$, so that $H(cT)=H(T)$ and $P_{v,\lambda}(cT)=P_{v,\lambda}(T)+\lambda\log|c|_v$ for a non-zero scalar $c$ (the *rule of scalars*). Corollary 2.2 of the same work: for a fixed non-zero integral tensor and a fixed sample the loss $L(\lambda)=H-P_\lambda$ is concave and non-decreasing, and $L(\lambda)/\lambda$ is non-increasing; the initial slope $D_T=\lim_{\lambda\downarrow0}L(\lambda)/\lambda$ lies in $[0,+\infty]$, is finite almost surely at each prime, and $\sum_p\mathbb E_{1,p}\,D_T\le h_\infty(T)$ for the laws at scale one. As the scale tends to zero the loss of a sample with a finite slope vanishes, hence almost surely. Different tensors can differ in this slope, and positive integers are determined by it (ATG.02.X03); it does not distinguish all tensors: $\mathrm{diag}(1,4)$ and $\mathrm{diag}(2,2)$, with their two indices one unit apart, have the slope $\log2$ at the prime two and zero at the others, with losses $\log\frac85$ and $\log2$ at the scale one (by hand, from the formula of ATG.02.T05). The scope notes of the formal library in the repository of the sources say that its verified statements do not cover these results. Neither is verified here; the route of their proofs is restated in Appendix C.2.

**ATG.14.T03 (Theorem, block sums under the change of scale; formal).** $\lambda\,\mathrm{soft}_{w/\lambda}(a_j)=\mathrm{soft}_w(\lambda a_j)$ (ATG.12.T04 (2)): the rule $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ keeps the law of block sums. *(Formal: `soft_scale`, the identity; `block_sum_law_under_scale`, the rule, for a law of $P_1$ whose width is divided by $\lambda$ when the places are, $W(\mathbf x/\lambda)=W(\mathbf x)/\lambda$.)*

## The equations of chapter 14, with their domains and conditions

| Relation | Kind | Domain |
|---|---|---|
| (H) | cited | one totally imaginary number field, scale one |
| $\sum_vn_v(p_v(T)-H(T))\ge0$ | conditional on (H) | the same |
| (B) | cited | tensors with shared bits |
| (C) $\iff$ common laws | proved, with the envelope lemma cited | finitely many tests |
| the bound by $h_\infty$ | conditional on (A) | tensors of algebraic integers |
| the bound by $\lambda h_\infty$ for all $\lambda>0$ | cited | non-zero integral placed tensors over $\overline{\mathbb Q}$ |

## Conditions and open points of chapter 14

**Conditional results.** ATG.14.C01 on ATG.14.K01; ATG.14.C02 on (A).

**Representability alone.** The arithmetic laws at the primes are objects of the cited theory; they are not a directional mean and not a law of a physical ensemble.

**Missing steps.** The proofs of ATG.14.K01 to ATG.14.K03 are those of the sources. This paper does not verify them.
