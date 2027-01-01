# Arithmetic and continuity: maps between discrete and continuous data

**No universal equivalence is presumed or claimed.** Each correspondence below holds for one model, one family or one branch, under its own condition.

**Original forms used.** The chapter uses the model of binary records, the reading by relative rank and the criteria of full equivalence, and scale actions with their condition A.

**Proven results taken from other chapters.** This chapter uses readings and their equivalence (I.01.D04), the criterion for an evolution on a quotient (I.06.T05), and the ratio of a reading (I.03.T07).

**Choices introduced in this chapter.** (i) The binary model with its order and the reading by relative rank are choices. (ii) *Condition A* for scale actions requires finite dimension over a field of characteristic zero; entries that are finite Laurent polynomials in the ratio; and identity at ratio one and composition. It is a condition and not a consequence of the two principles. (iii) Arithmetic tensor geometry is used in two ways that are kept apart: as a source of ideas, and through theorems cited with their hypotheses. The cited theorems are taken from a preprint and are not verified here.

**Notation.** A *record* is an infinite binary string $\omega$; $r_n(\omega)$ is the relative rank of its first $n$ symbols and $R(\omega)$ its total reading. $F(r)$ is the response of a scale action to the ratio $r$. $D$ denotes a map from discrete to continuous data.

**Known results.** The decomposition of I.21.C01 is the weight decomposition of a representation of the multiplicative group. It is a known result and is used here to supply the discrete data of a scale action.

## Criteria of full equivalence

**I.21.D01 (Definition).** Two models with common names of actions and tests are *fully equivalent*, for these tests and all continuations, when there is a correspondence between their states that reaches every state on both sides, preserves every reading and is preserved by every action; for partial actions this includes that an action is defined on a state exactly when it is defined on the corresponding states. The *operational quotient* of a model is its set of states modulo indistinguishability: two states are indistinguishable when every test after every finite sequence of actions, the empty one included, agrees on them and, for partial actions, every such sequence is defined at both or at neither.

**I.21.T01 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. A full equivalence exists exactly when there is a bijection of the operational quotients that keeps every reading and intertwines every action.
2. *Common generating data.* For two readouts $P_d$, $P_c$ of one family onto their images, a bijection $T$ with $P_c=T\,P_d$ exists exactly when the two readouts have the same fibres. Such a $T$ is unique.
3. *Conjugacy.* If an evolution $U$ of the family induces evolutions of both readouts, then $T\,U_d=U_c\,T$ for the $T$ of (2).

*(Formal: `fullEquivalence_iff_quotient_bijection` for actions defined on every state; `partialFullEquivalence_iff_quotient_bijection` for partial actions, with the clause of I.21.D01 on definedness, from `partialIndist_iff`, `partial_correspondence_matches_records`, `partialIndist_act`; the two agree for actions defined on every state, `partialIndist_total_iff`, `partialFullEquivalence_total_iff`; `bijective_factor_iff_fibers`, `factor_unique`, `conjugacy_of_common_classes`.)*

Part (3) is the relation $D\,T_d=T_c\,D$ with $D=T$, $T_d=U_d$ and $T_c=U_c$: it holds whenever both actions are induced from one evolution of common data.

**I.21.X01 (Counterexample; the limits of finite checks; formal).** The strings that are eventually zero and all strings give the same records for every finite list of tests, each of which reads one coordinate, and differ in the complete records: finite checks match closures, not images. Two pairs of fair bits, $(B,B)$ and $(B,1-B)$, have the same law of each coordinate and different joint laws. *(Formal: `eventually_zero_strings_match_finite_checks`, `equal_marginals_not_joint`.)*

## One model in which the map is written

In the binary model a word $w$ of length $n$ has the rank $k(w)=\sum_jb_j2^{n-j}$ and the relative rank $r_n=k/2^n$.

**I.21.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. *The discrete action and the continuous one are intertwined.* Prepending a symbol $i$ to a word of length $n$ adds $i\,2^n$ to its rank. In relative ranks, prepending acts on readings as $R\mapsto(i+R)/2$.
2. *The total reading.* The relative ranks $r_n$ of an infinite string form a Cauchy sequence with limit $R=\sum_jb_j2^{-j}$, and $0\le R-r_n\le2^{-n}$.
3. *Continuity.* Two records that agree on their first $n$ symbols have readings within $2^{-n}$.

*(Formal: (1), `prefix_action_intertwines`, on relative ranks `prefix_action_relative_rank`, and on the readings of infinite records `prefix_action_on_reading`; (2), `partial_readings_tendsto`, with `partial_reading_eq_relative_rank`, and `reading_bound`; (3), `reading_close`. Statement (2) uses the completeness of the real numbers.)*

**I.21.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* The distance $d_*(\omega,\eta)=\lvert R(\omega)-R(\eta)\rvert$ is zero exactly when the strings are equal or form a pair $(w0111\ldots,\ w1000\ldots)$. On the quotient by this relation the reading is a bijection onto the unit interval and an isometry. *(Formal: the first sentence, `reading_eq_iff_equal_or_boundary`; the second, `reading_on_quotient_bijective_isometry`, with `reading_surjective_on_unit_interval`; at finite levels, `boundary_pair_adjacent`, `neighbours_iff_boundary`; also `boundary_pair_same_reading`, `reading_mem`.)*

In this model the map $D=R$ thus has a stated domain (records modulo boundary pairs), a stated invariant (the distance), and an inverse (the binary expansion). The map loses exactly the distinction between the two members of a boundary pair, and it is one-to-one once these members are identified.

## A scale action: integral weights against the continuous response

**I.21.C01 (Conditional theorem, under condition A; formal).** Let $F(r)=\sum_{k\in s}r^kP_k$ be a family of matrices over a field of characteristic zero, with $s$ a finite set of integers, and let $F(rt)=F(r)F(t)$ for all $r$, $t$ of an infinite set of non-zero ratios, with $F(1)=1$. Then:

1. the coefficients are complementary projections: $P_iP_j=\delta_{ij}P_i$ and $\sum_kP_k=1$;
2. the generator is $X=\sum_kk\,P_k$, and its eigenvalues are the integers $k$ with $P_k\ne0$, the *weights*;
3. *inversion.* Each projection is recovered from the generator as the Lagrange polynomial of $X$ at its weight.

*Proof.* $F(r)F(t)=\sum_{i,j}r^it^jP_iP_j$ and $F(rt)=\sum_k(rt)^kP_k$ agree for infinitely many $r$ and $t$, so the coefficients of $r^it^j$ agree: $P_iP_j=\delta_{ij}P_i$; $F(1)=1$ is $\sum_kP_k=1$. The generator is the formal derivative $r\,\frac{d}{dr}F$ of the Laurent polynomial $F$ at $r=1$. On the range of $P_k$ the polynomial $\prod_{j\ne k}(X-j)/(k-j)$ is one and on the range of every other $P_j$ it is zero. ∎ *(Formal: `projections_of_composition_on`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`, `sum_projections_of_unit`; the eigenvalues of the generator, `scaleGenerator_eigenvalues`; the generator as the derivative, for real matrices, `scaleGenerator_is_derivative`, and as the formal derivative over any field, `scaleGenerator_is_formal_derivative`, where the exponents are first shifted to natural numbers.)*

Here the discrete data are the weights with their projections, and the other datum is the response $F(r)$ for all ratios, which is continuous in the ratio when the ratios are positive real numbers. Each determines the other without any averaging. The correspondence respects composition; it relates the parameters of one action, and it involves no evolution of a system.

**I.21.X02 (Counterexample; the condition is not a consequence of composition; formal).** The response $r\mapsto r^{\sqrt2}$ satisfies the law of composition and has no integral weight. Integral weights follow from condition A as a whole (I.21.C01), in particular from the entries being finite Laurent polynomials, and not from composition alone. *(Formal: `sqrt_two_response`; against the form that condition A gives in one dimension by I.21.C01 (1), a finite sum $\sum_kc_kr^k$ with complementary idempotent coefficients, `sqrt_two_not_laurent`.)*

## A ratio: exponents against the logarithm

**I.21.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* For finitely supported families of integers $n=(n_p)$ on the primes, put $D(n)=\sum_pn_p\ln p$.

1. $D$ is additive: it carries the multiplication of positive rational ratios to the addition of logarithms.
2. $D$ is injective: $D(n)=0$ only for $n=0$.
3. Its image is dense in the line.
4. No single exponent extends continuously: the exponent of two is not a continuous function of the ratio, and likewise for every prime $p$, since the ratios $(p^n+1)/p^n$ tend to one while their exponent of $p$ is $-n$.

*(Formal: `coordinate_map_additive`, `coordinate_map_injective`, `log_group_dense`, `valuation_not_continuous`, `log_rationals_dense`; that the image is the set of the logarithms of the positive rationals, `coordinate_map_value`, `coordinate_map_onto_log_rationals`; every prime, and the discontinuity at one, `valuation_not_continuous_prime`, `valuation_discontinuous_at_one`.)*

On the branch of positive rational ratios the map $D$ has a domain (finitely supported integer families), an invariant (the group law), and an inverse on its image (factorization). The relation $D\,T_d=T_c\,D$ holds with $T_d$ the addition of exponents and $T_c$ the addition of logarithms. The topology of the exponents is lost: ratios arbitrarily close to one another have exponents that differ by whole numbers. The map extends to all positive ratios by completion in the distance $\lvert D(n)-D(m)\rvert$ of the logarithms, and on the completion the exponents are no longer defined.

## What is taken from arithmetic tensor geometry

**I.21.K01 (Known results; cited from a preprint, not verified).** OpenAI (2026), Theorem 1.3 and Corollary 2.2. For a non-zero tensor with algebraic-integer entries whose indices are placed at points of the plane, in the sense defined there, and its *loss* $L(\lambda)$ at a positive scale $\lambda$ (the difference between a geometric value of the tensor and its local value at a prime at that scale): the loss is non-negative, and the sum over the primes of its expected values is at most $\lambda$ times a constant of the tensor, called there its archimedean height (Theorem 1.3); the loss does not decrease with the scale, and $L(\lambda)/\lambda$ does not increase (Corollary 2.2). These statements are the hypotheses (H1) to (H3) below; only these statements are used.

**I.21.C02 (Conditional theorem, on the hypotheses of I.21.K01; formal).** Let a loss $L(\lambda)$, a family of measurable functions on a measure space indexed by the positive scales, satisfy: (H1) $L\ge0$ and non-decreasing in the scale; (H2) $L(\lambda)/\lambda$ non-increasing; (H3) $\int L(\lambda)\le\lambda h$ with a constant $h\ge0$, the integral of a non-negative function being taken with values in $[0,\infty]$, so that (H3) contains the integrability of $L(\lambda)$. Then for $0<a<b$,

$$0\le L(b)-L(a)\le\frac{b-a}{a}\,L(a)\ \text{ at every point},\qquad \int\lvert L(b)-L(a)\rvert\le(b-a)\,h .$$

The response is thus a Lipschitz map from the positive scales into the space of integrable functions, with constant $h$. Its restriction to a dense set of sample scales determines it, with an explicit error bound, and the restriction intertwines those dilations of the scale that keep the set of sample scales.

*Proof.* (H2) gives $L(b)\le(b/a)L(a)$, and (H1) the lower bound; integrate and use (H3). ∎

*(The hypotheses (H1) to (H3) are those of the cited theorem.)*

This is a correspondence between a response sampled on a dense set of scales and the response on all scales. The sample set is dense, not discrete. The result is therefore not a correspondence between a discrete and a continuous description of a system. *(Formal: the two bounds, `pointwise_scale_change`, `mean_scale_change`; that (H3) gives the integrability, `loss_integrable_of_mean_bound`; that the response is a map into the space of integrable functions, with the integral of the second bound as distance, and is Lipschitz with constant $h$, `loss_response_lipschitz_into_L1`; for maps of the scales into a metric space, `lipschitz_of_mean_bound`, `agree_on_dense_scales`, `extension_exists`, `extension_keeps_bound`; the restriction and the dilations, `sample_restriction_intertwines_dilation`; the positive rational scales as an example of a set of samples, `positive_rational_scales_dense`.)*

## The equations of chapter 21, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $P_c=T\,P_d$ with $T$ a bijection | exactly when the two readouts have the same fibres |
| $T\,U_d=U_c\,T$ | both evolutions induced from one evolution of common data; $P_c=T\,P_d$ |
| $R(\omega)=\sum_jb_j2^{-j}$; $0\le R-r_n\le2^{-n}$ | binary records; a bijection on the quotient by boundary pairs |
| $F(r)=\sum_kr^kP_k$ with $P_iP_j=\delta_{ij}P_i$ | condition A |
| $D(n)=\sum_pn_p\ln p$ | finitely supported integer families on the primes; injective, with dense image |
| $\int\lvert L(b)-L(a)\rvert\le(b-a)h$ | (H1) to (H3), from a cited theorem |

## Conditions and open points of chapter 21

**Conditional results.** Integral weights with their projections and the response of a scale action determine each other under condition A (I.21.C01). The response on dense sample scales determines the response on all scales under the hypotheses of a cited theorem (I.21.C02).

**Representability alone.** That a continuous description can be *written* over a discrete one, or the reverse, in one model does not make the two equivalent in general. Finite checks do not establish full equivalence (I.21.X01).

**Missing steps.**
- The external theorems of arithmetic tensor geometry are cited from a preprint and are not verified here.
- No correspondence between a discrete and a continuous description *of a system with its evolution* is shown. *(Open question I.21.Q01.)* The correspondences of Appendix A.21 (A scale action: integral weights against the continuous response) and Appendix A.21 (A ratio: exponents against the logarithm) concern the parameters of one action and the applied ratio.
