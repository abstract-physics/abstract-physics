# Invariant aggregates and means

**Results used.** I.17.T04.

**Choices introduced in this chapter.** (i) A non-empty set $X$ and a family $\mathcal R$ of self-maps, called here designated actions; no inverse, angle or period is assumed. (ii) From ATG.11.T02 on, the bounded real functions on $X$ as the observations, and positive linear functionals as the means.

**Notation.** $\sim$ is the least equivalence relation with $x\sim Rx$ for $R\in\mathcal R$; $q$ the quotient map. $B=\mathrm{span}\{f-f\circ R\}$ is the space of differences.

**Known results.** The existence of invariant means by the Hahn–Banach theorem is classical, see von Neumann (1929) and Day (1957); the theorem of extension is in Rudin (1991).

## Aggregates without topology

**ATG.11.T01 (Theorem, invariant aggregates factor through the quotient; formal).** For a map $F$ of $X$ into any set: $F(Rx)=F(x)$ for all $R\in\mathcal R$ and all $x$ exactly when $F=\bar F\circ q$ for a unique map $\bar F$ on $X/{\sim}$. If $\sim$ has one class, every invariant map is constant. *(Formal: `invariant_iff_factors`, `invariant_constant_of_one_class`.)*

*Proof.* Equality of the values of $F$ passes along the generating pairs, hence along the equivalence they generate; so $\bar F([x])=F(x)$ is well defined. Conversely $q(Rx)=q(x)$. ∎

For maps without inverses the quotient is by the generated equivalence, not by what is reached forwards. The statement selects no numerical aggregate.

## The criterion for an invariant mean

**ATG.11.T02 (Theorem, the criterion; formal).** On the bounded real functions of $X$ a linear functional $M$ with $M(1)=1$, $M(f)\ge0$ for $f\ge0$ and $M(f\circ R)=M(f)$ for every $R\in\mathcal R$ exists exactly when no element $b$ of $B$ satisfies $\inf_Xb>0$. *(Formal: `invariant_mean_exists`, `invariant_mean_excludes`; the analytic core `functional_below_sublinear_vanishing`, `mean_of_no_positive_difference`, `no_mean_of_positive_difference`.)*

*Proof.* Necessity: $M$ vanishes on $B$, and $b\ge\varepsilon>0$ would give $M(b)\ge\varepsilon$. Sufficiency: $B=-B$, so the hypothesis gives $\sup b\ge0$ for every $b\in B$. The supremum is sublinear; the zero functional on $B$ lies below it, and by the Hahn–Banach theorem it extends to a linear $M$ with $M\le\sup$ everywhere. Then $M(1)\le1$ and $M(-1)\le-1$ give $M(1)=1$; for $f\ge0$, $M(-f)\le\sup(-f)\le0$; and $M$ vanishes on $B$, which is the invariance. ∎

**ATG.11.T03 (Theorem, one generator; formal).** For one self-map $R$, with or without an inverse, an invariant mean exists. *(Formal: `invariant_mean_one_generator`, `one_generator_no_positive_difference`.)*

*Proof.* The differences $g-g\circ R$ already form a subspace. If $g-g\circ R\ge\varepsilon>0$, then $g(x)-g(R^nx)\ge n\varepsilon$ for all $n$, which contradicts the boundedness of $g$. ∎

**ATG.11.X01 (Counterexample, two generators without a common mean; formal).** Two maps that send every point to two different points $a\ne b$ admit no functional on the real functions of $X$ with $M(c)=c$ on constants that is unchanged by both: it would give $M(f)=f(a)$ and $M(f)=f(b)$; the same holds for a normalized linear functional on the bounded functions, with the indicator of $a$. The mean of ATG.11.T03 need not be countably additive: for the translation of the integers all points have equal mass, and no countably additive probability on the integers gives all points the same mass. *(Formal: `no_mean_two_collapsing_maps`, `no_mean_two_collapsing_maps_bounded`, `no_translation_invariant_probability`, `no_invariant_probability_on_integers`.)*

## Averaging does not keep products

**ATG.11.T04 (Theorem, the limits of averaging; restates I.17.T04 in its last part; formal).** (1) On pairs of non-negative reals with the operations by components, the swap-invariant normalized mean $M(x,y)=(x+y)/2$ has $M(u^2)=1/2\ne1/4=M(u)^2$ for $u=(1,0)$; more strongly, an additive normalized invariant evaluation gives both complementary idempotents the value $1/2$, while a multiplicative one allows only $0$ and $1$: this model has no invariant character. (2) For the uniform mean over a circle, $M((1+\cos\theta)^2)=3/2\ne1=M(1+\cos\theta)^2$. (3) For finitely many values with positive weights of total one, the mean of the square equals the square of the mean exactly when the values are equal; an average of characters therefore keeps products exactly when, for each argument, the characters agree on the support. *(Formal: `swap_average_not_multiplicative`, `no_invariant_character`, `circle_average_not_multiplicative`, `average_multiplicative_iff_constant`; `average_of_characters_multiplicative_iff`, for the average of characters.)*

This is why a direct average over the designated actions does not produce the evaluations of chapter 12.

## The equations of chapter 11, with their domains and conditions

| Relation | Domain |
|---|---|
| $F=\bar F\circ q$ | any set, any family of self-maps |
| an invariant mean exists $\iff$ no $b\in B$ with $\inf b>0$ | bounded real functions |
| $M(\varphi^2)=M(\varphi)^2\iff\varphi$ constant on the support | weights of total one |

## Conditions and open points of chapter 11

**Conditional results.** None.

**Representability alone.** An invariant mean, where it exists, is one positive linear functional; it is not unique in general and need not preserve products.

**Missing steps.** Countable additivity is obtained, for example, on a compact space with continuous actions by the theorem of Riesz, for the restriction of the mean to the continuous functions; it is not derived here. The actions and a mean do not give the laws of chapter 12 for products.
