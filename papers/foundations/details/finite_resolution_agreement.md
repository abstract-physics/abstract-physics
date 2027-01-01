# Agreement at finite resolution

**Starting point.** The chapter uses three separate judgments and the rule of comparison of I.19.D01: mathematical equivalence requires a structure-preserving correspondence; observational equivalence compares outputs under common arrangements; empirical support requires in addition compatibility with independent data. The inequality of agreement is $\sup_{z\in D}d(O_1(z),O_2(Fz))\le\varepsilon$.

**Proven results taken from other chapters.** This chapter uses maps between representations and the criterion of chapter 18 (I.18.T01), and readings with units and calibration (I.08.D02, I.08.T02).

**Choices introduced in this chapter.** One uniform tolerance $\varepsilon$ is used in the propositions; the rule of comparison allows a tolerance for each reading and each point. The readings take values in one metric space.

**Notation.** $O_1$ on $Z_1$ and $O_2$ on $Z_2$ are readings with values in a metric space with distance $d$; $F:Z_1\to Z_2$ is a map; $D\subseteq Z_1$ is the domain of observation. In I.19.T02 (3) $Z_1$ carries a distance as well, in which the Lipschitz constants and $\delta$ are taken.

## The definition

**I.19.D01 (Definition).** *Comparable readings* are two readings with values in one metric space, together with a map $F$ between the two sets of states. They *agree to the tolerance $\varepsilon$ on $D$* when

$$\sup_{z\in D}d\big(O_1(z),\,O_2(Fz)\big)\le\varepsilon .$$

The rule of comparison in full requires: a domain $D$ specified beforehand; variables mapped to readings in common units with a stated calibration; calibration data kept apart from independent tests; and the inequality for each reading and each point. Finite samples test sampled points only; a claim over a whole domain needs an error bound.

For a finite non-empty domain the supremum is a maximum, and a least tolerance exists.

## Exact agreement is not mathematical equivalence

**I.19.T01 (Theorem; formal).**

1. *Exact agreement on $D$* is the case $\varepsilon=0$: $O_1=O_2\circ F$ on $D$, with no statement about points outside $D$.
2. A bijection that preserves the readings and intertwines the actions gives exact agreement on every domain, also after the actions.
3. The converse fails: exact agreement on a domain does not give such a bijection.

*Proof.* (2): if $e$ is a bijection with $O_1=O_2\circ e$ and $e\circ T_1=T_2\circ e$, then $O_1(T_1z)=O_2(e\,T_1z)=O_2(T_2\,ez)$. ∎ *(Formal: `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `exact_agreement_no_bijection`.)*

## How tolerances behave

**I.19.T02 (Theorem; formal).**

1. *Composition.* Tolerances add under composition of comparisons, provided the second comparison holds on the image $F(D)$.
2. *Change of the scale of values.* A change with Lipschitz constant $K$ changes the tolerance to $K\varepsilon$.
3. *From samples to a domain.* Let $Z_1$ be a metric space. If $O_1$ and $O_2\circ F$ are Lipschitz with constants $K_1$, $K_2$ on a set containing $D$ and the sampled points, and every point of $D$ lies within $\delta$ of a sampled point, then agreement to $\varepsilon$ on the samples gives agreement to $\varepsilon+(K_1+K_2)\,\delta$ on $D$.
4. *Observed values.* If observed values lie within $\eta$ of the readings, agreement to $\varepsilon$ gives observed differences at most $\varepsilon+2\eta$; and observed differences at most $\varepsilon'$ give agreement to $\varepsilon'+2\eta$.

*Proof.* Apply the triangle inequality once for (1), through the intermediate reading, and twice for (3) and for (4), with the Lipschitz bounds on the two outer segments. The Lipschitz condition is sufficient, not necessary: with moduli of continuity $\omega_1$, $\omega_2$ the same proof gives $\varepsilon+\omega_1(\delta)+\omega_2(\delta)$. ∎ *(Formal: `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `agree_observed`, `agree_of_observed`. Part (3) as worded, for a general $F$ and with the bounds on a set containing $D$ and the sampled points, is `agree_of_net_general`; the version with non-decreasing moduli of continuity is `agree_of_net_moduli`.)*

Part (3) is the error bound that the rule of comparison requires: without a bound of this kind a finite sample gives no information about the points between the samples.

## Three judgments

1. *Mathematical equivalence*: a structure-preserving correspondence. It implies exact agreement on every domain (I.19.T01).
2. *Agreement at finite resolution*: the inequality of I.19.D01 on a stated domain with a stated tolerance. It relates two models to each other.
3. *Empirical support*: compatibility of a model with independent data, with their own bounds. Two models can agree with one another and both disagree with experiment.

Part (4) of I.19.T02 relates the two models through observed values. It is not empirical support, which requires a comparison of each model with independent data that have their own bounds. No data are used in this paper and no empirical claim is made.

## The equations of chapter 19, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\sup_{z\in D}d\big(O_1(z),$ $O_2(Fz)\big)\le\varepsilon$ | a domain $D$ fixed beforehand; readings in one metric space; a stated calibration |
| tolerance of a composite $\le\varepsilon_1+\varepsilon_2$ | the second comparison holds on $F(D)$ |
| $\varepsilon+(K_1+K_2)\delta$ on $D$ | Lipschitz readings; a sample that is $\delta$-dense in $D$ |

## Conditions and open points of chapter 19

**Conditional results.** The passage from samples to a domain uses Lipschitz bounds (or a modulus of continuity) and a dense sample.

**Representability alone.** Agreement within a tolerance on a domain is a relation between two models. It carries no information outside the domain (formal: `agree_says_nothing_outside`).

**Missing steps.** Calibration in the full sense (units, bandwidth, resolution, calibration data apart from tests) and empirical support against independent data are defined and not carried out here, since no data are used.
