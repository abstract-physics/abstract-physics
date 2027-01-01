# Scale reduction: when an evolution survives the removal of scale

**Original forms used.** The chapter uses the following criterion: a reduced evolution $V_t$ with $P\,U_t=V_t\,P$ exists exactly when $PG_1=PG_2$ implies $P\,U_tG_1=P\,U_tG_2$ for all admissible $t$. Completeness depends on observations and dynamics, beyond the number of coordinates.

**Proven results taken from other chapters.** This chapter uses the same criterion for one map (I.06.T05) and for the descent of an action (I.03.T02), the scale action with its projections (I.21.C01), and the criterion for a response to factor through a reading (I.08.T01).

**Choices introduced in this chapter.** The class of admissible initial states and of admissible parameters $t$ is part of the statement: the criterion refers to *every admissible* $t$. On a smaller class of states the condition is weaker.

**Notation.** $P$ is the projection that removes scale, onto its image. $U_t$ is the full evolution, $V_t$ the reduced one. A state is written $(x,s)$ where a model is given.

## Necessity and sufficiency

**I.16.T01 (Theorem; formal).** Let $P$ be a map onto its image and $U$ a map of the full states.

1. A map $V$ of the readings with $V(PG)=P\,UG$ for every $G$ exists exactly when $PG_1=PG_2$ implies $P\,UG_1=P\,UG_2$.
2. For a family with $U_{t+s}=U_t\circ U_s$: a reduced family $V_t$ with $P\circ U_t=V_t\circ P$ exists exactly when the condition of (1) holds for every admissible $t$; and then $V_{t+s}=V_t\circ V_s$.

*Proof.* *Necessity.* If $V$ exists and $PG_1=PG_2$, then $P\,UG_1=V(PG_1)=V(PG_2)=P\,UG_2$. *Sufficiency.* Define $V$ on a reading as the reading of the evolved state of any state with that reading; the condition makes this independent of the state chosen. *Composition.* $V_{t+s}(PG)=P\,U_{t+s}G=P\,U_t(U_sG)=V_t(P\,U_sG)=V_tV_s(PG)$. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes`.)*

The condition says that $U$ respects the fibres of $P$. It is the same statement as I.06.T05; here $P$ is the removal of scale.

**I.16.T02 (Theorem; formal).** If two states have the same reading and their evolved states have different readings, then no map $V$ of the readings satisfies $P\,U=V\,P$ on both. *(Formal: `no_reduced_evolution_of_distinguishing_pair`.)*

This is the contrapositive of necessity, in the form in which it is used: one distinguishing pair refutes the reduction.

## A counterexample with lost scale information

**I.16.X01 (Counterexample; formal).** Let a state be a pair $(x,s)$, let $P(x,s)=x$, and let $U(x,s)=(x+s,\,s)$. The states $(0,0)$ and $(0,1)$ have the same reading $x=0$. After the evolution their readings are $0$ and $1$. So no evolution of $x$ alone exists. The lost information is $s$: when it is retained, $U$ is a well-defined evolution. *(Formal: `no_induced_evolution`.)*

**I.16.X02 (Counterexample with decay; formal).** Under $\dot x=-ax+bs$, $\dot s=-cs$, two states with the same initial $x$ have

$$x_1(t)-x_2(t)=b\,(s_1-s_2)\,\frac{e^{-ct}-e^{-at}}{a-c},$$

or $b(s_1-s_2)\,t\,e^{-at}$ at $a=c$. With $b\neq0$ and distinct initial scales, $x$ alone fails the criterion. Adding the reading $\dot x$ recovers the scale, $s=(\dot x+ax)/b$. *(Formal: `decaying_pair_solution` and `decaying_pair_separates`, for $a\ne c$; `decaying_pair_equal_rates`, for $a=c$; `scale_from_two_readings`; that the solution with given initial values is unique, `decaying_pair_unique`; the displayed difference of two solutions, `decaying_pair_difference` for $a\ne c$ and `decaying_pair_difference_equal_rates` for $a=c$.)*

In the second example the reduction fails for the reading $x$ and succeeds for the pair of readings $(x,\dot x)$. Whether a set of readings is complete therefore depends on the readings and on the dynamics together, and not on the number of coordinates.

**I.16.X03 (Counterexample at two scales; formal).** Two populations at two scales with the same initial mean and the same population variance evolve to different means: for $\dot x_1=-(a+b)x_1$, $\dot x_2=-(a-b)x_2$ with $a=2$, $b=1$ and $t=\ln2$, the initial pairs $(2,0)$ and $(0,2)$, both of mean $m_0=1$, give the means $1/8$ and $1/2$. The mean and the variance together are still not a complete reading. *(Formal: `two_scale_distinguishing_pair`, `two_scale_model_closed_form`.)*

## Reduction of a scale action under aggregation

**I.16.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $F(r)=\sum_kr^kP_k$ be a scale action with complementary projections and $A$ a linear aggregation. The kernel of $A$ is kept by $F(r)$ for every non-zero $r$ of an infinite field (infinitely many ratios suffice) exactly when it is kept by every projection $P_k$. In that case, and only then, an induced action on the aggregated readings exists (I.06.T05 applied to each $F(r)$). The formal statements are over an infinite field.

*(Formal, for matrices: `kernel_invariant_iff_projections`; an infinite set of ratios, `kernel_invariant_on_infinite_ratios`; the induced action, `induced_scale_action_iff_projections`; for linear maps in any dimension, `kernel_invariant_iff_projections_linear`, `induced_action_on_readings_iff`, and for an infinite set of ratios `laurent_module_coefficients_zero_on`.)*

**I.16.X04 (Counterexample; formal).** For the reciprocal block $\mathrm{diag}(r,r^{-1})$ and the aggregation that adds the two components, no function of the sum gives the sum of the transformed vector, unless $r$ is its own inverse. *(Formal: `no_quotient_action`.)*

I.16.T03 is I.16.T01 for a linear $P$ and a linear family: the fibres of a linear map are the translates of its kernel, so the fibres are respected exactly when the kernel is kept.

## A response through a reading

**I.16.T04 (Theorem; formal).** *(Proof: this is I.08.T01.)* A response with a non-empty set of values factors through the reading without scale exactly when states with the same reading give the same response (I.08.T01). *(Formal: `response_factors_iff`.)*

The question whether a measured response depends on the scale is thus the same question, posed for a response instead of an evolution.

## The equations of chapter 16, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $V_t(PG)=P\,U_tG$ | on the image of $P$; exists exactly when $PG_1=PG_2\Rightarrow P\,U_tG_1=P\,U_tG_2$ for every admissible $t$ |
| $V_{t+s}=V_tV_s$ | follows when $U_{t+s}=U_tU_s$ |
| kernel of $A$ kept by every $P_k$ | necessary and sufficient for an induced scale action on $A$-readings |

**Data and uniqueness.** When the reduced evolution exists it is unique on the image of $P$: it is determined by the full evolution. The datum of the reduced problem is a reading, and the criterion is exactly what makes a reading a sufficient datum.

## Conditions and open points of chapter 16

**Conditional results.** There are none beyond the hypotheses stated, namely that $P$ is onto its image and, for statement 2 of I.16.T01, that the family composes. I.16.T03 is stated for a linear aggregation and a scale action with complementary projections over an infinite field.

**Representability alone.** Any evolution can be *written* in terms of readings together with enough further data. The content of the criterion is whether the readings chosen suffice.

**Missing steps.**
- Recovery in both directions, that is, reconstructing the full state from the readings, is a separate question and is not claimed. Exact reconstruction requires that $P$ be injective on the admissible states; the two-way equivalence of chapter 11 gives recovery only up to differences that are unobservable (I.11.X01).
- Where the reduction fails, the statistical treatment of the lost variable is the subject of chapter 17 and of Paper IV, chapter 7.
