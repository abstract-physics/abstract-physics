# Composition, aggregation and the actions of parts and wholes

**Original forms used.** The chapter uses the action of chapter 1 (I.01.D01), with two remarks: an action may stand in the place of an object when roles and types permit, and a decomposition may be multivalued or undefined.

**Proven results taken from other chapters.** This chapter uses the condition for a composite of partial maps to be defined, and its associativity (I.01.T01); and the bridge of chapter 2 (I.02.T02), which is generalized here.

**Choices introduced in this chapter.** (i) In Appendix A.3 (Actions on wholes) a whole is represented as a weight on a set of elements. This is one representation, chosen here; it presupposes the set of elements, which the statistics path (chapter 17) does not require. (ii) The aggregation that carries a weight is an example. The theory imposes no aggregation.

**Notation.** A family is $(G_i)_{i\in I}$ with $I$ finite. $f_*w$ is the image of the weight $w$ under a map $f$ of the elements. $\kappa$ is a map from the objects of one level to those of another.

## Composition

**I.03.T01 (Theorem; formal).**

1. $T_2\circ T_1$ exists at $G$ exactly when $T_1$ is defined at $G$ and $T_2$ at $T_1G$, and composition is associative wherever defined (I.01.T01).
2. An action has a left inverse on its range exactly when it is injective on its domain.
3. Two coexisting actions need not commute.

*Proof.* (1) is I.01.T01. (2): a left inverse on the range sends $T G$ back to $G$, which is well defined exactly when $TG=TG'$ implies $G=G'$. (3) follows from the example of I.01.X01. ∎ *(Formal: `pcomp_assoc`, `actions_need_not_commute`, `pcomp_isSome_iff`, `left_inverse_iff_injective`; for a partial action, `partial_left_inverse_iff_injective`.)*

## Local, collective, self and cross-scale actions

**I.03.D01 (Definitions).**

- A *local* action changes one member of a family by a map of that member alone.
- A *collective* action changes every member.
- A *self-action* is $G\mapsto c(G,G)$, defined where the object is admissible as an action.
- A *cross-scale* action is given with a map $\kappa$ from the objects of one level to those of another. An action $T_1$ on the first level *descends* to an action $T_2$ on the second when $\kappa\circ T_1=T_2\circ\kappa$.

**I.03.T02 (Theorem; formal).**

1. Two local actions on different members commute. On the same member they need not. A change of one member that depends on another member need not commute with a change of that other member.
2. If $T_1$ descends to $T_2$ along $\kappa$, objects with the same image under $\kappa$ keep the same image after the action.

*Proof.* (1): the two changes act on different coordinates of the family. (2): $\kappa(T_1g)=T_2(\kappa g)$ depends on $g$ through $\kappa g$ only. ∎ *(Formal: `local_actions_commute`, `localAct_comm`, `cross_scale_descends`; the two failures of commutation, with the maps of Appendix M.9, `local_actions_same_member_fail`, `dependent_change_fails_to_commute`.)*

The condition of (2) is the first appearance of a criterion that returns in chapters 16 and 18: an action descends to a coarser description exactly when it respects the fibres of the map to that description. For a partial action this includes that the action is defined either on a whole fibre or nowhere on it.

## Actions on wholes

In the representation of a whole as a finitely supported real weight on a set of elements (signed weights allowed), an action on elements is a map $f$ of the set, and the action that it induces on wholes sends a weight to its image under that map.

**I.03.T03 (Theorem; formal).** $(g\circ f)_*=g_*\circ f_*$ and $\mathrm{id}_*=\mathrm{id}$. Every rule of composition of actions on elements, a second iterate $f\circ f$ and a succession of local actions among them, therefore holds for the induced actions on wholes. The total weight is kept.

*Proof.* The weight of an element after $g_*f_*$ is the sum of the weights of the elements that $g\circ f$ sends to it. ∎ *(Formal: `whole_action_comp`, `whole_action_id`, `whole_action_total`.)*

**I.03.X01 (Example; formal).** Not every action on weights is carried over from one map of the set: no map of two elements sends the whole "all on the first" to the whole "half on each". This is a fact about the representation. It gives no criterion for separating the two paths of chapter 17, because a mixing is itself a weighted combination of maps of elements, and with a second factor the same mixing is induced by a map of an enlarged set. *(Formal: `mixing_not_from_elements`, `mixing_from_elements_of_a_larger_set`, `induced_keeps_concentration`.)*

## Aggregation

**I.03.D02 (Definition).** An *aggregation* is an operation from finite families to objects. It is in general partial: it exists on a declared domain of families, and that domain is part of its definition. Its laws (associativity, commutativity, invertibility) are to be stated for each choice.

**I.03.X02 (Example; formal).** The mean of two values is not associative. The aggregation that carries a weight,

$$(w_1,x_1)\oplus(w_2,x_2)=\Big(w_1+w_2,\ \frac{w_1x_1+w_2x_2}{w_1+w_2}\Big),$$

exists when the total weight is not zero. For positive weights it is associative and commutative, and it gives the weighted mean of a family in every bracketing. It is not invertible: a decomposition of an aggregate is not unique. *(Formal: `mean_not_associative`; over every ordered field, in particular over the real numbers, `waggIn_assoc_comm`, associativity and commutativity, `bracketing_aggregate`, the weighted mean of a family of any size in every bracketing, and `waggIn_not_injective`; over the rational numbers also `wagg_assoc`, `wagg_comm`, `wagg_fold`, `wagg_not_injective`.)*

**I.03.P01 (Proposition; formal).** A change of values $\varphi$ that is applied to every member and keeps the weights commutes with the weighted aggregation for all positive weights and all families of values exactly when $\varphi$ is affine on the convex set of values. A family of equal values shows that the map of the aggregates can only be $\varphi$ itself. The weighted mean is thus a cross-scale map under which, among the collective actions that apply one change of values to every member, exactly the affine ones descend. *(Formal, for a law on a convex set of values in a real vector space: `mean_commutes_on_convex_set_iff_affine`; that the map of the aggregates can only be $\varphi$, `aggregate_map_eq_law_on_set`; that one exists exactly for an affine $\varphi$, `mean_descends_on_convex_set_iff_affine`. For real values: `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`, `aggregate_map_eq_law`, `mean_descends_iff_affine`; on a convex set of the line, `mean_commutes_on_convex_iff_affine`, `mean_descends_on_convex_iff_affine`.)*

*Proof.* If $\varphi$ commutes for all positive weights, then $\varphi(\lambda x+(1-\lambda)y)=\lambda\varphi(x)+(1-\lambda)\varphi(y)$ for every $\lambda$ between $0$ and $1$, which is affinity. The converse is direct. ∎ 

This is the precise sense in which acting before aggregation and acting after it differ: for a collective action that is not affine, the aggregate of the changed members is not in general the change of the aggregate.

## The second-order form from composition alone

The bridge of chapter 2 used a product rule. Part of that bridge needs composition only.

**I.03.T04 (Theorem; formal).** Let $T$, $b$, $b'$ be maps of the objects that satisfy the rule of exchange $T\circ b=b'\circ T$. If $TG=bG$ then $T(TG)=b'(bG)$. If $T$ commutes with $b$ the second-order coefficient is exactly $b$ applied twice.

*Proof.* $T(TG)=T(bG)=b'(TG)=b'(bG)$. ∎ *(Formal: `second_order_from_composition`, `second_order_commuting`.)*

**I.03.T05 (Theorem; formal).** Let $D$ be additive on a ring with the twisted product rule $D(xy)=D(x)\,y+\sigma(x)\,D(y)$. If $DG=BG$ then

$$D^2G=\big(DB+\sigma(B)\,B\big)\,G .$$

With $\sigma$ the identity this is the bridge I.02.T02. With $D$ the difference of a sequence and $\sigma$ the shift it is the discrete identity: for the one-step generation $G_{n+1}=(1+B_n)G_n$ the quadratic term is $B_{n+1}B_n$.

*Proof.* $D^2G=D(BG)=D(B)G+\sigma(B)D(G)=D(B)G+\sigma(B)BG$. ∎ *(Formal: `twisted_generator_identity`, `discrete_generator_identity`, `discrete_minus_differentiable`; `difference_shift_twisted`, that the difference with the shift satisfies the twisted rule, and `discrete_identity_from_twisted`, the discrete identity derived from the twisted one.)*

One identity therefore covers the differentiable and the discrete product rule. The discrete case is limited to this one bridge; it is not a rule for discrete realizations in general.

## Coexisting actions

**I.03.T06 (Theorem; formal).** Let $U$, $V$ be one-parameter groups in a group. If their product $t\mapsto U(t)V(t)$ is again a one-parameter group, then $U(t)$ and $V(s)$ commute for all $s$, $t$.

*Proof.* $U(s+t)V(s+t)$ equals $U(s)V(s)U(t)V(t)$ by hypothesis and $U(s)U(t)V(s)V(t)$ by the two group laws; cancel $U(s)$ on the left and $V(t)$ on the right. ∎ *(Formal: `product_group_forces_commuting`.)*

Read in the other direction: where two actions do not commute, the product of their evolutions is not a one-parameter group, and an evolution generated by their sum, which has to be constructed separately (I.07.C01), is not that product. A realization in which a local and a collective action coexist without commuting is given in Paper III (bosonic fields, III.07.C03).

## The ratio of a reading under a family of actions

**I.03.T07 (Theorem; formal).** Let a monoid of actions act on a non-empty set of states and let $h$ be a positive reading. If $h(gy)=r(g)\,h(y)$ with $r(g)$ the same for all states, then $r(gk)=r(g)\,r(k)$ and $r(1)=1$. If the ratio depends on the state, $r(g,y)=h(gy)/h(y)$ satisfies $r(gk,y)=r(g,ky)\,r(k,y)$ and need not define a global factor (I.03.X03).

*Proof.* $h(gky)=r(g)\,h(ky)=r(g)\,r(k)\,h(y)$, with $r(g,ky)\,r(k,y)$ in place of $r(g)\,r(k)$ in the second case, and $h(y)>0$. ∎ *(Formal: `reading_ratio_multiplicative`, `reading_ratio_cocycle`; `no_global_factor` for the example.)*

**I.03.X03 (Example; formal).** For $h(y)=y^2+1$ under multiplication the ratio for $g=2$ is $5/2$ at $y=1$ and $37/10$ at $y=3$, so there is no global factor. *(Formal: `ratio_depends_on_state`, the two values; `no_global_factor`, that no constant factor exists.)*

## The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $T_2\circ T_1$ at $G$ | $T_1$ defined at $G$, $T_2$ defined at $T_1G$ |
| descent: $\kappa\circ T_1=T_2\circ\kappa$ | a map $\kappa$ between two levels |
| $(g\circ f)_*=g_*\circ f_*$ | wholes as finitely supported weights on a set |
| $(w_1,x_1)\oplus(w_2,x_2)$ | total weight not zero; associative and commutative for positive weights |
| $D^2G=(DB+\sigma(B)B)G$ | a ring with an additive $D$ obeying the twisted product rule; $DG=BG$ |
| $r(gk)=r(g)r(k)$ | a monoid acting on states; a positive reading whose ratio does not depend on the state |

## Conditions and open points of chapter 3

**Conditional results.** I.03.T03 and I.03.X01 hold in the representation of wholes as weights on a set. I.03.P01 holds for the weighted aggregation with positive weights. I.03.T05 in its discrete reading applies to the bridge by one-step generation.

**Representability alone.** The weighted aggregation is an example of an aggregation with a declared domain. No aggregation is imposed by the theory, and no theorem is stated about aggregations in general.

**Missing steps.**
- Wholes that are not weights on a set of elements are not treated.
- Results on cross-scale actions in particular realizations are in chapters 9 to 12 and 16; self-actions are defined and not developed.
- The realization of non-commuting coexisting actions is developed in Paper III, not here.
