# Abstract dynamics: constraints, composable evolution, generators

**Original forms used.** The first-order relation $\nabla G=BG$ of chapter 2 is used as the form of a generated evolution, together with the bridge to the second-order relation (I.02.T02).

**Proven results taken from other chapters.** This chapter uses the composition of maps (I.01.T01) and the criterion of descent along a map (I.03.T02), which becomes here the criterion for an evolution on a quotient.

**Choices introduced in this chapter.** The parameters form an ordered set; in the statements on generators they are real numbers and the maps are linear. A family of maps with two indices is one representation of an evolution; a single map with an additive parameter, $U_{t+s}=U_t\circ U_s$ with $U_0$ the identity, is the special case in which the maps depend only on the difference.

**Notation.** $U_{b,a}$ takes the object at parameter $a$ to the object at parameter $b$. $C_a$ is the set of admissible objects at $a$. $V_a$ is a family of invertible maps (a *frame*).

## Composable evolution, ordered and two-way

**I.06.D01 (Definitions).**

- An *ordered* evolution is a family of maps $U_{b,a}$ for $a\le b$ with $U_{a,a}$ the identity and $U_{c,b}U_{b,a}=U_{c,a}$ for $a\le b\le c$.
- A *two-way* evolution has $U_{b,a}$ for all pairs, with $U_{a,a}$ the identity and the law of composition for all triples.
- *Constraints* are subsets $C_a$ of admissible objects, one for each parameter. An evolution *carries* a constraint when $U_{b,a}(C_a)\subseteq C_b$.

**I.06.T01 (Theorem; formal).**

1. A two-way evolution is invertible, $U_{a,b}U_{b,a}=\mathrm{id}$, and factors through any reference parameter, $U_{b,a}=U_{b,o}U_{o,a}$.
2. It is exactly of the form $U_{b,a}=V_bV_a^{-1}$ for a family of invertible maps $V_a$, determined up to one common factor on the right.
3. An ordered evolution need not be invertible.
4. If each step carries a constraint, so do composites. One composable evolution can carry some constraints and not others.
5. A family depending on two parameters need not be composable.

*Proof.* (1): $U_{a,b}U_{b,a}=U_{a,a}$ and $U_{b,o}U_{o,a}=U_{b,a}$. (2): with $V_a=U_{a,o}$, $U_{b,a}=V_bV_a^{-1}$; another choice of $o$ multiplies every $V_a$ by one map on the right, and if $V_bV_a^{-1}=V'_bV_a'^{-1}$ for all $a$, $b$, then $V_a'^{-1}V_a$ does not depend on $a$. Conversely $V_cV_b^{-1}V_bV_a^{-1}=V_cV_a^{-1}$. (3): the family equal to $(x,y)\mapsto(x,0)$ for $a<b$ and to the identity for $a=b$ satisfies the law and is not injective. ∎ *(Formal: `propagator_of_frames`, `propagator_of_frames_id`, `propagator_inverse`, `propagator_factor`, `ordered_evolution_composes`, `ordered_evolution_not_injective`, `constraint_transported`, `non_composable_example`, `propagator_is_ratio_of_frames`, `frames_unique_up_to_right_factor`. The equivalence of (2) with the freedom of the frames, `two_way_iff_ratio_of_frames`; the second sentence of (4), `evolution_carries_one_constraint_not_other`.)*

The ordered case is the form of an irreversible evolution. It is defined here and developed only in the realizations (Paper II, chapter 8; Paper III, chapter 9).

**The law on one history is not the law on all objects.** The relation $G_b=U_{b,a}G_a$ for one history gives the law of composition on that history only. The law for all objects is a condition on the family. On a single object the coefficients compose with a twist:

**I.06.T02 (Theorem, the cocycle on an object; formal).** *(Proof: $T_s(b(t)G)=\sigma_s(b(t))\,b(s)\,G$.)* Let $T_s$ be maps of a module with $T_{s+t}=T_s\circ T_t$ and $T_s(ax)=\sigma_s(a)\,T_s(x)$. If $T_sG=b(s)\,G$ for every $s$, then

$$b(s+t)\,G=\big(\sigma_s(b(t))\,b(s)\big)\,G .$$

*(Formal: `cocycle_on_object`.)*

**I.06.T03 (Theorem; formal).** A positive factor $\varphi(b,a)$ with two indices composes, $\varphi(c,a)=\varphi(c,b)\,\varphi(b,a)$, exactly when it is a ratio $g(b)/g(a)$ of values of one function.

*Proof.* Put $g(b)=\varphi(b,o)$ for a fixed $o$; the converse is direct. ∎ *(Formal: `cocycle_is_ratio`, `ratio_is_cocycle`.)*

This is the scalar case of I.06.T01 (2).

## Generators are a further condition

**I.06.T04 (Theorem; formal).**

1. Composability does not imply differentiability: $U_{b,a}x=(f(b)/f(a))\,x$ is composable for every function $f$ without zeros, differentiable or not.
2. For a two-way family of linear maps of a normed space that is differentiable, in the norm or only on each vector, the generator $X_b=(\partial_bU_{b,a})\,U_{b,a}^{-1}$ does not depend on the start $a$.

*Proof.* (2): $(\partial_bU_{b,a})U_{b,a}^{-1}=(\partial_bV_b)V_a^{-1}V_aV_b^{-1}=(\partial_bV_b)V_b^{-1}$. ∎ *(Formal: for (1), `composable_ratio` and `composable_not_differentiable`, with $f(b)=\lvert b\rvert+1$; for (2), `propagator_derivative`, the first equality, and `generator_independent_of_start`, the second as an identity of matrices with the derivatives as symbols; the two joined, `generator_of_frames_independent_of_start`, and for every two-way family, `generator_of_two_way_family_independent_of_start`, in a normed algebra with the derivative taken in the norm; for linear maps of a normed space, not assumed bounded, that are differentiable on each vector, `generator_on_vectors_independent_of_start`. Maps that are defined only on a part of the space are not two-way families in the sense of I.06.D01 and are not treated.)*

Where a generator exists the evolution satisfies the first-order relation $\partial_bG_b=X_bG_b$, and, where the product rule holds for $X_bG_b$ (for example for bounded maps $X_b$ that are differentiable in the operator norm), it satisfies by the bridge the second-order relation $\partial_b^2G_b=(\partial_bX_b+X_b^2)\,G_b$ (I.02.T02). *(Formal, the first-order relation for $G_b=U_{b,a}G_a$ with $G_a$ an element of the normed algebra, `evolution_first_order_relation`, and with $G_a$ a vector, `evolution_first_order_relation_on_vectors`; the application of the second-order relation to $G_b$ is by hand.)* The second principle then reads $\partial_bX_b+X_b^2=K_b$ for an independently given source $K_b$.

**I.06.K01 (Known result; cited).** For a self-adjoint operator $H$ on a Hilbert space and a constant $\hbar>0$, $U(t)=\exp(-itH/\hbar)$ is a strongly continuous one-parameter unitary group; the limit of $(U(t)\psi-\psi)/t$ at zero exists exactly for $\psi$ in the domain of $H$, and $U(t)$ maps that domain to itself. *(Teschl (2009), Theorems 3.7 and 5.1.)*

An existence theorem for an evolution from a given generator is thus a matter of the realization. None is given at the level of the foundation.

## Evolution on a quotient

**I.06.T05 (Theorem; formal).** Let $P$ be a readout and $\hat U$ a map of the full objects. A map $U$ on the readings with $U(PG)=P\hat UG$ exists exactly when $PG_1=PG_2$ implies $P\hat UG_1=P\hat UG_2$. For a family $\hat U_t$ with $\hat U_{t+s}=\hat U_t\hat U_s$ the criterion is applied for each $t$, and on the image of $P$ (in the formal statement, for $P$ onto) the reduced maps then compose in the same way.

*Proof.* Define $U$ on a reading by the reading of the evolved object; the hypothesis makes this independent of the object chosen. Then $U_{t+s}(PG)=P\hat U_{t+s}G=U_t(P\hat U_sG)=U_tU_s(PG)$. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes`.)*

In other words, if $G\sim H$ implies $TG\sim TH$, then $[G]\mapsto[TG]$ does not depend on the representative. The same result applies to the projection that removes scale (chapter 16) and to maps between representations (chapter 18).

## The parameter

**I.06.T06 (Theorem, for a real parameter; formal).** *(Proof: Appendix M.9.)* If $U$ composes additively, $U_{a+b}=U_a\circ U_b$, then so does the relabelled family $a\mapsto U_{ca}$ for every constant $c$. *(Formal: `relabelled_composition`.)*

Composition alone does not fix the unit of the parameter, and nothing above uses the assumption that the parameter is time. The parameter is read as time only in a realization that supplies a clock reading (chapter 9); it is read as scale in chapter 16, where the same law of composition holds for the maps between scales.

## The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $G_b=U_{b,a}G_a$ | $a\le b$ for an ordered evolution; all pairs for a two-way evolution |
| $U_{c,b}U_{b,a}=U_{c,a}$ | a condition on the family; it is not implied by its validity on one history |
| $U_{b,a}=V_bV_a^{-1}$ | exactly the two-way evolutions |
| $X_b=(\partial_bU_{b,a})U_{b,a}^{-1}$ | linear, two-way, differentiable; independent of $a$ |
| $U(PG)=P\hat UG$ | exactly when $\hat U$ respects the fibres of $P$ |

**Data and uniqueness.** For an evolution given as a composable family, the datum is the object at one parameter, and the evolved object is determined. For an evolution given by a generator, existence and uniqueness are those of the realization: for continuous coefficients in finite dimension they are those of a linear equation of first order; for a self-adjoint generator they follow from I.06.K01.

## Conditions and open points of chapter 6

**Conditional results.** The generator needs differentiability and linearity. The unitary group of a self-adjoint generator is the cited theorem I.06.K01.

**Representability alone.** Writing an evolution as $G_b=U_{b,a}G_a$ for one history is always possible and says nothing about composition.

**Missing steps.**
- No existence theorem for an evolution from a given generator is given at this level.
- Ordered evolutions are defined and not developed.
- The parameter is not interpreted here.
