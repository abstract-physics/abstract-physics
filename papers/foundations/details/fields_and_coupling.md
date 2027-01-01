# Abstract fields and coupling

**Original forms used.** We use the following vocabulary: an action involving several objects is an *interaction*, and its number of inputs is its *arity*; a *collective structure* is an object formed of many objects and considered as a whole. An illustrative decomposition is $H=H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$.

**Proven results taken from other chapters.** This chapter uses the preservation of a relation and of its solution set (I.04.T01), composable evolution and its generator (I.06.T01, I.06.T04), and the theorem that a product of one-parameter groups which is again a one-parameter group forces commutation (I.03.T06).

**Choices introduced in this chapter.** (i) A relation is a subset; a conservation hypothesis is rendered as $Q\circ U_{b,a}=Q$. (ii) The additive realization of Appendix A.7 (Coexistence is not commutation) is for bosonic fields under the conditions of III.07.C03 (a bounded non-negative self-adjoint term in each sector); it is one realization, and the theory does not require it. (iii) The field strengths of Appendix A.7 (Sources and their conservation in one realization) are antisymmetric arrays built from commuting additive maps, the electromagnetic realization.

**Notation.** $X$ is an index set; $M_x$ the set of values at the index $x$. $G=(G_x)$ is a family, $J=(J_x)$ a source. $\tau$ is a bijection of the index, $g=(g_x)$ a family of maps of the values.

**Known results.** The passage from a closed semibounded form to its self-adjoint operator (I.07.C01) is the representation theorem for such forms (Friedrichs (1934); Kato (1966), chapter VI).

## Families, sources, interaction

**I.07.D01 (Definitions).**

- A *family* is a map $x\mapsto G_x$ on an index set $X$ with $G_x\in M_x$; the sets $M_x$ are its *domain*.
- A *source* is a second family $J_x$ that enters the relation. A transformation acts on the pair $(G,J)$.
- An *interaction* is an action with several inputs; its number of inputs is its arity. Whether its inputs sit at one index (a contact term) or at several (a non-local or collective term) is a separate distinction; so is the question whether a term with several inputs splits into terms with one input.

The index is not interpreted as a position until a realization supplies that interpretation (chapter 9), just as the parameter of chapter 6 is not interpreted as time.

## Transformations and their composition

A bijection $\tau$ of the index acts on a family by $(\tau G)_x=G_{\tau^{-1}x}$. A family of maps $g_x$ of the values acts by $(gG)_x=g_x(G_x)$.

**I.07.T01 (Theorem; formal).** Let the types of values be the same along each orbit of $\tau$, so that $(\tau G)_x=G_{\tau^{-1}x}$ is again a family, and let a pair act by $(\tau,g)G=g(\tau G)$.

1. $\tau(gG)=(\tau\cdot g)(\tau G)$ with $(\tau\cdot g)_x=g_{\tau^{-1}x}$.
2. Pairs therefore compose as $(\tau,g)(\tau',g')=(\tau\tau',\ g\,(\tau\cdot g'))$: a semidirect product.
3. When every coordinate takes at least one value, $\tau$ and $g$ commute on every family exactly when $g$ is constant along the orbits of $\tau$.

*Proof.* $(\tau(gG))_x=g_{\tau^{-1}x}(G_{\tau^{-1}x})=((\tau\cdot g)(\tau G))_x$. The two commute on all families exactly when $g_{\tau^{-1}x}=g_x$ for every $x$. ∎ *(Formal, for types of values that are the same along each orbit and may differ from one orbit to another: (1), `index_fibre_exchange_types`; (2), `index_fibre_semidirect_types`; (3), `index_fibre_commute_iff_types`. For one type of values at all indices: `index_fibre_exchange`, `index_fibre_commute`, `index_fibre_need_not_commute`, `index_fibre_semidirect`, `index_fibre_commute_iff`.)*

A transformation of the values that depends on the index is the abstract form of a gauge transformation. It is treated in selected branches in Paper III.

## Compatibility and conservation

**I.07.D02 (Definition).** A transformation is *compatible* with a relation when it preserves the relation in both directions; it then carries solutions to solutions (I.04.T01). A reading $Q$ is *conserved* by an evolution $U_{b,a}$ when $Q\circ U_{b,a}=Q$. For a continuous linear reading and a bounded linear generator $H$ this is $Q(Hv)=0$ for every $v$. *(Formal, the last sentence, on a complete normed space: `conserved_iff_generator`.)*

**I.07.X01 (Counterexample; formal).** Conservation is a hypothesis on the interaction and not a consequence of the form. For $Q(v)=v_1+v_2$, $H_1v=(v_2,0)$ and $H_2v=(0,-v_2)$: $Q((H_1+H_2)v)=0$, while $Q(H_1v)=v_2$ and $Q(H_2v)=-v_2$. A reading can be conserved by a non-zero sum of two interactions and by neither of the two. *(Formal: `conserved_by_sum_not_by_parts`.)*

## Coexistence is not commutation

Two interactions can occur in one relation, as in $H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$, without commuting.

**I.07.T02 (Theorem; formal).** If the three evolutions are one-parameter groups in one additive parameter and the evolution of a sum is the product of the two evolutions at all parameters, the two evolutions commute, and for bounded terms the two terms commute, by differentiating the commutation of the two groups at zero (for unbounded terms that step needs their domains and is not made here). *(Formal: `product_group_forces_commuting`, `factorization_forces_commuting`; I.03.T06.)*

So when the two evolutions do not commute (for bounded terms: when the terms do not commute), the evolution of the sum is not obtained by composing the separate evolutions, and the sum must be given a meaning of its own. The following theorem gives one realization in which this is done.

**I.07.C01 (Conditional theorem; formal in part).** *(Proof: Appendix M.9.)* Let $q$ be a closed, non-negative, densely defined form with form domain $V$, and $B$ a bounded non-negative self-adjoint operator. Then:

1. *The operator of a form.* There is a unique self-adjoint operator $H$ with $q(v,u)=\langle v,Hu\rangle$ for $v\in V$ and $u$ in its domain; it is obtained from the identity $q(v,Rf)+\langle v,Rf\rangle=\langle v,f\rangle$ with $R=jj^*$ for the inclusion $j$ of $V$.
2. *The operator of the sum.* The form $\tilde q=q+\langle\cdot,B\,\cdot\rangle$ is closed on the same domain, with an equivalent form norm, and its operator is $\tilde H=H+B$ on the domain of $H$.
3. No commutation relation between $H$ and $B$ is used.

*(Formal: `form_identity`, `operator_unique`, `operator_of_sum`, `H_selfadjoint`, `form_norms_equivalent`; for the bounded non-negative term, the equivalence of the two form norms, `form_norms_comparable`, the completeness of the new form space, `new_form_space_complete`, and $\tilde H=H+B$ on the domain of $H$, `ham_of_sum_nonneg`. That a closed form is given by a continuous map with dense range from a complete space is by hand. The spectral theorem and the unitary group are the cited I.06.K01.)*

The additive decomposition is illustrative. It is available here because one term is bounded; for two unbounded terms the sum is not defined by this argument.

## Sources and their conservation in one realization

**I.07.T03 (Theorem; formal).** Let the indices range over a finite set, let $D_i$ be commuting additive maps and $F$ an antisymmetric array, $F_{ji}=-F_{ij}$.

1. *The source is conserved identically.* With $J_j=\sum_iD_iF_{ij}$: $\sum_jD_jJ_j=0$, in an abelian group without 2-torsion.
2. *A potential gives the homogeneous relations identically.* For $F_{ij}=D_iP_j-D_jP_i$: $D_iF_{jk}+D_jF_{ki}+D_kF_{ij}=0$.

*Proof.* (1): $\sum_{i,j}D_jD_iF_{ij}$ is the finite contraction of a symmetric with an antisymmetric array. (2): the six terms cancel in pairs by commutation. ∎ *(Formal: `source_conserved`, `potential_closed`, in the module of field identities.)*

In this realization the conservation of the source is a consequence of the antisymmetry of the field strength and is not a separate hypothesis. This is the electromagnetic realization; at the level of the foundation conservation remains a hypothesis (I.07.X01).

## The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $(\tau G)_x=G_{\tau^{-1}x}$, $(gG)_x=g_x(G_x)$ | $\tau$ a bijection of the index; $g_x$ a map of $M_x$ |
| $(\tau,g)(\tau',g')=(\tau\tau',g(\tau\cdot g'))$ | all such pairs, the types of values being the same along each orbit |
| $Q\circ U_{b,a}=Q$ | a hypothesis on the interaction |
| $\tilde H=H+B$ | $q$ closed, non-negative, densely defined; $B$ bounded, non-negative, self-adjoint |
| $\sum_jD_jJ_j=0$ for $J_j=\sum_iD_iF_{ij}$ | $D_i$ commuting and additive; $F$ antisymmetric; no 2-torsion |

**Data and uniqueness.** For the evolution generated by $\tilde H$ the datum is a vector of the Hilbert space; existence and uniqueness are those of the unitary group of a self-adjoint operator (I.06.K01).

## Conditions and open points of chapter 7

**Conditional results.** The operator of a sum of a closed form and a bounded term is determined under the conditions of I.07.C01.

**Representability alone.** The additive decomposition $H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$ represents coexisting actions in one realization, for bosonic fields. It does not follow from the two principles, which fix no support, no law of composition and no generator.

**Missing steps.**
- No conservation law is derived at the level of the foundation; it is shown in the electromagnetic realization only.
- Sources and coupling are defined, not studied here. Their development is in Paper II, chapters 6 and 7.
