# Maps between representations

**Original forms used.** The notion of a realization and of equivalent realizations is that of I.01.D06.

**Proven results taken from other chapters.** This chapter uses maps of structures of actions (I.01.T03), the criterion of reduction (I.06.T05, I.16.T01), the criteria of full equivalence (I.21.T01), the exact inverse of the matrix reading (I.09.T02), and the actions that descend along the weighted mean (I.03.P01).

**Choices introduced in this chapter.** There are none beyond the two conditions. The criterion is a method for examining a proposed map; it is not an axiom of the theory.

**Notation.** $F:Z_1\to Z_2$ is a map between the states of two representations, $U_t$, $V_t$ are their evolutions, and $O_1$, $O_2$ are their readouts, with values in one set.

## The criterion

**I.18.T01 (Theorem; formal).** If $F\,U_t=V_t\,F$ for every $t$ and $O_1=O_2\,F$, then

$$O_1\,U_t=O_2\,V_t\,F\qquad\text{for every }t .$$

For a single step iterated $n$ times, $O_1(U^nx)=O_2(V^nFx)$ for every $n$.

*Proof.* $O_1(U_tx)=O_2(F\,U_tx)=O_2(V_t\,Fx)$; the first equality is the preservation of the readout, the second is the compatibility. ∎ *(Formal: `readings_agree_of_compatible`, `readings_agree_iterate`.)*

**I.18.X01 (Counterexample; the converse fails; formal).** There are maps $F$, evolutions $U$, $V$ and readouts $O_1$, $O_2$ on a set of four states such that the readouts agree, $O_1=O_2F$, and the readings agree after every number of steps, while $F\,U\neq V\,F$. The two evolutions differ in a component that is not read. For instance, let the states be pairs of bits, let $F$ and $U$ be the identity, let $V$ flip the second bit, and let both readouts read the first bit. *(Formal: `compatible_not_of_readings_agree`.)*

**I.18.X02 (Counterexample; equal readings do not make the map invertible; formal).** A map of two states onto one preserves a constant readout and is not injective. *(Formal: `equal_readings_not_injective`.)*

Agreement of readings is thus weaker than compatibility together with preservation of the readout, and a compatible map need not be invertible. Each of the three is a separate claim.

## Four kinds of map

<!-- caption: Kinds of map between two representations, with what holds for each and an example -->

| Kind | What holds | Example |
|---|---|---|
| invertible | $F$ is a bijection; its inverse is then again compatible; the two representations carry the same information for these readouts | the reading $(x,s)$ of a positive matrix and its inverse (I.09.T02; formal: `model_inverse`); the bijection $T$ between two readouts with the same fibres (I.21.T01; formal: `conjugacy_of_common_classes`) |
| one-way | $F$ is injective and not onto; there is no two-sided inverse | the map of a point of a finite set of at least two points to its weights: one-to-one, not onto the normalized weights (formal: `point_injective`, `mixture_not_point`) |
| quotient | $F$ is onto and identifies states, and $U_t$ respects the fibres of $F$, which is exactly when $V_t$ exists | the projected evolution of chapter 16 (formal: `reduced_evolution_iff`) |
| information-losing | $F$ identifies states that the evolution later separates; no compatible $V_t$ exists | the reading $x$ of $(x,s)$ under $(x,s)\mapsto(x+s,s)$ (I.16.X01); for a group of unitary evolutions in both directions of the parameter, a compression to a subspace that the group does not keep (by hand) |

**I.18.T02 (Theorem; a compression that keeps the evolution; formal).** *(Proof: Appendix M.9.)* Let $K$ be a closed subspace with orthogonal projection $P_K$ and let $U$ be unitary. The compression keeps norms on $K$ in both directions of time exactly when $P_K$ commutes with $U$. *(Formal: `compression_iff_commutes`.)*

When the projection does not commute with the evolution, some vector of the subspace leaves it in at least one direction of time: the lost part of a vector $v$ has the norm $\lVert(1-P_K)Uv\rVert$ (with $U^{-1}$ for the backward direction).

**I.18.T03 (Theorem; the mean as a map; formal).** *(Proof: this is I.03.P01.)* As a map from a family to a value, the weighted mean is compatible, for all families and all positive weights, with a law applied to every member exactly when the law is affine (I.03.P01). For every other law the mean is an information-losing map with respect to that law. *(Formal, for real values and a law on the line: `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`; with an arbitrary map of the means, `aggregate_map_eq_law`, `mean_descends_iff_affine`; for a law on a convex set of the line, `mean_commutes_on_convex_iff_affine`.)*

## How the criterion is used

To examine a proposed relation between two descriptions, four items are stated for the map: its domain; what it preserves; whether it is invertible; and what it loses, with an example. The maps between the branches of the theory are examined in this way in Paper IV. The criterion gives a conclusion only *from* a compatible map; it does not produce one, and by I.18.X01 agreement of readings found in an example does not show that a compatible map exists.

## The equations of chapter 18, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $F\,U_t=V_t\,F$ | every admissible $t$; every state of $Z_1$ |
| $O_1=O_2\,F$ | every state of $Z_1$ |
| $O_1\,U_t=O_2\,V_t\,F$ | follows from the two above |
| $P_KU=UP_K$ | exactly when the compression to $K$ keeps norms in both directions |

## Conditions and open points of chapter 18

**Conditional results.** No condition is used beyond the two stated.

**Representability alone.** Equal readings in examples, or even at every step, do not establish a compatible map (I.18.X01), and a compatible map need not be invertible (I.18.X02).

**Missing steps.** The maps between the branches of the theory are tabulated and examined in Paper IV, chapters 1 to 8; none is examined here.
