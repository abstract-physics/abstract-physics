# Appendix L: formal verification

This appendix states what the formal proofs in Lean 4 cover, what they do not cover, on what they rest, and how they are reproduced. The proof assistant is Lean 4 (de Moura and Ullrich (2021)), with the library Mathlib (The mathlib Community (2020)).

## L.1 Scope

**Covered.** The table of statements gives for each of the 197 statements of this paper its state of formal verification. The map of formal statements gives, for each claim that has one, the module and the full name of every declaration.

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of formal statements named in the claim | 147 |
| L2 | selected lemmas or cases are formal; the gap to the claim is stated in the table of statements (Supplemental Material) | 8 |
| L0 | not formalized | 0 |
| NA | outside formal proof: an original form, a definition, an input, a cited result, an open question | 42 |

**The meaning of an L3 entry.** An entry L3 means that the cited declarations cover the whole statement. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less the entry is L2 and the gap is named. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built with the network unavailable.

**Excluded.** Physical interpretations: that a parameter is time, a label a position, a central weight a scale; that a weight is a probability. Observational claims: there are none in this paper. The cited theorems (spectral theorem, unitary group, periods of closed forms, isotypic decomposition, the facts on compact operators and operators with a trace in I.13.P01, the functional equation behind the power laws in I.08.T02, and the statements on arithmetic tensor geometry of I.21.K01) are used and not proved. Derivations in the running text that carry no identifier are by hand unless a declaration is cited at their place.

## L.2 Representation

The table shows how the notation of the paper corresponds to Lean, and the restrictions that the formal statements carry.

| In the paper | In Lean | Restriction |
|---|---|---|
| a partial action $c:S\times M\rightharpoonup N$ | a structure whose operation has values in the type `Part` of partial values; an instance is a predicate on a triple | binary, single-valued |
| composition of partial maps | composition in the option monad (`pcomp`, `tcomp`) | — |
| an algebra with a map $D$ obeying the product rule | a ring with an additive map and the rule as a hypothesis | the rule is a hypothesis of each statement, not a typeclass |
| a state | a structure: a linear functional with positivity and normalization on an algebra with involution | no norm is assumed |
| density matrices, effects, projections | complex matrices over a finite index type, with positive semidefiniteness from Mathlib | finite dimension |
| relations, solution sets | predicates and sets | — |
| a response and its action on histories | functions of a real variable with values in an inner product space, of class $C^1$ with compact support | a linear response; a symmetric bounded generator |
| the reading of scale and its inverse | real symmetric and complex self-adjoint matrices of size $n$ | every $n\ge1$; positivity is formal by the least eigenvalue; for $n=2$ the domain is formal for both; for $n=3$ that it is not a ball is formal for both |
| Theorems T, X, S | a normed space of finite dimension with a set; a bilinear map on functions from a finite type to the reals; complex matrices | Theorem X is for all natural $d$, with rotations as real matrices with $R^{\mathsf T}R=1$, $\det R=1$ |
| transformations between descriptions | real two-by-two matrices written by their entries | one direction; three dimensions where stated |
| the contracted identity | arrays indexed by a finite type, with the symmetries and the cyclic identity as hypotheses | the existence of the coordinates in which the hypotheses hold is not formalized |
| a scale action | a finite set of integers and a family of matrices over a field | characteristic zero where the inversion is used |

**Statements whose hypotheses carry part of the work.** In the following statements the analytic step is a hypothesis, and the formal statement is the algebra that follows from it:

- `generator_independent_of_start`: an identity of matrices with the derivatives as symbols; the derivative of the propagator is `propagator_derivative`;
- `variance_from_mean_energy`: the derivatives of the two sums are hypotheses, supplied by `partition_deriv` and `moment_deriv`;
- `contracted_bianchi`: the cyclic identity of the derivative of the curvature is a hypothesis; `second_bianchi_normal` proves it for the expression of $\nabla_eR_{abcd}$ in third derivatives, and that the covariant derivative has this expression, and commutes with contraction, is by hand;
- `conservation_iff_constant`: the contracted identity, the null source law, and the rule $\nabla^a(h\,g_{ab})=\nabla_bh$ are hypotheses;
- `normalized_velocity_orthogonal`: the compatibility of the derivative along $u$ with the metric is a hypothesis;
- `joint_projection_*`: the commutation of the two families of projections is a hypothesis, supplied by `projections_commute_iff_operators_commute`;
- `atomic_weights_le`: for an operator defined on the whole space;
- `dust_motion`: the divergence of $\mu u\otimes u$ is the hypothesis;
- `closure_gives_K`: the equality of the diagonal entries of a product is the hypothesis;
- `conservation_iff_matching`, `matching_cross_multiplied`: the difference of the two ratios, or the two readings after the map, are taken as the given expressions;
- `multiplier_projection`: the map $D$ is arbitrary and not tied to the residual;
- `right_inverse_of_lift`: the scalar identity at the slice.

None of these has a hypothesis that is the conclusion in another form.

## L.3 Theorem map

The map of formal statements in the Supplemental Material has one line for each pair of a claim and a declaration. Where two declarations are both meant (a statement for total actions and the same for partial ones), both are listed. Fourteen declarations are cited in the running text for remarks that carry no identifier and are therefore not in the map: `evolution_first_order_relation`, `evolution_first_order_relation_on_vectors` (chapter 6); `free_mode_partition`, `partition_diverges_of_nonpos`, `infinite_modes_multipliable` (chapter 13); `exchange_sector`, `ccr_same`, `car_two_modes` (chapter 14); `shear_branch_members`, `circular_branch_members` (chapter 12); `dephase_statState_commute_with_evolution`, `dephase_ne_statState_example` (chapter 17); `point_injective`, `mixture_not_point` (chapter 18).

## L.4 Assumptions and trust

- **Axioms.** The axioms of each declaration are checked by a program through a generated file in which `#print axioms` is run for it, with the result recorded. For the declarations cited in the papers of this work, the test is part of the repository of this work and runs without further input: `checks/check_lean_axioms.py` (2763 declarations in 247 modules, no failure; where a cited name is borne by more than one declaration, each of them is tested, so the number is above that of the cited names; the result is in `papers/common/lean_axioms.tsv`). That every statement has a formal state, that every cited declaration is in the sources and is reached by the build, and that no source holds a placeholder is checked by `checks/check_formal_coverage.py`, which also writes the list of the statements that are not formal as worded (`papers/common/formal_coverage.md`). The only axioms that occur are the three of Lean's standard library with Mathlib: `propext`, `Classical.choice`, `Quot.sound`. No statement depends on `sorryAx`.
- **Unfinished proofs.** The sources contain no `sorry` and no `admit`; this is checked by a program.
- **Added axioms.** None.
- **Inputs that are not proved.** They are the inputs of Appendix A.22 (The register of choices and inputs), and the cited theorems. None of them is an axiom in Lean: a statement that rests on one has it as a hypothesis.
- **Does a hypothesis encode the conclusion?** The statements listed under L.2 were examined for this; in each of them the hypothesis is an independent fact.

## L.5 Reproduction

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `v4.37.0-rc1` (revision 31ce06eaad) |
| build | `lake build`, with the network unavailable, on the pinned packages |
| axioms | `checks/check_lean_axioms.py`, which prints the axioms of every declaration cited |

The formal sources are part of the repository of this work (see Data and code availability); `lake build` in its folder `lean/`, with the pinned packages present, builds them all.

## L.6 Results and limits

- **Counts.** L3: 147; L2: 8; L0: 0; NA: 42; of 197 statements. Lemmas and tests are not counted as claims. A claim shared with a later paper is counted here once. Eight claims of this paper restate another claim of the paper in the setting of a later chapter and are marked so in the table; they are counted, but each should be read as one result together with the claim that it restates. The two declarations on which I.11.T02 rests are also cited for I.10.T01, which has one more, for the dual vector.
- **Not formal (L0):** none. Every statement with something to prove has a formal part; what remains by hand is named in the row of each statement marked L2.
- **Written proof complete, formalization partial (L2):** listed in the table with the part that is proved by hand.
- **Warnings.** The builds give linter warnings (deprecated names of Mathlib, unused variables) and no error.
