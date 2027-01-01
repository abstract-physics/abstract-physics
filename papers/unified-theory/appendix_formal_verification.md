# Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I. The proof assistant is Lean 4, see de Moura and Ullrich (2021), with the library Mathlib, see The mathlib Community (2020).

## L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 49 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 21 |
| L0 | not formalized | 0 |
| NA | outside formal proof | 9 |

Of 79 statements, 23 restate a statement of Papers I to III and are counted here again only for the completeness of this paper. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less, the entry is L2 and the gap is named. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built with the network unavailable.

**Excluded.** The following are excluded: every classification of chapter 9 (a judgement resting on the statements cited); the propositions that list or assemble inputs and statements proved elsewhere (IV.01.P01, IV.03.P01, IV.05.P01, IV.05.P02); the external theorems of chapter 8; and every physical reading of a mapping identity.

## L.2 Principal formal statements

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| IV.02.T01, IV.02.X01 | equality of readings from intertwining and preservation of the readout; a counterexample to the converse | `readings_agree_of_compatible`, `readings_agree_iterate`; `compatible_not_of_readings_agree` | maps of sets; any number of steps of one map. Reduction (`reduced_evolution_iff`), invertibility (`model_inverse`, `state_of_vector_of_state`) and equality of readings are separate statements |
| IV.04.T01 | conditions for exchanging acting and aggregating | `dephase_reads_functions`, `statState_reads_functions`, `agree_on_scalar_compressions`, `agree_iff_scalar_compressions`, `dephase_eq_statState_iff`, `dephase_eq_statState_all_iff`, `dephase_ne_statState_example`, `time_average_bound`, `time_average_hilbert_schmidt_bound`, `time_average_tends_to_dephase`; for the entropies `unital_entropy_matrix`, `entropy_dephase_le_statState`, `entropy_le_statState` | finite dimension; a family of projections that annihilate one another, over any field; for the entropies complex matrices and a complete family of self-adjoint projections. Shared inputs: the sectors, the trace, the weights. Both directions of each equivalence, over the complex numbers; the limit of the time average with its bound in the Hilbert–Schmidt norm, for self-adjoint sectors |
| IV.03.T01, IV.03.X01 | trace expectations equal classical sums in a shared diagonal basis | `shared_basis_expectation`; `noncommuting_expectation_example` | finite dimension; one basis diagonalizing both. The limitation without commutation is a formal example for one pair of matrices of size two |
| IV.07.T01 | composition of changes of scale | `tower_property`, `finite_rg_composition`; for parameters `parameter_step_composes`, `matrix_parameter_composes`, `decimation_composes`, `one_loop_composition` | finite sets and kernels with positive entries; each parameter in its model and domain |
| IV.08.T01 | invariants and propagation of an error from dense sample scales to all scales | `pointwise_scale_change`, `mean_scale_change`; the extension and its uniqueness, `extension_exists`, `continuous_extension_unique`; the propagation of an error, `error_propagation`, `error_at_mesh`, for a Lipschitz response in a metric space | from the hypotheses (H1) to (H3), which are those of an external theorem: only their consequences are verified. The sample set is dense, not discrete |

## L.3 Theorem map

The map of formal statements is in the Supplemental Material. 

## L.4 Assumptions and trust

No axiom is added; the only axioms that occur are the three of Lean's standard library with Mathlib (`propext`, `Classical.choice`, `Quot.sound`); the sources contain no `sorry`. Inputs that are not proved are hypotheses of the statements that rest on them. The details are those of Appendix L.4 of Paper I.

## L.5 Reproduction

Lean `leanprover/lean4:v4.37.0-rc1` with Mathlib `v4.37.0-rc1`; `lake build` in the folder `lean/`, with the network unavailable, on the pinned packages.

## L.6 Results and limits

- **Not formal (L0):** none. Every statement with something to prove has a formal part; what remains by hand is named in the row of each statement marked L2.
- **Reported separately for chapters 1, 5 and 6:** *mathematical lemmas* with a formal part — IV.05.C01, IV.05.T01, IV.05.T02, IV.05.T03, IV.05.X01, IV.05.X02, IV.06.T01, IV.06.T02, IV.06.T03, IV.06.T04, IV.06.P01 (its condition 2), IV.01.D01 (the acceleration at rest), IV.01.C01, IV.01.T01, IV.01.T02, IV.01.T03, IV.01.T04, IV.01.T05, IV.01.T06, IV.01.X01; *model choices* — listed in Appendix A.5 (The equations of chapter 5, with their domains and conditions), Appendix A.6 (The equations of chapter 6, with their domains and conditions) and Appendix A.1 (The equations of chapter 1, with their domains and conditions); *observational evidence* — none used in the chapters; the comparisons are in Appendix O.
