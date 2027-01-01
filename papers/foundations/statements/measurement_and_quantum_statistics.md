# Statements of: Measurement and quantum statistics

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| I.15.D01 | Definition | the trace realization; weights of effects | a definition; the bound by the identity stated in it: `effect_le_one` | NA |
| I.15.T01 | Theorem | positivity and normalization of the weights | `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `complete_projections_orthogonal`, `effect_weight_cyclic` | L3 |
| I.15.I01 | Input | the weight read as a probability | an input | NA |
| I.15.T02 | Theorem | frequencies in repeated preparation | `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, `projection_parts`, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`, `frequency_deviation_norm`, `wrong_frequency_part_norm`, `frequency_operator_norm_sq`, `wrong_frequency_part_norm_sq` | L3 |
| I.15.T03 | Theorem | the update after an outcome | `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes` | L3 |
| I.15.C01 | Conditional theorem | operations; the update singled out by two conditions | `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`, `update_unique_of_states` | L3 |
| I.15.T05 | Theorem | restriction to a subsystem | `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`, `reduced_dynamics_state` | L3 |
| I.15.T06 | Theorem | product states are uncorrelated; correlations beyond the classical bound | `cov_eq`, `prodState_cov`, `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`, `two_pairs_sharp_identity`, `chsh_selfAdjoint`, `state_selfAdjoint_im`, `chsh_expectation_le`, `chsh_quantum_bound`, `commutator_norm_le_two`, `chsh_square_le_eight`, `chsh_value_fourteen_fifths`, `chsh_state_value_exceeds_two`, `chsh_separate_values`, `chsh_bound_fails_without_selfadjointness` | L3 |
| I.15.T07 | Theorem | a criterion of entanglement | `product_iff_minors`, `separable_partialTranspose` | L3 |
| I.15.T08 | Theorem | the classical sum in a shared diagonal basis | `shared_basis_expectation` | L3 |
| I.15.X01 | Counterexample | without commutation the classical sum is not kept under functions of the quantity | `noncommuting_expectation_example`; for the remark in parentheses, for polynomial functions, `spectral_weights_read_polynomials`, and for every function, `spectral_weights_read_functions` | L3 |
