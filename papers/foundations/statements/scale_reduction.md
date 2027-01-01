# Statements of: Scale reduction: when an evolution survives the removal of scale

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| I.16.T01 | Theorem | necessity and sufficiency for a reduced evolution; composition (restates I.06.T05) | `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes` | L3 |
| I.16.T02 | Theorem | a distinguishing pair refutes the reduction | `no_reduced_evolution_of_distinguishing_pair` | L3 |
| I.16.X01 | Counterexample | the reading $x$ under $(x,s)\mapsto(x+s,s)$ | `no_induced_evolution` | L3 |
| I.16.X02 | Counterexample | a decaying pair: one reading fails, two succeed | proof in the text, `decaying_pair_separates`, `scale_from_two_readings`, `decaying_pair_solution`, `decaying_pair_equal_rates`, `decaying_pair_unique`, `decaying_pair_difference`, `decaying_pair_difference_equal_rates` | L3 |
| I.16.X03 | Counterexample | two scales with equal mean and variance evolve differently | `two_scale_distinguishing_pair`, `two_scale_model_closed_form` | L3 |
| I.16.T03 | Theorem | a scale action descends to an aggregation exactly when the kernel is kept by the projections | `kernel_invariant_iff_projections`, `kernel_invariant_on_infinite_ratios`, `induced_scale_action_iff_projections`, `kernel_invariant_iff_projections_linear`, `induced_action_on_readings_iff`, `laurent_module_coefficients_zero_on` | L3 |
| I.16.X04 | Counterexample | the sum of the two components of a reciprocal block has no induced action | `no_quotient_action` | L3 |
| I.16.T04 | Theorem | a response through a reading (restates I.08.T01) | `response_factors_iff` | L3 |
