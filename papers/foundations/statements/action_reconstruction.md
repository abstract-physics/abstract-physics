# Statements of: Reconstruction of an action from a response

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| I.05.T01 | Theorem | the exact variation of the residual | `residual_variation` | L3 |
| I.05.T02 | Theorem | the weak form; stationarity in the multiplier | `residual_eq_zero_iff_weak`, `multiplier_variation`, `multiplier_stationary_iff` | L3 |
| I.05.T03 | Theorem | projection of stationary pairs; existence and uniqueness of the multiplier | `multiplier_projection`, `multiplier_zero_stationary`, `multiplier_unique` | L3 |
| I.05.X01 | Counterexample | a multiplier that is not unique | `multiplier_not_unique_example`, `zero_pairing_projection_is_everything`, `zero_pairing_projection_larger` | L3 |
| I.05.X02 | Counterexample | a stationary point of a squared residual that is not a solution | `residual_counterexample`, `squared_residual_and_hessian` | L3 |
| I.05.T04 | Theorem | for a linear residual the squared residual has exactly the solutions as stationary points | `linear_residual_stationary_iff`, `squared_residual_first_variation`, `pairing_with_every_direction_zero_iff`, `squared_residual_stationary_iff` | L3 |
| I.05.C01 | Conditional theorem | an action in the original variables under symmetry conditions | `intrinsicAction_expansion`, `intrinsic_stationary_iff`, `first_variation_quadratic_residual` | L3 |
| I.05.T05 | Theorem | stationarity under reduction, and the two-way condition | `reduced_stationarity`, `two_way_stationarity_condition` | L3 |
| I.05.X03 | Counterexample | a stationary point of the reduced action that is not one of the ambient action | `reduction_counterexample`, `reduced_stationary_counterexample` | L3 |
| I.05.T06 | Theorem | the response on a linear space of histories has an action; interior tests recover the equation | `response_symmetric`, `action_radial_integral`, `action_variation_is_response`, `interior_tests_recover_equation`, `response_linear_in_history` | L3 |
| I.05.T07 | Theorem | a closed response with a non-zero period; stationarity is still the equation of motion | `response_period_of_force`, `force_primitive_periodic_iff`, `local_action_jump_round_loop`, `single_valued_action_zero_period`, `circle_response_closed`, `circle_action_differential`, `circle_stationarity_iff_equation` | L3 |
| I.05.X04 | Example | the response does not fix the action | `added_action_of_winding`, `closed_term_euler_lagrange`, `winding_classes_and_constants`, `action_unique_up_to_constant`, `circle_history_has_lift`, `one_constant_for_each_class`, `one_constant_from_directional_derivatives`, `circleHistoryClass`, `circle_history_class_contractible` | L3 |
