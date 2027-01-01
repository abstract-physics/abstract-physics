# Statements of: Product realizations of the two principles

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| ATG.01.X01 | Counterexample | both principles hold and no evaluation that adds on products is non-zero | `idempotent_solutions`, `additive_evaluation_vanishes` | L3 |
| ATG.01.T01 | Theorem | the second-order relation of a product realization (restates I.02.T02) | I.02.T02; `bridge`, `bridge_source`, `second_derivative_of_first_order`, `bridge_converse`, `bridge_converse_not_equal` | L3 |
| ATG.01.D01 | Definition | the realization by shift and left multiplication on sequences | a definition | NA |
| ATG.01.T02 | Theorem | agreement of shift and left multiplication on a sequence that starts at one fixes the powers; the two-step relation | `shift_ne_leftMul`, `powers_of_agreement`, `agreement_iff_powers`, `two_step`, `two_step_even_odd` | L3 |
| ATG.01.T03 | Theorem | the two-step relation with two initial values returns the powers; without the second value the odd terms are free | `two_step_converse`, `two_step_needs_second_value` | L3 |
| ATG.01.T04 | Theorem | the term of index $n$ regroups to the $n$-th power at every site; local restriction commutes with repetition | `tensorPow_succ`, `regroup`, `regroup_power`, `restrict_power`, `regroup_keeps_coefficients`, `regroup_keeps_sizes`, `coefficients_of_tensor_power`, `coefficients_of_restriction`, `regroupTensor`, `regroupTensor_coefficients`, `regroupTensor_pure`, `regroupTensor_unique`, `regroupTensor_power`, `regroupTensor_restriction` | L3 |
| ATG.01.T05 | Theorem | the stepwise test for an existing realization | `stepwise_test_iff`, `stepwise_test` | L3 |
| ATG.01.X02 | Example | two sites: identities of size 1, 2, 4, 8; the rank does not see diag(1, 2) | `identity_kronecker`, `rank_identity`, `rank_identity_block`, `diagonal_power_rank`, `loss_of_diag_one_two`; program Q01 | L3 |
