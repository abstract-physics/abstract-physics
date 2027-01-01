# Statements of: Abstract fields and coupling

| Identifier | Class | Claim | Evidence | Formal state |
|---|---|---|---|---|
| I.07.D01 | Definition | indexed family, source, interaction | a definition | NA |
| I.07.T01 | Theorem | transformations of index and values and their composition | `index_fibre_exchange`, `index_fibre_commute`, `index_fibre_need_not_commute`, `index_fibre_semidirect`, `index_fibre_commute_iff`, `index_fibre_exchange_types`, `index_fibre_semidirect_types`, `index_fibre_commute_iff_types` | L3 |
| I.07.D02 | Definition | compatibility; the conservation hypothesis | a definition; the equivalence stated in it for a bounded generator: `conserved_iff_generator` | NA |
| I.07.X01 | Counterexample | a reading conserved by the sum of two interactions and by neither of them | `conserved_by_sum_not_by_parts` | L3 |
| I.07.T02 | Theorem | factorization of the evolution of a sum forces commutation (restates I.03.T06) | `product_group_forces_commuting`, `factorization_forces_commuting` | L3 |
| I.07.C01 | Conditional theorem | the operator of a form and of its sum with a bounded term | `form_identity`, `operator_unique`, `operator_of_sum`, `H_selfadjoint`, `form_norms_equivalent`, `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg` | L2: for a form given by a continuous map with dense range from a complete space, the form identity, the self-adjointness of the operator and its uniqueness are formal; for a bounded non-negative added term, that the two form norms are equivalent (`form_norms_comparable`; as an inequality of numbers `form_norms_equivalent`), that the new form space is complete (`new_form_space_complete`), and that the operator of the new form is $H+B$ on the domain of $H$ (`ham_of_sum_nonneg`; in resolvent form, with the completeness as a hypothesis, `operator_of_sum`) are formal; that a closed form is given in this way is by hand; the spectral theorem is cited |
| I.07.T03 | Theorem | the source of an antisymmetric field strength is conserved; a potential gives the homogeneous relations | `source_conserved`, `potential_closed` | L3 |
