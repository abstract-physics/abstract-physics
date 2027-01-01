# Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I. The proof assistant is Lean 4, see de Moura and Ullrich (2021), with the library Mathlib of The mathlib Community (2020).

## L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 79 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 55 |
| L0 | not formalized | 0 |
| NA | outside formal proof: definitions, cited results, tables | 20 |

Of 154 statements, six restate a statement of Paper I and one a statement of Paper IV. Every statement with something to prove has a formal part. An entry is marked L3 only when the declarations it cites, with the definitions they use, state the claim with its hypotheses.

**Cited theorems are hypotheses, not axioms.** The seven statements of class K are not formal here. Where a theorem of this paper rests on one of them, the formal statement has the property used as a hypothesis: `finite_loss_bound` assumes the two parts of the comparison; `common_laws_iff` assumes compact convex sets of vectors of expected values; `two_error_from_D` assumes the inequality (D) and the two bounds of the correction terms; `scale_period_constant` assumes monotonicity and the period, `scale_period_zero` also the bound of the loss; `asymptotic_lower_bound` assumes the estimate for every power. No declaration of this paper states a cited theorem as proved.

## L.2 Principal formal statements

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| ATG.01.T02 | the first principle on sequences fixes the powers | `shift_ne_leftMul`, `powers_of_agreement`, `agreement_iff_powers`, `two_step`, `two_step_even_odd` | any monoid; the two actions differ in a monoid with zero and $1\ne0$ |
| ATG.01.T04 | the power in regrouped indices; restriction commutes with repetition | `regroup_power`, `restrict_power` | coefficients on finite index sets, any commutative semiring |
| ATG.11.T02 | the criterion for an invariant mean | `invariant_mean_exists`, `invariant_mean_excludes` | bounded real functions on any non-empty set, written as bounded continuous functions for the discrete topology; any family of self-maps |
| ATG.12.T03 | the logarithmic law | `additive_monotone_linear`, `log_law` | real functions; monotone, no continuity assumed |
| ATG.12.T04 | the soft maximum | `soft_ge_max`, `soft_le_max_add`, `soft_scale`, `soft_variational`, `soft_variational_eq` | finitely many real terms, positive width |
| ATG.12.T05 | the value of shared labels | `nat_log_law`, `sharedLabel_product`, `sharedLabel_projection` | functions on the positive integers; the coefficients of shared labels on at least one site |
| ATG.13.T02 | distances and inner products; the criterion for the plane | `gram_of_points`, `distances_of_gram`, `planar_realization_iff` | any real inner product space; for the last, any finite number of sites in the plane |
| ATG.02.T01 | the balance of scalars | `scalar_balance`, `scalar_characterization` | positive integers |
| ATG.02.T02 | the finiteness test | `finitely_generated_iff_integral` | commutative rings, finitely many elements |
| ATG.02.T05 | integer matrices | `local_loss_bound`, `matrix_comparison_diagonal` | positive invariant factors; a finite set of primes that contains their prime factors |
| ATG.14.T02 | the criterion for common laws, for vectors of expected values | `common_laws_iff`, `common_point_of_support` | finitely many places; compact convex sets of finite dimension; real non-negative directions |
| ATG.14.C02 | the bound of the finite losses | `finite_loss_bound`, `finite_loss_bound_all_places` | finitely many places with non-negative weights; for the second, any family of finite places with a convergent sum |
| ATG.15.C01, ATG.15.C02 | the two-error estimate and its limit | `two_error_from_D`, `entropy_le_log_card`, `asymptotic_lower_bound` | real numbers and sequences |
| ATG.03.T02 | no cycle under strict increase | `monotone_cycle_constant`, `no_cycle_of_strict_increase` | any self-map of any set |
| ATG.03.T03 | the root of the level function | `level_root_existsUnique` | every distance $D>0$ and every $v$ between $-D$ and $D$; among $u\ge D$ |
| ATG.03.T07 | stationary current; area of a loop; common periods; near returns | `ring_stationary`, `ring_current`, `hysteresis_area`, `common_period_iff_rational`, `near_returns` | real parameters |
| ATG.03.T09 | a monotone function with a multiplicative period | `scale_period_constant`, `scale_period_zero` | real functions of the positive scale |
| ATG.03.C05 | the production of entropy and the Gibbs weights | `zero_production_iff_gibbs`, `production_is_entropy_rate_minus_heat` | finitely many levels, positive rates and weights |
| ATG.03.C06 | the three least periods of the model | `occupation_least_period`, `entropy_least_period`, `vector_least_period` | every shorter positive shift fails |
| ATG.04.C01 | from turning and reflection to the source-free equations | `source_free_from_rotation` | complex matrices at one pair of opposite wave vectors; one turning with sine not zero |
| ATG.04.T02 | open chains and loops | `open_chain_equivalent`, `loop_equivalent_iff` | real couplings, any number of links |
| ATG.04.C05, ATG.04.T04 | the unit of charge; the two labels | `full_turn_iff_integer_label`, `label_no_loss_iff`, `label_faithful_iff`, `phases_acting_trivially_int` | real charges, unit not zero; all non-zero integers |
| ATG.04.T05 | several kinds of matter | `jointly_faithful_iff` | any finite family of integers |
| ATG.03.C08 | the hidden part of a cycle | `separate_scales`, `hidden_part_bound` | finite sets of primes; the properties of the losses as hypotheses |
| ATG.04.C08 | a unit of charge from comparisons | `charge_rational_along_chain`, `unit_iff_bounded_denominators`, `largest_unit`, `unit_of_finite_network` | chains of any length; any set of rational ratios; finitely many kinds |
| ATG.04.C09 | the sources from the work | `drives_from_work`, `residual_rate_zero` | any real inner product space |
| ATG.04.C06 | the flux period and the losses | `flux_period_loss` | the relation between the periods and the losses; the periods themselves by hand |
| ATG.04.T06 | returns of several cycles | `return_multiplicity_dvd`, `returns_at_once_iff`, `denominator_of_form_dvd` | integer matrices of any finite size |
| ATG.05.T01 | the common label | `state_unchanged_iff`, `state_unchanged_iff_common_label`, `residual_phases_common_label` | finite sums of quantities with a label and their limits, a continuous linear functional and continuous turnings; any set of labels |
| ATG.05.T05 | the coherent labels are all multiples | `coherent_labels_multiples_of_common`, `coherent_in_first_iff_dvd`, `labels_of_both` | a complete normed algebra over the complex numbers with an adjoint, and turnings that respect products and adjoints, keep the norm and depend continuously on the phase; S2 as a hypothesis |
| ATG.05.C01 | no odd label is coherent | `no_odd_label_coherent`, `exchange_odd_not_coherent`, `loss_at_two` | a complete normed algebra over the complex numbers with turnings as for ATG.05.T05; S2 and X as hypotheses on the copies at places that recede |
| ATG.05.T02, ATG.05.T03 | the order of the states; the number of stages | `losses_grow`, `number_of_stages` | any sets of labels; common labels not zero |
| ATG.05.C05 | the lines of a junction | `line_divisible`, `lines_divisible_gcd`, `certified_label` | any function on the circle with a non-zero coefficient at the index |
| ATG.05.C03 | the relation for films | `film_relation`, `vortex_energy_entropy`, `film_relation_log_form` | the algebra; the energy of a vortex as an integral over the radius |
| ATG.06.T01 | the bound of the stiffness | `stiffness_bound` | any set of states with an energy, an entropy and a least free energy |
| ATG.06.T02 | the condition for formation | `formation_iff`, `temperature_unique`, `temperature_bound` | any finite set of levels with weights that are not negative |
| ATG.06.T04, ATG.06.C04 | binding hinders motion | `motion_bound`, `strong_attraction_bound` | real numbers that satisfy the two inequalities; every positive temperature |
| ATG.06.T03 | full places | `binding`, `full_place_lowest`, `full_place_attained`, `single_carriers_lowest` | any finite set of places and any capacity |
| ATG.07.T02 | the lattice of a body | `unchanged_iff_lattice`, `up_to_phase_iff`, `body_unchanged_iff_lattice`, `body_unchanged_iff_lattice_hasSum` | any finite number of turns and any set of labels; a body of finitely many parts, or a convergent sum of parts where the turns keep an inner product |
| ATG.07.T04 | the orders of the changes of two cycles | `orders_are_least`, `finite_order_orders` | integer matrices of size two; determinant one for the second |
| ATG.07.C01 | the turns of the scale model | `H_motion`, `K_motion`, `quadric`, `H_turns`, `K_turns` | every point with $z\ne0$ and every displacement |
| ATG.08.T01 | the boundary of a boundary | `boundary_of_boundary`, `source_kept` | any number of directions; integers, and real numbers for the source |
| ATG.08.C01, ATG.08.T02 | the labels of light | `triples_iff`, `lattice_index_two`, `occurring_triples_index_two` | all integers |
| ATG.09.C01 | labels of the same sign repel | `links_matrix_positive`, `equal_labels_repel`, `closed_links_kernel_constant`, `closed_scale_constant_mode` | any finite set of points; a scale direction of finitely many steps, or of a length |
| ATG.09.T01 | blocks and networks | `equal_cost_opposite_gain`, `prime_of_den`, `order_of_group` | any finite family of blocks; any integer matrix with a determinant other than zero |
| ATG.09.T03 | a unit against its mean | `unit_reading`, `readings_whole_iff` | any number of steps |
| ATG.09.C04 | the conversion of light | `conversion_of_light_counts`, `net_number_six`, `net_number_six_with_units` | any numbers of parts of the three kinds; all integers |
| ATG.09.T04 | the weight of the balls | `weight_of_inverse_distance`, `covariant_weight`, `weight_positive`, `double_cover` | every positive radius and every decay that is not negative |
| ATG.09.C06 | the thresholds of carriers in motion | `square_threshold`, `triangle_threshold`, `triangle_at_threshold`, `triangle_excess_nonneg`, `large_pair` | the two reduced functions and the real inequalities of the comparison of all states at the thresholds, every positive size of the element of the motion |
| ATG.10.T01 | conversions and the quotient | `allowed_iff_quotient`, `prime_by_prime` | any group of labels and any subgroup |
| ATG.10.T02 | the rules of the crystal orders | `two_coordinates`, `rule_six`, `crystal_orders_units` | all integers; the orders below forty |
| ATG.10.T04 | combined operations | `screw_lattice`, `rotoreflection_odd`, `bicircular_in_material` | all integers |
| ATG.10.T05 | the multiple of a body | `differences_of_multiple`, `composite_differences_example`, `harmonic_map_bijective_iff` | any set of integer labels; any order |
| ATG.10.C01 | a mean field from a pump with a common label | `mean_field_iff`, `outputs_of_pump` | all integers; any two lattices |
| ATG.10.C02 | the mismatch of a cascade | `odd_power_mismatch`, `mismatch_is_label_every_step`, `closed_labels_rank` | every step with $b^2=tb+1$, $t$ an integer, every odd power, every integer $n$ |
| ATG.10.C05 | the order of a prime | `amplitude_odd`, `amplitude_even` | every real $x>1$ in the place of the prime |
| ATG.10.T09 | light and two charged orders | `neutral_labels` | all integers |

The table names the principal declarations; the lemmas named in each statement are in the map of formal statements.

## L.3 Theorem map

The table of statements and the map of formal statements are in the Supplemental Material.

## L.4 Assumptions and trust

No axiom is added; the only axioms that occur are the three of Lean's standard library with Mathlib (`propext`, `Classical.choice`, `Quot.sound`); the sources contain no `sorry`. This is tested for every cited declaration by `checks/check_lean_axioms.py`. The product formula of a number field (`number_field_product_formula`) is the theorem of Mathlib under another name.

## L.5 Reproduction

Lean `leanprover/lean4:v4.37.0-rc1` with Mathlib `v4.37.0-rc1`; `lake build` in the folder `lean/`, with the network unavailable, on the pinned packages. The declarations new in this paper are in the library `ArithmeticTensor` (47 modules), with instances in `ArithmeticTensorTest`; those of the restated statements are in `AbstractPhysics` and `PhaseOne`.

## L.6 Results and limits

- **Not formal (L0):** none.
- **The largest gaps of the statements marked L2:** the grouping by types (ATG.12.T06, Appendix M.1); the formula of the mean width for a convex polygon (ATG.13.T01); the passage from laws to vectors of expected values and from integer multiplicities to real directions (ATG.14.T02); the short decompositions (ATG.14.T01, Appendix M.2); the reduction to the Smith normal form and Hadamard's inequality (ATG.02.T05); the continuity of the root of the level function (ATG.03.T03); the passage from the wave vectors to the fields in space (ATG.04.C01); the passage to the closed space and the decomposition of the vector fields (ATG.08.C01); the response of one mode in space (ATG.09.C01, ATG.09.C02); the common volume of two balls and the recovery of the law from the weight (ATG.09.T04); the reduction to states with one spinor on each sublattice, the identities of the spins, the bound on the motion, the states for which the sum of squares vanishes and the reduction of the case of one large pair (ATG.09.C06); the means over the classes and the product over the primes (ATG.10.C05); the passage from finite sets of places to all places (ATG.14.C01).
- **Not attempted:** a formal statement of any theorem of the cited works.
