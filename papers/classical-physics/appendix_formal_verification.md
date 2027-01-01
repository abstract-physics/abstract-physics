# Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I, which is not repeated; this appendix gives what differs for Paper II. The proof assistant is Lean 4, de Moura and Ullrich (2021), with the library Mathlib, The mathlib Community (2020).

## L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 72 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 19 |
| L0 | not formalized | 2 |
| NA | outside formal proof | 12 |

The table above covers 105 statements. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less, the entry is L2 and the gap is stated. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built without network access.

**Excluded.** Every physical identification is excluded: that $\epsilon_s$ and $\kappa$ are the measured responses, that a clock rate is that of a place near matter, that a weight is a probability. Also excluded are the cited theorems of analysis (existence and uniqueness for differential equations; the invariance of volume from zero divergence; the existence of coordinates with vanishing first derivatives of the metric).

## L.2 Representation: what the formal statements of this paper are about

The restrictions here are stronger than in Paper I and should be read before the table of statements.

| Subject | In Lean | Restriction |
|---|---|---|
| transformations of chapter 2 | real two-by-two matrices; real functions of the parameter | one direction; the three-dimensional brackets, and the members along the three axes with one general constant, as four-by-four matrices |
| free fall | motions in a real inner product space of any dimension, with derivatives along the motion; also identities between real numbers | the canonical equations are taken in the form stated in II.03.T02; that they are those of $H=N\varepsilon$ is formal through the gradients of $H$ in momentum and place |
| the null-cone lemma | real symmetric matrices of size $m+1$ | the Minkowski form in an orthonormal frame; for the null source law also a metric congruent to it, the frame being a hypothesis |
| the contracted identity | arrays on a finite index set with the symmetries as hypotheses | no manifold; the existence of the coordinates is not formalized |
| the field equation | a module of tensors over a ring of functions with additive maps for divergence and gradient | the differential geometry is in the hypotheses |
| brackets and conservation | a commutative ring with two commuting derivations, or $n$ pairs of them; trajectories in a real inner product space of any dimension | solutions on open intervals of times, whose existence is not formalized; for the bracket of conserved observables, an algebra closed under the bracket, or functions of class $C^2$ of the coordinates; the flow as a map of the space of states is not formalized; in its place, for the transport of a density, stands a measurable bijection of the space of states with the invariance of volume as a hypothesis |
| the Legendre correspondence; the first variation of an action | positions and rates in a real normed space, momenta in its dual; functions differentiable everywhere, for the first variation of class $C^2$ (in II.04.T03 the potential, and in II.04.T04 $H$, of class $C^1$) | the inverse of the Legendre map is differentiable everywhere; the domain is the whole space |
| the field equations | functions on all of time and space, $\mathbb R^4$, with partial derivatives, of class $C^2$ (for continuity and the wave equations the derived fields, and $\mathbf M$, are of class $C^2$); also **single modes**: the values of amplitudes with symbols $s$, $\mathbf k$ for the derivatives, over a commutative ring | the first variation (II.06.T04) for variations of class $C^2$ with compact support; plane waves whose components have arbitrary amplitudes and phases, and single modes; the change of the functional with its boundary term (II.06.T03) on a box |
| energies, fluxes, balances | for constant coefficients, differentiable fields on all of time and space, with the product rules; for the charged wave and for coefficients that depend on states, **values at a point**: independent real vectors for the fields and for their derivatives | no integral over a region of space is formalized |
| the force on a charge | the rates along a differentiable history, with the derivatives of the coupling term in place and rate and the Euler–Lagrange equation of $L_m+L_{\rm int}$; identities at a point | one particle; the fields are differentiable at its place |
| statistics | finite sums over a finite index set; real functions of $\beta$ | finitely many levels |
| processes | finite matrices of rates or of step weights | finite systems and reservoirs |

**Six statements with their formal counterparts.**

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| II.02.T01 | the generator-square identity | `one_parameter_group_generator_form`, `reflection_inverse_is_opposite_member`; `group_law_generator_odd`, `generator_form`, `generator_square` | real two-by-two matrices; the reflection $\mathrm{diag}(1,-1)$ |
| II.03.T01 | the lemma on a symmetric bilinear form that vanishes on null directions | `null_cone` | dimension $m+1$, $m\ge1$; the form $\mathrm{diag}(-1,1,\dots,1)$; no source hypothesis. The differential steps of the field equation are separate: II.03.T05, II.03.C01 |
| II.04.T01 | the regular Legendre correspondence | `legendre_correspondence_several`; for one degree of freedom `legendre_correspondence` and four lemmas | any number of degrees of freedom; an inverse that is differentiable everywhere |
| II.06.T01 | continuity from the sourced equations | `continuity_of_sources_class_two`; `continuity_of_sources`; `continuity`; `Dynamics.source_conserved`; `interval_continuity`, `chain_continuity` | for $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$ on time and space; for modes; in the general algebraic form with commuting additive maps; integrated on an interval and on a chain with no interchange of derivatives |
| II.08.T01 | the variance identity of the partition function | `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy` | finitely many levels; real $\beta$ |
| II.09.T01 | the differential of the energy at equilibrium | `energy_differential_split`, `heat_term_is_T_dS`; joined in `gibbs_energy_rate` | finitely many levels with differentiable weights and levels; the laws of processes of chapter 10 are separate |

**Statements whose hypotheses carry part of the work.** `bianchi_step`, `conservation_iff_constant` (the contracted identity and the compatibility of the metric are hypotheses); `contracted_bianchi` (the cyclic identity); `dust_motion` (the divergence of $\mu u\otimes u$); `hamilton_jacobi_iff`, `hamilton_jacobi_iff_pairs` (the chain rule; `hamilton_jacobi_chain_rule_several` supplies it); `density_carried_by_flow`, `integral_of_density_constant` (the invariance of volume); `mean_derivative_is_sum_of_rates`, `mean_square_place_derivative`, `mean_place_derivative` (a summable bound of the terms on an interval of times); `newtonian_equation` (the Euler–Lagrange equation as the rate of $m\dot q$; only the derivative of $m\dot q$ is added); `conserved_iff_bracket_zero`, `conserved_iff_bracket_zero_time_dependent`, `conserved_iff_total_rate_zero`, `bracket_and_product_conserved_time_dependent` (a solution through every point); `graph_carried_into_itself` (the existence of the auxiliary solution on the whole interval); `momentum_balance_background`, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions` (the equations of the field at a point); `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions` (the separate balances of field and scalar; `scalar_balances_of_function` supplies those of the scalar); `sourced_vector_equation`, `sourced_scalar_equation` (the condition on the representation); `wave_number_balance`, `wave_energy_balance`, `wave_momentum_balance` (the commutators of the covariant derivatives); `lowest_level_not_reached` (the least joint weight); `variance_from_mean_energy` (the derivatives of the two sums are hypotheses; `partition_deriv` and `moment_deriv` supply them); `entry_d` (the entries $a$, $b$ are given); `joint_momentum_balance` (its conclusion is the hypothesis multiplied by a gradient); `deviation_decays` (a lower bound of the form is a hypothesis; `chain_dirichlet_bound` supplies it for the chain); `momentum_balance` (the sourced equations at a point). Apart from `joint_momentum_balance`, in none of these statements is the hypothesis a restatement of the conclusion.

**Remarks outside the numbered statements.** They are not formalized unless a declaration is named at the place.

## L.3 Theorem map

The map of formal statements is in the Supplemental Material. Most declarations stand in two groups of modules:

- `AbstractPhysics.ClassicalPhysics`: `Mechanics`, `Electromagnetism`, `StatisticalMechanics`, `Thermodynamics`;
- `AbstractPhysics.SpacetimePhysics`: `Kinematics`, `GravitationalPhenomena`.

The statements with derivatives along a motion, fields on time and space, limits and several degrees of freedom stand for the most part in the modules `PhaseOne.CoverageClassical`, `PhaseOne.CoverageClassicalFurther`, `PhaseOne.CoverageClassicalCompletion`, `PhaseOne.CoverageClassicalRemainder` and `PhaseOne.CoverageClosing`.

## L.4 Assumptions and trust

As in Paper I, only the three standard axioms are used; there is no `sorry` and no added axiom.

## L.5 Reproduction

The build is reproduced as described in Paper I, section L.5.

## L.6 Results and limits

- **Not formal (L0):** II.08.N01, a computed numerical result (Appendix R); II.11.T01, a pairwise comparison of statements already proved, which is not formalized. Every other theorem, conditional theorem, example and counterexample has a formal part, and so has every proposition except II.07.P01 (NA), which is read from the statements it cites, with the uniqueness of the fields by hand; what is not formalized is stated in the row of each statement marked L2.
- The proofs for which the chapters refer to an appendix are in Appendix M.
- **The largest gaps between a claim and its formal part** are these: the integrals of the balances over a region of space and the uniqueness of the fields (chapters 6 and 7); the invariance of volume under the flow and the differential equation of a transported density (II.05.T05, II.08.T02); the curvature of the static family from its metric and the differential geometry of the field equation (II.03.C04, II.03.C01); and the normalization of the orbit from the geodesic, with the effect of the quadratic remainder on the first-order advance (II.05.C01).
