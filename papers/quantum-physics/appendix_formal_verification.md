# Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I. This appendix states what differs for Paper III. Evidence is recorded separately for finite dimension, finitely many modes and continuum models. The proof assistant is Lean 4, de Moura and Ullrich (2021), with the library Mathlib, The mathlib Community (2020).

## L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 57 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 36 |
| L0 | not formalized | 0 |
| NA | outside formal proof | 7 |

The counts refer to 100 statements. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less, the entry is L2 and the gap is named. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built with the network unavailable.

**Excluded.** The inputs (probability; the sector of exchange; equilibrium) are excluded, and so are the cited theorems: the spectral theorem and the unitary group; the isotypic decomposition with Schur's lemma; the polar decomposition of a closed operator; the min–max principle for the eigenvalues of forms; the passage from convergence of resolvents to convergence of groups; the Fourier transform; that an operator with a trace is compact and that a non-zero compact self-adjoint operator has an eigenvector (used in III.08.P01).

## L.2 Representation, by kind of model

**Finite dimension.** States, effects, projections, operations and partial traces are complex matrices over a finite index type; the entropy is a function of the spectrum. Formal for the whole statement, among others: III.01.T07 (for vector spaces over any field), III.03.T01, III.03.T02, III.03.T03, III.03.C01, III.03.C02, III.04.T01, III.04.X01, III.04.T02, III.04.T03, III.04.T04, III.04.T05, III.04.T06, III.04.T07 (for bounded operators), III.04.C01, III.08.T01, III.08.T02, III.08.T03, III.08.C02, III.08.T06, III.09.T01, III.09.X01, III.09.T02, III.09.T03, III.09.C01, III.09.C02; formal in part, as the table of statements says, among them: III.02.T06, III.09.X02.

**Finitely many modes.** Mode operators are maps on sequences of components; identities hold on components, and for bosons on every sequence with no condition of summability. Formal, among others: III.05.T05, III.05.T07, III.06.T02, III.07.T02, III.07.T01 (on square-summable sequences), III.10.T01, III.08.T04, III.08.C01, III.08.T07; formal in part: III.05.T04, III.06.T01. A cut-off of the occupations changes the algebra (III.06.T02): statements for a cut-off model are not statements for the modes.

**Continuum.** Mathlib contains no space of symmetric functions of several points. The following are formal: the inequalities and the criterion behind the contact estimate (III.07.C01), the abstract passage from a closed form to its operator and the addition of a bounded term (III.07.C02, III.07.C03, III.02.C02), the abstract chain of strong convergence (III.10.C02), and, on the line, the identity of position and momentum on the whole common domain (III.02.T07). Every statement on the sectors of the continuum is proved by hand. **No check in a finite sector is extrapolated to the full space.**

**The target statements.**

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| III.02.T01 | norm preservation under unitary evolution | `inner_product_conserved`, `inner_product_constant`; `norm_conserved_with_potential` | two differentiable solutions with values in a subspace on which the generator is symmetric, the whole space included; an abstract symmetric operator on a domain plus a bounded symmetric term. The inner product is that of the space; positivity is not used; the unitary group itself is cited |
| III.03.T01 | normalization of the weights of a finite complete readout | `outcome_weights_sum`, `outcome_weight_nonneg`, `effect_weight_nonneg_general` | finite dimension. Positivity and completeness enter separately; the identity of a weight with a squared norm is `projection_weight_squared_norm` and `basis_weight_squared_overlap` (`weight_is_squared_norm` is the uniqueness of the additive function, not that identity); the Born correspondence is not part of any of them |
| III.07.T01 | two-mode dynamics | `diagonal_selfadjoint`, `phase_group_law`, `phase_norm`, `phase_strongly_continuous`, `phase_equation_every_time`, on components; `diagonalEvolution_add`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`, `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt`, for the operator $U(t)$ | all number sectors of two modes, on square-summable sequences. The continuum trace estimates, self-adjointness on the sectors and the extension to the full space are separate (III.07.C01, III.07.C02) and are by hand |
| III.10.T01 | two-mode correlations, direct against spectral sums | `two_routes`, `connected_unique` | the preparation in the state without quanta; the stated order |
| III.08.T01 | the equilibrium state and the free energy | `gibbs_state`, `free_energy_minimum_iff`, `free_energy_minimum_matrix`, `gibbs_free_energy_value`; in spectral form `klein_spectral`, `gibbs_minimizes_general` | finite dimension, for matrices. Zero eigenvalues of the state are allowed; convergence does not arise |
| III.09.T01 | spectral invariance under unitary conjugation and the entropy | `unitary_conj_charpoly`, `entropy_unitary`, `energy_kept` | finite dimension. Open dynamics is treated independently: `unital_entropy_matrix`, `reservoir_inequality` |

## L.3 Theorem map

The map of formal statements is in the Supplemental Material. The declarations are contained in the modules `AbstractPhysics.AbstractStructure.QuantumTheory` and `AbstractPhysics.QuantumPhysics.{QuantumMechanics, QuantumFieldTheory, QuantumStatisticalMechanics, ManyBody}`, in the modules `PhaseOne.CoverageQuantum` and those whose names continue it, and, for some statements, in others that the map names.

## L.4 Assumptions and trust

The assumptions and the basis of trust are as in Paper I.

## L.5 Reproduction

The procedure is that of Paper I, section L.5.

## L.6 Results and limits

<!-- caption: Unformalized steps that involve an unbounded operator, infinite dimension or a continuum field, each with the place of its written proof or its gap -->

| Step | Statement | Written proof | State |
|---|---|---|---|
| the spectral theorem; projections of sets | III.01.K01 | cited (Teschl 3.7) | not formal |
| a vector of the continuous subspace has a measure without atoms | III.01.T04 | cited | not formal |
| discreteness from a threshold | III.01.C01 | with the cited spectral theorem (III.01.K01) | the count formal; the application to spectral projections by hand |
| the spectrum of the factorized pair | III.01.C02 | uses the polar decomposition | gap: cited step |
| the wave equation from the functional for general fields | III.02.C01 | chapter 2 | the variation at a point, and that an integral vanishing for all variations gives the equation, formal; the integral and its boundary terms by hand |
| self-adjointness of $H_0+V$ | III.02.C02 | Appendix M.2 | abstract steps formal |
| the unitary group | III.02.T01 | cited (Teschl 5.1) | not formal |
| the commutator on the common domain in several dimensions | III.02.T07 | chapter 2 | formal on the line |
| the bound for the group rate on amplitudes with a weak derivative | III.02.T11 | chapter 2 | the commutator on differentiable amplitudes and the abstract bound formal |
| the time average | III.03.T04 | chapter 3 | the average and its limit as the sum over levels formal for a finite measure on the line, and in finite dimension for the spectral measure of a self-adjoint matrix; in infinite dimension the spectral measure cited |
| the adjoint of a mode operator on the space of square-summable sequences (not a part of the statement) | III.05.T05 | not written out | formal on basis vectors |
| both sectors by one construction | III.05.T06 | chapter 5; a program in exact arithmetic | the third relation and the first on a sector formal; the rest by hand |
| the scalar and the gauge action; the gauge equation | III.06.C01, III.06.C03 | chapter 6 | one integration by parts formal, the symmetry of the response by hand (C01); the radial integral and the count of pairs (C03) |
| the scalar equation on a configuration, in four variables | III.06.C04 | chapter 6 | the step of variation in one variable and the static coefficients formal |
| the first-order equation on the static family with its connection terms | III.06.C05 | chapter 6; the terms checked by program R01 | the symbol in a diagonal frame and the radial coefficient formal |
| the contact estimate on the sectors | III.07.C01 | Appendix M.3 and M.10 | inequalities formal |
| the generator and evolution on the full space | III.07.C02, III.07.C03 | Appendix M.2 and M.10 | abstract steps formal |
| correlations of every finite order in the continuum | III.10.C01, III.10.C02 | Appendix M.10 | the product bound from the bounds of the single insertions, and the chain of strong convergence, formal |
| convergence of finite-mode calculations | III.10.C03 | Appendix M.10 | abstract chain formal |
| no trace for a free particle; densities | III.08.P01 | Appendix M.10 | that a multiplication with null level sets has no eigenfunction, and that this is so for $e^{-\beta(\epsilon+\kappa\lvert k\rvert^{2s})}$, formal; the Fourier transform and the densities by hand |
| the interacting model on a box | III.08.C03 | Appendix M.10 | two comparisons of sums of weights formal; the rest by hand |

**Not formal (L0):** none. Every statement with something to prove has a formal part; what is proved only by hand is named in the row of each statement marked L2.

**Further unformalized steps of the same kind,** each by hand in its chapter: the types and multiplicities of the three spectra of III.01.X02; the superposition of modes for a general square-integrable initial function (III.02.T03, with the Fourier transform cited); the statement of III.02.T06 for unbounded operators; the integral of III.02.T04 over space (a remark after III.02.T01); the integrated form of III.02.T09; the restricted form in III.10.T02; the slope of III.10.T03, with the spectral measure as a hypothesis of the formal part; higher derivatives (III.08.T05); the kernel for a complete orthonormal family of modes (III.06.T01).

