# Appendix B: what is established, what is conditional and what is open

This appendix records, for the whole paper, what has been established, on what each result rests, what is not shown, and what the other papers take from this one.

## What has been established

**Representation.** Given an algebra of observables with a state, the inner product space, the amplitudes and the action of observables as operators are constructed. Labels of commuting operators, their degeneracy, selection, conservation and completeness are theorems in finite dimension. For one energy the spectral type is decided by exact criteria; a scale action leaves it open; a cost that grows without bound on weight spaces of finite rank, or a factorized model, decides it.

**Evolution.** The scalar wave equation follows from one functional; in one space dimension, where the wave does not vanish, it is equivalent to two statistical equations. The generator is self-adjoint on a stated domain for bounded non-negative potentials; the norm is conserved; the uncertainty relation holds on the whole common domain.

**Measurement.** Weights are non-negative and normalized without interpretation. The reading of a weight as a probability is an input; for a sharp outcome on identical pure preparations it can be expressed as a rule for the vanishing weight of the wrong frequencies; that this weight vanishes is proved without the rule. The projection update is the only operation with the given weight that leaves unchanged every state for which the outcome is certain.

**Composition.** Restriction to a part keeps local expectations, the trace and positivity, and is the only map that keeps the expectation of every observable of the part (remark after III.04.T01). A pure state is a product, and so separable, exactly when all two-by-two minors of the matrix of its coefficients $\psi_{ij}$ vanish. The reduced dynamics of a product state under a joint unitary evolution is a state and need not compose.

**Many bodies.** Under the condition that exchange keeps the ray there are two sectors. The occupancy rule of fermions follows from the symmetry of exchange, and so do both operator algebras, for the maps that remove and insert one particle as normalized in III.05.T04 to III.05.T06.

**Fields.** The free equations of second and first order and the quadratic gauge action are obtained from their selections; the expression of the field strength as a commutator is an identity. For interacting bosons with bounded non-negative contact terms, collective terms bounded and non-negative in each sector, and $2s>d(p-1)$, there exist a unique self-adjoint generator, a unitary evolution, and correlations of every finite order, for preparations with the moment of that order, on which two routes agree, and finite-mode calculations converge for increasing spaces of modes with dense union in the form domain. On a configuration of the geometry with a scale dimension the scalar equation and the first-order equation have one quadratic form, with the flat and the static gravitational equations as cases (III.06.C04, III.06.C05), and a scale mode restricted to it carries a phase factor (III.06.T04).

**Correlations.** For two species with a contact weight between them and a collective term independent of distance, the initial slope of the connected signal is the sum of the two contributions (III.10.T03); for Gaussian packets on the line and a constant contact weight, two distances determine both strengths (III.10.T04).

**Statistics and thermodynamics.** The equilibrium state has, in finite dimension and at positive temperature, the least free energy among all states, commuting or not. For modes without interaction, with energy linear in the occupation, the two occupation distributions follow from it, with a chemical potential, and the exchange symmetry of the sector; in an explicit interacting model of two bosonic modes the Bose law fails. In finite dimension, closed evolution keeps the spectrum and the entropy; an operation of one state space into itself that preserves the trace lowers the entropy of no state exactly when it preserves the identity; one contact with an uncorrelated reservoir in equilibrium satisfies $\Delta S_S\ge\beta Q$.

## Each branch at a glance

<!-- caption: Representation, domain and rules of each branch -->

| Branch (chapter) | Representation | Domain | Generator or transformation | Measurement rule | Statistical rule |
|---|---|---|---|---|---|
| labels (1) | an algebra with a state; its inner product space; commuting matrices; multiplication operators | finite dimension for joint labels; the domain of a multiplication operator | commuting families; the bracket of three generators; a scale action | weights of joint projections; weights of sets of values | — |
| one scalar system (2) | square-integrable functions | the domain of $-\nabla^2$, for bounded non-negative potentials; the common domain of position and momentum | $H=H_0+V$; the unitary group | means and variances in a state | — |
| measurement (3) | matrices with the trace | finite dimension | operations | weights $\mathrm{Tr}(\rho E)$; the projection update | the correspondence with probability (input); frequencies in repeated preparation |
| composites (4) | the tensor product | finite dimension | joint unitaries; operations on a part | local readings through the partial trace | — |
| identical systems (5) | the symmetric and the antisymmetric sector; occupations | vectors with finitely many particles | mode operators with their relations | number operators | sums over occupations with given weights |
| free and gauge fields (6) | modes; fields as indexed families | smeared fields; finite-particle vectors | the wave operator; the first-order operator; covariant derivatives | not treated in this chapter: the readings are those of chapters 3 and 10 | — |
| interacting fields (7, 10) | all numbers of bosons with a closed form | the form domain in each sector, for $2s>d(p-1)$ | the self-adjoint operator of the form; its unitary group | smeared correlations of finite order for prepared states | — |
| statistics (8) | density operators; traces over modes | where the trace converges | — | means in the equilibrium state | equilibrium weights (input); the exchange symmetry; a chemical potential |
| thermodynamics (9) | density matrices | finite dimension | unitaries; operations; a contact with a reservoir | energy and entropy as readings | inequalities for operations that preserve the identity and for one contact |

## Theorems, selections, inputs

<!-- caption: Standing of the principal statements -->

| Kind | Items |
|---|---|
| inputs | the correspondence of weight and probability, of which the trace rule for means is the form for expectations (III.03.I01); the sector of exchange (premise X3 of chapter 5); the equilibrium weights, with or without a chemical potential (premises E1 and E3 of chapter 8) |
| selections of a realization | the algebra and the state; finite dimension; the tensor product; the wave functional; the expansion of a field in modes; the response of the scalar field; the first-order relations; the connection and the response of the gauge field; the configuration of scale with its clock rate and spatial metric, and the torsion-free metric connection on it; the cross response and the phase rule of the two-mode model; the continuum data of the interacting model |
| conditions proposed here | exchange keeps the ray; the change at an outcome is an operation with the total weight $\mathrm{Tr}(P\rho)$; an outcome that is certain changes nothing; a reservoir that is uncorrelated and in equilibrium at the beginning of a contact |
| theorems, given the above | everything listed in the first section of this appendix, except the input named there |

## What is not shown

- **A construction from the two principles.** The theory is built here from an algebra with a state and selections; where the two principles reappear they describe an object already obtained.
- **A general classification of quantum numbers** with every kind of label placed.
- **Unbounded polynomial potentials**, the oscillator among them: the algebraic relations behind the equations of the means are for polynomial $V$, the evolution theorem is for bounded $V$, and only a constant $V$ satisfies both hypotheses (remark after III.02.T05). For a polynomial $V$ that is not constant the evolution and the equations of the means are not proved together here.
- **The inputs:** probability from dynamics; the sector from another property; equilibrium from dynamics.
- **Several dimensions** in the formal statements on position and momentum, beyond the commutators on differentiable functions.
- **Infinite dimension** for measurement, composition, entropy.
- **A necessary and sufficient criterion of entanglement** for mixed states in arbitrary finite dimension.
- **Interacting fermions.**
- **The case $2s\le d(p-1)$,** including two-particle contact in three dimensions with a second-order kinetic term.
- **A quantized gauge field;** sources for the gauge field.
- **Equivalence of all joint weights** of two descriptions; agreement with an independent statistical law (Paper IV, chapter 4).
- **The limit of a large box with interaction;** an attractive interaction; a general law of occupations with interaction (the two-mode example III.08.X01 shows only that the law without interaction fails).
- **A rate inequality for density matrices;** repeated contact with one reservoir.
- **A decision by observation between this theory and an established one.** The comparisons of Appendix O test equations whose form both share.

For each unformalized step that involves an unbounded operator, infinite dimension or a continuum field, the chapter or Appendix L gives the place of the written proof or states the gap.

## What Paper IV takes from this paper

Paper IV takes from this paper, as its main items, the free equations on a configuration of scale (III.06.C01, III.06.C02, III.06.C04, III.06.C05, III.06.T04) and the bound for the rate of place (III.02.T11), for the common origin of the kinematic, the static gravitational and the free quantum equations; the agreement of two routes under shared inputs (chapter 10) and the time average (III.03.T04), to be set against independent statistical laws; the equations of the means (chapter 2), for the comparison with classical mechanics; the case of a state and a quantity diagonal in one basis, common to classical and quantum statistics (chapters 3, 8); and the spectral types and the counting bound (chapter 1), for the comparison of discrete and continuous descriptions.
