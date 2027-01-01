# Constitutive relations and readings with units

**Original forms used.** The first principle is read as an *abstract constitutive relation*: intrinsic response parameters constrain the outcome of an action. Different structures may share the same charge or mass.

**Proven results taken from other chapters.** This chapter uses the definition of a reading and of equivalent readings (I.01.D04).

**Choices introduced in this chapter.** (i) The readings of Appendix A.8 (Three readings: rest energy, mass, charge) are taken on a branch of modes with a spectral relation $\omega(\mathbf k)$ that depends on $\lvert\mathbf k\rvert$ only and is twice differentiable at rest with $\omega''(0)\neq0$. (ii) The rule that a force changes $a\mathbf k$ at its own rate is an input for every branch except that of the wave functional (Paper III), where it is derived for the means. (iii) Two spectral relations are used: the square-root relation, which is an input, and the quadratic relation, a chosen example.

**Notation.** $G$ is a structure, $J$ a response. $C(G,J)=0$ is a constitutive relation; $q_a=O_a(G,J)$ a reading on its solutions. $a$ is the action constant of a branch, $\omega(\mathbf k)$ its spectral relation. The frequency and the wave number are the pair of the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$ (chapters 10 and 12). The *rate of place* of a packet is defined as $\nabla_{\mathbf k}\omega$. No velocity is taken as a basic quantity.

## Constitutive relation and reading

**I.08.D01 (Definition).** A *constitutive relation* is a relation $C(G,J)=0$ between a structure and a response. The abstract constitutive relation $AG=BG$, with $A$ independently defined as a response or measurement map and $B$ a fixed parameter, is the case $C(G,J)=J-BG$ with $J=AG$. A *reading* is a map $q_a=O_a(G,J)$ on the solutions. 

An example is scalar elasticity, where $G$ is a strain, $A$ assigns to a strain the stress measured, and $B$ is multiplication by the modulus; $AG=BG$ is the law of the material.

**I.08.T01 (Theorem; formal).** Let the set of values of the response be non-empty. A response factors through a reading $r$, that is, there is a map $Q$ with $\mathrm{resp}(x)=Q(r(x))$ for every state, exactly when states with the same value of $r$ give the same response.

*Proof.* If the response factors, equal readings give equal responses. Conversely define $Q$ on the values of $r$ by the response of any state with that value; the hypothesis makes this well defined. ∎ *(Formal: `response_factors_iff`.)*

**I.08.X01 (Example; formal).** A reading need not be one-to-one: two different pairs of integers have the same sum. Distinct structures may share a reading, and a further reading may separate them. *(Formal: `reading_not_injective`.)*

## Units and calibration

**I.08.D02 (Definition).** A *unit* of a reading is a positive factor by which its value is divided. Fixing it by setting the reading to one on a reference solution on which it is positive is its *calibration*.

**I.08.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. For *a reading with a fixed zero* (mass, charge, a difference of energies), the ratio to a non-zero reference does not depend on the unit.
2. For *a reading with a free zero* (energy), the ratio of two different values depends on the zero. The ratio of differences $(E-E_0)/(E_1-E_0)$, with $E_1\ne E_0$, depends neither on the zero nor on the unit. Two references are therefore needed.
3. A power law $q_1=k\,q_2^{\,p}$ between positive readings keeps its form under changes of the two units, with the constant multiplied by $u_2^{\,p}/u_1$: the constant carries units.
4. If $q_1=k_{12}q_2$ and $q_2=k_{23}q_3$ hold on a class of solutions, then $q_1=k_{12}k_{23}\,q_3$.

*(Formal: `calibrated_reading_unit_free`, `ratio_depends_on_zero`, `ratio_not_shift_invariant`, `affine_reading_invariant`, `power_law_constant`, `power_law_constant_rpow`, `conversion_constants_compose`. That among measurable relations with one multiplicative constant exactly the power laws keep their form under every change of units is a standard result on functional equations; it is cited from Aczél (1966) and is not formalized.)*

When two readings are calibrated independently, the value of a constant relating them is a quantity to be measured. It is a prediction only where the theory derives it.

<!-- keep: 9 -->

## Three readings: rest energy, mass, charge

For a branch with spectral relation $\omega(\mathbf k)$ and action constant $a\neq0$:

**I.08.D03 (Definitions; none uses a relation between energy and mass).**

- The *rest energy* is $E^{\mathrm{rest}}=a\,\omega(0)$, up to an additive constant $C$.
- The *inertia at rest*, or mass, is $m=a/\omega''(0)$: a force $\mathbf F$ changes the wave number at the rate $\mathbf F/a$, and the rate of place of a packet is $\nabla_{\mathbf k}\omega$; hence a packet at rest is accelerated by $\omega''(0)\,\mathbf F/a$ *(formal: `packet_acceleration`, the chain rule; `packet_acceleration_at_rest`, with the second derivative at rest taken as $\omega''(0)$ times the identity, which follows from the dependence on $\lvert\mathbf k\rvert$ only: for the rate of place $f'(\lvert\mathbf k\rvert)\,\mathbf k/\lvert\mathbf k\rvert$ with $f'(0)=0$ and $f''(0)=\omega''(0)$, `radial_rate_derivative_at_rest`, `packet_acceleration_at_rest_radial`; that this rate is the gradient of $f(\lvert\mathbf k\rvert)$, `radial_relation_gradient`; that $f'(0)=0$ follows because $\omega$ is differentiable at $\mathbf k=0$ as a function of the vector, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable`)*. *At rest* names the point $\mathbf k=0$ of the branch. The two readings are the value and the curvature of the branch there; the curvature is fixed by the branch on every neighbourhood of that point, so that the readings describe the structure of the branch at its zero of wave number (I.20.X01) and do not assume a mode or a packet whose wave number or rate of place is exactly zero.
- The *charge* $q$ is read from the response to a field: $a\,\dot{\mathbf k}=q\,\mathbf E$.

| Reading | What fixes its unit | Reference | Degeneracy |
|---|---|---|---|
| rest energy | the units of $a$ and of frequency | a zero and a unit: fixed up to the additive constant $C$ | two species with one rest level and different inertia have one rest energy and different masses |
| mass | the units of $a$, frequency and length | a unit only; it does not depend on $C$ | branches with equal action constant and equal $\omega''(0)$ have equal mass and may differ in charge |
| charge | only the product $q\mathbf E$ is read: the unit of charge is fixed together with that of the field | a unit only; signed; a neutral solution cannot be the reference | equal charge with different mass or rest energy is not excluded |



Three calibrations are independent: one action constant, one reference for the zero of energy, and one unit of charge with the field.

**I.08.C01 (Conditional theorem; formal).** *(Proof: Appendix M.9.)* In the square-root branch $\omega=\sqrt{c^2\lvert\mathbf k\rvert^2+\Omega^2}$ with $\Omega>0$, the frequency at rest, $c>0$, and with the force rule as input:

1. the rate of place is $c^2\mathbf k/\omega$; it stays below $c$ in size, and $c$ is the bound it approaches at large wave numbers;
2. $\omega''(0)=c^2/\Omega$, hence $m=a\,\Omega/c^2$ and $E^{\mathrm{rest}}=C+mc^2$;
3. for two such branches with one $a$, one $c$ and one reference $C$: $m_1-m_2=a(\Omega_1-\Omega_2)/c^2$, and the masses differ exactly when the rest energies differ.

*(Formal: `inertia_at_rest`, `rate_gap`, `mass_difference_from_readings`, `rate_of_place`, `rate_below`, `rate_gap_tends_to_zero`, `rest_energy_with_reference`, `mass_difference_preserved`, `rate_of_place_space`, `rate_gap_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit`; in any dimension the derivative $c^2/\Omega$ of the rate of place at rest, `sqrt_branch_rate_derivative_at_rest`, the mass and the rest energy, `sqrt_branch_mass`, and that the size of the rate of place tends to $c$ at large wave numbers, `sqrt_branch_rate_norm_tends_to_bound`, and stays below $c$, `sqrt_branch_rate_norm_lt`.)*

In this paper the square-root relation is an input; its derivation from a scalar action, under a condition on the action, is not given here. In the hyperbolic branch of chapter 12 the relation is derived: $\omega^2-c_*^2k^2$ is kept (I.12.T02), so a mode with the frequency $\Omega$ at rest has $\omega^2=\Omega^2+c_*^2k^2$ in every other description of the family (II.02.T05), and $c$ is then the constant $c_*$ of the family. The absence of an additive constant in the frequency is an input: neither the inertia nor the bound depends on such a constant. The square-root relation, multiplied by the action constant, has the form of the relativistic relation between energy and momentum, when $a\omega$ and $a\mathbf k$ are read as these: the relation between rest energy and mass is contained in that input, and the theorem makes it explicit. It expresses that one constant $c^2$ multiplies $\lvert\mathbf k\rvert^2$ in the relation, at rest and at large wave numbers alike. Since a reading of energy has a free zero (I.08.T02), the rest energy is meaningful relative to the reference in which the relation has no additive constant. The constant $c$ is the bound of the rate of place *in this branch*. No universal bound is asserted.

**I.08.X02 (Counterexample, a rest level that carries no mass; formal).** For the branch $a\omega=b\lvert\mathbf k\rvert^2+V$ with $a\ne0$, $b\ne0$, the inertia is $a^2/(2b)$ whatever the level $V$. Two species with one action constant $a$, one $b$, a common reference of energy and different $V$ have different rest energies and the same mass. *(Formal in any dimension: `quadratic_branch_any_dimension`; along one direction of the wave number, with the value $V/a$ at rest: `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`; that $a\omega$ at rest is $V$, and that different levels give different rest energies with one reference, `quadratic_branch_rest_energy_levels`.)*

A proportionality between rest energy and mass is thus a property of a branch and is not assumed: it holds in the square-root branch with reference $C=0$ and fails in the quadratic branch. The conversion of differences of energy into differences of mass therefore requires independently calibrated rest branches.

## The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $C(G,J)=0$; $q_a=O_a(G,J)$ | the solutions of the relation |
| $\mathrm{resp}=Q\circ r$ | exactly when equal readings give equal responses |
| $(E-E_0)/(E_1-E_0)$ | invariant under change of zero and of unit; $E_1\ne E_0$ |
| $m=a/\omega''(0)$ | a branch twice differentiable at rest with $\omega''(0)\ne0$; the force rule |
| $E^{\mathrm{rest}}=C+mc^2$ | shown for the square-root branch; not a relation between rest energy and mass in the quadratic branch, where species with different $V$ and one $b$ have one mass (I.08.X02) |
| $a\,\dot{\mathbf k}=q\,\mathbf E$ | the response of a branch to a field; fixes the product $q\mathbf E$ |

## Conditions and open points of chapter 8

**Conditional results.** The relation between rest energy and mass, and the statement that the masses differ exactly when the rest energies differ, hold in the square-root branch with one action constant, one bound and one reference (I.08.C01).

**Representability alone.** Writing a law as $AG=BG$ with $B$ fixed represents it as a constitutive relation; it does not derive the law. The value of a constant that carries a unit is a quantity to be measured, except where the theory derives it.

**Missing steps.**
- Reading phase, charge and mass together in one branch is not done here, and it is open in Paper IV as well (chapter 1).
- For charge against mass or energy no proportionality is stated.
- The table of Appendix A.8 (Three readings: rest energy, mass, charge) is assembled by hand from the formal statements cited; it is not itself a formal statement.
