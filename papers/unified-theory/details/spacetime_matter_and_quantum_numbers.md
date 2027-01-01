# Spacetime, matter and quantum numbers

**Results used.** For Appendix A.1 (One model for the kinematic branch, the static gravitational branch and free quantum propagation) the chapter uses I.02.F01, I.02.F02, I.09.C01 to I.09.C03, I.10.T01; II.02.C01, II.02.T06, II.03.T06 to II.03.T08; III.02.T07, III.02.T11, III.06.C01, III.06.C02, III.06.C04, III.06.C05, III.06.T04. It uses the readings of a branch (I.08.D03, I.08.C01, I.08.X02), the relation $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (II.02.T05), the wave functional and its relation of frequency and wave number (III.02.C01, III.02.T02), the force on a charge (II.07.T01), free fall (II.03.T02), the vector of two components (III.01.T06), and the classes of quantum numbers (chapter 1 of Paper III).

**The question on mass.** The question examined is whether two branches have distinct masses, that is, for real masses, whether $|m_i-m_j|>0$ for some pair. An answer needs an independently calibrated mass reading that responds to the frequency at rest; a reading that does not respond to the level at rest gives none (IV.01.X01).

**Premises of this chapter.**

- *(Q1) A branch of modes* with a relation $\omega(\mathbf k)$ depending on $|\mathbf k|$ only, twice differentiable at rest with $\omega''(0)\ne0$, and an action constant $a\ne0$.
- *(Q2) The force rule* (input): the rate of change of $a\mathbf k$ is the force; the rate of place of a packet is $\nabla_{\mathbf k}\omega$.
- *(Q3) Calibration:* one action constant, one characteristic constant and one reference of energy for the branches compared.

**Known results.** The relation $\omega^2=\omega_0^2+c^2|\mathbf k|^2$ with an energy proportional to the frequency and a momentum proportional to the wave number is that of de Broglie (1925); the inertia read from the second derivative of the frequency at rest is the effective mass of band theory; the statement that free fall does not read the mass is the classical universality of free fall.

## The readings and their constitutive relations

**IV.01.D01 (Definition, the readings; formal).**

| Reading | Taken from | Constitutive relation |
|---|---|---|
| phase | the argument of the wave, written $e^{-i\theta}$ | $d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x$: its rates in time and place are $\omega$ and $-\mathbf k$ |
| frequency and wave number | the rates of the phase | $E=a\omega$, $\mathbf p=a\mathbf k$ |
| charge | the rate of the wave number in a uniform electric field | $a\dot{\mathbf k}=q\mathbf E$ |
| mass (inertia at rest) | the acceleration of a packet at rest under a force | $m=a/\omega''(0)$ |
| rest energy | the frequency at rest | $E^{\rm rest}=a\,\omega(0)$, relative to a reference |
| a limiting rate $c$ | the limit of the rate of place at large wave numbers, where there is one; it is a bound only where no rate of place exceeds it | — |



None of these readings uses a relation between energy and mass. The mass is read as an inertia: by Q2, a force $\mathbf F$ changes the wave number at the rate $\mathbf F/a$, and the rate of place of a packet is $\nabla_{\mathbf k}\omega$; hence the acceleration of a packet at rest is $\omega''(0)\,\mathbf F/a$. *(Formal, for a relation in $|\mathbf k|$ alone with the derivative $u=\omega'$ and $u(0)=0$: that $\nabla_{\mathbf k}\omega=(u(|\mathbf k|)/|\mathbf k|)\,\mathbf k$, `radial_relation_gradient`; its derivative at rest and the acceleration, `radial_rate_of_place_derivative`, `rate_of_place_acceleration_at_rest`, `radial_acceleration_at_rest`; that $u(0)=0$ follows from Q1, by which $\omega$ is differentiable at $\mathbf k=0$ as a function of the vector, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable`.)*

**In the classes of the theory.** Frequency and wave number are readings tied to time and space: quantum characteristics of spacetime. Mass and rest energy are readings of the structure of matter. Charge is the coefficient of a coupling. The label of III.01.C03 and the weights of a scale action (III.01.C04) are further labels, of a representation; nothing in this chapter relates them to mass or charge.

## Mass from a spectral value

**IV.01.C01 (Conditional theorem, the square-root branch; restates I.08.C01; formal).** *(Proof: as for I.08.C01.)* For $\omega=\sqrt{c^2|\mathbf k|^2+\Omega^2}$ with $\Omega>0$ and $c>0$, under Q2: the rate of place is $c^2\mathbf k/\omega$, of magnitude below $c$; $\omega''(0)=c^2/\Omega$; hence

$$m=\frac{a\,\Omega}{c^2},\qquad E^{\rm rest}=m\,c^2,$$

and with a reference $C$ of energy, $E^{\rm rest}=C+mc^2$. *(Formal: `inertia_at_rest`, `rest_energy_from_second_derivative`, `rest_energy_with_reference` along one direction; `rate_of_place_space`, `rate_gap_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit` in any dimension, with the derivative $c^2/\Omega$ of the rate of place at rest, `sqrt_branch_rate_derivative_at_rest`, and the acceleration, `rate_of_place_acceleration_at_rest`; $m=a\Omega/c^2$ and the rest energy, `sqrt_branch_mass`; the magnitude below $c$, `sqrt_branch_rate_norm_below`.)*

The square-root relation, multiplied by $a$, is the relativistic relation of energy and momentum; the result is a consequence of that input alone. It expresses the fact that one constant $c^2$ multiplies $|\mathbf k|^2$ at rest and at large wave numbers alike. The constant $c$ belongs to the branch.

**IV.01.T01 (Theorem, a pair of distinct masses with the spectral difference preserved; formal).** For two branches of the form of IV.01.C01 with one $a$ and one $c$ (Q3):

$$m_1-m_2=\frac{a\,(\Omega_1-\Omega_2)}{c^2},\qquad m_1\ne m_2\ \text{exactly when}\ \Omega_1\ne\Omega_2 .$$

The map $\Omega\mapsto a\Omega/c^2$ from spectral values at rest to masses is of first degree: it preserves every difference up to the factor $a/c^2$. Branches with equal $\Omega$ have equal mass and may differ in charge or in other labels: degeneracy is allowed. *(Formal: `mass_difference_from_readings`, `mass_difference_from_rest_energies`, `M4_iff_positive_difference`, `mass_difference_preserved`, `sqrt_branch_along_unit`, `norm_sq_along_unit`; the inertia $a\Omega/c^2$ of a branch from $\omega''(0)=c^2/\Omega$, `deriv2_omegaC_zero`, and in any dimension `sqrt_branch_rate_derivative_at_rest`; and the reading at rest, `rest_energy_with_reference`.)*

The question is thus answered by a conditional statement: *given* two branches of the square-root form with different frequencies at rest and a common calibration, there is a pair of distinct masses, read as inertias, and the difference of the masses is the difference of the spectral values times a constant. Inertia and frequency at rest are two readings of one assumed function $\omega(\mathbf k)$, and the preserved difference is the linearity of the map: the statement is a consequence of the assumed form of the branch. The existence of two such branches in the theory is not derived here; the two species are assumed.

**IV.01.X01 (Counterexample: a rest level that carries no mass; restates I.08.X02; formal).** For the branch of the wave functional, $a\omega=b|\mathbf k|^2+V$, with $a\ne0$, $b\ne0$, the inertia is $a^2/(2b)$ for every level $V$. Two species with one $a$, one $b$, a common reference of energy and different $V$ have different rest energies and the same mass. *(Formal in any dimension: `quadratic_branch_any_dimension`, and for a radial rate of place `radial_rate_of_place_derivative`; along one direction of the wave number, with the value $V/a$ at rest: `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`; the rest energies $V$, different exactly when the levels are, `quadratic_branch_rest_energies`.)*

The example illustrates a caution of the theory: an arbitrary level carries no rest-mass label by itself. A map from energies to masses must be a reading that responds to the structure — here, the curvature of the branch at rest — and not a relabelling of levels.

**IV.01.T02 (Theorem, the exact condition for $E^{\rm rest}=mc^2$; formal).** *(Proof: Appendix M.5.)* *Conditions.* The reference of the energy is zero, and $c>0$ is the limit of the rate of place at large wave numbers. With the readings of mass, rest energy and limiting rate of IV.01.D01, $E^{\rm rest}=mc^2$ holds exactly when $\omega(0)\,\omega''(0)=c^2$: this is a condition on the relation at rest and at large wave numbers only, and not on the range between them. That $\omega^2$ be of first degree in $|\mathbf k|^2$ is sufficient and not necessary: $\omega=1+\ln\cosh k$ has $\omega(0)=\omega''(0)=1$, a rate of place below one that tends to one, and a square that is not of first degree. *(Formal: the equivalence, `rest_energy_mass_iff`; the sufficiency, `first_degree_sufficient`, with the coefficient $c$ as the limit of the rate of place, `sqrt_branch_rate_tends_to_bound`, `sqrt_branch_rate_norm_tends_to_bound`; the example, with the bound and the limit of its rate, `softRelation_rate_below_one_tends`, `softRelation_sq_not_first_degree`, `softRelation_rate`, `softRelation_second`, `softRelation_rate_below`, `softRelation_gap_tends`, `softRelation_rest_relation`.)*

## What a reading of energy does and does not fix

**IV.01.T03 (Theorem, the free zero and the lost sign; formal in part).** Let an energy $H$ be identified from a calibrated unitary group $e^{-itH/a}$. Adding a constant to $H$ shifts every level and changes no difference of levels: no zero of energy is fixed by the evolution of the rays (the group itself changes by a phase). The reading of second order, $-H^2/a^2$, is even in $H$ and does not distinguish $H$ from $-H$. *(Formal, on each level: `shift_leaves_gap`, `shift_is_phase_and_second_order_even`; for the eigenvectors of an operator $H$: `shift_moves_every_level`; for a bounded $H$ and its group: `shift_is_phase_of_group`, and that the rays do not change, `shift_leaves_rays`. For the group and the square of an unbounded $H$ by hand.)*

Hence a map to masses can preserve a spectral *difference*, whereas a spectral value needs a reference (Q3). For this reason the question is asked of a pair.

**IV.01.T04 (Theorem, free fall and the reading of mass; formal in part).** In a background of clock rates (premises G1 and G2 of Paper II: flat space, in which only the clock rate depends on the place; not the static configuration of IV.01.T06, in which the radial length changes too) the acceleration of a body does not contain its rest reading (II.03.T02). Hence free fall reads no mass: two species of different mass, with one common constant $c_*$, at the same place and with the same rate of place, have the same acceleration, and the pair of IV.01.T01 cannot be distinguished by free fall. Mass is read from the response to a known force that is not proportional to the mass, for example one force applied to each body at rest. In matrix form: bodies with different inertia $M$ and coupling $B$ and the same $M^{-1}B$ have the same acceleration. *(II.03.T02. Formal: the canonical equations from $H=N\varepsilon$, `free_fall_hamiltonian_gradients`; the acceleration, which does not contain the rest reading, `free_fall_acceleration_local`; `free_fall_universal_motion`, `free_fall_universal_motion_local`, `free_fall_universal`; the matrix form, `free_fall_criterion`; the application to the pair of IV.01.T01, `free_fall_does_not_distinguish_pair`. By reading: that mass is read from the response to a known force that is not proportional to the mass.)*

## A discrete label with its continuous object

**IV.01.T05 (Theorem; restates III.01.T06 and map 11 of chapter 2; formal).** *(Proof: as for III.01.T06.)* For two components a pure state corresponds to exactly one unit direction, the one along which the two-valued reading is $+1$ with certainty, and the state as a whole corresponds one-to-one to a vector of length at most one, with evolution $\dot r=b\times r$ for the generator $\tfrac12b\cdot\sigma$. *(III.01.T06; IV.02.T06, map 11. Formal: `dirMatrix_bracket`, `direction_state`, `dirMatrix_injective`, `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_reading`, `state_rate` for the evolution, `projection_vector_unit` and `state_purity` for the pure states; `state_posSemidef_iff`, with `state_hermitian` and `state_trace`, that the matrix of $r$ is a state exactly for $\lvert r\rvert\le1$.)*

The theorem concerns the label of a representation. It says nothing about phase, frequency, charge or mass.

## One model for the kinematic branch, the static gravitational branch and free quantum propagation

This subsection is the discussion of the results II.02.T06, II.03.T06 to II.03.T08, III.02.T11, III.06.C04, III.06.C05 and III.06.T04, with their consequence for quantum theory. The discussion without quantum theory is in the discussion of one geometric origin of the two branches in Appendix A.3 of Paper II, and is not repeated. Each assertion below carries its formula and the statement that supports it; the characterizations of the difficulties are those of the literature cited.

**IV.01.T06 (Theorem, the kinematic transformations, the static gravitational geometry and the free quantum equations from one model; formal in part).** Take the geometry of II.03.T06 on time, space and scale, with its two configurations (section E.11 gives the data), the reciprocal action of a change of scale of II.02.T06, and the phase of the model with its restriction to a configuration (I.10.T01). On each configuration let $G_f=c_*^2N_f^2\,dt^2-q_f$ and $Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta$. Then:

1. the hyperbolic transformations of the kinematic branch are the reciprocal action of scale, and the flat reference and the static gravitational family are the two configurations (II.03.T08);
2. the free scalar equation and the first-order equation, with the form $G_f$ of the configuration, are, under the premises F2 and F3 of Paper III, those of III.06.C01 and III.06.C02 on the flat configuration (in the Cartesian frame, with $c_*=1$) and their forms on the static family (III.06.C04, III.06.C05), the first-order equation there with the torsion-free metric connection of the frame, as III.06.C05 specifies;
3. on each configuration one quadratic form occurs three times: its temporal and radial part is preserved by the dual of the reciprocal action (II.03.T07), $Q_f$ is, up to its sign, the principal symbol of the scalar equation, and
$$\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I$$
for every covector $p$ (III.06.C05);
4. the covector of a wave on a configuration is identified with the restriction of the phase covector of the model, with the scale frequency: $\omega_{\rm eff}=\omega-\kappa f_t$, $k_{{\rm eff},i}=k_i+\kappa\,\partial_if$ (I.10.T01 and the remark after it), and a scale mode carries the factor $e^{i\kappa f}$ (III.06.T04).

*(Formal, in the statements named, whose conjunction the theorem is: for (1) `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`, `scale_configuration_profile`, and for the clock `scale_configuration_clock`; for (2) `static_scalar_coefficients`, and on the flat configuration `factorization_on_smooth_fields`, `smooth_first_order_solution_second_order`; for (3) `dual_reciprocal_form`, `frame_clifford_square`; for (4) `effective_dual_vector_on_graph`, `phase_factor_derivative`. By hand: the action and the scalar equation, the assembly of the static equation in four variables and the connection terms; and that $Q_f$ is the principal symbol.)*

**IV.01.P01 (Proposition, kinematics in spectral variables; assembled from the statements it cites).**

1. The two principles (I.02.F01, I.02.F02) are stated without a chart, a clock, a world line or a rate of place; time, space and scale are obtained under the conditions of I.09.C01 to I.09.C03.
2. The kinematic family is the action $u'=e^\sigma u$, $v'=e^{-\sigma}v$ on two readings; its parameter is a scale parameter, and the rate of place is the derived ratio $c_*\tanh\sigma$ (II.02.T06).
3. The basic quantities are the frequency, the wave number and the scale frequency, the components of the phase covector $(\omega,-\mathbf k,-\kappa)$ (I.10.T01).
4. The uncertainty relation holds in these variables, $\Delta x\,\Delta k\ge\tfrac12$ (III.02.T07 with $p=ak$), and is kept by every linear isometric correspondence that carries the two observables (III.02.T11 (4)).
5. For the rate laws $V=P/m$ and $V=c_*^2P/E$ and on the domains of III.02.T11, a rate of place determined exactly excludes a finite spread of place (III.02.T11 (3)).

*What a relativistic quantum equation uses of special relativity.* The free scalar equation $(c_*^{-2}\partial_t^2-\Delta+\mu^2)\phi=0$ and the first-order equation use the quadratic form $p_t^2/c_*^2-|\mathbf p|^2$ on phase covectors and a representation of its Clifford relations; these are the premises F2 and F3 of Paper III, chapter 6, with $\mu$ the rest term, from which III.06.C01 and III.06.C02 are derived, and the derivations use nothing else of special relativity.

*Special relativity takes exact kinematic quantities as basic, and this does not agree with the uncertainty relations.* The premise of the argument is the definition of a frame in special relativity by bodies at rest in it: each has a place and a rate of place equal to zero, both exact. For a branch with the rate $V=P/m$, $m>0$, and for the square-root branch with $c_*>0$ and a rest reading $\varepsilon_0>0$, with $a>0$ (III.02.T11),

$$\Delta Q\,\Delta V\ge\frac{a}{2m},\qquad\Delta Q\,\Delta V\ge\frac a2\Big\langle\frac{c_*^2\varepsilon_0^2}{E^3}\Big\rangle>0$$

where $Q$ is the place, $P$ the momentum, $V$ the rate of place and $m$ the inertia; in $A=1-2m/r$ below, $m$ is the length of II.03.C04. A rate determined exactly therefore excludes a finite spread of place: the body at rest by which a frame is defined is not described by any state of the quantum theory. A branch without a rest reading, or with another rate law, is outside this statement.

*The model does not make this presupposition.* By IV.01.P01 its kinematic family is defined by a scale parameter acting on readings, with no place or rate of a body in the definition; its basic quantities are the frequency and the wave number, the spectral variables of the quantum theory, with the scale frequency; the uncertainty relation is derived in them; and the two principles presuppose no fixed system of coordinates, the chart of II.03.T06 being that in which the data of one geometry are written.

*The model provides the geometric input of the quantum equations, and the same construction gives the equations on the gravitational configuration.* On the flat configuration, in the Cartesian frame and with $c_*=1$, the equations are those of III.06.C01 and III.06.C02. On the static family,

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0,\qquad A=1-\frac{2m}{r}$$

(III.06.C04), with the first-order equation of III.06.C05. The kinematic transformations, the static gravitational geometry and the free quantum equations, under F2 and F3 and with the connection of III.06.C05, are thus derived from one model and related by the identity of IV.01.T06 (3), valid for every covector. In the foundation of the quantum equations the definition of the kinematics by exact kinematic quantities is thus replaced by the action of a scale parameter on readings; the family of transformations and its invariant are kept, and are derived; the flat equations are recovered.

*A new element.* Two modes of scale frequencies $\kappa_1$, $\kappa_2$ carry on a configuration the relative factor $e^{i(\kappa_1-\kappa_2)f}$ (III.06.T04), which is one on the flat configuration, where $f=0$.

*The difficulties known in the literature*, see Busch (2008), Hegerfeldt (1998) and Haag (1955), fall into three classes.

<!-- caption: Difficulties of joining special relativity to quantum mechanics, and the model -->
| Difficulty | Class | Reason |
|---|---|---|
| time as a parameter, place as an operator | the premise is absent | the difficulty comes from the demand to treat time and place alike; in the model, under the conditions of I.09.C01 and I.09.C02, time is one ordered direction and space three directions, with distinct structures |
| strict localization and immediate spreading | the premise is absent | the contradiction is with one universal limiting speed; the constant $c_*$ is that of a branch (II.02.C01) |
| a frame defined by a body at rest | the premise is absent | III.02.T11; the family is defined by $\sigma$ acting on readings (II.02.T06) |
| the single-particle description | absent under a condition | for a free branch with a real spectral function the evolution $b(k)\mapsto e^{-it\omega(k)}b(k)$ of an amplitude keeps $\lvert b(k)\rvert$ at every $k$, hence the norm |
| the order of two measurements at a distance | absent under a condition | the condition is that the two operations commute, $MN=NM$; then the order does not enter, $\lVert MN\psi\rVert=\lVert NM\psi\rVert$ |
| the representation of the non-compact family on states; the theorem of Haag for interacting fields | further questions | not addressed by the results above |

In the first two rows no operator of time and no operator of place with further properties is constructed, and none is demanded. *(Formal, for the fourth row: `spectral_evolution_modulus`, and for the norm, the integral of $\lvert b(k)\rvert^2$, `evolved_amplitude_norm`.)*

*What the result does not address.* It does not address the law that selects the configuration, the action of matter on the geometry, or interacting fields.

## The equations of chapter 1, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $m=a/\omega''(0)$ | Q1, Q2 |
| $m=a\Omega/c^2$, $E^{\rm rest}=mc^2$ | the square-root branch; no additive constant in the frequency |
| $m_1-m_2=a(\Omega_1-\Omega_2)/c^2$ | two such branches; Q3 |
| $E^{\rm rest}=mc^2$ | exactly when $\omega(0)\,\omega''(0)=c^2$; Q1, Q2; the reference of the energy zero |
| $(\gamma_f^\alpha p_\alpha)^2=Q_f(p)\,I$ | F3 of Paper III; the two configurations of II.03.T06; every covector $p$ |

**The three kinds of statement distinguished.** *Mathematical lemmas:* IV.01.C01, T01 to T06, X01. *Model choices:* the square-root branch; the force rule; a common calibration; two species; for IV.01.T06, the premises listed after the table of IV.09.P01. *Observational evidence:* none used; no mass of any particle is computed or compared; differences of masses are compared in Appendix O.

## Conditions and open points of chapter 1

**Conditional.** The derivation of mass from the frequency at rest in the square-root branch is conditional (IV.01.C01).

**Representability alone.** This label (Appendix A.9) applies to the assignment of the readings to the classes of quantum numbers of the theory. A mapping identity does not establish a physical interpretation of mass.

**The kind of relation.** Between spectral values at rest and masses, in the square-root branch with a common calibration, there is an invertible correspondence of first degree; it is classed in chapter 9 as an equality of selected readings because it is a consequence of the assumed form of the branch. Outside that branch there is none in general (IV.01.X01).

**Not shown.**
- The law that selects the configuration of scale, the action of matter on the geometry, and interacting fields on a configuration.
- Two species derived and not assumed: why there are branches with different frequencies at rest.
- Phase, charge and mass read together in the branch that has the pair.
- A relation of the label of a representation, or of the weights of scale, to mass or charge.
- A mass gap: the question of this chapter concerns a distinct pair, not the exclusion of an interval of low energies.
