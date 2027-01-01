# Gravitation and electromagnetism

**This chapter is partial.** The table of the two static sectors and the statement on one static pair are obtained. Joint readings of matter and light under one protocol are obtained only in part, since a test needs a factor of lengths given independently. The conditions under which the two characteristic constants may be compared are collected here in one statement.

**Results used.** The chapter uses, from Paper II, the hyperbolic family and its constant (II.02.C01, II.02.T05), the field equations and the wave relation (II.06.C01, II.06.C02, II.06.T01, II.06.T06), the balances in a background of deformation with its scalar (II.07.C02), and free fall (II.03.T02).

**Known results.** The opposite signs of the static interaction of a scalar and of the electric sector (IV.06.T01) are the known difference between static forces carried by fields of even and of odd rank (Feynman, Morinigo and Wagner (1995), lecture 3); the comparison of the bending of a ray and of a slow body in one static background is classical.

## Two static sectors of one form

**IV.06.T01 (Theorem, sources, couplings and conservation in the two static sectors; formal in part).** *Conditions.* The coefficients $\rho_s>0$ and $K_s>0$ are constant, so that the equation for the scalar in section E.4 has no term $R_\sigma$; the space has three dimensions; the fields vanish at infinity and the energies are finite; the couplings $\gamma$ and $g_m$ are not zero; sources of one sign are compared, for the words *repel* and *attract* two separated round ones. The static scalar sector with its equation for $\sigma$, a static density of matter and the ray form the coupled model; letting the matter move — the force on a particle, the interaction energy of two sources and the slow body of IV.06.T03 — is a further step, in one constitutive model, and is not a law of force of gravitation. Under these conditions the two sectors compare as follows:

| quantity | electric sector (static) | scalar of deformation |
|---|---|---|
| field and equation | $\rho_s\nabla^2\psi=-\gamma\rho$ | $-K_s\nabla^2\sigma=g_m\rho_m$ |
| source and coupling | charge density $\rho$; $\gamma$ | mass density $\rho_m$; $g_m$ |
| conservation of the source | follows from the field equations (II.06.T01) | not given by the sector: in the coupled model matter is held fixed |
| force on a particle | $-\gamma q\nabla\psi$ | $+g_mm\nabla\sigma$ |
| static functional | $-\tfrac{\rho_s}2\lvert\nabla\psi\rvert^2+\gamma\rho\psi$ (minus the static Lagrangian; not an energy) | $\tfrac{K_s}2\lvert\nabla\sigma\rvert^2-g_m\rho_m\sigma$ (the energy) |
| energy on solutions | $+\tfrac{\rho_s}2\int\lvert\nabla\psi\rvert^2$, with $\psi$ fixed by its constraint | $-\tfrac{K_s}2\int\lvert\nabla\sigma\rvert^2$ |
| like sources | repel | attract |

The energy of two sources together is lower than that of the sources apart by $K_s\langle\nabla\sigma_1,\nabla\sigma_2\rangle$ in the scalar sector, and higher by $\rho_s\langle\nabla\psi_1,\nabla\psi_2\rangle$ in the electric sector.

*Proof.* On solutions, integrate by parts: $\int K_s|\nabla\sigma|^2=g_m\int\rho_m\sigma$, so the scalar energy is $-\tfrac{K_s}2\int|\nabla\sigma|^2$; for two sources the cross term is $-K_s\langle\nabla\sigma_1,\nabla\sigma_2\rangle$. In the electric sector the energy on solutions is $+\tfrac{\rho_s}2\int|\nabla\psi|^2$ (the field energy of II.06.T06 with $\mathbf Y=0$), with cross term $+\rho_s\langle\nabla\psi_1,\nabla\psi_2\rangle$. By the solutions of the two equations the cross terms are $-\frac{g_m^2}{4\pi K_s}$ and $+\frac{\gamma^2}{4\pi\rho_s}$ times $\iint\frac{f_1(\mathbf x)f_2(\mathbf y)}{|\mathbf x-\mathbf y|}\,d^3x\,d^3y$, with $f_1$, $f_2$ the two densities; for two separated round sources the integral is the product of their totals divided by the distance of their centres, so for totals of one sign the energy grows with the distance in the scalar sector and falls with it in the electric one. ∎ *(Formal: `interaction_from_stationarity`, `interaction_energy_scalar`, `interaction_energy_potential`, `electric_interaction_positive_energy`, `scalar_functional_completed`, `potential_functional_unbounded_below`; the integrals by parts, the conservation of the source, the force on a particle and the signs for like sources are by hand.)*

The two equations have one form. The opposite signs of interaction do not come from the sign of the gradient term, which enters the energy density positively in both sectors. In the scalar sector the source term is part of the energy and outweighs the gradient term; in the electric sector the potential is fixed by a constraint and the energy is the gradient term alone. (The electric functional of the table is not bounded below as a functional of $\psi$.)

**What is mapped and what is not.** Sources map to sources, couplings to couplings, field equations to field equations. The conservation of the source has no counterpart in the scalar sector: charge obeys continuity as a consequence of the field equations, while the scalar sector gives no law for its source. Hence the two sectors share a form; they are not shown to share an origin.

## The two characteristic constants

**IV.06.T02 (Theorem, the two constants are derived separately; formal in part).**

1. *Kinematic.* In a closed reciprocal family of transformations of the hyperbolic branch, for $\omega_0\ne0$ and $k\ne0$, $(\omega^2-\omega_0^2)/k^2$ is one constant $c_*^2$ (II.02.T05). The labels of the members are ratios of magnitude below $c_*$; this is a bound on a parametrization of that family.
2. *Electromagnetic.* For the generator functional with inertia $\rho_s>0$ and stiffness $H>0$, on the uniform branch without sources and for $\mathbf k\ne0$, plane waves with non-zero derived fields $\mathbf X$, $\mathbf Y$ exist exactly for $\omega^2=c_{\rm EM}^2|\mathbf k|^2$ with $c_{\rm EM}^2=H/\rho_s$ (II.06.C02). This constant is the rate of a wave of one branch; it is not a bound.

Neither derivation uses the other. *(II.02.T05, II.02.T03; II.06.C02. Formal: the entries of II.02.T05, `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `entry_d`, and the constant, `common_ratio`, `common_ratio_two_rest_frequencies`, `composite_diag`, `closure_gives_K`; for a stationary pair without sources the four equations, `stationary_pair_maxwell_form`, and for plane waves of its fields with real amplitudes and one phase the relation, `plane_wave_equations_iff_amplitudes`, `plane_wave_exists_iff`, also for components with different phases, `phased_wave_equations_iff_amplitudes`, `phased_wave_exists_iff`; for modes `dispersion`, `nonzero_amplitude_dispersion`, the existence of a transverse wave, `free_transverse_solves`, `free_scalar`, with derived fields that are not zero, `transverse_wave_fields_nonzero`; and the bound on the labels, `label_below_constant`, `label_bound`.)*

**IV.06.P01 (Proposition, the conditions under which the two may be compared; formal in part).** A statement "$c_{\rm EM}=c_*$" has a meaning when the following are given, and is then the matching condition $H/\rho_s=c_*^2$:

1. *shared clocks and lengths:* the frequency and wave number of the kinematic family and of the wave are read with one clock and one unit of length;
2. *one background:* both are taken where the clock rate and the factor of lengths are the same; if the free field of the generator and matter both enter in the form with the kinetic part divided by the clock rate and the stored part multiplied by it — whether light enters in that form is not decided — then with a clock rate $N$ a wave of the generator and a body have, in the reference time, the constants $N\sqrt{H/\rho_s}$ and $Nc_*$ (when these are read with local clocks, the factor $N$ cancels); the two constants depend on $N$ in the same way and are equal exactly under the matching condition;
3. *an independent calibration of the kinematic constant:* $c_*$ is fixed from a family of actions that is not the electromagnetic wave itself, for example from the relation $\omega^2=\omega_0^2+c_*^2k^2$ of a body with $\omega_0\ne0$.

Under these conditions, equality is a relation between constants of two branches that can hold or fail. It is not derived in the theory, and it is not required. *(Formal, of condition 2: `wave_constant_in_background`, from the relation of frequency and wave number with these coefficients, and `constants_equal_iff_matching`; for the body, the limit $Nc_*$ of a rate $N\,c_*^2k/\sqrt{c_*^2k^2+\Omega^2}$, `body_constant_in_background`, and that this is its rate of place, `body_rate_in_background`. The relation of the wave from the functional is by hand.)* The two may be linked by an explicit parameter-matching condition; no common origin of the two is shown, and none is assumed here.

A wave rate and a bound are different notions: the first is a property of one branch; the second, where it holds, is a property of the labels of one family. Even under the matching condition no universal bound on rates follows.

## Matter and light in one background

**IV.06.T03 (Theorem, one static pair reads both a ray and a slow body; formal in part).** *(Proof: Appendix M.5.)* In the background $\sigma$ of a centre, for small angles at the impact distance $b$: a ray in a medium with rate $c_0e^{-\lambda\sigma}$ is deflected by the angle $\lambda D$, and a slow body with rate of place $v$ and inertia $m_i>0$ by $g_mmD/(m_iv^2)$, both to first order in $\sigma$, with the same $D=\int\partial_\perp\sigma\,dl$ along the undeflected path. For every $\lambda$ and $g_m$ there is a static pair of factors that gives both readings, that of the body as the term in $1/v^2$ of its angle, which leads for small $v$ where $g_m\ne0$: the clock rate $N=e^{-\kappa\sigma/c^2}$ with $\kappa=g_mm/m_i$ and $c$ the constant $c_*$ of the energy relation of the body (it is not identified with the constant $c_0$ of the medium; the ray has the rate $c_0N/A$), and the factor of lengths $A=e^{(\lambda-\kappa/c^2)\sigma}$. The index of the ray is $A/N=e^{\lambda\sigma}$, and a body at rest has, to first order in $\sigma$, the acceleration $\kappa\nabla\sigma$. With this pair a body that passes with the rate $v$, $0<v<c$, is deflected, to first order in $\sigma$, by the angle $\big(\kappa/v^2+\lambda-\kappa/c^2\big)D$; where $\kappa\ne0$ the terms beside $\kappa D/v^2$ have, relative to it, the size $v^2|\lambda-\kappa/c^2|/|\kappa|$, and for $D\ne0$ they vanish exactly when $\lambda=\kappa/c^2$, that is, when $A=1$. *(Formal: `one_pair_reads_both`, for the index of the ray and the derivative of $-c^2\ln N$, which is the acceleration to first order in $\sigma$, `slow_body_acceleration_factor`, and `deflection_ratio`; with the factor of lengths, the canonical equations, that for $\dot{\mathbf p}$ at $\mathbf p=0$, `length_factor_hamiltonian_gradients`, the acceleration at rest $-c^2N\nabla N/A^2$, `acceleration_at_rest_with_length_factor`, and that its coefficient $\kappa e^{-2\lambda\sigma}$ differs from $\kappa$ by a term of first order in $\sigma$, so that the factor of lengths enters the acceleration at rest at second order only, `acceleration_at_rest_pair_of_factors`. By hand: the law of the ray, the two angles of deflection, the equation for $\dot{\mathbf p}$ at $\mathbf p\ne0$, and the angle at the rate $v$ with the pair.)*

Hence the two readings do not force a relation between the coupling of light and that of matter. A single geometry for all bodies requires that $\kappa=g_mm/m_i$ be common to them, which for $g_m\ne0$ means a common $m/m_i$; the two readings then *fix* the factor of lengths, where $D$ is known and not zero, to first order in $\sigma$ and exactly within the exponential form used here. A relation between $\lambda$ and $g_m$ is forced, at leading order for small $v$, only when the lengths are given independently, and the test is then $\lambda-\kappa/c^2$ against that factor. The factor $A$ is the same in every direction, while that of the static configuration of chapter 1 (IV.01.T06) is radial, and $\sigma$ is here the scalar of deformation and not the parameter of a change of scale; no relation between the two pairs is asserted. The ratio of the two angles, $\lambda m_iv^2/(g_mm)$ where $g_mD\ne0$, contains the rate of the body and is not a discrepancy in itself.

*Remark (the factor of lengths taken from the static configuration, proved by hand).* The static configuration of chapter 1 can serve as the factor that is given independently, if the background is identified with it, with the same clock and the same isotropic coordinates of place; this identification is a further premise. Its radial factor is first brought to an isotropic form. With $r=\varrho\,(1+w)^2$, $w=m_g/2\varrho<1$, where $m_g$ is the length parameter written $m$ in chapter 1, $dr/d\varrho=1-w^2$ and $1-2m_g/r=(1-w)^2/(1+w)^2$, so that

$$
N=\frac{1-w}{1+w},\qquad \frac{dr^2}{1-2m_g/r}+r^2d\Omega^2=A^2\,(d\varrho^2+\varrho^2d\Omega^2),\quad A=(1+w)^2,\qquad AN=1-w^2 .
$$

To first order in $m_g/\varrho$ this is $N=1-m_g/\varrho$, $A=1+m_g/\varrho$ and $AN=1$. The pair of IV.06.T03 has $AN=e^{(\lambda-2\kappa/c^2)\sigma}$. The comparison of the clock rates gives $\kappa\sigma/c^2=m_g/\varrho$, and that of the products, where $\sigma\ne0$, $\lambda=2\kappa/c^2$, both to first order; the ray is then deflected by $2\kappa D/c^2$, twice the part $\kappa D/c^2$ that the clock rate alone gives. Beyond the first order the exponential pair is not this configuration, since $AN=1-w^2$ there. Without the identification $\lambda$ and $\kappa$ remain independent.

**The standing of light in a region without matter.** The deflection of a ray where no matter is present is not, in the theory, evidence that a local field of spacetime acts on light there. In the model of IV.06.T03, with the contribution of the light to $\sigma$ neglected, the background is fixed by matter elsewhere through its equation, and the deflection is read from the assumed rate $c_0e^{-\lambda\sigma}$ (II.07.C02 for the dependence of the coefficients). Theorem IV.06.T03 concerns the values of two readings; it does not decide by what dependence these values arise.

**IV.06.T04 (Theorem, conditional as II.07.C02: exchange in the coupled model; restates II.07.C02; formal in part).** *(Proof: as for II.07.C02.)* With the coefficients of the electromagnetic generator depending on the scalar $\sigma$ alone, the energy that the field gives to the background is taken up by the scalar, and the momentum likewise with the opposite sign of the response; what leaves the field and the scalar is transferred to the charges and to matter; matter receives momentum at the rate $g_m\rho_m\nabla\sigma$ and energy at the rate $-g_m\rho_m\partial_t\sigma$ (the field and the scalar gain $g_m\rho_m\partial_t\sigma$, as the balance of section E.4 of *The equations of both sides* shows). *(II.07.C02. Formal for values at a point: `energy_balance_with_sources`, `momentum_balance_background`, `stress_divergence`, `scalar_stress_divergence`, `joint_momentum_balance`, `joint_balance_light_scalar`, `momentum_density_rate`; joined for functions of time and place, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`, `scalar_balances_of_function`, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`. By hand: as for II.07.C02.)*

Here the electromagnetic field and the scalar of deformation are coupled by an equation, and not merely compared.

## The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| the table of IV.06.T01 | static sources; uniform coefficients; the coupled model |
| $c_*$; $c_{\rm EM}$ | each in its own branch |
| $c_{\rm EM}=c_*$ | a matching condition; meaningful under IV.06.P01 |
| one pair $(N,A)$ for a ray and a slow body | static background; small angles; slow bodies, at leading order for small $v$; $m/m_i$ common |

**The three kinds of statement distinguished.** *Mathematical lemmas:* IV.06.T01 to T04. *Model choices:* the scalar sector with matter held fixed; a ray in a medium of rate $c_0e^{-\lambda\sigma}$; the constants $\lambda$, $g_m$, whose values are not determined. *Observational evidence:* none used (comparisons are in Appendix O of Papers II, III and IV).

## Conditions and open points of chapter 6

**Representability alone.** This label (Appendix A.9) applies to the conditions of comparison (IV.06.P01).

**The kind of relation.** The two static sectors have a common form. For the two constants no relation is shown, and a matching condition is optional. For matter and light in one background the relation is representability of two readings by one pair of factors, which, in the setting of IV.06.T03, is available for every $\lambda$ and $g_m$ and so tests nothing by itself.

**Not shown — the open part of this chapter.**
- Joint readings of matter and light under one protocol with a factor of lengths given independently.
- Anything beyond static sources, small angles and slow bodies.
- A common origin of the two sectors, or of the two constants.
- A law for the source of the scalar sector.
