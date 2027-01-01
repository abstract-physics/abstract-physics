# Classical fields and electromagnetism

**The standing of the field here.** In the theory the electromagnetic field is a reading of a deformation, namely of the order of a generator in a selected sector. The source functions $\rho$, $\mathbf C$, $\mathbf M$ are data of the state of matter at the selected scale. The equations of this chapter are relations between the field and these data; they are not read as a production of one by the other.

**Results of Paper I used.** The chapter uses the field as an indexed family with a field strength and the two identities of a field strength (I.07.T03), the stationarity of an action functional (as in II.04.T02), and evolution with a generator and its conserved readings (I.06).

**Premises of this chapter.** 

- *(E1) The functional.* For a vector generator $\mathbf a$ and a scalar $\psi$,
$$\mathcal S_{\rm EM}[\mathbf a,\psi]=\int\Big[\frac{\rho_s}{2}|\partial_t\mathbf a+\nabla\psi|^2-\frac H2|\nabla\times\mathbf a|^2+\gamma\big(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot(\nabla\times\mathbf a)\big)\Big]dV\,dt,$$
with constants $\rho_s>0$ (inertia of the generator), $H>0$ (stiffness), $\gamma\ne0$ (conversion), and given source functions $\rho$, $\mathbf C$, $\mathbf M$. The requirement is $\delta\mathcal S_{\rm EM}=0$.
- *(E2) The dictionary.* $\mathbf X=\partial_t\mathbf a+\nabla\psi$, $\mathbf Y=\nabla\times\mathbf a$; $\mathbf E=-\gamma\mathbf X$, $\mathbf B=\gamma\mathbf Y$; $\epsilon_s=\rho_s/\gamma^2$, $\kappa=\gamma^2/H$.

The functional E1 is one mathematical realization, not a new universal variational principle. The functional, its linear coupling and the dictionary are constitutive choices. No field equation of established electromagnetism is among the premises. In the variables of the dictionary, with $\Phi=\gamma\psi$, $\mathbf A_s=\gamma\mathbf a$ it is identically $\int\big[\tfrac{\epsilon_s}2|\mathbf E|^2-\tfrac1{2\kappa}|\mathbf B|^2-\rho\Phi+\mathbf C\cdot\mathbf A_s+\mathbf M\cdot\mathbf B\big]$, the standard action of the electromagnetic field with sources. The field equations are therefore contained in the choice of E1, as the equations of any variational theory are in its functional. The theory adds the reading: $\mathbf a$ is a generator of deformation with an inertia $\rho_s$ and a stiffness $H$, and the electric and magnetic fields are its rate and its rotation.

**Notation.** $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$. A *mode* is a field of the form $f_0\,e^{\mathbf k\cdot\mathbf r+st}$, for which $\nabla f=\mathbf kf$ and $\partial_tf=sf$.

**Known results.** The four equations of II.06.C01 have the form of Maxwell's equations Maxwell (1865), and the functional from which they are obtained is the standard action of the electromagnetic field in other variables; the balance of II.06.T06 is the theorem of Poynting (1884). A standard account is Jackson (1999).

## The two identities

**II.06.T02 (Theorem, the field identities; formal).** For every $\mathbf a$ and $\psi$ of class $C^2$ and constant $\gamma$, with no equation assumed,

$$\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B .$$

*Proof.* $\nabla\cdot(\nabla\times\mathbf a)=0$. $\nabla\times\mathbf E=-\gamma\nabla\times(\partial_t\mathbf a+\nabla\psi)=-\partial_t(\gamma\nabla\times\mathbf a)$, because the curl of a gradient vanishes and the derivatives commute. ∎ *(Formal, for $\mathbf a$ and $\psi$ of class $C^2$ on time and space: `magnetic_divergence_zero`, `faraday_identity`; for modes, `div_fieldB`, `curl_fieldE`, with no hypothesis; in general form `potential_closed`: for commuting additive maps $D_i$ and $F_{ij}=D_iP_j-D_jP_i$, the cyclic sum $D_iF_{jk}+D_jF_{ki}+D_kF_{ij}$ vanishes.)*

These are the homogeneous equations. They are properties of the representation by a generator and hold also for histories that are not stationary.

**II.06.T03 (Theorem, the freedom of the representation; formal in part).** The replacement $\mathbf a\to\mathbf a+\nabla\chi$, $\psi\to\psi-\partial_t\chi$ leaves $\mathbf X$, $\mathbf Y$ and hence $\mathbf E$, $\mathbf B$ unchanged. For $\rho$ and $\mathbf C$ of class $C^1$ the functional E1 changes under this replacement by $\gamma\int(\rho\,\partial_t\chi+\mathbf C\cdot\nabla\chi)=-\gamma\int\chi\,(\partial_t\rho+\nabla\cdot\mathbf C)$ plus boundary terms: for $\chi$ of compact support the functional is unchanged for every such $\chi$ exactly when the source data obey continuity (II.06.T01); for other $\chi$, under continuity, it changes by a boundary term. *(Formal: `representation_freedom`, for functions on time and space with $\chi$ of class $C^2$; for modes, `genX_representation`, `genY_representation`, `fields_representation`; the change of the integrand of the functional, `lagrangian_change_under_representation`, and for $\chi$ of compact support the change of the functional, `functional_change_under_representation`, and its vanishing exactly under continuity, `functional_unchanged_iff_continuity`. For every $\chi$ of class $C^2$, with the functional over a box of time and space: the change with its boundary term, `functional_change_on_box`, which vanishes when $\chi$ vanishes on the faces, `functional_change_on_box_vanishing_boundary`. The boundary term for a region of another shape is by hand.)*

## The two sourced equations

**II.06.T04 (Theorem, the first variation and stationarity; formal in part).** For $\mathbf a$ and $\psi$ of class $C^2$, $\rho$ and $\mathbf C$ continuous and $\mathbf M$ of class $C^1$, and for variations $\delta\psi$, $\delta\mathbf a$ whose boundary terms vanish,

$$\delta\mathcal S_{\rm EM}=\int\Big(\big[-\rho_s\nabla\cdot\mathbf X-\gamma\rho\big]\delta\psi+\big[-\rho_s\partial_t\mathbf X-H\nabla\times\mathbf Y+\gamma\,\mathbf J_{\rm eff}\big]\cdot\delta\mathbf a\Big)dV\,dt,$$

and $\delta\mathcal S_{\rm EM}=0$ for all such variations exactly when

$$-\rho_s\nabla\cdot\mathbf X=\gamma\rho,\qquad\rho_s\partial_t\mathbf X+H\nabla\times\mathbf Y=\gamma\,\mathbf J_{\rm eff}.$$

*Proof.* $\delta_\psi\mathbf X=\nabla\delta\psi$, $\delta_\psi\mathbf Y=0$; $\delta_{\mathbf a}\mathbf X=\partial_t\delta\mathbf a$, $\delta_{\mathbf a}\mathbf Y=\nabla\times\delta\mathbf a$. Insert and integrate by parts, using $\mathbf u\cdot(\nabla\times\mathbf w)=\mathbf w\cdot(\nabla\times\mathbf u)-\nabla\cdot(\mathbf u\times\mathbf w)$. The terms discarded are
$$\partial_t\big[\rho_s\mathbf X\cdot\delta\mathbf a\big]+\nabla\cdot\big[\rho_s\,\delta\psi\,\mathbf X+H\,\mathbf Y\times\delta\mathbf a-\gamma\,\mathbf M\times\delta\mathbf a\big].$$
The converse follows by the argument of II.04.T02. ∎ *(Formal, for general fields and variations of class $C^2$ with compact support: the first variation, `field_first_variation`, from `generatorX_variation`, `fieldCurl_variation`, `integralZero_curl_pairing`; the converse step, `continuous_eq_zero_of_integral_mul_eq_zero`; stationarity exactly when the two equations hold at every point, `field_stationary_iff`. For a field mode and a variation mode: `density_expansion`, `firstVariationGeneral_eq`, `stationary_iff`. The formula for other variations whose boundary terms vanish is by hand.)*

**II.06.C01 (Conditional theorem, the Maxwell form; formal).** For a stationary pair $(\mathbf a,\psi)$ under the regularity of II.06.T04, with $\rho_s$, $H$, $\gamma$ constant:

$$\nabla\cdot\mathbf E=\rho/\epsilon_s,\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E .$$

*Proof.* The second and third are II.06.T02. Multiply the first equation of II.06.T04 by $\gamma/\rho_s$ and the second by $\gamma/H$ and use the dictionary. ∎ *(Formal: for a pair that is stationary under variations of class $C^2$ with compact support, `stationary_pair_maxwell_form`; from the two sourced equations, `maxwell_form`, for $\mathbf a$ and $\psi$ of class $C^2$; for modes, `first_field_equation`, `fourth_field_equation`, `four_equations`.)*

These have the form of Maxwell's equations with a total effective source, when $\epsilon_s$ and $\kappa$ are identified with the measured electric and magnetic constants of established electromagnetism and $\rho$, $\mathbf J_{\rm eff}$ with total charge and current. That identification is outside the derivation. Of the four, two are identities of the representation and two are conditions of stationarity. The formal statements reflect this division: the two identities, the second and the third equation, are proved for every pair of class $C^2$, with no condition of stationarity.

## Continuity

**II.06.T01 (Theorem, continuity as a consequence of the sourced equations; formal).** If the two sourced equations hold, with $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$, then

$$\partial_t\rho+\nabla\cdot\mathbf C=0 .$$

*Proof.* Take the divergence of the second sourced equation: $\rho_s\partial_t(\nabla\cdot\mathbf X)=\gamma\nabla\cdot\mathbf C$, since the divergence of a curl vanishes. With the first, $-\gamma\partial_t\rho=\gamma\nabla\cdot\mathbf C$, and $\gamma\ne0$. ∎ *(Formal: `continuity_of_sources_class_two`, for $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$ on time and space; `continuity_of_sources`, for $\mathbf a$, $\psi$ of class $C^3$ and $\mathbf M$ of class $C^2$; for modes, `continuity`; in general form `Dynamics.source_conserved`: for an antisymmetric field strength and commuting additive maps, the source defined by its divergence has divergence zero. In integrated form, with no interchange of derivatives: `interval_continuity`, for an interval of the line, where the content changes at the rate of the flux through the two ends; `chain_continuity`, for a chain of cells.)*

The step uses the interchange of $\partial_t$ and $\nabla$ (for fields of a class in which it holds, for instance $\mathbf X$ of class $C^2$) and the constancy of $\rho_s$, $H$, $\gamma$. The part $\nabla\times\mathbf M$ of the effective source drops out identically, so that the statement constrains only $\rho$ and $\mathbf C$.

Continuity is a condition on the source data: the two sourced equations have no solution for data that violate it. It is not an equation of motion for matter.

## Waves

**II.06.C02 (Conditional theorem, the uniform source-free linear branch; formal).** For solutions $\mathbf E$, $\mathbf B$ of class $C^2$ of the four equations of II.06.C01 with constant coefficients and $\rho=\mathbf C=\mathbf M=0$:

$$\nabla^2\mathbf E-\epsilon_s\kappa\,\partial_t^2\mathbf E=0,\qquad\nabla^2\mathbf B-\epsilon_s\kappa\,\partial_t^2\mathbf B=0,\qquad\epsilon_s\kappa=\rho_s/H .$$

A plane wave with frequency $\omega$, wave vector $\mathbf k$ and non-zero amplitude exists exactly when

$$\omega^2=c_{\rm EM}^2\,|\mathbf k|^2,\qquad c_{\rm EM}^2=\frac H{\rho_s}=\frac1{\epsilon_s\kappa};$$

its amplitudes satisfy $\mathbf k\cdot\mathbf E_0=0$ and $\omega\mathbf B_0=\mathbf k\times\mathbf E_0$.

*Proof.* Take the curl of the third equation of II.06.C01 and insert the fourth: $\nabla\times\nabla\times\mathbf E=-\epsilon_s\kappa\,\partial_t^2\mathbf E$; and $\nabla\times\nabla\times\mathbf E=\nabla(\nabla\cdot\mathbf E)-\nabla^2\mathbf E$ with $\nabla\cdot\mathbf E=0$. The argument for $\mathbf B$ is the same. For a plane wave the equation is $(|\mathbf k|^2-\epsilon_s\kappa\,\omega^2)\mathbf E_0=0$. The amplitude relation is the third equation evaluated on the wave. Conversely, when the relation holds, a non-zero $\mathbf E_0$ orthogonal to $\mathbf k$ with $\omega\mathbf B_0=\mathbf k\times\mathbf E_0$ solves the four equations (for $\mathbf k=0$ and $\omega=0$, a constant field). ∎ *(Formal: the wave equations for fields of class $C^2$, `wave_equations_of_maxwell_form`, `wave_equations_fields_class_two`, and for $\mathbf a$, $\psi$ of class $C^3$, `wave_equations_generator`, `wave_equations_fields`; for modes, `wave_equation_E`, `wave_equation_B`, `dispersion`, `nonzero_amplitude_dispersion`, `planeWave_amplitudes`, `epsS_mul_kappa`, `free_transverse_solves`, `free_scalar`, `transverse_fields`; for plane waves $\mathbf E_0\cos(\mathbf k\cdot\mathbf r-\omega t)$, $\mathbf B_0\cos(\mathbf k\cdot\mathbf r-\omega t)$ as fields, the four equations in the amplitudes, `plane_wave_equations_iff_amplitudes`, and the existence of amplitudes that are not both zero exactly under the relation, the constant field at $\omega=0=\mathbf k$ included, `plane_wave_exists_iff`. For a plane wave whose components have different phases (a complex amplitude), $\mathbf E_c\cos\theta+\mathbf E_s\sin\theta$ and $\mathbf B_c\cos\theta+\mathbf B_s\sin\theta$ with $\theta=\mathbf k\cdot\mathbf r-\omega t$: the four equations hold exactly when the parts in the cosine and in the sine each satisfy the relations of the amplitudes, `phased_wave_equations_iff_amplitudes`, and such a wave exists exactly under the relation, `phased_wave_exists_iff`.)*

**What the constant is.** The constant $c_{\rm EM}$ is fixed by the two constants of the functional, that is, by the ratio of stiffness to inertia of the generator, or equivalently by the two static responses. It is the characteristic constant of *this* branch. The relation $\omega^2=c_{\rm EM}^2|\mathbf k|^2$ is the limiting form $\omega_0\to0$ of the relation in II.02.T05 (3); that $c_{\rm EM}$ equals the constant $c_*$ of a kinematic family of chapter 2 is an identification between two branches, not a consequence of either. In this uniform linear branch the phase rate and the packet rate both equal $c_{\rm EM}$; the front rate is not derived here, and with dispersion the rates can differ.

**II.06.T05 (Theorem, the equations with sources as wave equations; formal).** *(Proof: Appendix M.8.)* *Conditions.* The two sourced equations of II.06.T04 are assumed. Under the condition $\rho_s\partial_t\psi+H\nabla\cdot\mathbf a=0$ on the representation,

$$\rho_s\partial_t^2\mathbf a-H\nabla^2\mathbf a=\gamma\,\mathbf J_{\rm eff},\qquad\frac1{c_{\rm EM}^2}\partial_t^2\psi-\nabla^2\psi=\frac{\gamma\rho}{\rho_s}.$$

*(Formal: `sourced_wave_equations`, for $\mathbf a$ and $\psi$ of class $C^2$ on time and space; for modes, `sourced_vector_equation`, `sourced_scalar_equation`. That the condition can be attained by II.06.T03 is not part of the statement; it requires a solution of a wave equation and is not formalized.)*

## Energy and its flux

**II.06.T06 (Theorem, the balance of field energy; formal).** On solutions of the four equations of II.06.C01 with constant coefficients,

$$\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff},\qquad u=\frac{\epsilon_s}2|\mathbf E|^2+\frac{|\mathbf B|^2}{2\kappa},\qquad\mathbf P=\frac{\mathbf E\times\mathbf B}{\kappa}.$$

In terms of the generator, $u=\frac{\rho_s}2|\mathbf X|^2+\frac H2|\mathbf Y|^2\ge0$ and $\mathbf P=-H\,\mathbf X\times\mathbf Y$.

*Proof.* $\nabla\cdot(\mathbf E\times\mathbf B)=\mathbf B\cdot(\nabla\times\mathbf E)-\mathbf E\cdot(\nabla\times\mathbf B)=-\mathbf B\cdot\partial_t\mathbf B-\kappa\epsilon_s\,\mathbf E\cdot\partial_t\mathbf E-\kappa\,\mathbf E\cdot\mathbf J_{\rm eff}$, by the third and fourth equations. Divide by $\kappa$; the first two terms are $-\partial_tu$. ∎ *(Formal: the balance with its product rules, for differentiable fields on time and space, `energy_balance_fields`; $u\ge0$, `energyDensity_nonneg`; $u$ and $\mathbf P$ in terms of the generator, `kinetic_density`, `distortion_density`, `energy_flux`; for the values of the fields and of their derivatives at a point, `Electromagnetism.energy_balance`, `energy_flux_divergence`, `energy_balance_with_sources`.)*

The flux $\mathbf P$ is fixed, up to a field of divergence zero, by the requirement that the rate of $u$ on solutions be a divergence plus the exchange term. The right side is the exchange with the source data. Integration over a region gives

$$\frac{d}{dt}\int_\Omega u\,dV+\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS=-\int_\Omega\mathbf E\cdot\mathbf J_{\rm eff}\,dV .$$

With no source and no flux through the boundary the field energy is constant. The integrated form is by hand.

## The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\nabla\cdot\mathbf B=0$, $\nabla\times\mathbf E=-\partial_t\mathbf B$ | every $\mathbf a$, $\psi$ of class $C^2$ |
| $\nabla\cdot\mathbf E=\rho/\epsilon_s$, $\nabla\times\mathbf B=\kappa\mathbf J_{\rm eff}+\epsilon_s\kappa\partial_t\mathbf E$ | stationary pairs; constant $\rho_s$, $H$, $\gamma$; variations with vanishing boundary terms |
| $\partial_t\rho+\nabla\cdot\mathbf C=0$ | necessary for the source data |
| $\omega^2=c_{\rm EM}^2\lvert\mathbf k\rvert^2$ | no sources; uniform coefficients; linear |
| $\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff}$ | solutions; constant coefficients |

**Variable coefficients.** If $\rho_s$ and $H$ vary in space, with $\gamma$ constant, the same variation gives $\nabla\cdot(\epsilon_s\mathbf E)=\rho$ and $\nabla\times(\mathbf B/\kappa)=\mathbf J_{\rm eff}+\partial_t(\epsilon_s\mathbf E)$; this is not formalized.

**Data and uniqueness.** For given source data obeying continuity, the fields are fixed by their values at one time, which must themselves satisfy $\nabla\cdot\mathbf E=\rho/\epsilon_s$ and $\nabla\cdot\mathbf B=0$. On all of space the argument by the total energy uses a condition at infinity, and without one the balance of II.06.T06 on balls whose radius shrinks at the rate $c_{\rm EM}$ gives uniqueness, since $|\mathbf P|\le c_{\rm EM}\,u$; on a bounded region it suffices to have conditions on its boundary under which the flux of the difference of two solutions through the boundary vanishes. Uniqueness for the source-free problem follows from II.06.T06, since the difference of two solutions with the same data has an energy that is zero at one time and constant. The pair $(\mathbf a,\psi)$ is fixed only up to the replacement of II.06.T03, on a region where every curl-free field is a gradient. *(Formal, the bound $|\mathbf P|\le c_{\rm EM}\,u$: `flux_le_speed_mul_energy`. The arguments for uniqueness are by hand.)*

**Units and signs.** With the dictionary above, $\mathbf a$ is a length and $\psi$ a length squared over time; $\mathbf E$ is measured in volts per metre and $\mathbf B$ in tesla. The sign convention is contained in $\mathbf E=-\gamma\mathbf X$.

## Conditions and open points of chapter 6

**Conditional.** The Maxwell form depends on E1, E2 and constant coefficients (II.06.C01). Waves with the constant $c_{\rm EM}$ are derived in the uniform source-free linear branch (II.06.C02).

**Representability alone.** This is the status of the identification of $\epsilon_s$, $\kappa$ with measured responses, and of $\rho$, $\mathbf J_{\rm eff}$ with total charge and current.

**Not shown.**
- That E1 follows from the core forms of the deformation theory. It does not follow from them: it is a selected realization.
- The formal statements on general fields are for generators of class $C^2$ on all of time and space, with the derived fields (and $\mathbf M$) also of class $C^2$ for continuity and the wave equations. The first variation and stationarity (II.06.T04) are formal for variations of class $C^2$ with compact support, with the difference of the functional between the varied pair and the pair in place of the functional; the statements on plane waves are formal for components with arbitrary amplitudes and phases; the existence of the action integral is not formalized.
- Phase, packet and front rates in a dispersive medium.
- A law of evolution for the source data: chapter 7.
- A comparison of $c_{\rm EM}$ with a measured speed: the identification of the two constants is used as a calibration in Appendix O and is not tested there.
- How the equations of this chapter behave under the transformations of chapter 2; the transformation of $\mathbf E$, $\mathbf B$ is not derived in this paper.
