# Matter–field coupling

**Results used.** The chapter uses the Euler–Lagrange equation (II.04.T02); the field equations, continuity and the balance of field energy (II.06.C01, II.06.T01, II.06.T06); and the relation of work and kinetic energy (II.05.T02).

**Premises of this chapter.**

- *(C1) The particle realization of the source term.* For a particle of charge $q$ at the place $\mathbf r(t)$, the source functions of chapter 6 are $\rho=q\,\delta(\mathbf x-\mathbf r)$, $\mathbf C=q\,\dot{\mathbf r}\,\delta(\mathbf x-\mathbf r)$, $\mathbf M=0$, and the interaction term of the functional E1 becomes
$$L_{\rm int}=q\big(\mathbf A_s(\mathbf r,t)\cdot\dot{\mathbf r}-\Phi(\mathbf r,t)\big),\qquad\Phi=\gamma\psi,\ \mathbf A_s=\gamma\mathbf a .$$

- *(C2) A law for matter.* The particle has a Lagrangian $L_m(\mathbf r,\dot{\mathbf r})$ of its own before the interaction is added; for the mechanics of chapter 5, $L_m=\tfrac12m|\dot{\mathbf r}|^2$. Its form is not fixed by the coupling.

*The separate treatment.* Under C1 and C2 the matter has a law of its own and the field is discussed apart from it; the balances of this chapter are written for that division, which is part of the premises and is not asserted beyond them. What the division does not affect is the joint balance (II.07.T04).

The rate $\dot{\mathbf r}$ enters only through C1: it is the reading of the transport of the particle in the source data. It is not a basic descriptor of the coupling.

**Notation.** The quantities $u$, $\mathbf P$ are as in II.06.T06. The vector $\mathbf g=\epsilon_s\,\mathbf E\times\mathbf B$ is the momentum density of the field and $T_{ij}=\epsilon_s\big(E_iE_j-\tfrac12\delta_{ij}|\mathbf E|^2\big)+\kappa^{-1}\big(B_iB_j-\tfrac12\delta_{ij}|\mathbf B|^2\big)$ its stress. In terms of the generator these are $\mathbf g=-\rho_s\mathbf X\times\mathbf Y$ and $T_{ij}=\rho_s(X_iX_j-\tfrac12\delta_{ij}|\mathbf X|^2)+H(Y_iY_j-\tfrac12\delta_{ij}|\mathbf Y|^2)$.

**Known results.** The force of II.07.T01 has the form of the Lorentz force, and the balances of momentum and energy of field and charges are those of classical electrodynamics Jackson (1999); the growth of the field energy of a shrinking charge (II.07.X01) is the classical problem of the self-energy of a point charge.

## The force on a charge

**II.07.T01 (Theorem, the force law; formal).** *Conditions.* The term $-\partial L_m/\partial\mathbf r$ on the left is present when $L_m$ depends on the place. Under C1 and C2 the Euler–Lagrange equation of the particle is

$$\frac{d}{dt}\frac{\partial L_m}{\partial\dot{\mathbf r}}-\frac{\partial L_m}{\partial\mathbf r}=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big).$$

For $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the left side is $m\ddot{\mathbf r}$. The fields are taken of class $C^1$ at the place of the particle: its own field is excluded (Appendix A.7 (Matter and field together)).

*Proof.* $\partial L_{\rm int}/\partial\dot r_i=qA_{s,i}$ and $\frac{d}{dt}A_{s,i}(\mathbf r(t),t)=\partial_tA_{s,i}+\dot r_j\partial_jA_{s,i}$; $\partial L_{\rm int}/\partial r_i=q(\dot r_j\partial_iA_{s,j}-\partial_i\Phi)$. Hence
$$\frac{\partial L_{\rm int}}{\partial r_i}-\frac{d}{dt}\frac{\partial L_{\rm int}}{\partial\dot r_i}=q\big[-\partial_i\Phi-\partial_tA_{s,i}+\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})\big],$$
and $\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})=(\dot{\mathbf r}\times(\nabla\times\mathbf A_s))_i$. With the dictionary E2 this is $q(\mathbf E+\dot{\mathbf r}\times\mathbf B)_i$. ∎ *(Formal: the derivatives of $L_{\rm int}$, `coupling_rate_derivative`, `coupling_place_derivative`; the Euler–Lagrange equation of $L_m+L_{\rm int}$ holds exactly when the equation of the statement does, `euler_lagrange_iff_force_law`; for $L_m=\tfrac12m|\dot{\mathbf r}|^2$, `kinetic_lagrangian_partial_derivatives`, `euler_lagrange_kinetic_iff_force_law`, `kinetic_lagrangian_gradient`; the steps, `rate_along_history`, `force_law_along_history`, `lagrange_expression`, `lorentz_form`.)*

This has the form of the Lorentz force. It was obtained from the coupling term of the functional and the Euler–Lagrange equation; no transformation between descriptions was used. The term of the functional that introduces the source data into the field equations also gives the force on the matter: the two are one coupling, read from two sides.

**II.07.T02 (Theorem, the power; formal).** The part $q\,\dot{\mathbf r}\times\mathbf B$ does no work: $\mathbf F\cdot\dot{\mathbf r}=q\,\mathbf E\cdot\dot{\mathbf r}$. For $L_m=\tfrac12m|\dot{\mathbf r}|^2$, $\frac{d}{dt}\tfrac12m|\dot{\mathbf r}|^2=q\,\mathbf E\cdot\dot{\mathbf r}$. *(II.05.T02. Formal: `lorentz_power`, `particle_energy_rate`, `kinetic_energy_rate`; with the force inserted, `charged_particle_kinetic_rate`.)*

This force depends on the rate and has no potential of the kind used in chapter 5; it is the case mentioned after II.05.X01.

## Momentum of the field

**II.07.T03 (Theorem, the balance of field momentum; formal).** On solutions of the four equations of II.06.C01 with constant coefficients and $\mathbf M=0$,

$$\partial_tg_i-\partial_jT_{ij}=-\big(\rho\,\mathbf E+\mathbf C\times\mathbf B\big)_i .$$

*Proof.* $\partial_t\mathbf g=\epsilon_s(\partial_t\mathbf E\times\mathbf B+\mathbf E\times\partial_t\mathbf B)$. Insert $\epsilon_s\partial_t\mathbf E=\kappa^{-1}\nabla\times\mathbf B-\mathbf C$ and $\partial_t\mathbf B=-\nabla\times\mathbf E$:
$$\partial_t\mathbf g=-\mathbf C\times\mathbf B-\kappa^{-1}\mathbf B\times(\nabla\times\mathbf B)-\epsilon_s\mathbf E\times(\nabla\times\mathbf E).$$
For any field $\mathbf V$, $-[\mathbf V\times(\nabla\times\mathbf V)]_i=\partial_j\big(V_iV_j-\tfrac12\delta_{ij}|\mathbf V|^2\big)-V_i\nabla\cdot\mathbf V$. With $\nabla\cdot\mathbf B=0$ and $\epsilon_s\nabla\cdot\mathbf E=\rho$ the statement follows. ∎ *(For uniform coefficients. Formal: `momentum_balance_fields`, for differentiable fields on time and space that satisfy the four equations; at a point, `momentum_density_rate`, `stress_divergence`, `momentum_balance`.)*

The momentum density and the stress are a choice, made here: adding to both a pair that cancels in the balance changes the split, not the exchange term. With this choice $T$ is symmetric, so, up to its flux through the boundary, the moment of momentum of the field about a point balances with the moment of the exchange term (this is neither formalized nor a numbered statement).

## Matter and field together

**II.07.T04 (Theorem, the joint balances for particles; formal in part).** *Conditions.* In (4) the support of each charge, connected or not, lies during the time considered wholly inside $\Omega$ or wholly outside its closure, and the sums run over the charges inside; a bounded $\Omega$ has a piecewise smooth boundary, and the fields are of class $C^1$ up to it. Let particles $a$ with energies $K_a(\mathbf p_a)$, rates $\dot{\mathbf r}_a=\partial K_a/\partial\mathbf p_a$ and charges $q_a$ obey $\dot{\mathbf p}_a=q_a(\mathbf E+\dot{\mathbf r}_a\times\mathbf B)$, with the source data of C1, and let the fields solve the four equations of II.06.C01 with these sources and constant coefficients; for charges of an extended rigid shape (statement 4) the source data are $\rho=\sum_aq_aw_a(\mathbf x-\mathbf r_a)$ and $\mathbf C=\sum_aq_a\dot{\mathbf r}_aw_a(\mathbf x-\mathbf r_a)$ with fixed normalized profiles $w_a$, without rotation, internal current or moment density, and the fields in this law are averaged with the same profile. For point charges the fields in (2) and (3) are fields regular at the particle, the singular field of the particle itself being excluded (II.07.X01); for them (2) and (3) give the rates of gain in that regular field, and that these rates are the whole loss of the field is stated only for extended charges, with the averaged fields. Here $\mathbf p_a$ is the kinetic momentum $\partial L_m/\partial\dot{\mathbf r}$, not the canonical one, which is $\mathbf p_a+q_a\mathbf A_s$, with $\mathbf A_s$ averaged with the same profile for an extended charge. Then:

1. the source data satisfy continuity identically;
2. $\dot K_a=q_a\,\dot{\mathbf r}_a\cdot\mathbf E$: each particle gains energy at the rate at which the field loses it in II.06.T06;
3. each particle gains momentum at the rate at which the field loses it in II.07.T03;
4. for charges of a fixed extended shape, in a region $\Omega$ that contains the support of each charge wholly or not at all (for profiles without bounded support, on all of space with convergent integrals and vanishing flux at infinity),
$$\frac{d}{dt}\Big[\int_\Omega u\,dV+\sum_aK_a\Big]=-\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS,\qquad\frac{d}{dt}\Big[\int_\Omega g_i\,dV+\sum_ap_{a,i}\Big]=\int_{\partial\Omega}T_{ij}n_j\,dS .$$

*Proof.* (1) $\partial_t\delta(\mathbf x-\mathbf r(t))=-\dot{\mathbf r}\cdot\nabla\delta(\mathbf x-\mathbf r)$. (2) $\dot K=\partial_{\mathbf p}K\cdot\dot{\mathbf p}=\dot{\mathbf r}\cdot q(\mathbf E+\dot{\mathbf r}\times\mathbf B)$. (3) and (4): integrate II.06.T06 and II.07.T03 over $\Omega$; $\int\mathbf C\cdot\mathbf E\,dV=\sum_aq_a\dot{\mathbf r}_a\cdot\mathbf E$ and $\int(\rho\mathbf E+\mathbf C\times\mathbf B)dV=\sum_a\dot{\mathbf p}_a$, the fields being averaged over the shape of each charge. ∎ *(Formal: `lorentz_power`, `particle_energy_rate`, `particle_total_energy_rate`, for the rates of one particle; statement 1 for charges of fixed extended shapes with differentiable profiles, `extended_charge_continuity`, `extended_charges_continuity`. Statement 1 for point charges, against test functions, `point_charges_continuity_weak`. By hand: the reading of the rates in (2) and (3) as the losses of the field, and the integrals of (4).)*

**Signs and boundary flux.** $\mathbf P\cdot\mathbf n$ is the energy leaving $\Omega$ per unit area and time; $T_{ij}n_j$ is the momentum entering. If the fields fall off so that both surface integrals vanish in the limit of a large sphere, the total energy and the total momentum of matter and field are constant. Statement 2 holds for any $K(\mathbf p)$: the joint balance does not depend on the law of inertia of the matter.

**II.07.X01 (Example: the limit of a point depends on the background; formal in part).** A charge at rest of Gaussian shape of standard deviation $w$ has, for uniform $\rho_s>0$, in its own static field on all of space ($\psi\to0$ at infinity, $\mathbf B=0$), the field energy $\gamma^2q^2/(8\pi^{3/2}\rho_sw)$: finite for every $w>0$ and, for $\gamma q\ne0$, unbounded as $w\to0$. Statement 4 is therefore restricted to extended charges; for point charges in a uniform background the integral of $u$ has no meaning, and the statement holds only for the mutual terms of different charges (by polarization, for smooth charges; the point limit is not proved here). *(The value is derived in Appendix M and confirmed numerically. Formal, the value from the radial integral and its growth: `gaussian_charge_energy`, `gaussian_charge_energy_unbounded`. By hand: the reduction of the field energy to that integral (Appendix M.8), and the clause on point charges and mutual terms.)*

**II.07.C01 (Conditional theorem, matter as a charged wave; formal at a point).** Let $a>0$ and $b>0$ be two constants of the wave (its action constant and its kinetic coefficient) and let $V_0$ be a real potential. Let matter be a complex wave $\psi_m$ with the covariant derivatives $\mathcal D_t=\partial_t+\tfrac{iq}a\Phi$, $\boldsymbol{\mathcal D}=\nabla-\tfrac{iq}a\mathbf A_s$, obeying $ia\,\mathcal D_t\psi_m+b\,\boldsymbol{\mathcal D}^2\psi_m-V_0\psi_m=0$, with $n=|\psi_m|^2$, $\rho=qn$, $\mathbf C=q\,\tfrac{2b}a\mathrm{Im}(\psi_m^*\boldsymbol{\mathcal D}\psi_m)$, and for the joint balances with the field let $\mathbf M=0$. On solutions with $\psi_m$ of class $C^3$, potentials $\Phi$, $\mathbf A_s$ of class $C^2$ and $V_0$ of class $C^1$:

$$\partial_tu_m+\nabla\cdot\mathbf S_m=\mathbf C\cdot\mathbf E+n\,\partial_tV_0,\qquad\partial_tg_{m,i}+\partial_jT^m_{ij}=(\rho\mathbf E+\mathbf C\times\mathbf B)_i-n\,\partial_iV_0,$$

with $u_m=b|\boldsymbol{\mathcal D}\psi_m|^2+V_0n$, $\mathbf S_m=-2b\,\mathrm{Re}\big((\mathcal D_t\psi_m)^*\boldsymbol{\mathcal D}\psi_m\big)$, $\mathbf g_m=a\,\mathrm{Im}(\psi_m^*\boldsymbol{\mathcal D}\psi_m)$ and $T^m_{ij}=2b\,\mathrm{Re}\big((\mathcal D_i\psi_m)^*\mathcal D_j\psi_m\big)-\delta_{ij}\tfrac b2\nabla^2n$. (The stress of the wave is written with the sign convention opposite to that of the field: $\partial_tg_{m,i}+\partial_jT^m_{ij}$.) Added to II.06.T06 and II.07.T03, these balances show that the energy of field and wave is conserved locally when $\partial_tV_0=0$, and their momentum when $\nabla V_0=0$. *(Proof: Appendix M.8. Formal: `wave_number_balance`, `wave_energy_balance`, `wave_momentum_balance`; the commutators of the covariant derivatives are hypotheses.)*

The force density on the wave has the form of II.07.T01, now for densities and not for a point. The wave is used here as a classical field of matter; no quantum reading of it is used in this paper.

## A background of deformation

**II.07.C02 (Conditional theorem; coefficients that depend on states; formal at a point).** Let $\rho_s$ and $H$ depend on time and place only through finitely many states $\xi$ of the deformation, differentiably, with $\gamma$ constant; let the states be differentiable and be held fixed when E1 is varied in $\mathbf a$ and $\psi$, and let the fields be a classical solution of the equations so obtained. Put $R_\xi=\tfrac12(\partial_\xi\rho_s)|\mathbf X|^2-\tfrac12(\partial_\xi H)|\mathbf Y|^2$. With $\mathbf M=0$:

$$\partial_tu+\nabla\cdot\mathbf P=-\sum_\xi R_\xi\,\partial_t\xi-\mathbf C\cdot\mathbf E,\qquad\partial_tg_i-\partial_jT_{ij}=+\sum_\xi R_\xi\,\partial_i\xi-(\rho\mathbf E+\mathbf C\times\mathbf B)_i .$$

If the only such state is a scalar $\sigma$ of deformation, of class $C^2$, obeying the equation $-K_s\nabla^2\sigma=g_m\rho_m+R_\sigma$, with $K_s>0$ a constant stiffness, $\rho_m$ a given density of matter and $g_m$ its coupling, then with $u_\sigma=\tfrac{K_s}2|\nabla\sigma|^2$, $\mathbf P_\sigma=-K_s\partial_t\sigma\nabla\sigma$ and $S_{ij}=K_s(\partial_i\sigma\partial_j\sigma-\tfrac12\delta_{ij}|\nabla\sigma|^2)$:

$$\begin{aligned}\partial_t(u+u_\sigma)+\nabla\cdot(\mathbf P+\mathbf P_\sigma)&=-\mathbf C\cdot\mathbf E+g_m\rho_m\partial_t\sigma,\\ \partial_tg_i-\partial_j(T_{ij}-S_{ij})&=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i-g_m\rho_m\partial_i\sigma .\end{aligned}$$

*(Proof: Appendix M.8. Formal, for values at a point: `energy_balance_with_sources`, `momentum_balance_background`, `stress_divergence`, `scalar_stress_divergence`, `joint_momentum_balance`, `joint_balance_light_scalar`, `energy_flux_divergence`, `momentum_density_rate`. The time derivative of the density of energy, `field_energy_density_rate`; the chain rule through the states that turns the coefficient terms into $R_\xi$, `coefficient_rates_through_states`; for the scalar, the product rule for the stress, `scalar_stress_product_rule`, and the rate of $u_\sigma$ with the divergence of $\mathbf P_\sigma$, `scalar_energy_rates`. Joined for functions of time and place, at a point: the balances of the field in $\mathbf X$ and $\mathbf Y$, with its equations as hypotheses, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`; the equality $\partial_t\nabla\sigma=\nabla\partial_t\sigma$, `scalar_mixed_derivatives`, and the balances of the scalar, `scalar_balances_of_function`; the addition of the balances of field and scalar, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`. By hand: the equations of the field with varying coefficients from the functional, and the rewriting of the balances of the field in $\mathbf E$, $\mathbf B$, $\mathbf C$ by the dictionary E2.)*

The same response $R_\xi$ exchanges energy through the rate of the state in time and momentum through its rate in place, with opposite signs. When $\sigma$ is the only variable state, no term with $R$ remains in the joint balance: the scalar takes up what the field gives to the background. The scalar sector is stated for a fixed distribution of matter and a scalar without dynamics of its own in time; moving matter is not treated here.

## When the system is closed

**II.07.P01 (Proposition, conditions for a closed system).** The equations of this chapter and of chapter 6 specify a system in which the fields and the motion are to be solved for together when:

1. *a law for matter is given* — $L_m$ or $K(\mathbf p)$ in C2, regular, so that its equations determine the accelerations; the coupling does not supply this law;
2. *the source data are functions of the state of matter* as in C1, so that continuity holds identically (II.07.T04 (1)) and is not an extra condition;
3. *the charges are extended* as in II.07.T04, or only mutual terms are kept, with the regular field at each particle prescribed (II.07.X01);
4. *no further state of the background varies*, or those that do have independent equations of their own (II.07.C02);
5. *data are given*: the fields and the states of matter at one time, the fields satisfying $\nabla\cdot\mathbf E=\rho/\epsilon_s$ (for a coefficient that varies in place, $\nabla\cdot(\epsilon_s\mathbf E)=\rho$) and $\nabla\cdot\mathbf B=0$ at that time, with conditions at the boundary or at infinity; $\mathbf B$ is at that time the curl of a field on the whole region, as the representation by a generator requires (that is, its flux through every closed surface in the region vanishes, which on a contractible region follows from $\nabla\cdot\mathbf B=0$).

Then the unknowns are $(\mathbf a,\psi)$ up to the replacement of II.06.T03 (on a region where every curl-free field is a gradient, Appendix A.6 (The equations of chapter 6, with their domains and conditions)), $(\mathbf r_a,\mathbf p_a)$, and the states of the background that vary; the equations are the two sourced equations, which with continuity satisfy one differential identity corresponding to that replacement, and the equations of motion. Existence and uniqueness of solutions of this coupled system are not proved here.

With prescribed source data the field equations, with compatible data at one time and boundary conditions under which the flux $\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS$ of the difference of two solutions vanishes, fix the fields (Appendix A.6 (The equations of chapter 6, with their domains and conditions)); on smooth sources they impose locally only continuity: it is necessary by II.06.T01, and conversely the two equations with a curl give $\partial_t(\epsilon_s\nabla\cdot\mathbf E-\rho)=-(\partial_t\rho+\nabla\cdot\mathbf C)$ and $\partial_t(\nabla\cdot\mathbf B)=0$, so that under continuity the two divergence equations hold at all times when they hold at one (that the two equations with a curl have a smooth solution locally, for smooth sources and smooth data, is the standard theorem on linear symmetric hyperbolic systems and is used here without proof); boundary data can add an integral condition, such as the total charge fixed by the flux of $\mathbf E$. These assertions, that the fields are fixed and that locally only continuity is imposed, are by hand and are not formalized.

## The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dot{\mathbf p}=q(\mathbf E+\dot{\mathbf r}\times\mathbf B)$ | C1, C2; $L_m$ independent of the place; a point charge with no moment; fields of class $C^1$ at its place |
| $\partial_tg_i-\partial_jT_{ij}=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i$ | solutions of chapter 6; constant coefficients; $\mathbf M=0$ |
| joint balances with boundary fluxes | extended charges, each wholly inside or wholly outside the region |
| balances with $R_\xi$ | coefficients depending on place and time through states only; $\mathbf M=0$ |

**Signs.** The right sides of II.06.T06 and II.07.T03 are the negatives of the losses of the field; those of II.07.T04 (2), (3) are the gains of the matter. For $\mathbf M=0$ and extended charges they are equal and opposite, term by term, when the terms of the field are integrated over the charge.

**Units.** The unit of $u$ is the joule per cubic metre, that of $\mathbf P$ the watt per square metre, that of $\mathbf g$ the newton second per cubic metre, and that of $T$ the pascal.

## Conditions and open points of chapter 7

**Conditional.** The balances of field and charged wave together (II.07.C01), the balances in a background of deformation, and those of field and scalar together (II.07.C02) are conditional.

**Representability alone.** The conditions of a closed system (II.07.P01) are a list of what must be supplied; that they suffice for existence and uniqueness is not shown.

**Not shown.**
- A moment density $\mathbf M\ne0$ in the momentum balance and in a background.
- A scalar of deformation with its own dynamics in time.
- The moment of momentum of an extended charge, which needs the turning of the charge about its centre.
- Self-force and radiation reaction of one charge.
- One geometry for matter and for light: not claimed (Appendix A.3 (Conditions and open points of chapter 3)).
- The behaviour of the coupled system under the transformations of chapter 2. With $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the system of matter and field is not expected to preserve its form under the hyperbolic or the shear family (this is not shown here, and for the hyperbolic family it depends on the relation of $c_{\rm EM}$ to $c_*$, which is not assumed); a law for matter of the hyperbolic branch, $K(\mathbf p)=\sqrt{c_*^2|\mathbf p|^2+\varepsilon_0^2}$, is admitted by II.07.T04 and is not examined further.
- A complete formalization of the joint balances: the balances of the field for constant coefficients are formal (II.06.T06, II.07.T03), those of the matter at a point; their sum and the integrals over space are not formalized.
