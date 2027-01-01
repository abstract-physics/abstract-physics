# Classical mechanics

**Results of Paper I and of chapters 3 and 4 used.** The equation of motion of this chapter is that obtained from the stationary action in II.04.T03, and its canonical form is a case of II.04.T01. The chapter uses the reading of inertia at rest of a branch (I.08.D03, I.08.C01) and the energy reading with a clock rate, $H=N\varepsilon$ (premise G1 of chapter 3); for Appendix A.5 (Orbits in the static family) it uses the static family (II.03.C04).

**Premises of this chapter.**

- *(M1) Configurations and histories.* A configuration is a point $q$ of $\mathbb R^n$ (the places of the bodies together); a history is a twice differentiable map $t\mapsto q(t)$.
- *(M2) The inertial response.* The response of a body to a history is $m\,\ddot q$, with $m>0$ constant; for several bodies, $m_a\ddot{\mathbf x}_a$ for each, and the formulas below are written with one $m$ for brevity, $|p|^2/2m$ standing for $\sum_a|\mathbf p_a|^2/2m_a$. This is a constitutive choice; II.05.P01 shows where it comes from in the hyperbolic branch.
- *(M3) Conservative forces.* The force is $F=-\nabla V(q)$ for a function $V$ of class $C^1$ of the configuration. "Force" is the name of this term of the equation of motion. Where $V=m\Phi$ comes from a clock rate (II.05.P01) it is the first-order form of II.03.T02 and not an independent action of gravitation.

**Notation.** $p=m\dot q$ is the momentum; $T=\tfrac12m|\dot q|^2$ the kinetic energy; $H(q,p)=|p|^2/2m+V(q)$; $\{f,g\}=\partial_qf\,\partial_pg-\partial_pf\,\partial_qg$.

**Known results.** The canonical equations (Hamilton (1835)), the work–energy theorem, the conserved momenta and the theorem on the divergence of the flow Liouville (1838) are classical; a standard account is Arnold (1989). The connection between invariance and conserved quantities (II.05.T04) is that of Noether (1918). Existence and uniqueness of the motion are those of ordinary differential equations Coddington and Levinson (1955). The first-order advance of II.05.C01 has the form of the known relativistic advance of an orbit, Einstein (1915a), in the exterior field of Schwarzschild (1916).

## Where the Newtonian form comes from

**II.05.P01 (Proposition; formal).** In the energy reading $H=N(\mathbf x)\,\varepsilon(\mathbf p)$ of chapter 3 put $N=1+\Phi/c_*^2$ and $m=\varepsilon_0/c_*^2$, with $\varepsilon_0>0$ for the positive mass of M2. To first order in $\Phi/c_*^2$ and in $c_*^2|\mathbf p|^2/\varepsilon_0^2$,

$$H=\varepsilon_0+\frac{|\mathbf p|^2}{2m}+m\,\Phi .$$

*Proof.* $\varepsilon=\varepsilon_0\sqrt{1+c_*^2|\mathbf p|^2/\varepsilon_0^2}=\varepsilon_0+c_*^2|\mathbf p|^2/2\varepsilon_0+\dots$, and $N\varepsilon=\varepsilon+\varepsilon_0\Phi/c_*^2+\dots$ ∎ *(Formal, the expansion with its remainder and the joined estimate, with $u=c_*^2\lvert\mathbf p\rvert^2/\varepsilon_0^2$ and $\varphi=\Phi/c_*^2$: `newtonian_energy_identity`, `newtonian_energy_remainder`, `newtonian_energy_estimate`; the estimate for $H=N\varepsilon$ with $N$, $\varepsilon(\mathbf p)$ and $m$ as in the statement, `newtonian_energy_reading`.)*

In this branch, to this order, the inertial response M2 and the potential $V=m\Phi$ therefore carry the same constant $m$, the inertia at rest. The additive constant $\varepsilon_0$ does not enter the equations of motion; it enters only through $m=\varepsilon_0/c_*^2$. Outside this branch M2 and M3 are premises.

## The equation of motion in two forms

**II.05.D01 (Definition).** The *equation of motion* is $m\ddot q=-\nabla V(q)$ (Newton's equation). The *canonical equations* for a function $H(q,p)$, which may also depend on the time, are $\dot q=\partial_pH$, $\dot p=-\partial_qH$ (Hamilton's equations).

**II.05.T01 (Theorem; formal).** For $H=|p|^2/2m+V$ a pair $(q,p)$ of histories satisfies the canonical equations exactly when $p=m\dot q$ and $q$ satisfies the equation of motion. In general, for commuting derivations $\partial_q$, $\partial_p$ of a commutative algebra of observables with $\partial_qq=\partial_pp=1$ and $\partial_qp=\partial_pq=0$, and $D_Hf=\{f,H\}$: $D_Hq=\partial_pH$, $D_Hp=-\partial_qH$, and, for differentiable functions $f(q,p,t)$, along a solution $\dot f=\partial_tf+\{f,H\}$.

*Proof.* $\partial_pH=p/m$ and $\partial_qH=\nabla V$, so the canonical equations are $\dot q=p/m$, $\dot p=-\nabla V$; eliminate $p$. The bracket identities are computed from the definition; the last is the chain rule, $\dot f=\partial_tf+\partial_qf\,\dot q+\partial_pf\,\dot p$. ∎ *(Formal: the equivalence, for bodies with different masses and histories on an open set of times, `canonical_iff_newton_on_interval`, with the derivatives of $H$, `hamiltonian_partial_derivatives`; for histories defined at all times and one mass $m$, `canonical_iff_newton`, with `kinetic_energy_gradient`; `hamilton_iff_newton` for a constant force on polynomial histories; the bracket identities, `hamilton_equations` and for $n$ pairs `canonical_equations_pairs`; the chain rule along a solution, `rate_along_solution`.)*

## Momentum, work and energy

**II.05.T02 (Theorem, work and kinetic energy; formal).** *Conditions.* The integral form assumes a continuous acceleration. Along any solution of $m\ddot q=F$, for any force $F$,

$$\frac{d}{dt}\Big(\tfrac12m|\dot q|^2\Big)=F\cdot\dot q,\qquad T(t_1)-T(t_0)=\int_{t_0}^{t_1}F\cdot\dot q\,dt .$$

The integral is the *work* of the force along the history. *Proof.* $\frac{d}{dt}\tfrac12m|\dot q|^2=m\ddot q\cdot\dot q$. ∎ *(Elementary. Formal: the rate, `kinetic_energy_rate`; the integral form, `work_energy_integral`.)*

**II.05.T03 (Theorem, conservation of energy; formal).** Under M3 the work between two configurations is $V(q_0)-V(q_1)$, the same for every history joining them, and $E=T+V$ is constant along every solution. In the canonical form: $D_HH=0$.

*Proof.* $F\cdot\dot q=-\nabla V\cdot\dot q=-\frac{d}{dt}V(q(t))$; with II.05.T02, $\frac{d}{dt}(T+V)=0$. $\{H,H\}=0$ by antisymmetry. ∎ *(Formal: `Mechanics.energy_conserved`, `energy_conserved_pairs`; the work, `conservative_work`; the constancy along a solution on an open interval of times, `newtonian_energy_constant_on_interval`, and for bodies with different masses `newtonian_energy_constant_masses`; for a solution defined at all times, `newtonian_energy_constant`.)*

**II.05.T04 (Theorem, conservation conditions; formal).**

1. A differentiable observable $F(q,p)$ is constant along every solution exactly when $\{F,H\}=0$ (a solution passing through every point); for a differentiable $F(q,p,t)$, with a solution through every point at every time, the condition is $\partial_tF+\{F,H\}=0$.
2. The bracket and the product of two conserved observables are conserved (observables and $H$ of class $C^2$; the bracket is then of class $C^1$, and statement 1 applies to it).
3. *Momentum.* For bodies with places $\mathbf x_a$ and $V$ depending only on the differences $\mathbf x_a-\mathbf x_b$, the total momentum $\mathbf P=\sum_a\mathbf p_a$ is constant. With an added external force on each body, $\dot{\mathbf P}$ is the sum of the external forces.
4. *Angular momentum.* If $V$ depends only on the distances $|\mathbf x_a-\mathbf x_b|$, $\mathbf L=\sum_a\mathbf x_a\times\mathbf p_a$ is constant.

*Proof.* (1) is II.05.T01. (2) $D_H$ is a derivation of the product and of the bracket. (3) $\dot{\mathbf P}=-\sum_a\nabla_aV$; a function of differences is unchanged by a common translation, and the derivative of that invariance is $\sum_a\nabla_aV=0$. (4) The same with a common rotation: $\sum_a\mathbf x_a\times\nabla_aV=0$; and $\dot{\mathbf x}_a\times\mathbf p_a=0$. ∎ *(Formal: statement 1, with explicit dependence on time and solutions on open intervals, `conserved_iff_bracket_zero_time_dependent`, and without that dependence, for solutions defined at all times, `conserved_iff_bracket_zero`, a solution through every point being a hypothesis; for the bracket in coordinates, `bracket_is_rate_along_solution`, `conserved_iff_coordinate_bracket_zero`, and with explicit dependence on time (`timeBracket`, `totalRate`, `IsTimeCanonicalSolution`), `total_rate_along_solution`, `conserved_iff_total_rate_zero`; statement 2, for observables and $H$ of class $C^2$ in the coordinates of $n$ degrees of freedom and in the time, a solution through every point at every time being again a hypothesis, `bracket_and_product_conserved_time_dependent`, with the vanishing of the rates $\partial_t+\{\cdot,H\}$ of bracket and product, `conserved_bracket_time_dependent`, `conserved_product_time_dependent`, and the differentiability of the bracket, which is what statement 1 uses, `timeBracket_differentiable`; without dependence on time, `bracket_and_product_conserved_along_solutions`, with the vanishing of the brackets with $H$, `conserved_bracket_class_two`, `conserved_product_class_two`, and for an algebra of observables closed under the bracket, `conserved_bracket`, `conserved_product`; statement 3, `function_of_differences_translation_invariant`, `translation_invariant_forces_sum_zero`, `total_momentum_constant`, and with external forces `total_momentum_rate`; statement 4, `function_of_distances_rotation_invariant`, `rotation_invariant_moments_sum_zero`, `angular_momentum_constant`, with $\dot{\mathbf x}_a\times\mathbf p_a=0$, `moment_rate_isotropic`.)*

Each conservation law thus has its condition, and the condition is a property of $V$: independence of time for the energy, invariance under a common translation for the momentum, and invariance under a common rotation (in the statement, dependence on the distances only) for the angular momentum.

**II.05.T05 (Theorem, the flow preserves volume; formal in part).** *Conditions.* The flow is taken where it exists; $H$ is of class $C^2$; the transport equation holds for a density of class $C^1$, at the points whose solution extends back to the initial time (at the other points the density is zero; otherwise in the weak sense of II.08.T02). The vector field $(\partial_pH,-\partial_qH)$ has divergence zero. Hence the flow preserves the volume of the space of states, a density is transported by $\partial_tf+\{f,H\}=0$, and every integral $\int\Phi(f)\,dq\,dp$ of a measurable function of the density with $\Phi(0)=0$ is constant in time, when the flow exists for almost every point of the support of the density during the time considered and the integral converges absolutely.

*Proof.* $\partial_q\partial_pH-\partial_p\partial_qH=0$. For the last statement, $\Phi(f)$ is transported with $f$ and the flow preserves volume. ∎ *(Formal: `hamiltonian_flow_divergence_free`, for $H$ of class $C^2$ and $n$ degrees of freedom; `hamiltonian_divergence_free`, `hamiltonian_divergence_free_pairs`, `liouville_formula`. With the invariance of volume as a hypothesis, for a flow that maps the whole space of states one to one onto itself: the transport of a density, `density_carried_by_flow`; the constant integrals, `integral_of_density_constant`. By hand: the differential equation of the transported density, and a flow that exists only for almost every point of the support. The step from zero divergence to the invariance of volume is Liouville's classical theorem, which is used here without proof.)*

This result is used in chapter 8: the entropy $-\int f\ln f$ of a density is constant under this flow, so that the flow alone cannot increase the entropy.

**II.05.X01 (Counterexample: outside the conservative class; formal).** For $F=-\nabla V-\gamma\dot q$ with $\gamma>0$, $\frac{d}{dt}(T+V)=-\gamma|\dot q|^2\le0$: the energy is not conserved, and the work along a closed history that is not constant is not zero. The force depends on the rate and has no potential. *(Elementary; II.05.T02.)* *(Formal: `damped_energy_rate`, `damping_term_nonpos`, `damped_total_energy_rate`; the work along a closed history, `damped_work_closed_history`; that no function of the configuration gives the work along every history by its difference, `damped_force_has_no_potential`.)*

Forces that depend on the rate without doing work, and constraints, lie outside the class of this chapter. The magnetic force is of the first kind and is treated in chapter 7.

## Turning and the rigid body

**II.05.T06 (Theorem, the generator of a turning; formal).** *Conditions.* The frame $F$ is differentiable and invertible, $W$ is differentiable at the times at which $\dot W$ and $\ddot F$ are written, and $W_iv=e_i\times v$ for an oriented orthonormal basis. Let a frame $F(t)$ satisfy $\dot F=XF$. Then $\frac{d}{dt}(F^{\mathsf T}F)=F^{\mathsf T}(X^{\mathsf T}+X)F$, so lengths are kept exactly when $X=W$ is skew, and $\ddot F=(\dot W+W^2)F$. With $Wv=\boldsymbol\omega\times v$:

$$W^2=\boldsymbol\omega\boldsymbol\omega^{\mathsf T}-|\boldsymbol\omega|^2\,\mathbf 1,\qquad[W_1,W_2]=W_3\ \text{and cyclically}.$$

The source $\dot W+W^2$ has the skew part $\dot W$ and the symmetric part $W^2$; the eigenvalues of $W^2$ are $0,-|\boldsymbol\omega|^2,-|\boldsymbol\omega|^2$, and it is the centripetal term. *(Formal: `frame_metric_rate`, `lengths_kept_iff_skew`, `frame_second_rate`, `skew_symmetric_split`, `turning_square_on_perpendicular`, `crossMat_sq`, `crossMat_sq_apply_axis`, `crossMat_sq_trace`, `crossMat_bracket`, `deformation_second_rate`; that $\dot W$ is skew and $W^2$ symmetric, `skew_family_rate_skew`, `skew_square_symmetric`; the second eigenvalue with an eigenspace of dimension two for $\boldsymbol\omega\ne0$, `turning_square_eigenvalue_double`; one value of $F^{\mathsf T}F$ on an interval of times, `frame_lengths_constant`; the second rate for a frame on an interval, `frame_second_rate_local`.)*

This is the bridge of I.02.T02 for a frame: the second-order relation follows from the first-order one without division.

**II.05.T07 (Theorem, the free rigid body; formal).** Take as given the equation of a free rigid body in the frame of the body, $\dot{\mathbf L}=\mathbf L\times\boldsymbol\omega$ with $\mathbf L=I\boldsymbol\omega$, $I$ constant and symmetric. Along a solution, both $|\mathbf L|^2$ and $\boldsymbol\omega\cdot I\boldsymbol\omega$ are constant.

*Proof.* $\frac{d}{dt}|\mathbf L|^2=2\mathbf L\cdot(\mathbf L\times\boldsymbol\omega)=0$. $\frac{d}{dt}(\boldsymbol\omega\cdot I\boldsymbol\omega)=2\boldsymbol\omega\cdot I\dot{\boldsymbol\omega}=2\boldsymbol\omega\cdot\dot{\mathbf L}=2\boldsymbol\omega\cdot(\mathbf L\times\boldsymbol\omega)=0$, the first step by the symmetry of $I$. ∎ *(Formal: `rigid_body_constants`, the two rates along a solution; `rigid_body_momentum`, `rigid_body_energy`, `rigid_body_energy_rate`; one value of each on an interval of times, `rigid_body_constants_on_interval`.)*

## The equation of motion and the first principle

**II.05.P02 (Proposition, representation; formal).** On histories $q\in\mathbb Q[t]$ let $Aq=m\ddot q$ and $Bq=f$, a constant force, with $m,f\in\mathbb Q$, $m\ne0$. The two actions are distinct (for $f\ne0$ they differ on $q=0$, for $f=0$ on $q=t^2$, where $Aq=2m$); $q=ft^2/2m$ satisfies $Aq=Bq$, and $q=0$ does not when $f\ne0$. The equation of motion is therefore an instance of $AG\doteq BG$, $A\ne B$, and the solutions are the objects on which the two actions agree. *(Formal: `newton_solution`, `newton_nonsolution`; that the two actions are distinct for every $f$, `newton_actions_distinct`.)*

Inserting the two sides of the equation into the first principle shows that the equation can be *represented* by this form. The insertion derives nothing: the content is in M2 and M3.

## Orbits in the static family

**II.05.C01 (Conditional theorem; under the family and flux law of II.03.C04 and geodesic motion of a test body; formal in part).** *(Proof: Appendix M.8.)* In this statement $m$ is the length of II.03.C04 and $p=h^2/m$ a length of the orbit; they are not the mass and momentum of the rest of the chapter. In the family with $A=1-2m/r$, with $E=A\dot T$ and $h=r^2\dot\varphi\ne0$ constant (the dot is the derivative in $\ell=c_*\tau$, the proper time $\tau$ of the body read as a length; $h$ is written $j$ in chapter 3), $y=1/r$ and a prime for the derivative in $\varphi$, a body on a geodesic in the plane $\vartheta=\pi/2$ satisfies

$$y''+y=\frac{m}{h^2}+3my^2 .$$

To first order in $m/p$, with $p=h^2/m$, the pericentre of a bound orbit of eccentricity between zero and one advances by $6\pi m/p$ per revolution. *Proof of the equation.* The normalization of the proper time is $E^2-h^2y'^2=(1-2my)(1+h^2y^2)$; differentiate in $\varphi$ and divide by $2h^2y'$ where $y'\ne0$; where $y'=0$, at a turning point or along a circular orbit, it is the radial equation of the geodesic (the equation for $\ddot r$), written in $y$ with the normalization; at an isolated turning point it also follows by continuity. ∎ *(Formal, from the normalization: the equation where $y'\ne0$, `orbit_equation_from_normalization`, and at an isolated turning point, `orbit_equation_at_turning_point`; the linearization about $y=1/p$, `orbit_equation_linearization`; the solution of the linearized equation, `advance_general_eccentricity`, and its advance to first order, `advance_first_order`. By hand: the normalization and the radial equation from the geodesic, and that the quadratic remainder does not change the advance at this order; the first-order value is confirmed numerically.)*

Geodesic motion of a single test body in this family is assumed (a premise here); II.03.C02 gives geodesic motion only for a conserved pressureless continuum, and a concentrated source is not treated. Moreover, this law of free motion differs from that of II.03.T02: the energy reading $N\varepsilon$ gives (Appendix M.8, by hand) geodesics of $-N^2dt^2+|d\mathbf x|^2/c_*^2$, which is not the static family with $A=N^2$. The term $3my^2$ is the term that the family adds to the Newtonian equation $y''+y=m/h^2$. The comparison with a measured advance is in Appendix O.

## The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $m\ddot q=-\nabla V$ | M1 to M3: constant $m>0$, $V$ of class $C^1$ |
| $\dot q=\partial_pH$, $\dot p=-\partial_qH$ | $H$ of class $C^1$; equivalent to the line above for $H=\lvert p\rvert^2/2m+V$ |
| $T(t_1)-T(t_0)=\int F\cdot\dot q\,dt$ | any force, constant mass, continuous acceleration |
| $T+V$ constant | conservative force, $V$ independent of time |
| $\mathbf P$ constant; $\mathbf L$ constant | $V$ unchanged by a common translation; by a common rotation |
| volume preserved by the flow | $H$ of class $C^2$ |

**Data and uniqueness.** Where $\nabla V$ is locally Lipschitz, a configuration and a rate at one time fix the solution on an interval about that time; this is the standard theorem on ordinary differential equations. Without the Lipschitz condition uniqueness can fail.

**Units and signs.** The force is minus the gradient of $V$. Work done *by* the force on the body is counted positive in II.05.T02.

## Conditions and open points of chapter 5

**Conditional.** The orbit equation and the advance depend on the static family, the flux law and geodesic motion (II.05.C01).

**Representability alone.** The Newtonian form from the hyperbolic branch to first order (II.05.P01) shows where the premises come from in one branch. The equation of motion is represented as an instance of the first principle (II.05.P02).

**Not shown.**
- Forces that are not conservative, beyond II.05.T02, II.05.X01 and the force of chapter 7.
- Constraints and their responses. No result on them is claimed in this paper.
- A mass that varies.
- Existence of solutions for all times.
