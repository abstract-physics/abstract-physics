# Gravitational geometry

**The standing of gravitation here.** Gravitation is treated as a phenomenon: an expression of the deformation of time and space, or of statistics (Paper IV, chapter 5). No gravitational force is introduced as an independent action. In Appendix A.3 (Free fall) the acceleration of a body is a consequence of the dependence of its energy reading on place; no force term is added.

**Results of Paper I and of chapter 2 used.** Appendix A.3 (The kinematic and the static gravitational branch in one geometry) and Appendix A.3 (Discussion: one geometric origin of the two branches) use the reduction to a configuration (I.11.T02), the simultaneous realization (I.11.T04), the action of a change of scale on directions of opposite weight (I.10.T04) and the reciprocal action of a change of scale (II.02.T06). The chapter also uses the zero of a reading (I.20.X01), and the effective geometry as a selected realization, with the null source law and conservation as inputs (I.12.D01, I.12.I01, I.12.I02). The contracted identity, the field equation and the motion of a pressureless source (II.03.T05, II.03.C01, II.03.C02) restate I.12.T04, I.12.C04 and I.12.C05 and are proved here again. It uses the relation $\omega^2=\omega_0^2+c_*^2k^2$ of the hyperbolic branch (II.02.T05) and the readings of energy and momentum of a branch, $E=a\omega$, $\mathbf p=a\mathbf k$, taken on the whole branch as part of premise G1 (at rest they are the readings of I.08.D03).

**Premises of this chapter.**

- *(G1) The energy reading with a clock rate.* Where the clock rate is $N(\mathbf x)>0$ relative to a reference, the energy reading of a body is $H=N(\mathbf x)\,\varepsilon(\mathbf p)$ with $\varepsilon^2=c_*^2|\mathbf p|^2+\varepsilon_0^2$. This is the basic form of the temporal deformation, applied here to a clock rate that differs from place to place, with the relation of chapter 2; $\varepsilon_0$ is the rest reading of the body. One $N$ multiplies the whole energy reading of every body; $\mathbf p$ is a momentum in flat space; and the time of the equations is the reference time.
- *(G2) The canonical equations* $\dot x_i=\partial H/\partial p_i$, $\dot p_i=-\partial H/\partial x_i$ (chapter 4).
- *(G3) The null source law* (input): $\mathrm{Ric}(k,k)=\kappa\,T(k,k)$ for every null direction $k$ at every point, with $T$ symmetric and $\kappa$ a non-zero constant. Paper I states the input in the equivalent pointwise form $\mathrm{Ric}-\kappa T=f\,g$ (I.12.I01); the equivalence is the corollary of II.03.T01 below.
- *(G4) Conservation of the source* (input): $\nabla\!\cdot T=0$.
- *(G5) The static model* (a selected realization; data): on time, space and scale, for a length $m>0$ and $r>2m$, the flat spatial base, $h=1$, the clock $N_m(r,s)$ and the configuration $s=f_m(r)$ written out in II.03.T06. II.03.T06 to II.03.T08 rest on it and do not use G1 to G4.

*The separate treatment.* Under G1 to G4 the bodies and the source reading $T$ are discussed apart from the clock rate and the metric. This is a treatment under these premises and not a separation in general: one clock rate multiplies the whole local reading $\varepsilon$ of every body (G1), and the vanishing of the source reading in a region does not imply the vanishing of the curvature there (II.03.C04).

**Notation.** $c_2=c_*^2$. $S=\nabla N\cdot\mathbf p$. $\mathrm{Ric}$, $\mathrm{Scal}$ are the Ricci array and its trace for a metric $g$ of dimension $n$; $\eta=\mathrm{diag}(-1,1,\dots,1)$.

**Known results.** The field equation of II.03.C01 has the form of Einstein's equation with a cosmological constant Einstein (1915b), Einstein (1917), and the step from the equation without its trace part and conservation to the constant $\Lambda$ is the standard one, used by Jacobson (1995) and going back to Einstein (1919). The null-cone lemma II.03.T01 is standard. The horizon route of II.03.C03 is that of Jacobson (1995), which rests on the entropy of horizons Bekenstein (1973) and their temperature Hawking (1975), Unruh (1976). Where the source reading and $\Lambda$ vanish the static family of II.03.C04 has the profile of Schwarzschild (1916).

## Free fall

**II.03.T02 (Theorem; under G1, G2; formal).** *Conditions.* The bodies compared have one common constant $c_2$ (this is part of G1), and the branch is smooth, $\varepsilon\ne0$. The canonical equations are $\dot x_i=N c_2p_i/\varepsilon$ and $\dot p_i=-\varepsilon\,\partial_iN$. Write $v_i=\dot x_i$. Then:

1. the energy $N\varepsilon$ is constant along the motion when $N$ does not depend on time;
2. for $N$ independent of time, as the rate of place tends to zero the acceleration tends to $-c_2N\,\partial_iN$ (the acceleration *at rest*); for a rate $\mathbf v$ it differs from this by the last term of (3), which is at most $2|\mathbf v|^2|\nabla N|/N$ in size: the statement is the leading term for small rates and does not assume a body whose rate is exactly zero;
3. a body in motion, in any number of dimensions and for $N$ independent of time, has
$$\dot v_i=-c_2N\,\partial_iN+\frac{2\,v_i\,(\mathbf v\cdot\nabla N)}{N} ;$$
4. *universality:* two bodies with different rest readings $\varepsilon_0$, at the same place with the same $\mathbf v$, have the same acceleration.

*Proof.* The equations are the derivatives of $H$, with $\partial\varepsilon/\partial p_i=c_2p_i/\varepsilon$. (1) $\dot H=\nabla N\cdot\dot{\mathbf x}\,\varepsilon+N\,(c_2\mathbf p/\varepsilon)\cdot\dot{\mathbf p}=0$. (3) Along the motion $\dot N=\mathbf v\cdot\nabla N=Nc_2S/\varepsilon$ and $\dot\varepsilon=c_2\mathbf p\cdot\dot{\mathbf p}/\varepsilon=-c_2S$. Then
$$\dot v_i=c_2\Big(\frac{\dot N\,p_i+N\dot p_i}{\varepsilon}-\frac{Np_i\dot\varepsilon}{\varepsilon^2}\Big)=-c_2N\partial_iN+\frac{2Nc_2^2\,S\,p_i}{\varepsilon^2},$$
and the last term is $2v_i(\mathbf v\cdot\nabla N)/N$. (2) is the limit of (3) as $\mathbf v$ tends to zero, and $|v_i(\mathbf v\cdot\nabla N)|\le|\mathbf v|^2|\nabla N|$ by the inequality of Cauchy and Schwarz. (4) The right side of (3) contains only $N$, its gradient and $\mathbf v$. ∎ *(Formal, with derivatives along the motion: the derivatives of $H$ that give the canonical equations, `free_fall_hamiltonian_gradients`; (1) the zero rate, `free_fall_energy_constant`, and one value on an interval of times, `free_fall_energy_constant_on_interval`; (2) `free_fall_motion_term_bound`, `free_fall_acceleration_at_rest_limit`; (3) `free_fall_acceleration_local`; (4) `free_fall_universal_motion_local`; for motions defined at all times, `free_fall_acceleration`, `free_fall_universal_motion`; the algebra of the rates, `GravitationalPhenomena.energy_conserved`, `acceleration_at_rest`, `acceleration_in_motion`, `free_fall_universal`.)*

Given that one clock rate multiplies the entire local reading $\varepsilon$ of every body, universality of free fall follows for bodies of one kinematic family (one constant $c_*$, the condition of the statement): the rest reading cancels from the acceleration. Two bodies at rest at one place with different constants have different accelerations $-c_*^2N\,\partial N$, where $\partial N\ne0$. A first integral expresses the universality for whole motions: for $N$ independent of time, $\big(1-|\mathbf v|^2/(c_*^2N^2)\big)/N^2=\varepsilon_0^2/E^2$ is constant along the motion (from $E=N\varepsilon$ and $\mathbf v=Nc_*^2\mathbf p/\varepsilon$; the identity is formal: `first_integral_static`, and in any number of dimensions `free_fall_first_integral`), and its left side contains $\mathbf v$ and $N$ alone. For $\varepsilon_0=0$ it gives $|\mathbf v|=c_*N$, and otherwise $|\mathbf v|<c_*N$: this bound varies with the place. These are statements of the classical description of this paper, under its premises G1 and G2; nothing is claimed here for the quantum description. Universality enters through the premise G1. To first order in $\Phi$, and for $c_*^2|\mathbf p|^2\ll\varepsilon_0^2$, it reads $H=\varepsilon+(\varepsilon_0/c_*^2)\Phi$, which is the equality of an inertial and a gravitational mass in the Newtonian description; with an independent coefficient in place of $\varepsilon_0/c_*^2$ universality would not follow, and bodies with different ratios of the two coefficients would fall differently where $\nabla\Phi\ne0$. The theorem adds that no second mass needs to be defined: one reading of energy and one clock rate suffice. (If $N$ depends on time, statement 3 gains the term $v_i\,\partial_t\ln N$, again the same for all bodies of one kinematic family; formal: `free_fall_acceleration_time_dependent`.)

**II.03.T03 (Theorem, the first-order form; formal).** *(Proof: by substitution of $N=1+\Phi/c_2$ in II.03.T02.)* With $N=1+\Phi/c_2$ the acceleration at rest (II.03.T02 (2)) is $-(1+\Phi/c_2)\,\partial_i\Phi$; to first order in the amplitude of $\Phi$ and its derivatives it is $-\partial_i\Phi$. *(Formal: `newtonian_limit`; the gradient of $N$, `first_order_clock_rate_gradient`; for the potential $s\Phi$ the exact remainder $-(s^2\Phi/c_2)\nabla\Phi$ of the first-order form, `first_order_acceleration_remainder`; the acceleration at rest, `free_fall_acceleration_at_rest_limit`.)*

How matter determines $\Phi$ is not part of this statement.

**II.03.T04 (Theorem, readings of energy at two places; formal).** *(Proof: by substitution in II.03.T02 (1).)* Define the local reading of a state of conserved energy $E\ne0$, where the clock rate is $N\ne0$, as $E/N$ (by G1 this is its $\varepsilon$ there). Then its local readings at two places are in the inverse ratio of the clock rates. *(Formal: `local_energy_ratio`, `gradient_is_reciprocal_scale`.)*

**II.03.P01 (Proposition, free fall as an instance of the first principle; a one-dimensional model; formal).** For bodies in a homogeneous field, in one dimension, let $A$ assign to a body the map $x\mapsto m_ix$ and $B$ the map $x\mapsto m_gx$, with the equation of motion $m_ia=m_gg$, $g\ne0$, and the action $A$ invertible on the body concerned (in the numbers of the model, $m_i\ne0$). As actions on all bodies $A$ and $B$ are distinct when some body has $m_i\ne m_g$; they agree on every body of a class exactly when $m_i=m_g$ for each, that is, exactly when every body of the class falls with $a=g$.

*Proof.* $m_ix=m_gx$ for all $x$ exactly when $m_i=m_g$, and then $a=g$; conversely $a=g$ with $g\ne0$ gives $m_i=m_g$. ∎ *(Formal: `free_fall_instance` for each body, `free_fall_class` for a class of bodies.)* 

This is a Newtonian comparison model. Unlike II.03.T02, it presupposes two masses and an action of a field. It reads universality as $AG\doteq BG$, $A\ne B$. Substitution into the first principle shows that the first principle can represent the phenomenon. Universality is derived in II.03.T02, not by this reading.

## The pointwise lemma

**II.03.T01 (Theorem, the null-cone lemma; formal).** Let $S$ be a real symmetric matrix on $\mathbb R^{1+m}$, $m\ge1$, with $k^{\mathsf T}Sk=0$ for every $k$ with $k^{\mathsf T}\eta k=0$. Then $S=\lambda\,\eta$ with $\lambda=-S_{00}$.

*Proof.* For $i\ne0$ the vectors $e_0\pm e_i$ are null, so $S_{00}\pm2S_{0i}+S_{ii}=0$: hence $S_{0i}=0$ and $S_{ii}=-S_{00}$. For $i\ne j$, both non-zero, $5e_0+3e_i+4e_j$ is null, because $-25+9+16=0$, so
$$25S_{00}+9S_{ii}+16S_{jj}+30S_{0i}+40S_{0j}+24S_{ij}=0,$$
which with the first step is $24S_{ij}=0$. ∎ *(Formal: `null_cone`.)*

**II.03.X01 (Counterexample: the form matters; formal).** For the Euclidean form on $\mathbb R^2$ the only null vector is zero, so every symmetric $S$ satisfies the hypothesis, and the conclusion fails. The lemma therefore requires a form with null directions. *(Elementary.)* *(Formal: `euclidean_null_is_zero`, `euclidean_form_conclusion_fails`.)*

**Corollary (what the null source law contains).** Applied at each point in an orthonormal frame to $S=\mathrm{Ric}-\kappa T$, with $T$ symmetric: G3 holds exactly when

$$\mathrm{Ric}-\kappa\,T=f\,g\quad\text{for a function }f .$$

Equivalently, the trace-free parts agree: $\mathrm{Ric}-\tfrac1n\mathrm{Scal}\,g=\kappa\big(T-\tfrac1n\mathrm{tr}T\,g\big)$. The null source law supplies the trace-free content of the field equation and no information about its trace. The trace is recovered in the next step. *(Formal, in an orthonormal frame: `null_source_law_iff` at a point, `null_source_law_iff_field` at every point with a function $f$, `null_source_law_iff_trace_free` for the equivalent form; for a metric $P^{\mathsf T}\eta P$ with $P$ invertible, `null_source_law_iff_congruent`. That every metric of this signature has this form at a point is by hand.)*

## The field equation

**II.03.T05 (Theorem, the contracted Bianchi identity; formal in part).** *(Called the contracted identity below.)* For a metric of class $C^3$, of any signature and dimension, with its torsion-free metric connection, $\nabla_e\mathrm{Scal}=2\,\nabla^aR_{ae}$.

*Proof.* In coordinates in which the first derivatives of the metric vanish at a point, the covariant derivative of the curvature there is a combination of third derivatives of the metric, and its cyclic sum over the index of the derivative and the last pair of indices vanishes by their symmetry. Contracting twice, with the antisymmetry of the curvature in each pair, gives the statement. The details are in Appendix M.2. ∎ *(Formal: `second_bianchi_normal`, `contracted_bianchi`, `contracted_bianchi_normal`; the existence of the coordinates, the expression of the covariant derivative of the curvature in them, and that contraction commutes with the covariant derivative are not formalized.)*

**II.03.C01 (Conditional theorem, the field equation; under G3, G4; formal in part).** *Conditions.* Here $T$ is symmetric and differentiable and $\kappa$ is a constant; if $\kappa$ varies, a term $T_{ab}\nabla^a\kappa$ is added (by hand). Let $\kappa\ne0$. Given $\mathrm{Ric}-\kappa T=f\,g$ and the contracted identity:

1. the source is conserved exactly when $2f-\mathrm{Scal}$ has gradient zero;
2. on a connected region $2f-\mathrm{Scal}$ is then one constant, written $-2\Lambda$, and
$$\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda\,g=\kappa\,T ;$$
3. conversely this equation with $\Lambda$ constant gives conservation.

*Proof.* (1) Take the divergence of $\mathrm{Ric}-\kappa T=fg$. The metric is covariantly constant, so $\nabla\!\cdot(fg)=df$; with the identity, $\tfrac12d\,\mathrm{Scal}-\kappa\nabla\!\cdot T=df$, that is $\kappa\,\nabla\!\cdot T=-\tfrac12d(2f-\mathrm{Scal})$. (2) A function with gradient zero on an open connected region is constant; substitute $f=\tfrac12\mathrm{Scal}-\Lambda$. (3) This is the same computation in reverse. ∎ *(Formal: `bianchi_step`, `field_equation`, `conservation_iff_constant`, `conservation_corrected`, `constant_on_connected`, `constant_on_preconnected`, `zero_gradient_locally_constant`. In these declarations $\nabla\!\cdot(fg)=df$ and the contracted identity are hypotheses; that the first follows from the product rule and $\nabla g=0$ is, as algebra at a point, `contraction_of_scalar_times_metric`; that the covariant derivative has these two properties is by hand.)*

*Remark (the constant).* The trace of $\mathrm{Ric}-\kappa T=f\,g$ in dimension $n$ gives $f=(\mathrm{Scal}-\kappa\,\mathrm{tr}\,T)/n$, hence $\Lambda=\big[(n-2)\,\mathrm{Scal}+2\kappa\,\mathrm{tr}\,T\big]/(2n)$: under G3 the source is conserved exactly when $(n-2)\,\mathrm{Scal}+2\kappa\,\mathrm{tr}\,T$ is constant on each connected component. *(Formal, in an orthonormal frame, for the two formulas: `null_source_factor`, `cosmological_constant_from_trace`; their insertion in statement 1 is by hand.)*

Four remarks distinguish what was assumed from what was derived.

- *The trace term* $-\tfrac12\mathrm{Scal}\,g$ is not assumed. It comes from the contracted identity together with G4.
- *The constant* $\Lambda$ is one number on each connected component, not fixed by the argument. On a region with several components the numbers can differ.
- *Conservation and the constancy of $\Lambda$* are equivalent given the rest. The route of the theory assumes conservation.
- *Dimension.* The lemma needs $n\ge2$. In dimension two the combination $\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g$ vanishes identically (by hand), so the equation contains no curvature and only forces $\kappa T=\Lambda g$; it has geometric content for $n\ge3$.

**II.03.C02 (Conditional theorem, motion of a pressureless source; formal in part).** For $T^{ab}=\mu u^au^b$ with differentiable $\mu$, $u$ and $g(u,u)=-1$: conservation holds exactly when the flux $\mu u$ is conserved and $\mu\,a=0$, with $a$ the acceleration of $u$. Where $\mu\ne0$ the lines of $u$ are geodesics.

*Proof.* $\nabla_a(\mu u^au^b)=m\,u^b+\mu\,a^b$ with $m=\nabla_a(\mu u^a)$. Pair with $u$: $g(u,a)=0$ because $g(u,u)$ is constant, so $-m=0$; then $\mu a=0$. ∎ *(Formal, the algebraic step in both directions: `dust_motion`, `dust_motion_iff`, `dust_acceleration_zero`. By hand: the divergence of $\mu u\otimes u$; that $g(u,a)=0$ follows from $g(u,u)$ constant is a hypothesis of these declarations.)*

This follows from conservation alone, and the field equation adds nothing to it. The motion of the source and the equation for the geometry are therefore separate consequences, joined only by G4.

## The origin of the null source law

G3 is an input. One route to it follows the known argument of Jacobson from a relation between heat and entropy on local horizons. The argument is restated here, with an indication of what is proved.

**II.03.C03 (Conditional theorem, the horizon route to leading order; formal).** Let $\mathrm{Ric}$ and $T$ stand for the values of $\mathrm{Ric}(k,k)$ and $T(k,k)$, constant on a segment $-\ell\le\lambda\le0$ of a pencil of null generators, and put $\delta Q=-a\int_{-\ell}^0\lambda\,T\,d\lambda$, $\delta S=-\eta\int_{-\ell}^0\lambda\,\mathrm{Ric}\,d\lambda$. If $\delta Q=\frac{a}{2\pi}\,\delta S$ with $a,\ell,\eta\ne0$, then $\mathrm{Ric}=\frac{2\pi}{\eta}\,T$.

*Proof.* $\int_{-\ell}^0\lambda\,d\lambda=-\ell^2/2$; the factors $a$ and $\ell^2/2$ cancel. ∎ *(Formal: `segment_weight`, `clausius_null_law`.)*

The inputs of the route are five: a geometry with local horizons; entropy proportional to area with coefficient $\eta$; local equilibrium, which enters as the equality $\delta Q=(a/2\pi)\,\delta S$; the identification of the heat flux; a temperature $a/2\pi$ on local horizons. The conclusion holds for one segment; G3, with $\kappa=2\pi/\eta$, requires the five inputs at every point and for every null direction, with the same $\eta$. The route mixes geometric and statistical inputs. The conclusion is proved to leading order in the length of the segment; no control of the remainder is proved as the segment shrinks. The origin of G3 is thus stated, and G3 remains an input of this chapter. *Units.* Here $\delta Q$ and $\delta S$ are taken per unit of transverse area, entropy has no unit, and energy is expressed in units of inverse length, as the temperature $a/2\pi$ is; $2\pi/\eta$ is then an area. For an energy in its own unit, equal to a constant $C$ (energy times length) times the energy in inverse length, the coefficient is $\kappa=2\pi/(C\eta)$, a length over an energy as in II.11.D01.

## A static exterior family

The figure below compares the two profiles of the following statement.

<!-- figure: static_profiles -->

**II.03.C04 (Conditional theorem; within a chosen family, with the flux law as an added condition; formal in part).** Consider the family $ds^2=A(r)\,dT^2-A(r)^{-1}dr^2-r^2d\Omega^2$, $T=c_*t$, $A>0$, with the torsion-free metric connection.

1. $R_{TT}=A\,(A''/2+A'/r)$, $R_{rr}=-(A''/2+A'/r)/A$, $R_{\vartheta\vartheta}=1-(Ar)'$.
2. *The flux law.* Constancy of $r^2A'$ across spheres is, within the family, $A''/2+A'/r=0$; its solutions are $C_0+C_1/r$, and $R_{\vartheta\vartheta}=1-C_0$.
3. The normalization $A\to1$ at infinity fixes $C_0=1$; the sign $C_1<0$ is a further selection, with $m=-C_1/2>0$. Then $A=1-2m/r$ for $r>2m>0$, all three components vanish, and the quadratic invariant of the curvature (the Kretschmann invariant $R_{abcd}R^{abcd}$) is $48m^2/r^6$.
4. A second profile with the same first-order form, $A=e^{-2m/r}$, has $A''/2+A'/r=2m^2A/r^4\ne0$.

*(Proof: Appendix M.8. Formal: `flux_condition_iff`, `flux_profile_curvature`, `flux_profile_derivatives`, `ricci_temporal_identity`; the general solution on an open interval of positive radii, `flux_law_general_solution_on_interval`, and for all $r>0$, `flux_law_general_solution`; the profile of (3) on the exterior radii, `flux_profile_on_exterior`, with the normalization, `flux_profile_normalized`; that every $C_0+C_1/r$ satisfies the flux law, `flux_profile_general_constants`; the second profile, `sigma_flux_profile`, `sigma_flux_profile_second`; the sums of the displayed terms of $R_{rr}$ and $R_{\vartheta\vartheta}$, as identities of numbers, `ricci_radial_identity`, `ricci_angular_identity`. The coefficients of the connection, the expression of the components of the curvature by them, and the quadratic invariant as a function of $A$ are by hand.)*

The flux law is an added constitutive condition; it is not derived from the two principles of the theory. The constant $m$ is a length; its relation to a mass is not assumed. Both profiles can be written as a reciprocal pair of scale factors $A$, $A^{-1}$ depending on the radius, so that form alone does not select the profile; a dynamics is needed. Within this paper the field equation of II.03.C01, in a region where the source reading $T$ and $\Lambda$ vanish, supplies one: $\mathrm{Ric}=0$ gives, within the family, $A''/2+A'/r=0$ and $1-(Ar)'=0$, that is the flux law with $C_0=1$. The vanishing of the source reading in a region does not imply the vanishing of the curvature there: by (3) the three components of the Ricci array vanish while the quadratic invariant of the curvature equals $48m^2/r^6\ne0$. The zero of the source reading is a zero in the sense of I.20.X01. The flux law is used here as a closure within the family, independently of the field equation.

## The kinematic and the static gravitational branch in one geometry

The scale-dependent form of the theory has the measures $d\tau=N\,dt$ and $d\Sigma^2=g_{ij}dx^idx^j+h\,ds^2$ on time, space and scale. On a configuration $s=f(x)$ the clock rate is $N|_f$ and the spatial metric is $g_{ij}+h\,\partial_if\,\partial_jf$ (I.11.T02); they are written $N_f$ and $q_f$, with radial entry $q_{rr}$. This form of the theory is called here the model on time, space and scale.

**II.03.T06 (Theorem, the static family as a configuration of scale, with its clock; formal).** Fix $m>0$ and $r>2m$. Over the flat spatial base $dr^2+r^2d\Omega^2$ with $h=1$ let

$$f_m(r)=2\sqrt{2m(r-2m)},\qquad N_m(r,s)=\Big(1+\frac{s^2}{4(r-2m)^2}\Big)^{-1/2},\qquad A(r)=1-\frac{2m}{r}.$$

The clock $N_m$ is part of the data of the geometry and depends on $m$. On the configuration $s=0$ the clock rate is $1$ and the spatial metric is flat. On the configuration $s=f_m(r)$ the spatial metric is $A^{-1}dr^2+r^2d\Omega^2$ and the square of the clock rate is $A$: the measures of the static family of II.03.C04. On both configurations $N^2q_{rr}=1$: with the local parameter $\sigma(r)=\tfrac12\ln q_{rr}$ the clock rate is $e^{-\sigma}$ and the radial length factor $e^{\sigma}$, with $\sigma=0$ on the first configuration and $\sigma=-\tfrac12\ln A$ on the second.

*Proof.*

$$f_m'(r)=\frac{2m}{\sqrt{2m(r-2m)}},\qquad f_m'(r)^2=\frac{2m}{r-2m},\qquad1+f_m'(r)^2=\frac{r}{r-2m}=A(r)^{-1},$$

and the angular derivatives of $f_m$ vanish, so I.11.T02 gives the spatial metric. For the clock, $f_m(r)^2/\big(4(r-2m)^2\big)=8m(r-2m)/\big(4(r-2m)^2\big)=2m/(r-2m)=f_m'(r)^2$, hence $N_m(r,f_m(r))^2=1/(1+f_m'^2)=A$. ∎ *(Formal: `scale_configuration_profile`, `scale_configuration_clock`, `static_reciprocal_parameter`; the reduction is I.11.T02, `effective_metric_on_graph`, `reduced_metric`. Program R01.)*

The data $(N_m,\,dr^2+r^2d\Omega^2,\,h=1)$ are the same for both configurations, for each $m$; only the configuration changes. Which law selects the profile $A$ within the family is the subject of II.03.C04 and is not used here.

**II.03.T07 (Theorem, one reciprocal law on both configurations; formal).** At a point of either configuration of II.03.T06 put $Y=c_*N_f\,dt$, $X_r=\sqrt{q_{rr}}\,dr$, $U=Y+X_r$ and $V=Y-X_r$. Then

$$UV=c_*^2N_f^2\,dt^2-q_{rr}\,dr^2=\begin{cases}c_*^2dt^2-dr^2&(s=0),\\ c_*^2A\,dt^2-A^{-1}dr^2&(s=f_m),\end{cases}$$

and the reciprocal action $U'=e^\sigma U$, $V'=e^{-\sigma}V$ of II.02.T06, for every real $\sigma$, preserves it on both. For a covector with components $p_Y=p_t/(c_*N_f)$ and $p_X=p_r/\sqrt{q_{rr}}$ put $P_U=(p_Y+p_X)/2$ and $P_V=(p_Y-p_X)/2$; then $p_YY+p_XX_r=P_UU+P_VV$, the dual action is $P_U'=e^{-\sigma}P_U$, $P_V'=e^{\sigma}P_V$, and it preserves

$$4P_UP_V=\frac{p_t^2}{c_*^2N_f^2}-\frac{p_r^2}{q_{rr}} ,$$

the angular components being left fixed. *(Formal: `reciprocal_readings_interval`, `reciprocal_scaling_invariant`, `dual_reciprocal_form`. Program R01.)*

**II.03.T08 (Theorem, the geometric unification of the kinematic and the static gravitational branch; formal).** In the geometry of II.03.T06 on time, space and scale, on its domain $r>2m$ and point by point, the flat reference of the kinematic branch is the configuration $s=0$ and the static gravitational family is the configuration $s=f_m$. The hyperbolic members of the kinematic branch are the reciprocal action of a change of scale on the two readings of II.02.T06, which keeps their product $uv$, the interval. The clock rate and the radial length factor of the second configuration are those of the first multiplied by $e^{-\sigma(r)}$ and $e^{\sigma(r)}$, with $\sigma(r)=-\tfrac12\ln A(r)$: a reciprocal block of the same form, with a parameter that depends on the place, which acts on the pair of the clock rate and the radial length factor and not on the two readings. It keeps their product, $N\sqrt{q_{rr}}=1$, hence the density $c_*N\sqrt{q_{rr}}\,r^2\sin\vartheta$ of the flat reference, and it changes the interval from $c_*^2dt^2-dr^2$ to $c_*^2A\,dt^2-A^{-1}dr^2$. In both cases the block has the form of the action of a change of scale on a pair of weights $1$ and $-1$ (I.10.T04), and what it keeps is the product of the two members of the pair. On each configuration the action on the readings $U$, $V$ preserves the local interval and its dual form (II.03.T07). The curvature of the static family is that of the resulting metric and its torsion-free metric connection; it is not a further datum. In general, any two clock rates and spatial metrics of the deformation theory are the reductions of one set of data on two configurations, with no relation required between them (I.11.T04). *(Formal: the statements named, and for the block on the clock rate and the radial length factor `configuration_reciprocal_block`, `configuration_block_changes_interval`, `static_reciprocal_parameter`, `static_density`; the theorem is their conjunction.)*

## Discussion: one geometric origin of the two branches

Each assertion of this subsection is a statement of Appendix A.3 (The kinematic and the static gravitational branch in one geometry), of chapter 2 or of Paper I; the formula is repeated where it carries the argument.

*The hyperbolic transformations are an action of scale.* The kinematic branch is not introduced through a rate of place. In the readings $u=c_*\Delta t+\xi$, $v=c_*\Delta t-\xi$ its members are $u'=e^\sigma u$, $v'=e^{-\sigma}v$, that is

$$\begin{pmatrix}c_*\Delta t'\\ \xi'\end{pmatrix}=\begin{pmatrix}\cosh\sigma&\sinh\sigma\\ \sinh\sigma&\cosh\sigma\end{pmatrix}\begin{pmatrix}c_*\Delta t\\ \xi\end{pmatrix},\qquad u'v'=uv$$

(II.02.T06). The rate of place is the derived ratio $c_*\tanh\sigma$.

*The static gravitational geometry is a configuration of scale.* In one geometry the configuration $s=0$ gives the flat reference and the configuration $s=2\sqrt{2m(r-2m)}$ gives

$$q_{rr}=1+f_m'^2=\Big(1-\frac{2m}{r}\Big)^{-1},\qquad N^2=1-\frac{2m}{r}$$

(II.03.T06).

*In the static family the clock rate and the radial length factor are reciprocal.* $N=e^{-\sigma(r)}$ and $\sqrt{q_{rr}}=e^{\sigma(r)}$ with $\sigma=-\tfrac12\ln(1-2m/r)$ (II.03.T06): the static configuration is obtained from the flat reference by a reciprocal block of the same form as that of the kinematic branch, with a parameter that depends on the place, acting on the pair of the clock rate and the radial length factor. Their product is kept, $N\sqrt{q_{rr}}=1$; the interval is not.

*One law on both.* $UV$ is $c_*^2dt^2-dr^2$ on the flat configuration and $c_*^2A\,dt^2-A^{-1}dr^2$ on the static one, and the action of II.02.T06 on $U$, $V$ preserves it on each (II.03.T07).

*The result.* The transformations of the kinematic branch and the geometry of the static gravitational branch are derived from one model on time, space and scale (II.03.T08). Neither the hyperbolic family nor the metric of the static family is assumed: the first is computed from the action of scale on two readings, the second by reduction to a configuration of scale. A reciprocal block of scale occurs in both, on the two readings in the first and on the clock rate and the radial length factor in the second. What is given is the data that name the members: the correspondence of the readings (II.02.T06) and the configuration with its clock (II.03.T06, premise G5).

*What the result does not address.* Which law selects the configuration (for the static family, II.03.C04 with its flux law) and how a configuration changes are further questions. A vanishing source reading does not imply a vanishing curvature: for the static family with $m>0$ the Ricci array vanishes and the quadratic invariant of the curvature is $48m^2/r^6$ (II.03.C04 (3)). The meaning of the result for quantum theory is discussed in Paper IV, chapter 1.

## The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dot v_i=-c_2N\partial_iN+2v_i(\mathbf v\cdot\nabla N)/N$ | G1, G2; $N>0$ differentiable and independent of time; $\varepsilon\ne0$; any dimension |
| acceleration $-\partial_i\Phi$ | $N=1+\Phi/c_2$, first order; the limit of zero rate of place |
| $\mathrm{Ric}-\kappa T=fg$ | G3, at each point; signature with null directions |
| $\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda g=\kappa T$ | G3, G4; $\kappa\ne0$; a connected region; $n\ge3$ for content |
| geodesic lines of a pressureless source | G4; where $\mu\ne0$ |
| $A=1-2m/r$ | the static family; the flux law; $A\to1$; $r>2m>0$ |
| $s=f_m(r)=2\sqrt{2m(r-2m)}$ with the clock $N_m$ | $r>2m>0$; the flat spatial base; $h=1$ |

**Data and uniqueness.** The field equation is a system for the metric given a source; a solution needs data on an initial surface and conditions at the boundary of the region, and it is fixed only up to a change of coordinates. Existence and uniqueness for given data are results of the theory of such systems and are not proved here. The free-fall equations are ordinary differential equations: a place and a rate at one time fix the motion where $N$ is of class $C^2$.

**Signs.** $\eta=\mathrm{diag}(-1,1,\dots,1)$ in Appendix A.3 (The pointwise lemma), Appendix A.3 (The field equation) and Appendix A.3 (The origin of the null source law); the family of Appendix A.3 (A static exterior family) and the intervals of Appendix A.3 (The kinematic and the static gravitational branch in one geometry) and Appendix A.3 (Discussion: one geometric origin of the two branches) are written with the opposite sign. $\kappa$ and $\Lambda$ are as in the equation displayed.

## Conditions and open points of chapter 3

**Conditional.** The field equation depends on G3 and G4 (II.03.C01); the geodesic motion of a pressureless source on G4 (II.03.C02); the null source law to leading order on the five inputs of the horizon route (II.03.C03); and the static profile on the family and the flux law (II.03.C04).

**Representability alone.** This is the status of universality as an instance of the first principle (II.03.P01).

**Not shown.**
- How matter determines the clock rate $N$ in the first derivation. The two derivations of this chapter are separate; joining them requires the relation between $N$ and the metric, which is given here for the static family only, where II.03.T06 has the clock rate and the spatial metric together. Paper IV, chapter 5, compares the geometric with the statistical account of the mean force for a given $N$.
- A body of finite size, a source with pressure, the limit of a concentrated source.
- That the law under G1 holds beyond leading order: not claimed. G1 changes the reading of time alone and leaves the lengths unchanged; for slow bodies it agrees with the static family of Appendix A.3 (A static exterior family) at leading order, and for the advance of an orbit and for light the static family is used (II.05.C01; Appendix O.3).
- One geometry for matter and for light: not claimed. The behaviour of a signal in the family of Appendix A.3 (A static exterior family) needs a further condition on signals, which is not among the premises of this chapter.
- The remainder of the horizon route; the origin of its inputs.
- Existence and uniqueness of solutions of the field equation.
