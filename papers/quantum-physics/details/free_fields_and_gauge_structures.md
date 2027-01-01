# Free fields and gauge structures

**Results used.** The chapter uses, for Appendix A.6 (The free equations on a configuration of the spacetime–scale model), the reduction to a configuration of the spacetime–scale model with its phase (I.11.T02, I.10.T01), the two configurations with their reciprocal law (II.03.T06, II.03.T07) and one constant for all directions (II.02.C04). It uses the operators of modes (III.05.T04, III.05.T05), the reconstruction of an action functional from a closed response (I.04.T06, I.05.T06), whose steps are carried out here for the responses F2 and F5, the identities of a field strength (I.07.T03), and, for comparison, the relation of the hyperbolic kinematics (II.02.T05) and the charged wave (II.07.C01).

**Premises of this chapter.** The premises are selected realizations.

- *(F1) Modes.* A field is expanded in mode functions $u_j$, with one pair of operators for each mode.
- *(F2) The scalar response.* $\alpha_\phi(v)=\int v\,\big(-(\Box+\mu^2)\phi\big)\,d^4x$, with $\Box=\partial_t^2-\nabla^2$ in units in which the characteristic constant is one.
- *(F3) The first-order relations.* Elements $\gamma^\mu$ of an algebra with $\gamma^\mu\gamma^\nu+\gamma^\nu\gamma^\mu=2\eta^{\mu\nu}$ with $\eta=\mathrm{diag}(1,-1,-1,-1)$, supplied, not derived.
- *(F4) A connection.* Elements $A_\mu$ of an algebra with commuting derivations $\partial_\mu$, and $D_\mu=\partial_\mu+A_\mu$ on fields; on a field strength, and on every quantity that transforms by conjugation, the variation of the connection included, $D_\mu F=\partial_\mu F+[A_\mu,F]$.
- *(F5) The linear constitutive response of the gauge field,* $F/g^2$, with a constant coupling $g\ne0$, and a symmetric, bilinear, non-degenerate pairing $\langle\cdot,\cdot\rangle$ of field strengths that is unchanged by conjugation, compatible with the derivations, $\partial_\mu\langle X,Y\rangle=\langle\partial_\mu X,Y\rangle+\langle X,\partial_\mu Y\rangle$, and whose sign is fixed by convention.

**Known results.** The field strength as a commutator of covariant derivatives and the quadratic gauge action (III.06.T03, III.06.C03) are those of Yang and Mills (1954); the equation of the free scalar field is that of Klein (1926) and Gordon (1926), and its first-order factorization that of Dirac (1928).

## Modes and field operators

**III.06.T01 (Theorem, the commutator of a field operator; formal in part).** *Conditions.* For finitely many modes the identity holds pointwise. For a complete orthonormal family the kernel is $\delta_{xy}$ on a space of sequences; on $L^2(\mathbb R^d)$ it is not a function and the statement is meant after smearing with test functions. For bosonic mode operators and $\Psi(x)=\sum_ju_j(x)\,a_j$:

$$[\Psi(x),\Psi^\dagger(y)]=\sum_ju_j(x)\,\overline{u_j(y)}=:K(x,y).$$

For orthonormal modes $K$ is Hermitian and reproduces itself under integration: it is the kernel of the projection on the span of the modes. *(Formal: `ccr_same`, `ccr_distinct`, `lower_commute`, `field_commutator_kernel`, `kernel_is_projection`, `kernel_hermitian`, `kernel_integral`, the commutator for two modes; the kernel for finitely many modes, for finite sums and for an integral; `field_commutator_finite`, the commutator for any finite number of modes; `kernel_projects_on_span`, `kernel_annihilates_orthogonal`, the projection on the span, on a finite set of points; `kernel_integral_apply`, `kernel_projects_on_span_integral`, `kernel_annihilates_orthogonal_integral`, the same for an integral. The statements for a complete family, on a space of sequences and after smearing, are by hand.)*

For a complete orthonormal family of modes on $L^2(\mathbb R^d)$ the kernel is that of the identity, which is not a function: the field at a point is then not an operator, and fields are smeared with test functions. Products of field operators are taken on the vectors with finitely many particles.

**III.06.T02 (Theorem, a cut-off of the occupations loses the commutator; formal).** With finitely many modes and occupations cut off at a finite value the operators are finite matrices, the commutator of any two has trace zero, and no commutator equals the identity. *(Formal: `cutoff_commutator_trace`, `commutator_trace_zero_ne_one`.)*

Hence unbounded occupations are needed for the bosonic relations. This is a condition on the representation; in this paper the occupations are unbounded.

## The free equation of second order

**III.06.C01 (Conditional theorem, the scalar action and its equation; under F2; formal in one step).** The response of F2 is symmetric on fields of compact support. Its radial integral is

$$S[\phi]=\tfrac12\int\big(\partial_\nu\phi\,\partial^\nu\phi-\mu^2\phi^2\big)\,d^4x,$$

and variations vanishing on the boundary give $(\Box+\mu^2)\phi=0$. A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ solves it exactly when $\omega^2=\mu^2+|\mathbf k|^2$.

*Proof.* Symmetry: $\int v\,\Box\phi=\int\phi\,\Box v$ by two integrations by parts. The radial integral of a linear symmetric response is half its value on the pair $(\phi,\phi)$: $S=\tfrac12\alpha_\phi(\phi)=-\tfrac12\int\phi(\Box+\mu^2)\phi$, and one integration by parts gives the displayed form. ∎ *(Formal: `wave_operator_symmetric`, one integration by parts in one direction; the symmetry, by integrating twice in each direction, and the remaining steps are proved by hand.)*

This is the Klein–Gordon equation. Its relation of frequency and wave number is that of II.02.T05 with $\omega_0=\mu$ and unit constant; this is the hyperbolic branch of the kinematics, which appears here as the equation of a free field.

## The free equation of first order

**III.06.C02 (Conditional theorem, the factorization; under F3; formal).** *Conditions.* The matrices are constant and commute with the derivatives, the mass is a constant scalar, and the fields are smooth, so that the partial derivatives commute. With $\Gamma=\gamma^\nu\partial_\nu$: $\Gamma^2=\Box$, and

$$(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2).$$

A solution of $(i\Gamma-\mu)\psi=0$ satisfies $(\Box+\mu^2)\psi=0$ in each component.

*Proof.* $\Gamma^2=\tfrac12(\gamma^\mu\gamma^\nu+\gamma^\nu\gamma^\mu)\partial_\mu\partial_\nu=\eta^{\mu\nu}\partial_\mu\partial_\nu$, since the derivatives commute. Expanding the product gives the second relation. ∎ *(Formal: `clifford_square`, `clifford_commuting`, `first_order_factorization`, `dirac_implies_second_order`; `first_order_solution_second_order`, the consequence for a solution, for linear operators with $\Gamma^2=\Box$ on a space of fields. `gamma_derivative_squared`, that $\Gamma$ formed with the partial derivatives of functions with several components (`gammaDerivative`) satisfies $\Gamma^2=\eta^{\mu\nu}\partial_\mu\partial_\nu$ on functions twice continuously differentiable at the point. For $\Gamma$ and $\Box$ as linear maps of the space of smooth functions with several components (`smoothFields`, `gammaOperator`, `boxOperator`), on which the partial derivatives commute: $\Gamma^2=\Box$, `gamma_operator_squared`; the factorization, `factorization_on_smooth_fields`; the consequence for a smooth solution, at every point, `smooth_first_order_solution_second_order`.)*

This is the factorization of Dirac. The converse fails: the second-order equation by itself selects neither the elements $\gamma^\mu$, nor the number of components, nor a first-order equation, nor a statistics. The relations F3 are supplied.

## Gauge structures

**III.06.T03 (Theorem, the field strength as a commutator; an identity; formal).** Under F4, for every $\psi$:

$$[D_\mu,D_\nu]\psi=F_{\mu\nu}\psi,\qquad F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu+[A_\mu,A_\nu].$$

Under a gauge transformation $D'_\mu=UD_\mu U^{-1}$: $F'_{\mu\nu}=UF_{\mu\nu}U^{-1}$.

*Proof.* Antisymmetrize

$$D_\mu D_\nu\psi=\partial_\mu\partial_\nu\psi+(\partial_\mu A_\nu)\psi+A_\nu\partial_\mu\psi+A_\mu\partial_\nu\psi+A_\mu A_\nu\psi .$$

$UD_\mu U^{-1}UD_\nu U^{-1}=UD_\mu D_\nu U^{-1}$. By the product rule $D'_\mu=\partial_\mu+A'_\mu$ with $A'_\mu=UA_\mu U^{-1}-(\partial_\mu U)U^{-1}$, so that $F'_{\mu\nu}$ is formed from $A'$ as $F_{\mu\nu}$ is from $A$; here $\partial_\mu\partial_\nu U=\partial_\nu\partial_\mu U$ is used, the derivations of F4 commuting. ∎ *(Formal: `curvature_from_commutator`, for $\psi$ in the algebra of the potentials; `curvature_from_commutator_module`, for fields with values in another space; `curvature_conjugation`, and `field_strength_gauge_transform`, that $[D'_\mu,D'_\nu]\psi=(UF_{\mu\nu}U^{-1})\psi$. `transformed_covariant_derivative`, that $D'_\mu=\partial_\mu+A'_\mu$; `field_strength_of_transformed_potential`, that the field strength formed from $A'$ is $UF_{\mu\nu}U^{-1}$, for derivations that commute on $U$.)*

These are identities: they hold for every connection, with no equation assumed. For commuting $A_\mu$ the last term vanishes and $F$ is the field strength of chapter 6 of Paper II, with its two identities. The covariant derivative of II.07.C01 is the case of one component.

**III.06.C03 (Conditional theorem, the quadratic gauge action and its equation; under F4, F5 and the conditions stated; formal in two steps).** *Conditions, for the variation and the equation.* The connection and its variations are smooth functions on a region of spacetime with values in the algebra, the indices are raised with the constant $\eta$ of F3, and the pairing is taken at each point. The integral $\int\partial_\mu h\,d^4x$ vanishes for every smooth scalar function $h$ of compact support, as it does for the coordinate derivatives; this does not follow from F4 and F5 for derivations in general. The invariance of the pairing is used in its infinitesimal form, $\langle[A,X],Y\rangle+\langle X,[A,Y]\rangle=0$. For the linear response $F/g^2$ the radial integral in the space of field strengths is $\langle F,F\rangle/2g^2$ for each independent component; the independent components are the pairs $\mu<\nu$, each counted twice in the sum over all $\mu$, $\nu$; hence

$$S=\frac1{4g^2}\int\langle F_{\mu\nu},F^{\mu\nu}\rangle\,d^4x .$$

With $\delta F_{\mu\nu}=D_\mu\delta A_\nu-D_\nu\delta A_\mu$ and one integration by parts, variations of compact support give $D_\mu F^{\mu\nu}=0$.

*Proof.* $\delta S=\tfrac1{g^2}\int\langle D_\mu\delta A_\nu,F^{\mu\nu}\rangle=-\tfrac1{g^2}\int\langle\delta A_\nu,D_\mu F^{\mu\nu}\rangle$, since $\partial_\mu\langle X,Y\rangle=\langle D_\mu X,Y\rangle+\langle X,D_\mu Y\rangle$ by the compatibility of the pairing with the derivations and its invariance, and the integral of the left side vanishes for $X$ of compact support; non-degeneracy gives the equation. ∎ *(Formal: `radial_density`, `density_pairs`. The variation and the equation are derived by hand.)*

This is the action of Yang and Mills with its equation. The equation is dynamical: it holds for stationary connections. The constitutive choice F5 has to be justified separately; the coupling $g$ is not identified with any coupling of the models of chapter 7.

## The free equations on a configuration of the spacetime–scale model

The free equations of Appendix A.6 (The free equation of second order) and Appendix A.6 (The free equation of first order) use the quadratic form $p_t^2-|\mathbf p|^2$ on phase covectors and a representation of its Clifford relations. Here the form is that of a configuration of the geometry with a scale dimension, the scale-dependent form of the deformation theory (Paper I, the part before chapter 10, and chapter 11), called here the spacetime–scale model. On a stationary configuration $s=f(x)$ with clock rate $N_f$ and spatial metric $q_f$ (I.11.T02), and with one constant $c_*>0$ for all directions (II.02.C04), put

$$G_f=c_*^2N_f^2\,dt^2-q_f,\qquad w_f=\sqrt{|\det G_f|},\qquad Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta .$$

The two configurations of II.03.T06 are used: the flat reference $s=0$ and the static family $s=f_m$, $f_m(r)=2\sqrt{2m(r-2m)}$, with $A=1-2m/r$, on which the square of the clock rate is $A$ and the spatial metric is $A^{-1}dr^2+r^2d\Omega^2$.

**III.06.C04 (Conditional theorem, the scalar equation on a configuration; under F2 with the form of the configuration; formal in part).** The functional $S_f[\phi]=\tfrac12\int w_f\big(G_f^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi-\mu^2\phi^2\big)$ is stationary at a field $\phi$ of class $C^2$, with $w_f$ and $G_f^{\alpha\beta}$ of class $C^1$, for variations of compact support exactly when

$$w_f^{-1}\partial_\alpha\big(w_fG_f^{\alpha\beta}\partial_\beta\phi\big)+\mu^2\phi=0 .$$

On $s=0$, in Cartesian coordinates, $w_f=c_*$ and the equation is $(c_*^{-2}\partial_t^2-\Delta+\mu^2)\phi=0$, which with $c_*=1$ is III.06.C01. On $s=f_m$ the form has the diagonal entries $c_*^2A$, $-A^{-1}$, $-r^2$, $-r^2\sin^2\vartheta$, $w_f=c_*r^2\sin\vartheta$ (in the chart $r>2m$, $0<\vartheta<\pi$), and

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0 .$$

*Proof.* $\delta S_f[v]=\int w_f\big(G_f^{\alpha\beta}\partial_\alpha v\,\partial_\beta\phi-\mu^2v\phi\big)=-\int v\,\big[\partial_\alpha(w_fG_f^{\alpha\beta}\partial_\beta\phi)+w_f\mu^2\phi\big]$, by integration by parts with the variation vanishing at the boundary. The two forms follow by substitution. ∎ *(Formal: `weighted_parts`, the step of variation in one variable; `static_density`, `static_form_reciprocal`, `static_scalar_coefficients`, the coefficients of the static form. The assembly in four variables is by hand. Program R01.)*

**III.06.C05 (Conditional theorem, the symbol of the first-order equation on a configuration; under F3; formal in part).** If $\gamma^a$ satisfy $\gamma^a\gamma^b+\gamma^b\gamma^a=2\eta^{ab}$ and $\gamma_f^\alpha=e_a{}^\alpha\gamma^a$ in a frame of $G_f$ (a diagonal frame suffices for the two configurations), then for every covector $p$

$$\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I .$$

On the static form, with the coframe $(c_*\sqrt A\,dt,\ dr/\sqrt A,\ r\,d\vartheta,\ r\sin\vartheta\,d\varphi)$, $Q_f(p)=p_t^2/(c_*^2A)-A\,p_r^2-p_\vartheta^2/r^2-p_\varphi^2/(r^2\sin^2\vartheta)$, the quadratic form of the scalar operator of III.06.C04, and the first-order equation with the connection of this coframe is

$$\Big[\frac{i\gamma^0}{c_*\sqrt A}\partial_t+i\gamma^1\sqrt A\Big(\partial_r+\frac1r+\frac{A'}{4A}\Big)+\frac{i\gamma^2}{r}\Big(\partial_\vartheta+\tfrac12\cot\vartheta\Big)+\frac{i\gamma^3}{r\sin\vartheta}\partial_\varphi-\mu\Big]\psi=0 .$$

The terms $1/r+A'/(4A)$ and $\tfrac12\cot\vartheta$, multiplied by the factors $\sqrt A$ and $1/r$ that stand before their brackets, are half the divergences of the radial and of the polar frame vector, $\tfrac12w_f^{-1}\partial_\mu(w_fe_a{}^\mu)$. The connection is the torsion-free metric connection, $de^a+\omega^a{}_b\wedge e^b=0$, with $\nabla_\mu=\partial_\mu+\tfrac14\omega_{bc\mu}\gamma^b\gamma^c$ on the components; its contraction $\tfrac14\gamma^a\omega_{bca}\gamma^b\gamma^c$ is half the divergence of each frame vector times its $\gamma^a$, together with a part totally antisymmetric in the three indices, and that part vanishes for a diagonal coframe, for which $e^a\wedge de^a=0$. On $s=0$, in the Cartesian frame and with $c_*=1$, the equation is III.06.C02. On each configuration the temporal and radial part of $Q_f$ is the form preserved by the dual of the reciprocal action of scale (II.03.T07): the form of the kinematic branch in the temporal and radial part, the principal symbol of the scalar equation up to its sign and the square of the Clifford symbol are one form.

*Proof.* $(\gamma_f^\alpha p_\alpha)^2=\tfrac12\{\gamma_f^\alpha,\gamma_f^\beta\}p_\alpha p_\beta=e_a{}^\alpha e_b{}^\beta\eta^{ab}p_\alpha p_\beta=G_f^{\alpha\beta}p_\alpha p_\beta$. ∎ *(Formal: `clifford_square`, `frame_clifford_square`, the symbol in a diagonal frame; `static_connection_coefficient`, the coefficient $A'/(4A)$. The equation with its connection terms is by hand. Program R01.)*

**III.06.T04 (Theorem, the phase factor of a scale mode on a configuration; formal).** For the phase $d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x-\kappa\,ds$ of the model (I.10.T01), a mode $e^{i\kappa s}$ restricted to a configuration carries the factor $e^{i\kappa f}$, and

$$\partial_\alpha\big(e^{i\kappa f}\phi\big)=e^{i\kappa f}\big(\partial_\alpha\phi+i\kappa\,\partial_\alpha f\,\phi\big).$$

*(Formal: `phase_factor_derivative`. Program R01.)* For one mode this is a change of phase; two modes compared coherently carry the relative factor $e^{i(\kappa_1-\kappa_2)f}$, which has no counterpart on the flat form.

The quadratic form and its Clifford representation, which the free equations use, are thus those of a configuration of the model, and the same construction gives the equations on the flat reference and on the static gravitational family. The discussion is in Paper IV, chapter 1.

## The equations of chapter 6, with their domains and conditions

| Relation | Kind | Domain and condition |
|---|---|---|
| $[\Psi(x),\Psi^\dagger(y)]=K(x,y)$ | identity of the representation | bosonic modes; finite-particle vectors |
| $(\Box+\mu^2)\phi=0$ | dynamics | F2; variations vanishing on the boundary |
| $(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2)$ | identity | F3 |
| $[D_\mu,D_\nu]=F_{\mu\nu}$; $F'=UFU^{-1}$ | identity | every connection |
| $D_\mu F^{\mu\nu}=0$ | dynamics | F4, F5 with the conditions of III.06.C03; no sources |
| the scalar and the first-order equation on a configuration (III.06.C04, III.06.C05) | dynamics | F2, F3 with the form of the configuration; for the first-order equation the torsion-free metric connection; on the static family $r>2m>0$ |

**Units.** The characteristic constant and the action constant are one in Appendix A.6 (Modes and field operators) to Appendix A.6 (Gauge structures), where $\mu$ is a frequency at rest; in Appendix A.6 (The free equations on a configuration of the spacetime–scale model) $c_*$ is written and $\mu$ is the frequency at rest divided by $c_*$.

## Conditions and open points of chapter 6

**Conditional.** The equations on a configuration of the spacetime–scale model are conditional on F2 and F3 with the form of the configuration, the first-order equation also on the choice of the torsion-free metric connection of the frame (III.06.C04, III.06.C05). The scalar action and its equation are conditional on the response F2 (III.06.C01), the factorization on the relations F3 (III.06.C02), and the quadratic gauge action with its equation on the response F5 and the conditions stated with it (III.06.C03).

**Representability alone.** Each of F1 to F5 is a selection; none is derived from the two principles.

**Not shown.**
- The quantized free field as operators on a space with infinitely many modes, with its domains: only the mode algebra and the kernel are given.
- The scalar action beyond one integration by parts, and the gauge equation, as formal statements.
- Sources for the gauge field; the coupling of the first-order field to a gauge connection.
- The relations F3 and the statistics of the first-order field from anything more basic.
