# Scalar and gauge fields

*Paper III, chapter 6.*

## 1. The free scalar field

$$S[\phi]=\tfrac12\int\big(\partial_\nu\phi\,\partial^\nu\phi-\mu^2\phi^2\big)\,d^4x,\qquad(\Box+\mu^2)\phi=0 . \qquad\text{(III.06.C01)}$$

$\Box=\partial_t^2-\nabla^2$ in units in which the characteristic constant is one, and $\mu$ is a frequency at rest. The action is the radial integral (I.04.T06, I.05.T06) of the selected linear response $\alpha_\phi(v)=\int v\,\big(-(\Box+\mu^2)\phi\big)\,d^4x$, which is symmetric on fields of compact support; the equation is the condition of stationarity under variations vanishing on the boundary. The radial integral of a linear symmetric response is half its value on the pair $(\phi,\phi)$,

$$S=\tfrac12\alpha_\phi(\phi)=-\tfrac12\int\phi\,(\Box+\mu^2)\phi\,d^4x ,$$

and one integration by parts gives the displayed action. A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ solves the equation exactly when $\omega^2=\mu^2+|\mathbf k|^2$, the relation of the hyperbolic kinematics (II.02.T05) with $\omega_0=\mu$ and unit constant.

## 2. The gauge field

$$S=\frac1{4g^2}\int\langle F_{\mu\nu},F^{\mu\nu}\rangle\,d^4x,\qquad D_\mu F^{\mu\nu}=0 . \qquad\text{(III.06.C03)}$$

The connection $A_\mu$ has values in an algebra with commuting derivations $\partial_\mu$; $D_\mu=\partial_\mu+A_\mu$ on fields and $D_\mu F=\partial_\mu F+[A_\mu,F]$ on field strengths and on the variation $\delta A_\nu$; and $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu+[A_\mu,A_\nu]$ is the commutator $[D_\mu,D_\nu]$ for every connection, with $F'_{\mu\nu}=UF_{\mu\nu}U^{-1}$ under a gauge transformation $D'_\mu=UD_\mu U^{-1}$ (III.06.T03). The action is the radial integral, in the space of field strengths, of the selected response $F/g^2$, linear in $F$: it is $\langle F,F\rangle/2g^2$ for each pair $\mu<\nu$, which gives the factor $1/4g^2$ in the sum over all $\mu$, $\nu$. The coupling $g\ne0$ is constant, and the pairing $\langle\cdot,\cdot\rangle$ is symmetric, non-degenerate, unchanged by conjugation and compatible with the derivations. For smooth connections and variations of compact support, $\delta F_{\mu\nu}=D_\mu\delta A_\nu-D_\nu\delta A_\mu$ and one integration by parts give

$$\delta S=\frac1{g^2}\int\langle D_\mu\delta A_\nu,F^{\mu\nu}\rangle=-\frac1{g^2}\int\langle\delta A_\nu,D_\mu F^{\mu\nu}\rangle ,$$

and the non-degeneracy of the pairing gives the equation. For commuting $A_\mu$ the field strength is that of chapter 6 of Paper II.

## 3. Free fields on a configuration of scale

On a stationary configuration $s=f(x)$ of the geometry with a scale dimension (the spacetime–scale model), with clock rate $N_f$ and spatial metric $q_f$ (I.11.T02), and with one constant $c_*>0$ for all directions (II.02.C04), the quadratic form is $G_f=c_*^2N_f^2\,dt^2-q_f$, with $w_f=\sqrt{|\det G_f|}$. The action of section 6.1 with this form, $S_f[\phi]=\tfrac12\int w_f\big(G_f^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi-\mu^2\phi^2\big)$, is stationary for variations of compact support exactly when (III.06.C04)

$$w_f^{-1}\partial_\alpha\big(w_fG_f^{\alpha\beta}\partial_\beta\phi\big)+\mu^2\phi=0 ,$$

for $\phi$ of class $C^2$ and coefficients of class $C^1$; here $\mu$ is the frequency at rest divided by $c_*$. On the flat reference $s=0$, in Cartesian coordinates and with $c_*=1$, this is the equation of section 6.1. On the static family $s=f_m$ of II.03.T06, with $A=1-2m/r$, a length $m>0$, $r>2m$ and $\Delta_{S^2}$ the Laplace operator of the unit sphere, it is

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0 .$$

The symbol of the equation of first order has the same quadratic form as its square. With supplied elements $\gamma^a$, $\gamma^a\gamma^b+\gamma^b\gamma^a=2\eta^{ab}$, and $\gamma_f^\alpha=e_a{}^\alpha\gamma^a$ in an orthonormal frame $e_a$ of $G_f$, $G_f^{\alpha\beta}=e_a{}^\alpha e_b{}^\beta\eta^{ab}$ with $\eta=\mathrm{diag}(1,-1,-1,-1)$, the symbol $\gamma_f^\alpha p_\alpha$ satisfies $(\gamma_f^\alpha p_\alpha)^2=Q_f(p)\,I$ with $Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta$ for every covector $p$ (III.06.C05). On the flat reference, with $\Gamma=\gamma^\nu\partial_\nu$ on smooth fields, $(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2)$, so that every solution of $(i\Gamma-\mu)\psi=0$ satisfies the scalar equation in each component (III.06.C02).

Appendix A.6 gives the conditions and proofs, the first-order equation on the static family, the commutator of a field operator (III.06.T01) and the phase of a scale mode (III.06.T04).
