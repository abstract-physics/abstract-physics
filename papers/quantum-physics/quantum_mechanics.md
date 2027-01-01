# Wave mechanics

*Paper III, chapter 2.*

## 1. The wave equation from one functional

$$ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi . \qquad\text{(III.02.C01)}$$

Here $\psi$, the wave function, is a complex function of position and time, $a>0$ is the action constant, in established notation $\hbar$, $b>0$ is a second real constant with $m=a^2/2b$, and $V$ is a real function. The equation holds exactly when the wave functional

$$S_\psi=\int\Big[\frac{ia}{2}\big(\psi^*\partial_t\psi-\psi\,\partial_t\psi^*\big)-b\,|\nabla\psi|^2-V|\psi|^2\Big]d^dx\,dt$$

is stationary under variations with vanishing boundary terms, for $\psi$ once continuously differentiable in time and twice in space and $V$ continuous. The functional is a constitutive choice; no relation between frequency and wave number is assumed in it, and no velocity is used. With $\psi^*$ and $\psi$ varied independently, the change of the integrand under $\psi^*\to\psi^*+e$ is

$$e\,\big(ia\,\partial_t\psi+b\,\nabla^2\psi-V\psi\big)-\partial_t\Big(\frac{ia}{2}\,e\,\psi\Big)-b\,\nabla\cdot(e\,\nabla\psi),$$

the product of $e$ with the difference of the two sides of the equation, a time derivative and a divergence. With $a=\hbar$ and $b=\hbar^2/2m$ this is the Schrödinger equation of one scalar particle. Its two sides are two different actions on histories, $ia\,\partial_t$ and $-b\,\nabla^2+V$, that agree exactly on the solutions: the first of the two principles, $AG\doteq BG$.

For a bounded, measurable, non-negative $V$ that does not depend on time the evolution is $U(t)=e^{-itH/a}$ with the self-adjoint $H=-b\,\nabla^2+V$, and $\lVert U(t)\psi\rVert=\lVert\psi\rVert$ for every square-integrable $\psi$ (III.02.C02, III.02.T01). For solutions with the derivatives named above the density is also conserved locally, $\partial_t|\psi|^2+\nabla\cdot\mathbf j=0$ with $\mathbf j=\frac{2b}a\,\mathrm{Im}(\psi^*\nabla\psi)$ (III.02.T04).

## 2. The uncertainty relation of position and momentum

With $\hat p_j=-ia\,\partial_j$, for which $[\hat x_i,\hat p_j]=ia\,\delta_{ij}$ on differentiable functions (III.02.T05), every square-integrable $\psi$ with $x_j\psi$ and $k_j\widehat\psi$ square-integrable satisfies, for all real $\alpha$, $\beta$ and with no smoothness or decay assumed beyond this (III.02.T07),

$$\lVert(x_j-\alpha)\psi\rVert\,\lVert(\hat p_j-\beta)\psi\rVert\ \ge\ \frac a2\,\lVert\psi\rVert^2 .$$

It follows from the identity $\langle x_j\psi,\hat p_j\psi\rangle-\langle\hat p_j\psi,x_j\psi\rangle=ia\,\lVert\psi\rVert^2$, which holds on this domain, and the Cauchy–Schwarz inequality. The relation $[Q,P]=ia$ cannot hold for matrices of finite size nor for bounded operators on any space, so in every realization of a canonical pair at least one of the two operators is unbounded, and here both are; the identity and the bound hold also for states on which the products $\hat x_j\hat p_j$ and $\hat p_j\hat x_j$ are not defined.

## 3. The second principle in the stationary amplitude

In one space dimension, with $V$ independent of time, a stationary wave $\psi=e^{-iEt/a}u(x)$ turns the wave equation into $-b\,u''+Vu=Eu$. Where $u\ne0$ the logarithmic derivative $B=u'/u$ satisfies (III.02.T10)

$$B'+B^2=\frac{u''}u=\frac{V-E}{b} .$$

This is the second principle with the source $K=(V-E)/b$, obtained from $u'=Bu$ by one differentiation (I.02.T02). For a given $E$ the source is independent of $u$; for a bound state $E$ is itself restricted, by requiring $u$ to be square-integrable, to the levels of the energy, and in that sense the source is not given before the object.

Appendix A.2 gives the conditions and proofs, the equations of the means (III.02.T05), the bound for the spreads of place and of the rate of place (III.02.T11), the known extension to the Coulomb potential, and the equations of amplitude and phase (III.02.T08).
