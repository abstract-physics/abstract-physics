# Electromagnetic evolution, charge and flux

*Topical paper, chapter 4.*

## 1. Charge as an integer multiple of a unit

$$e^{2\pi iq/u}=1\iff\frac qu\in\mathbb Z,\qquad\text{so that}\qquad q=nu,\ \ n\in\mathbb Z .\qquad\text{(ATG.04.C05)}$$

The premise (Z) is that the phase of charged matter is a cycle: one turning of the phase, with the real parameter $s$, acts on all kinds of matter, on a kind of charge $q$ by $e^{2\pi isq/u}$ with one constant $u>0$, and the full turn $s=1$ acts as the identity on every kind. The displayed equivalence then gives $q=nu$; conversely, charges that are integer multiples of one $u$ satisfy the premise. The integer $n=q/u$ is the label of the kind of matter. A body whose total charge is smaller than $u$ in absolute value has the charge zero, since the total is $Nu$ with an integer $|N|<1$. The existence of a unit of charge is thus the statement that the phase returns for all matter at once, a recurrence in the sense of ATG.03.T01. With $u$ every $u/k$, $k=1,2,\dots$, has the same property, so the unit is named in each application, and labels and losses are relative to it.

## 2. The flux period

A flux $\Phi$ is confined to a tube, with no field where the matter is, and the matter, of charge $q\ne0$, is described by the wave of II.07.C01. Under the premise (Z), for carriers of the label $n\ne0$ the least period, in the enclosed flux, of the energy levels and of the interference of two paths round the tube is (ATG.04.C06)

$$P_n=\frac{P_1}{|n|},\quad P_1=\frac hu,\qquad\log\frac{P_1}{P_n}=\sum_pv_p(n)\log p ,$$

with $h$ the action constant times $2\pi$ and $v_p(n)$ the exponent of the prime $p$ in $n$: the right side is the sum over the primes of the losses at scale one (ATG.02.T01). The period comes from the levels of a ring of radius $R$ round the tube, for inertia $m$ and no other potential,

$$\frac{\hbar^2}{2mR^2}(l-\nu)^2,\qquad l\in\mathbb Z,\qquad\nu=\frac{nu\Phi}h ,$$

whose set is unchanged by $\nu\to\nu+1$, with $l\to l+1$, and contains zero only at integer $\nu$, so that its least period is one; the interference, with the phase $2\pi\nu$, has the same period. The sum of the losses of an integer is here the logarithm of the ratio of two measured fluxes. For several kinds of carriers, with labels not all zero, the least common period of their separate readings is $P_1/g$, with $g$ the greatest common divisor of the labels. In a plane system whose coupled cycles have the integer matrix $K$ and the coupling $t$ to the flux, the return of the cycles gives the conductance $(t^{\mathsf T}K^{-1}t)\,e^2/h$ (ATG.04.C07, on premise HC).

## 3. The free field as one rotation

With constant $\epsilon_s$ and $\kappa$, $c_{\rm EM}^2=1/(\epsilon_s\kappa)$ and $\mathbf F=\sqrt{\epsilon_s}\,\mathbf E+i\,\mathbf B/\sqrt\kappa$, the two evolution equations of II.06.C01 without sources, $\rho=0$ and $\mathbf J_{\rm eff}=0$, are one relation (ATG.04.T01):

$$i\,\partial_t\mathbf F=c_{\rm EM}\,\nabla\times\mathbf F .$$

Its imaginary and real parts are $\partial_t\mathbf E=c_{\rm EM}^2\nabla\times\mathbf B$ and $\partial_t\mathbf B=-\nabla\times\mathbf E$. The rate and the curl are two distinct actions that agree on $\mathbf F$, an instance of the first principle; a rotation is here an operator $J$ with $J^2=-1$ on a plane, and a turning of a body in space is not presupposed. At each wave vector $\mathbf k\ne0$ this operator is the quarter turn $J_{\mathbf k}\mathbf v=\hat{\mathbf k}\times\mathbf v$ of the plane transverse to $\mathbf k$: the curl is $i|\mathbf k|J_{\mathbf k}$, so that $\partial_t\mathbf F=c_{\rm EM}|\mathbf k|\,J_{\mathbf k}\mathbf F$. Applied twice, with $\nabla\cdot\mathbf F=0$, the relation gives $\partial_t^2\mathbf F=c_{\rm EM}^2\nabla^2\mathbf F$.

Up to their constants the free equations follow from four conditions (ATG.04.C01): the fields in space are real, and the field at each wave vector is a pair of transverse vectors with a linear evolution of first order in the time (R1); the evolution is unchanged under the turnings of space and under the reflection $\mathbf r\mapsto-\mathbf r$, one vector changing its sign under the reflection and the other not (R2); a positive quadratic form $\frac12(\alpha_e|\mathbf e|^2+\alpha_b|\mathbf b|^2)$ is conserved (R3); the rate is of first degree in the wave number (R4). The curl is derived and is not among the conditions. An operator of the transverse plane that commutes with the turnings about $\mathbf k$ is $x+yJ_{\mathbf k}$, and $J_{-\mathbf k}=-J_{\mathbf k}$: between two vectors of opposite behaviour under the reflection only the part in $J_{\mathbf k}$ remains, and the conserved form excludes the coupling of each vector to itself. With R4 the coupling is a constant times $i|\mathbf k|J_{\mathbf k}$, which is the curl.

Appendix A.4 holds the premises in full, the proofs, the equations with sources from the work of the sources (ATG.04.C09), and the conditions of refutation (ATG.04.P01).
