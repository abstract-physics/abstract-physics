# Classical motion and fields from quantum means

*Paper IV, chapter 3.*

## 1. The mean force on a wave

$$\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle,\qquad\big|\langle F(x)\rangle-F(\bar x)\big|\le\frac M2\,\big\langle|x-\bar x|^2\big\rangle .\qquad\text{(IV.03.T02)}$$

$\bar x=\langle x\rangle$ is the mean place of a normalized wave under a force $F$, in any dimension, and $M$ bounds the norm of the second derivative of $F$, as a bilinear map, on the whole space or on a convex region that carries the wave; the second moment is finite, and the domain is one on which the equation of the means (III.02.T05) holds. The bound is Taylor's formula about the mean place,

$$F(x)=F(\bar x)+F'(\bar x)(x-\bar x)+R,\qquad|R|\le\frac M2|x-\bar x|^2,$$

in which the mean of the middle term is zero. For a force of first degree, that is, affine in the place, the error is zero, and the map from a wave to its mean place and momentum is a reduction. Otherwise, for a body of mass $m>0$ with $m\,d\langle x\rangle/dt=\langle p\rangle$, a force with Lipschitz constant $L>0$ on a region that contains both trajectories, and an error of the mean force that stays below $\varepsilon$ up to the time $t$, the mean place stays within $\frac\varepsilon L\big(\cosh(\sqrt{L/m}\,t)-1\big)$ of the classical one with the same initial place and momentum (IV.03.C01); $\varepsilon$ depends on the width of the wave along the motion, a quantity that the classical description does not contain.

## 2. The mean field of a quantum state

The field is taken in a periodic box with uniform constant coefficients $\rho_s>0$, $H>0$, no charge density, and finitely many modes with wave vectors $\mathbf k\ne0$; the source is prescribed, transverse, of zero mean over the box, and in the span of these modes. Each mode, of frequency $\omega=\lvert\mathbf k\rvert\sqrt{H/\rho_s}$, is assumed to carry a lowering operator $b$ and its adjoint $b^\dagger$ with $[b,b^\dagger]=1$ (III.05.T05) and the energy $a\omega\,b^\dagger b-\gamma c\,(b+b^\dagger)\sqrt{a/2\rho_s\omega}$, with $a>0$ the action constant, $\gamma$ the conversion constant of the field and $c$ the real coefficient of the source; this input is an added premise. For any state with finite mean amplitudes, on a domain on which the equation of the means holds, the mean amplitude $\alpha=\langle b\rangle$ then obeys the equation of the classical mode (IV.03.C02, IV.03.T03),

$$i\dot\alpha=\omega\alpha-\frac{\gamma c}{\sqrt{2\rho_s\omega a}},$$

because the equation of the mean is linear in the mode operators, the case of first degree of section 3.1. So the mean field obeys the field equations of Paper II with the same prescribed source.

## 3. The energy beyond the mean field

With the energy of a mode taken as $a\omega\,(b^\dagger b+\tfrac12)$, the field energy of a vector state $\psi$ of unit norm with a finite mean number of quanta in each of finitely many modes is, with $U$ the classical field energy (IV.03.T04),

$$U[\text{mean field}]+\sum_ja\omega_j\,r_j+\sum_j\tfrac12a\omega_j,\qquad r_j=\lVert(b_j-\alpha_j)\psi\rVert^2\ge0,$$

which follows from the mean of $b^\dagger b=(b-\alpha)^\dagger(b-\alpha)+\bar\alpha b+\alpha b^\dagger-|\alpha|^2$. The remainders $r_j$ all vanish exactly when the state is a joint eigenvector of the lowering operators. The map from a state to its mean field is a reduction that loses this part: a state of exactly $n\ge1$ quanta and the state without quanta have the same mean amplitude, zero, and energies that differ by $n\,a\omega$ (IV.03.X02). The sums are over finitely many modes: in the state without quanta the mean square of the field at a point grows without limit as the cut-off on the wave vectors is raised.

Appendix A.3 holds the proofs, the conditions in full, the three occupation laws with their two classical limits (IV.03.T05, IV.03.T06), and the backgrounds of the quantum branch (IV.03.P01).
