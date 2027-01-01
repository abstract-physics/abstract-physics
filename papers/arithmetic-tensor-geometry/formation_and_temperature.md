# Film stiffness and the onset of coherence

*Topical paper, chapter 6.*

## 1. The stiffness and the number of carriers

$$J\le\frac{\hbar^2n}{m} . \qquad\text{(ATG.06.T01)}$$

$J$ is the stiffness, the response of the least free energy $F(\mathbf A_s)$, per area or per volume, to a uniform $\mathbf A_s$: $F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)=J\,u^2A_s^2/\hbar^2$ to second order; for a film it is the stiffness of the phase (premise S3 of ATG.05.C03). $n$ is the density and $m$ the inertia of the carriers of the label $1$, and $u$ the unit of charge. The bound holds whatever the interaction, at every temperature at which the response exists, on two premises: the state at the temperature $T$ is the one of least free energy (premise E), and each carrier has the kinetic energy $|\mathbf p-u\mathbf A_s|^2/2m$ while the interaction does not contain the field (premise K).

The state of least free energy without field, taken as a trial state in the field, keeps its entropy and its interaction; its kinetic energy changes, per unit of area or volume, by a term linear in $\mathbf A_s$ and by $u^2A_s^2n/2m$. The least free energy in the field is not larger than that of the trial state, and the sum for $\mathbf A_s$ and $-\mathbf A_s$ removes the linear term:

$$F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)\le\frac{u^2A_s^2\,n}{m} .$$

## 2. The upper bound on the transition temperature of a layer

In a film, a layer in which coherence is lost by free vortices, $k_BT_c=\pi J_c/2g^2$, where the label $g\ge1$ of the film is formed from correlations that fall as a power of the distance and not from means, with $J_c$ the stiffness at large distances just below $T_c$ (ATG.05.C03, on its premises). With the bound for $J$, and with $E_F=\pi\hbar^2n/m$, the highest occupied energy of free carriers of the same density $n$ per area, for $T_c>0$,

$$k_BT_c\le\frac{E_F}{2g^2},\qquad\log\frac{E_F}{2k_BT_c}\ge2\sum_pv_p(g)\log p . \qquad\text{(ATG.06.C01)}$$

For the labels $2$, $4$, $6$ the upper bound is $E_F/8$, $E_F/32$, $E_F/72$; the first is that of Hazra et al. (2019). In a crystal $m$ is the inertia of the free electron and $n$ counts all electrons; the inertia of a band may stand for $m$ only where the band is parabolic over the occupied states and the interaction restricted to it does not contain the field. At fixed $E_F$ every loss at a prime lowers the bound, on the logarithmic scale by twice the amount by which it shortens the flux period. The bound does not use that $g$ is even; for electrons $g$ is even, in a lattice film with interactions of finite range by a cited theorem (Hastings (2004); Appendix A.5) and otherwise as a premise, and the least such label, $g=2$, has the highest bound.

## 3. The condition for the onset of order

In the collective model the levels lie at the distances $\xi_k\ge0$ from a chemical potential held fixed, with weights $c_k\ge0$, not all zero, and every pair of opposite states acts on every other with the same attraction $V>0$ (premise CM). For many levels, with $\beta=1/k_BT$,

$$\text{order forms}\iff V\chi(\beta)>1,\qquad\chi(\beta)=\sum_kc_k\,\frac{\tanh(\beta\xi_k/2)}{2\xi_k} . \qquad\text{(ATG.06.T02)}$$

At $\xi_k=0$ the quotient has the value $\beta/4$. With $f(x)$ the free energy as a function of the square $x\ge0$ of the amplitude of the order parameter, $f(x)-f(0)\ge x\,(1/V-\chi)$ for $x>0$, because $\log\cosh$, as a function of the square of its argument, lies below its tangents; so no $x$ lowers the free energy if $V\chi\le1$. In the other direction $f(x)-f(0)\le x\,(1/V-\chi_x)$, where $\chi_x$ is $\chi$ with $\sqrt{\xi_k^2+x}$ in the place of $\xi_k$; since $\chi_x$ tends to $\chi$ as $x$ tends to zero, a small $x$ lowers it if $V\chi>1$. The response $\chi$ increases strictly with $\beta$, so that there is at most one temperature $T_c$ with $V\chi=1$, with order below it and none at or above it, and $k_BT_c\le\frac V4\sum_kc_k$. The criterion is that the response of the carriers to an order, times the action of the order on the carriers, exceeds one; it concerns the sum over all levels and no single level.

Appendix A.6 gives the premises in full, the proofs, the temperature of tightly bound composites (ATG.06.C02), and the attraction through a shared deformation (ATG.06.T03).
