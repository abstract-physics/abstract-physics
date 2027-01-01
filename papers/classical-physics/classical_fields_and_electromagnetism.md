# The electromagnetic field and its sources

*Paper II, chapter 6.*

## 1. The four field equations

$$\nabla\cdot\mathbf E=\frac{\rho}{\epsilon_s},\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E . \qquad\text{(II.06.C01)}$$

The fields are the rate and the rotation of a generator of deformation $\mathbf a$ with a scalar $\psi$: $\mathbf E=-\gamma\mathbf X$ and $\mathbf B=\gamma\mathbf Y$, where $\mathbf X=\partial_t\mathbf a+\nabla\psi$ and $\mathbf Y=\nabla\times\mathbf a$. The source functions $\rho$, $\mathbf C$, $\mathbf M$ are given data of the state of matter at the selected scale, with $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$; the constants are $\epsilon_s=\rho_s/\gamma^2$ and $\kappa=\gamma^2/H$, with $\rho_s>0$ the inertia of the generator, $H>0$ its stiffness and $\gamma\neq0$ a conversion constant.

The equations come from one functional with a linear coupling to the sources; the functional, the coupling and the dictionary of $\mathbf E$ and $\mathbf B$ are a constitutive choice:

$$\mathcal S_{\rm EM}[\mathbf a,\psi]=\int\Big[\frac{\rho_s}{2}|\mathbf X|^2-\frac H2|\mathbf Y|^2+\gamma\big(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot\mathbf Y\big)\Big]dV\,dt,\qquad\delta\mathcal S_{\rm EM}=0 .$$

It is the standard action of the electromagnetic field in the variables of the generator. The second and third equations hold for every $\mathbf a$ and $\psi$ of class $C^2$, stationary or not, because the divergence of a curl and the curl of a gradient vanish (II.06.T02); they are the cyclic identity of a field strength that comes from a potential (I.07.T03). The replacement $\mathbf a\to\mathbf a+\nabla\chi$, $\psi\to\psi-\partial_t\chi$ leaves the fields unchanged (II.06.T03). The first and fourth are the conditions of stationarity under variations of $\psi$ and $\mathbf a$ with the source data held fixed and vanishing boundary terms (II.06.T04),

$$-\rho_s\nabla\cdot\mathbf X=\gamma\rho,\qquad\rho_s\,\partial_t\mathbf X+H\,\nabla\times\mathbf Y=\gamma\,\mathbf J_{\rm eff},$$

multiplied by $\gamma/\rho_s$ and $\gamma/H$, with constant $\rho_s$, $H$, $\gamma$. For $\mathbf X$, $\mathbf Y$ and $\mathbf M$ of class $C^2$ the divergence of the second of these with the time derivative of the first gives $\partial_t\rho+\nabla\cdot\mathbf C=0$ (II.06.T01), the conservation of the source of an antisymmetric field strength (I.07.T03). It is a condition on the source data, without which the equations have no solution, and not an equation of motion for matter. The four equations have the form of Maxwell's equations when $\epsilon_s$ and $\kappa$ are identified with the measured electric and magnetic constants and $\rho$, $\mathbf J_{\rm eff}$ with total charge and current; that identification is outside the derivation.

## 2. Waves and the constant of the field

Without sources and with uniform coefficients, the curl of the third equation with the fourth, and the curl of the fourth with the third, give a wave equation for each field, and a plane wave of non-zero amplitude exists exactly when (II.06.C02)

$$\omega^2=c_{\rm EM}^2\,|\mathbf k|^2,\qquad c_{\rm EM}^2=\frac H{\rho_s}=\frac1{\epsilon_s\kappa} .$$

The square of the constant is the ratio of stiffness to inertia of the generator. That $c_{\rm EM}$ equals the constant $c_*$ of a kinematic family (II.02.T05) is an identification between two branches, not a consequence of either.

## 3. Energy of the field and its flux

On solutions of the four equations with constant coefficients (II.06.T06),

$$\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff},\qquad u=\frac{\epsilon_s}2|\mathbf E|^2+\frac{|\mathbf B|^2}{2\kappa},\qquad\mathbf P=\frac{\mathbf E\times\mathbf B}{\kappa} ,$$

from the divergence of $\mathbf E\times\mathbf B$ with the third and fourth equations. In the generator, $u=\tfrac{\rho_s}2|\mathbf X|^2+\tfrac H2|\mathbf Y|^2\ge0$. The right side is the exchange with the source data; with no source and no flux through the boundary the field energy is constant.

Appendix A.6 holds the proofs with their conditions of regularity, the equations with sources as wave equations (II.06.T05), and the data that fix the fields.
