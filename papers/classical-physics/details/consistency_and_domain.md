# Consistency and domain of the equations

## Constants

**II.11.D01 (Definition, the constants of the paper and what fixes each).**

| Constant | Enters in | Unit | Fixed by |
|---|---|---|---|
| $c_*$ | chapter 2: the hyperbolic family; chapter 3: $\varepsilon^2=c_*^2\lvert\mathbf p\rvert^2+\varepsilon_0^2$ | length over time | the family of actions; a reading of $\omega$ against $k$ |
| $\varepsilon_0$, $m=\varepsilon_0/c_*^2$ | chapters 3, 5 | energy; mass | a body; a reading at rest |
| $\kappa$ (of the geometry), $\Lambda$ | chapter 3: the field equation | length over energy; inverse length squared | the source law, with the source read as energy per volume in an orthonormal frame; $\Lambda$ not fixed by the argument |
| $\rho_s$, $H$, $\gamma$ | chapter 6: the functional | mass per volume; energy per volume; tesla | $\rho_s/\gamma^2$ and $\gamma^2/H$ by the two static responses, to a charge at rest and to a steady current; $\gamma$ itself not fixed by the functional |
| $\epsilon_s=\rho_s/\gamma^2$, $\kappa_{\rm m}=\gamma^2/H$ | chapter 6 | farad per metre; henry per metre | the two static responses |
| $c_{\rm EM}=\sqrt{H/\rho_s}$ | chapter 6: waves | length over time | follows from the two above |
| $q$ | chapter 7 | charge | a body |
| $\beta=1/T$ | chapters 8 to 10 | inverse energy | a reservoir; or the mean energy of a Gibbs state at fixed levels not all equal |
| $k$, $s$, $D=ks^2$; $w$; $\nu$ | chapter 8: the models of transport | rate; length; length squared over time; rate; rate | the model |
| $a$, $b$ of the charged wave; $K_s$, $g_m$ of the scalar | chapter 7 | action; action squared over mass; energy over length, for a scalar $\sigma$ without unit; coupling | the model |

Many letters carry more than one meaning across the chapters; each chapter states which meaning is used. The principal coincidences of notation are the following: $\kappa$ is the coupling of the field equation in chapter 3 and the magnetic response in chapters 6 and 7 (written $\kappa_{\rm m}$ in this table only); $H$ is a Hamiltonian in chapters 3 to 5 and 8 and the stiffness of the generator in chapters 6 and 7; $a$ is an entry of a transformation (2), an action constant (3, 7), an acceleration and a rate; $m$ is a mass, the length of the static family, and a lower bound of weights; $p$ is an entry of a generator, a momentum, a weight, and a length of an orbit; $T$ is a kinetic energy, a temperature, a source, a stress and a kernel; $S$ is an action functional, an entropy and $\nabla N\cdot\mathbf p$; $\eta$ is a parameter, a metric and a coefficient of entropy; $\gamma$ is the conversion constant (6, 7), a damping (5) and a multiplier (8); $N$ is a clock rate (3, 5) and a number (8, 10); $g_m$ is a coupling and, in II.07.C01, the momentum density of the wave; $j$ in the main text of chapter 3 is the constant $h$ of an orbit in chapter 5; $D$ is a coefficient of diffusion (8) and a relative entropy (10); $\mathbf P$ is a total momentum (5) and the flux of the field energy (6, 7). The table of symbols of this paper lists the principal meanings.

**II.11.P01 (Proposition, the two characteristic constants are not identified by this paper; formal in part).** *(Proof: the ratio $H/\rho_s$ is a free positive parameter of E1, and $c_*$ a constant of the kinematic family; no statement of the paper relates them.)* $c_*$ (chapter 2) is the constant of a kinematic family; $c_{\rm EM}$ (chapter 6) is $\sqrt{H/\rho_s}$. The statement $c_{\rm EM}=c_*$ is the matching condition $H/\rho_s=c_*^2$. It is not derived in any chapter. The two constants may be linked by an explicit condition that matches the parameters. *(Formal, that $H/\rho_s$ can equal and can differ from $c_*^2$: `electromagnetic_constant_not_fixed`. That no other statement of the paper relates the two constants is by hand.)*

A chapter that needs the matching condition must state it. In this paper no chapter needs it: chapter 3 uses only $c_*$, and chapters 6 and 7 use $c_{\rm EM}$, apart from the energy of a particle in chapter 7, which contains $c_*$.

## Signs

**II.11.D02 (Definition, the conventions of sign, chapter by chapter).**

| Quantity | Convention | Chapter |
|---|---|---|
| reflection | $R=\mathrm{diag}(1,-1)$ on $(dt,dx)$ | 2 |
| phase | $\omega\,dt-\mathbf k\cdot d\mathbf x$ | 2 |
| quadratic form of increments | $c_*^2dt^2-dx^2$ | 2 |
| metric in the lemma and the field equation | $\eta=\mathrm{diag}(-1,1,\dots,1)$ | 3, Appendix A.3 (The pointwise lemma), Appendix A.3 (The field equation) and Appendix A.3 (The origin of the null source law) |
| metric of the static family | $A\,dT^2-A^{-1}dr^2-r^2d\Omega^2$, the opposite sign | 3, Appendix A.3 (A static exterior family), Appendix A.3 (The kinematic and the static gravitational branch in one geometry) and Appendix A.3 (Discussion: one geometric origin of the two branches); chapter 5 |
| force | $-\nabla V$ | 5 |
| work | counted positive when done by the force on the body (chapter 5); $\delta W_{\rm on}$ positive when done on the system (chapters 9, 10) | 5, 9, 10 |
| electric field | $\mathbf E=-\gamma\mathbf X=-\nabla\Phi-\partial_t\mathbf A_s$ | 6 |
| energy flux | $\mathbf P\cdot\mathbf n$ leaves the region | 6, 7 |
| stress | $T_{ij}n_j$ is momentum entering the region | 7 |
| heat | $Q$ positive when absorbed by the system | 8, 9, 10 |

The two signatures of chapter 3 are those of two parts of that chapter and are not mixed in any formula: the lemma and the field equation use one, the static family the other. A reader who combines them must change one of the two signatures.

## Sources and exchange terms

**II.11.T01 (Theorem, the exchange terms are equal and opposite, pair by pair).** In each pair of balances of this paper the term that one side loses is the term the other side gains (in every row but the sixth the terms are rates, per unit time):

| Pair | Lost by | Gained by | Term |
|---|---|---|---|
| field and particle, energy | II.06.T06 | II.07.T04 (2) | the integral of $\mathbf C\cdot\mathbf E$ over the charge, that is $q\,\dot{\mathbf r}\cdot\mathbf E$ |
| field and particle, momentum | II.07.T03 | II.07.T04 (3) | the integral of $\rho\mathbf E+\mathbf C\times\mathbf B$ over the charge |
| field and charged wave | II.06.T06, II.07.T03 | II.07.C01 | the same two terms, for densities |
| field and scalar of deformation, energy | the field | the scalar | $R_\sigma\partial_t\sigma$ |
| field and scalar of deformation, momentum | the scalar | the field | $R_\sigma\partial_i\sigma$ (the opposite direction to the energy) |
| system and reservoir, energy | the reservoir | II.10.C03 | $Q=-\Delta E_R$ |
| two reservoirs through a system | II.10.C01 | II.10.C01 | $\dot Q_1=-\dot Q_2$ in a stationary state |

*Proof.* Each line is the comparison of two statements already proved, read with the signs of II.11.D02. ∎

Three qualifications apply. The rows for field and particle and for field and charged wave hold for $\mathbf M=0$, and those for particles under the regularity stated in II.07.T04; with a moment density the energy term is $\mathbf E\cdot\mathbf J_{\rm eff}$. The terms $g_m\rho_m\partial_t\sigma$ and $-g_m\rho_m\partial_i\sigma$ of II.07.C02 have no counterpart in this paper, because the matter is held fixed in that sector: the matter side of the scalar is otherwise absent. The terms $n\,\partial_tV_0$ and $-n\,\partial_iV_0$ of II.07.C01 have none either, because $V_0$ is given. Finally, the stress of the field enters its balance as $-\partial_jT_{ij}$ while that of the charged wave enters as $+\partial_jT^m_{ij}$.

**Sources and the conditions on them.**

| Source | Given as | Condition it must satisfy | Where from |
|---|---|---|---|
| force $-\nabla V$ | a function of the configuration | none (chapter 5) | M3 |
| $\rho$, $\mathbf C$ | functions, or the particle data of C1 | continuity, $\partial_t\rho+\nabla\cdot\mathbf C=0$ | II.06.T01; identically for particles, II.07.T04 (1) |
| $\mathbf M$ | a function | none: it enters through its curl | chapter 6 |
| $T_{ab}$ | a symmetric array | conservation, $\nabla\!\cdot T=0$ | G4; equivalent to the constancy of $\Lambda$, II.03.C01 |
| a reservoir | Gibbs weights at one $\beta$ | uncorrelated with the system before a step | P2 |

For $\rho$, $\mathbf C$ the condition is a consequence of the field equations, the source being read as data; for $T_{ab}$ it is the input G4, from which the constancy of $\Lambda$ follows; for a reservoir it is a premise. None of these conditions is in general an equation of motion for the source; for a pressureless source G4 gives one (II.03.C02).

## Readings

**II.11.D03 (Definition, readings of matter, of light, of energy and of statistical quantities).**

| Reading | Definition | Reference and unit | Chapter |
|---|---|---|---|
| time between two events at one place of a description | the increment $dt$ of that description | a clock; a unit of time | 2 |
| frequency and wave number of a process | the dual vector defined by its phase | the same clock and a unit of length | 2 |
| rate of place | the ratio $dx/dt$ along a history, or $\partial\omega/\partial\mathbf k$ of a packet; derived, not basic | — | 2, 5 |
| rest reading $\varepsilon_0$; inertia $m$ | $H$ at $\mathbf p=0$, $N=1$; $\varepsilon_0/c_*^2$ in the hyperbolic branch | a zero of energy; a unit of mass | 3, 5 |
| local energy at a place | $E/N$ for a conserved $E$ | the place where $N=1$ | 3 |
| momentum | canonical: $\partial L/\partial\dot q$; kinetic: $\partial L_m/\partial\dot{\mathbf r}$, which differs from the canonical one by $q\mathbf A_s$ for a charge ($\mathbf A_s$ at the particle, or averaged over the profile of an extended charge) | — | 4, 7 |
| energy of a body | $T+V$, or $H(q,p)$ | the zero of $V$ | 5 |
| electric and magnetic field | $-\gamma\mathbf X$, $\gamma\mathbf Y$ | the two static responses | 6 |
| energy and momentum of the field | $u$, $\mathbf g$ with fluxes $\mathbf P$, $T$ | fixed up to a pair that cancels in the balance | 6, 7 |
| a light wave | a solution of the source-free branch, with $\omega=c_{\rm EM}\lvert\mathbf k\rvert$ | — | 6 |
| charge | the coefficient $q$ of the coupling term | a unit of charge | 7 |
| mean, variance | $\langle F\rangle$, $\Gamma(F,F)$ in a state | — | 8 |
| temperature | $1/\beta$ of a Gibbs state or of a reservoir, $\beta\ne0$ | Boltzmann's constant | 8, 9, 10 |
| entropy | $-\sum_ip_i\ln p_i$ | the counting measure on levels | 8, 9, 10 |
| heat, work | $\sum_iE_i\,dp_i$, $\sum_ip_i\,dE_i$ | — | 9 |

**Conditions for comparing two readings.** The two readings refer to the same event and the same clock; the frames are calibrated; the clock rate is positive; and a reading that depends on the path carries the label of its path. The matching condition of II.02.C03 is an instance: the ratios of time and of frequency of one process agree for every direction of comparison only for a matched process and clock.

## Domains of validity, side by side

<!-- caption: Regime of each chapter, and what ends it -->

| Chapter | Regime | Fails or changes when |
|---|---|---|
| 2 | one direction; a closed family; matched clock | the sign of the generator is not hyperbolic; two constants on two directions |
| 3, free fall | a given clock rate, static for the conservation of energy | the clock rate depends on time |
| 3, field equation | the two inputs; a connected region; dimension at least three | the source is not conserved |
| 4 | $L$ of class $C^2$; a Legendre map that is invertible with differentiable inverse, for the canonical form | singular $L_{vv}$ |
| 5 | constant mass; conservative forces | forces depending on the rate; constraints |
| 6 | constant coefficients; for the formal statements, generators and fields of class $C^2$ on all of time and space, and variations of compact support for the first variation | coefficients that vary (Appendix A.7 (A background of deformation)); dispersion |
| 7 | extended charges; no moment density | point charges in a uniform background |
| 8 | finitely many levels; independent carriers where said | correlations; interacting carriers |
| 9 | a Gibbs family | states off the family |
| 10 | finite reservoirs in Gibbs weights; uncorrelated before each step | correlations present before a step; infinite reservoirs |

The first-order result on orbits of chapter 5 (II.05.C01) holds for small $m/p$ in the specified exterior family; no explicit error bound is given.

**Two laws of free motion.** The paper uses two different laws of free motion: the canonical equations of $H=N\varepsilon$ (II.03.T02), which are geodesics of $-N^2dt^2+|d\mathbf x|^2/c_*^2$; and geodesics of the static family $A\,dT^2-A^{-1}dr^2-r^2d\Omega^2$ (II.05.C01). With $A=N^2$ the two geometries differ in their spatial part. The two laws agree in the acceleration at rest to first order in $m/r$. Both assertions are proved in Appendix M.8; they are not numbered statements of this paper. Which, if either, holds for a body near matter is not decided in this paper.

## The equations of chapter 11, with their domains and conditions

The equation that opens the chapter, $\int\mathbf C\cdot\mathbf E\,dV=q\,\dot{\mathbf r}\cdot\mathbf E=\dot K$, joins the first row of II.11.T01 with II.07.T04 (2); it holds for $\mathbf M=0$ and a charge of fixed extended shape, with the field averaged over the shape. Appendix A.11 (Domains of validity, side by side) gives the table of domains.

## Conditions and open points of chapter 11

**Representability alone.** The tables of constants, signs and readings (II.11.D01 to II.11.D03) are the shared vocabulary that Paper IV takes from this paper.

**Not shown.**
- The equality of the two characteristic constants (II.11.P01).
- One geometry for matter and for light.
- A joint treatment of the geometric and the statistical account of gravitation: Paper IV, chapter 5.

**Conventions that differ between chapters.** Several letters have more than one meaning; two signatures are used in one chapter; there are two conventions for the sign of the stress, two settings for heat and work (chapter 10, notation) and two laws of free motion. Each is kept as it stands in its chapter and is listed above.
