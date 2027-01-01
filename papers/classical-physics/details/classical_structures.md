# Classical structures

**Scope.** The chapter assembles the components of the map in one table and the constitutive choices in a second.

## Definitions

**II.01.D01 (Definition).** A *description* of a system consists of:

1. *degrees of freedom*: a set of configurations, a point of $\mathbb R^n$ for bodies (chapter 5) or a pair of functions $(\mathbf a,\psi)$ on space and time for the field (chapter 6);
2. *motion*: a history, a map from an interval of time to configurations;
3. *states*: what must be given at one time to fix a history — a configuration with its rate or its momentum; for an ensemble, a list of weights or a density (chapter 8);
4. *sources*: functions given independently of the object they act on — a force, the source data $\rho$, $\mathbf C$, $\mathbf M$ of a field, the source $T_{ab}$ of the geometry;
5. *observables*: readings, maps from states to values, with a unit and a reference;
6. *constraints*: relations among configurations or rates that hold at all times. None is treated in this paper beyond the example II.04.X01.

A description is *classical* in the sense of this paper when its observables are functions on the space of states and all of them have simultaneous values in every state. No statement of this paper requires more than this.

**II.01.D02 (Definition).** A *background* is a part of the description that is prescribed and does not respond: the flat time and space of chapters 4 to 8 (apart from Appendix A.5 (Orbits in the static family), which uses the static family), a given clock rate $N(\mathbf x)$ in chapter 3, given source data in chapter 6, a reservoir in chapters 8 to 10. A statement that holds "in a background" does not say how the background is fixed.

## The map to Paper I

<!-- caption: Items of the classical description and their place in Paper I -->

| Item of the classical description | In Paper I | Where it becomes concrete |
|---|---|---|
| action of one thing on another | the partial operation $AG$ (I.01) | each chapter names its two actions |
| law as agreement of two actions | A0 (I.02.F01) | II.05.P02, II.03.P01: representation only |
| history, evolution | composable evolution and its generator (I.06) | chapters 4, 5 |
| response and action functional | I.04.T06, I.05 | chapter 4, premise L1; chapter 6, premise E1 |
| field | indexed family; field strength (I.07) | chapter 6 |
| source | the source $K$ of A1; the source of a field (I.07) | chapters 3, 6, 7 |
| observable | reading with unit and calibration (I.08.D02) | chapter 11 |
| energy, mass, charge | readings of a branch (I.08.D03) | chapters 3, 5, 7 |
| time, space | one and three directions under conditions (I.09) | chapter 2 |
| frequency and wave number | the effective dual vector (I.10.T01) | chapter 2 |
| effective geometry | I.12.D01 | chapter 3 |
| ensemble, mean, fluctuation | state and covariance (I.13) | chapter 8 |
| macroscopic variable | a reading that may or may not close (I.16.T01) | chapter 9 |

## The constitutive choices of this paper

A constitutive choice is a constitutive relation (I.08.D01), or a functional, that is selected and not derived.

**II.01.H01 (Choice; the list).**

| Choice | Chapter | Kind | What rests on it |
|---|---|---|---|
| a one-parameter group inverted by the reflection; or reciprocity and closure | 2 (K1, K2) | a selected realization | the three branches; the hyperbolic family |
| transverse lengths unchanged | 2 | a selected realization | II.02.T05 (2), II.02.C04 |
| the assignment of a converted time and a length to the two directions of a scale block | 2 | a condition; not derived | II.02.C05 |
| the hyperbolic sign of the generator | 2 | data | the characteristic constant; Appendix A.2 (Rates within the hyperbolic branch); in Appendix A.2 (Readings of time and of frequency), II.02.T04, II.02.C03 and the last formula of II.02.T05 |
| one constant for all directions | 2 | assumed | three dimensions |
| the energy reading $H=N\varepsilon$ in flat space, with the canonical equations | 3 (G1, G2) | a basic form, applied to a clock rate varying with place | free fall |
| the static model on time, space and scale: the flat spatial base, $h=1$, the clock $N_m(r,s)$ and the configuration $s=f_m(r)$ | 3 (G5) | a selected realization; data | II.03.T06 to II.03.T08 |
| the null source law; conservation of the source | 3 (G3, G4) | inputs | the field equation |
| a geometry with local horizons; entropy proportional to area; local equilibrium, as the equality $\delta Q=(a/2\pi)\,\delta S$; the heat flux; a temperature on horizons | 3 | the inputs of the horizon route | II.03.C03 |
| a static family with a flux law; geodesic motion of a test body in it | 3, 5 | a chosen family; the flux law is an added constitutive condition | the static profile; orbits |
| the inertial response $m\ddot q$, $m>0$ constant | 5 (M2) | classical | the equation of motion |
| conservative forces | 5 (M3) | classical | conservation of energy |
| the equation of a free rigid body, $\dot{\mathbf L}=\mathbf L\times\boldsymbol\omega$, $\mathbf L=I\boldsymbol\omega$ | 5 | classical | II.05.T07 |
| a potential from the cost of deformation of scale blocks | 4 | an example | II.04.T06 |
| the action functional $\int L\,dt$ with $L=\tfrac12m\lvert v\rvert^2-V$ | 4 (L3) | classical; its equation is the one given by the inertial response and the conservative force (II.04.T03) | the variational form |
| the generator functional with its linear coupling and its dictionary | 6 (E1, E2) | a selected realization | the field equations, waves, energy |
| the particle realization of the source term | 7 (C1) | a selected realization | the force on a charge |
| a law for matter, $L_m$ or $K(\mathbf p)$ | 7 (C2) | free | closure of the system |
| matter as a charged wave with its equation | 7 | a selected realization | II.07.C01 |
| coefficients depending on states of deformation; the equation of the scalar | 7 | a selected realization | II.07.C02 |
| the entropy functional and its reference measure | 8 (S2) | classical | Gibbs weights |
| the largest entropy at fixed mean | 8 (S3) | input | equilibrium |
| detailed balance; independence of colliding carriers; symmetric collision rates that conserve momentum and energy | 8 (S4, II.08.I01) | added | relaxation; the collision equation |
| the hopping models; a prescribed rate of reversal | 8 | added | II.08.C04, II.08.C05, II.08.C07 |
| steps with row and column sums one | 10 (P1) | a condition | II.10.T02 and what rests on it |
| reservoirs in Gibbs weights, uncorrelated before a step; a symmetric joint step keeping the energy; in the continuous models, the entropy of a reservoir changing at the rate $-\beta_r\dot Q_r$ (an identification) | 10 (P2, P3, P4) | added | the laws as laws of processes |

Each chapter states its main choices again in its section of Appendix A; further choices are stated in the statements that use them. The list is meant to cover the principal choices of this paper. The pressureless form of the source in II.03.C02 and the premise of II.07.T04, the force law for a rigid extended charge with the fields averaged over its shape, also belong to it.

## The equations of chapter 1, with their domains and conditions

The chapter uses one relation, $C(G,J)=0$ of I.08.D01, and derives no equation.

## Conditions and open points of chapter 1

**Representability alone.** The table of Appendix A.1 (The map to Paper I) as a whole shows that each item of the classical description has a place in the language of Paper I. That the classical laws follow from that language without the choices of Appendix A.1 (The constitutive choices of this paper) is not claimed.

**Not shown.**
- Constraints are defined but not treated.
