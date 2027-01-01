# Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

## A.0 What is taken from Paper I

**Order.** The concrete realizations of time and space come first (chapters 2, 3); mechanics (4, 5), fields (6, 7), statistics (8) and thermodynamics (9, 10) follow. Statistical readings of gravitation are not treated in this paper; they are reserved for Paper IV, chapter 5.

### The two principles

The theory starts from two principles.

- **A0.** Two distinct actions $A\ne B$ on one object have equivalent outcomes: $AG\doteq BG$. (I.02.F01.)
- **A1.** An action on an object together with an action on its self-composition equals a source given independently: $\mathcal L(X)+\mathcal R(X^2)=K$. (I.02.F02.)

In this paper A0 appears as the statement that an equation of motion, or a law of exchange, is the set of objects on which two actions agree (II.05.P02, II.03.P01). Each such appearance is marked as a *representation*: writing a law in the form A0 does not derive the law. A1 appears through the following lemma.

**The bridge (I.02.T02).** Let $D$ be an additive map of an algebra with $D(ab)=D(a)\,b+a\,D(b)$. If $DG=BG$ then $D^2G=(DB+B^2)\,G$.

*Proof.* $D(BG)=D(B)\,G+B\,D(G)=D(B)\,G+B\,BG$. ∎

No inverse of $G$ is used. In this paper the lemma is the step from a first-order to a second-order relation: for a turning frame (II.05.T06), and for the partition function, where $X=Z'/Z$ and $K=Z''/Z$ (II.08.T01). In the second case the source is defined from the generating function; the relation then organizes the quantities and makes no prediction.

**Where the two principles enter, chapter by chapter.** *Chapter 2:* the action of a change of scale on two directions of opposite weight, which keeps their pairing (I.10.T04; II.02.T06). *Chapter 3:* the reduction to a configuration of scale (I.11.T02; II.03.T06), and A0 as a representation of free fall (II.03.P01). *Chapter 4:* a closed response and its action functional (I.04.T06; II.04.T02). *Chapter 5:* A0, the equation of motion as the agreement of two actions (II.05.P02), and the bridge (II.05.T06). *Chapter 6:* again a functional and its stationarity, and the identities of a field strength (I.07.T03; II.06.T02). *Chapter 7:* the functional of chapter 6, realized for particles. *Chapter 8:* states (I.13.D01) and, through the bridge, A1 in the partition function (I.02.T02, I.13.T03; II.08.T01). *Chapter 9:* the Gibbs family (I.13.T05, I.13.T06) and the criterion for an evolution to close on a reading (I.16.T01). *Chapter 10:* exchange with reservoirs (I.13.C01). A0 and A1 stand in the equations themselves in chapters 3, 5 and 8; the other chapters use the results of Paper I named here. In each chapter the constitutive choices of II.01.H01 are added.

### Variation

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

**Admissible variation (I.20.D02).** In Paper I an admissible variation is a change of the object, of the actions or of the correspondence under which both outcomes and their comparison stay defined. In this paper only the history is varied, and the class is restricted further, by a choice of this paper: fixed end points (premise L2 of chapter 4) or vanishing boundary terms (chapter 6).

**A closed response has an action functional (I.04.T06).** A continuously differentiable response $\alpha$, a rule that assigns to a history $c$ a linear function $\alpha_c$ of variations, is the differential of a functional $S$ on an open region star-shaped about $c_0$ when $D\alpha_c[u](v)=D\alpha_c[v](u)$; then $S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau$.

*Proof.* The derivative of $S$ in the direction $v$ is $\int_0^1\big(\alpha(v)+\tau\,D\alpha[v](c-c_0)\big)d\tau$; by the symmetry the integrand is $\frac{d}{d\tau}\big[\tau\,\alpha_{c_0+\tau(c-c_0)}(v)\big]$. ∎

The equation does not fix the functional (I.05.X04); a closed response fixes it up to a constant on a star-shaped region. Chapters 4 and 6 each choose one functional.

### Readings and reduction

**A reading** is a map from states to values. A relation $C(G,J)=0$ between an object and a response is a *constitutive relation* (I.08.D01); the readings of rest energy and of inertia at rest of a branch $\omega(\mathbf k)$ are $a\,\omega(0)$ and $a$ divided by the second derivative of $\omega$ at $\mathbf k=0$ (I.08.D03), and in the branch $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ they are in the ratio $c_*^2$ when the additive constant of the rest energy is set to zero (I.08.C01).

**When an evolution closes on a reading (I.16.T01).** Let $U$ be a map of states and $r$ a reading onto its values. A map $V$ of values with $r\circ U=V\circ r$ exists exactly when $r(x)=r(y)$ implies $r(Ux)=r(Uy)$.

*Proof.* If $V$ exists, equal readings give equal $V(r(x))$. Conversely define $V(r(x))=r(Ux)$; the condition says this does not depend on the choice of $x$. ∎

This result is used in chapter 9: macroscopic variables that are not constant have an evolution of their own under every map of a family of states into itself only when they distinguish its states; for given steps the criterion decides.

### Time, space and the effective geometry

- There is one direction of history, when the increments form a non-zero real normed space of finite dimension and the forward increments a closed pointed set that with its negative is the whole space (I.09.C01), and there are three directions of space, under a non-zero alternating bilinear product of directions that is equivariant under rotations (I.09.C02). Both are conditional selections. This paper works in one time and three space dimensions and says where a statement holds in any dimension.
- An increment $(dt,d\mathbf x)$ and the pair $(\omega,\mathbf k)$ are paired by the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$; the dual vector $(\omega,-\mathbf k)$ transforms by the inverse transpose of the map of increments, so that the phase is preserved (I.12.T02; for the dual vector on a configuration see I.10.T01). Frequency and wave number are the basic spectral readings; a rate of place is a ratio derived from them.
- The effective geometry is a metric with its torsion-free connection, a selected realization (I.12.D01). The null source law and the conservation of the source are inputs (I.12.I01, I.12.I02).

### Fields

A field is a family of values indexed by places and times. For commuting derivatives $D_i$ and a potential $P$, the field strength $F_{ij}=D_iP_j-D_jP_i$ satisfies the cyclic identity, and the source defined as its divergence is conserved (I.07.T03).

*Proof.* Each term $D_iD_jP_k$ occurs twice with opposite signs in the cyclic sum. $D_iD_jF_{ij}=0$ because $F$ is antisymmetric and the $D_i$ commute. ∎

### Statistical inputs

- A *state* assigns to each observable a mean, linearly, with non-negative means of squares and mean one of the unit; for finitely many levels it is a list of weights (I.13.D01). $\Gamma(X,Y)$ is the mean of the product of the centred observables.
- The covariance of sums is the sum of the covariances, with no assumption of independence, and the mean of $N$ observables concentrates exactly when the sum of all their covariances is $o(N^2)$ (I.13.T01, I.13.T02). The proofs are given in II.08.T03.
- Sums over infinitely many levels need convergence, and an entropy depends on the reference measure (I.13.T04, I.13.X01).
- The reading of a weight as a probability is an input of Paper I (I.15.I01) and is used in chapters 8 to 10.
- *Statistical generation* (I.13.T03): for a generating function $M(t)=\langle e^{tX}\rangle$ of a self-adjoint $X$, the logarithmic derivative $m=M'/M$ is the mean in the tilted state, for real $t$ and on the commutative algebra generated by $X$, and $m'=M''/M-m^2$ is its variance; this is the bridge with $D=d/dt$. The result is used in II.08.T01 with $M=Z$.
- The selection of equilibrium by the largest entropy at fixed mean is an input (S3 of chapter 8).

### The results of Paper I used, by chapter

<!-- caption: Statements of Paper I, and the chapters of this paper that use them -->

| Result | Statement in brief | Class in Paper I | Used in chapters |
|---|---|---|---|
| I.02.F01, I.02.F02 | the two principles | Basic forms | 0, 3, 5, 8 |
| I.02.T02 | the bridge, with no inverse | Theorem | 5, 8 |
| I.20.D01, I.20.X01 | the zero of a reading; the structured zero | Definition, example | all |
| I.20.D02 | admissible variation | Definition | 4, 6 |
| I.04.T06 | a closed response has an action functional on a star-shaped region | Theorem | 4 |
| I.05.T06 | the action functional of a linear response of first order in the time, with tests in the interior | Theorem | 4 (for comparison) |
| I.05.X04 | the equation does not fix the action functional | Example | 4 |
| I.08.D01, I.08.D02; I.06 | constitutive relation; reading with unit; evolution and generator | Definitions | 1, 6 |
| I.08.D03, I.08.C01 | readings of rest energy and inertia of a branch; their ratio in the square-root branch | Definition; conditional theorem | 3, 5 |
| I.07.T03 | the identities of a field strength | Theorem | 6 |
| I.13.D01, I.13.T01, I.13.T02 | states, covariance, concentration | Definition; theorems | 8 |
| I.13.T03 | statistical generation | Theorem | 8 |
| I.13.T04, I.13.X01 | domains of sums and of an entropy | Theorem; example | 8 |
| I.13.T05, I.13.T06 | the Gibbs weights from the largest entropy; the partition function, the mean energy and its variance | Theorems | 8, 9, 10 |
| I.13.C01 | entropy production under detailed balance; the exchange condition for a joint step | Conditional theorem | 8, 10 |
| I.15.I01 | a weight read as a probability | Input | 8, 9, 10 |
| I.21.C01 | integral weights of a scale action; the reciprocal block is the case of the weights $+1$ and $-1$ | Conditional theorem | 2 (II.02.C05), 4 (Appendix A.4 (A potential from the cost of deformation)) |
| I.09.C01, I.09.C02 | one direction of history; three of space | Conditional theorems | 2 |
| I.11.T02 | the reduction to a configuration | Theorem | 3 |
| I.11.T04 | the simultaneous realization | Theorem | 3 |
| I.10.T01 | the effective dual vector | Theorem | 1 |
| I.10.T04 | a scale action and the pairing of opposite weights | Theorem | 2, 3 |
| I.12.D01, I.12.I01, I.12.I02 | effective geometry; the two inputs | Definition; inputs | 3 |
| I.12.T02 | the invariants of events and of frequency and wave number; the phase | Theorem | 2 |
| I.16.T01 | when an evolution closes on a reading | Theorem | 9 |

Chapters 2 and 3 prove again, in full, the statements of I.12 on which they rest.

### The equations of chapter 0, with their domains and conditions

The equations displayed above hold under the conditions stated with them; a result cited without its equation has the domain given in Paper I.

### Conditions and open points of chapter 0

**What a reader needs from Paper I.** Only the longer proofs are needed: those of the selection theorems for the dimensions (I.09) and of the theorem on periods of a closed response (I.04, I.05.T07), which this paper does not use beyond star-shaped regions.

**Geometric premises of this paper, in one list.** The premises are: one time and three space dimensions (conditional selections); the flat Euclidean space of chapters 4 to 8, apart from Appendix A.5 (Orbits in the static family); pairing of increments with dual vectors; a one-parameter group of transformations inverted by the reflection, or reciprocity and closure, with transverse lengths unchanged and, in three dimensions, one constant for all directions (chapter 2); the assignment of two readings to a scale block (II.02.C05); the measures $d\tau=N\,dt$ and $g_{ij}dx^idx^j+h\,ds^2$ of the scale-dependent form of the theory with its configurations $s=f$ (Paper I, *The deformation theory and its scale-dependent form*, C2 and C5; I.11.T02), and the data of the static geometry on them (chapter 3, G5); one clock rate for every process, in flat space (chapter 3, G1); a metric with its torsion-free connection, the null source law and conservation (chapter 3); a geometry with local horizons, for the horizon route (II.03.C03); a static family with a flux law, and geodesic motion of a test body in it (II.03.C04, II.05.C01). The list of the principal constitutive choices is II.01.H01.

**What is reserved.** Statistical and entropic readings of gravitation are treated in Paper IV, chapter 5. Quantum statistics is treated in Paper III and is not used here.

## A.1 The classical description and its constitutive choices

**Scope.** The chapter assembles the components of the map in one table and the constitutive choices in a second.

### Definitions

**II.01.D01 (Definition).** A *description* of a system consists of:

1. *degrees of freedom*: a set of configurations, a point of $\mathbb R^n$ for bodies (chapter 5) or a pair of functions $(\mathbf a,\psi)$ on space and time for the field (chapter 6);
2. *motion*: a history, a map from an interval of time to configurations;
3. *states*: what must be given at one time to fix a history — a configuration with its rate or its momentum; for an ensemble, a list of weights or a density (chapter 8);
4. *sources*: functions given independently of the object they act on — a force, the source data $\rho$, $\mathbf C$, $\mathbf M$ of a field, the source $T_{ab}$ of the geometry;
5. *observables*: readings, maps from states to values, with a unit and a reference;
6. *constraints*: relations among configurations or rates that hold at all times. None is treated in this paper beyond the example II.04.X01.

A description is *classical* in the sense of this paper when its observables are functions on the space of states and all of them have simultaneous values in every state. No statement of this paper requires more than this.

**II.01.D02 (Definition).** A *background* is a part of the description that is prescribed and does not respond: the flat time and space of chapters 4 to 8 (apart from Appendix A.5 (Orbits in the static family), which uses the static family), a given clock rate $N(\mathbf x)$ in chapter 3, given source data in chapter 6, a reservoir in chapters 8 to 10. A statement that holds "in a background" does not say how the background is fixed.

### The map to Paper I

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

### The constitutive choices of this paper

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

### The equations of chapter 1, with their domains and conditions

The chapter uses one relation, $C(G,J)=0$ of I.08.D01, and derives no equation.

### Conditions and open points of chapter 1

**Representability alone.** The table of Appendix A.1 (The map to Paper I) as a whole shows that each item of the classical description has a place in the language of Paper I. That the classical laws follow from that language without the choices of Appendix A.1 (The constitutive choices of this paper) is not claimed.

**Not shown.**
- Constraints are defined but not treated.

## A.2 Reciprocal scale transformations

**Results of Paper I restated and used.** The chapter uses the action of a change of scale on directions of opposite weight (I.10.T04), and one temporal and three spatial directions, each under its condition (I.09.C01, I.09.C02). A dual vector, the pair of frequency and wave number, transforms by the inverse transpose of the map of increments (I.12.T02). The statements of I.12 on families of transformations are proved here in full.

**Premises of this chapter.** The leading route is the action of a change of scale on two directions of weights $1$ and $-1$ (I.10.T04), with the sum and the difference of a converted time and a length assigned to them; the assignment is a choice (II.02.C05). Its members form a one-parameter group inverted by the reflection, so that K1 below is satisfied, with the hyperbolic sign (II.02.T06). Without the assignment there are two alternative premises, each a choice; under them the sign that distinguishes the branches is a datum.

- *(K1) A one-parameter group with reflection.* The transformations $J(\eta)$ of the increments $(dt,dx)$ form a group, $J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2)$, differentiable in $\eta$, and the reflection $R=\mathrm{diag}(1,-1)$ of the direction inverts them: $R\,J(\eta)\,R=J(\eta)^{-1}$.
- *(K2) Alternatively: reciprocity and closure* of a family of maps, with no parameter assumed. *Reciprocity:* the map from the second description to the first is the reflected map, $(RJR)\,J=1$. *Closure:* the product of two members is a member. This second route, for members of determinant one, gives the normal forms of the same three branches, with either sign of the diagonal entries; the members through the identity are of the same three forms (Appendix A.2 (The same members from reciprocity and closure)).

**Standing rule.** The basic readings are the entries of the maps, and frequency and wave number. A rate of place appears only as a ratio of two entries. No universal bound on rates is derived or assumed.

**Notation.** $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ acts on $(dt,dx)$. $B$ is the generator, $J(\eta)=e^{\eta B}$. $(\omega,k)$ are frequency and wave number; $\omega_0$ is the frequency of a process in the description in which it stays at one place.

**Known results.** The transformations of the hyperbolic branch have the form of the Lorentz transformations, with $c_*$ in the place of their constant Lorentz (1904), Einstein (1905a); their derivation from reciprocity and a law of composition, without a postulate on light, goes back to von Ignatowsky (1910). II.02.T01 to II.02.C02 follow that known route in the variables of this paper; the statements in terms of frequency and wave number (II.02.T05, II.02.C03) and the counterexample II.02.X01 are worked out here.

### The generator and the three branches

**II.02.T01 (Theorem; formal).** Under K1 the generator $B$ satisfies $RBR=-B$. This holds exactly when its diagonal vanishes,

$$B=\begin{pmatrix}0&p\\q&0\end{pmatrix},\qquad\text{and then}\qquad B^2=pq\cdot I .$$

*Proof.* Differentiate $RJ(\eta)R=J(-\eta)$ at $\eta=0$: $RBR=-B$. For $B=\begin{pmatrix}k_{00}&k_{01}\\k_{10}&k_{11}\end{pmatrix}$, $RBR=\begin{pmatrix}k_{00}&-k_{01}\\-k_{10}&k_{11}\end{pmatrix}$, which equals $-B$ exactly when $k_{00}=k_{11}=0$. The square follows by direct multiplication. ∎ *(Formal: `group_law_generator_odd`, `generator_form`, `generator_square`; from K1 as worded, $J(0)=1$ and $RJ(\eta)R=J(-\eta)$, `reflection_inverse_is_opposite_member`, and the form of $B$ with its square, `one_parameter_group_generator_form`.)*

Because $B^2$ is a multiple of the identity, the exponential is elementary: with $\lambda^2=pq$,

$$\begin{aligned}&J(\eta)=C(\eta)\,I+S(\eta)\,B,\\&C''=pq\,C,\ C(0)=1,\ C'(0)=0;\qquad S''=pq\,S,\ S(0)=0,\ S'(0)=1 .\end{aligned}$$

**II.02.T02 (Theorem, the three branches; formal).** *(Proof: Appendix M.1.)* The sign of $pq$ is a datum and distinguishes three branches.

| $pq$ | Branch | Members | Invariant |
|---|---|---|---|
| positive | hyperbolic | $\begin{pmatrix}\cosh\zeta&\sinh\zeta/c_*\\c_*\sinh\zeta&\cosh\zeta\end{pmatrix}$, $\zeta=\lambda\eta$ | $c_*^2dt^2-dx^2$ |
| zero, $p=0$ | shear | $\begin{pmatrix}1&0\\q\eta&1\end{pmatrix}$ | $dt$ |
| zero, $q=0$ | shear | $\begin{pmatrix}1&p\eta\\0&1\end{pmatrix}$ | $dx$ |
| negative | circular | $\begin{pmatrix}\cos\theta&-\sin\theta/c_*\\c_*\sin\theta&\cos\theta\end{pmatrix}$, $\theta=\sqrt{-pq}\,\eta$ | $c_*^2dt^2+dx^2$ |

The case $pq=0$ is the common limit of the two other branches: with $\lambda^2=pq$ in the hyperbolic branch, $C(\eta)=\cosh\lambda\eta\to1$ and $S(\eta)=\sinh(\lambda\eta)/\lambda\to\eta$ as $pq$ tends to zero with $B$ convergent, uniformly for bounded $\eta$, and the same with the circular functions from the other side, so that $J(\eta)\to I+\eta B$: a shear, determined by the entry of $B$ whose limit is not zero (the identity when both entries tend to zero). In the circular branch the entry $a=\cos\theta$ is negative for some parameters, so that some members of the group reverse the order of two events at one place. In the other branches $a>0$ throughout. The table is written for $p,q>0$ (hyperbolic) and $q>0>p$ (circular). For $p,q<0$ the hyperbolic member is that of $-\zeta$; for $p>0>q$ the circular member is that of $-\theta$ (in the circular branch $c_*=\sqrt{-q/p}$); and $p=q=0$ gives the identity. *(Formal: `time_direction_kept`, `sign_of_K`, `time_factor_branches`; the members, `exp_generator_hyperbolic`, `exp_generator_shear_lower`, `exp_generator_shear_upper`, `exp_generator_circular`, `exp_generator_hyperbolic_neg`, `exp_generator_circular_neg`; what is kept, `event_interval_invariant`, `shear_members_invariants`, `circular_member_invariant`; the coefficients and their limits, `hyp_member_coefficients`, `hyperbolic_coefficients_tend_to_shear`, `circular_coefficients_tend_to_shear`, and for the circular member `circular_member_coefficients`; the limit of the matrices $J(\eta)$, uniform for bounded $\eta$ and with no condition on the sign of $pq$, `members_tend_to_shear`; that a group under K1 is the exponential of its generator, `reflection_group_is_exponential`, and for matrices of any size `one_parameter_group_is_exponential`.)*

**II.02.C01 (Conditional theorem, the hyperbolic branch; formal).** *(Proof: Appendix M.1.)* For $p,q>0$ put $\lambda=\sqrt{pq}$ and $c_*=\sqrt{q/p}$. Then $p/\lambda=1/c_*$ and $q/\lambda=c_*$, the members are those of the table, $J(\zeta_2)J(\zeta_1)=J(\zeta_1+\zeta_2)$, and $J(\zeta)^{-1}=J(-\zeta)=RJ(\zeta)R$. *(Formal: `characteristic_constant`, `hyp_add`, `hyp_inverse`, `hyp_reflection`, `hyp_deriv`, `hyp_zero`, `generated_group_unique`, `exp_generator_hyperbolic`; that $J'(\eta)=J(\eta)B$ follows from the group law, `group_law_gives_linear_equation`, and that the group is the exponential of its generator, `one_parameter_group_is_exponential`, `reflection_group_is_exponential`.)*

$c_*$ is the *characteristic constant of the family*: the ratio in which the generator mixes the temporal and the spatial increment. It is a property of the family. Two families of actions may have different constants, and nothing derived here makes them equal.

### The same members from reciprocity and closure

**II.02.C02 (Conditional theorem, under K2; formal).** *Conditions.* Throughout, the members have determinant one and, where the branch through the identity is meant, also $a>0$.

1. If $(RJR)J=1$ then $(\det J)^2=1$; on the branch through the identity $\det J=1$ and $d=a$.
2. In a family of such maps closed under composition, equality of the diagonal entries of a product gives $b_2c_1=c_2b_1$; if some member has $c\ne0$ there is one constant $K$ with $b=Kc$ for all members.
3. If some member has $c\ne0$, the members are $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$ with $a^2-Kc^2=1$; they compose by $a_3=a_2a_1+Kc_2c_1$, $c_3=c_2a_1+a_2c_1$.
4. The family is contained in the normal form of (3), or in the shear with $c=0$ for every member. Where $K>0$ and all members have $a>0$, it is the full hyperbolic family when the parameters of the members contain an interval about zero.

*Proof.* (1) $RJR=\begin{pmatrix}a&-b\\-c&d\end{pmatrix}$, and $(RJR)J=\begin{pmatrix}a^2-bc&b(a-d)\\c(d-a)&d^2-bc\end{pmatrix}$. Equal to the identity, it gives $a=d$ where $b$ or $c$ is not zero, and $a^2-bc=1=\det J$; for $b=c=0$ it gives $a^2=d^2=1$, and $\det J=1$ gives $a=d$. (2) The diagonal entries of $J_2J_1$ are $a_2a_1+b_2c_1$ and $c_2b_1+a_2a_1$; equal by (1) for the product. (3) Substitution. (4) If no member has $c\ne0$, then $a=d=\pm1$ by (1) and the determinant; the other assertions are shown in the paragraph that follows. ∎ *(Formal: `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `closure_gives_K`, `member_normal_form_relation`, `collinear_group`; the form of the members in (3), `collinear_member_form`; that a member with $a>0$ and $K>0$ is the hyperbolic member of exactly one parameter, with $c_*=1/\sqrt K$, `normal_form_member_is_hyperbolic`; the full family from an interval of parameters, `closed_family_with_interval_is_hyperbolic_family`.)*

The sign of $K$ gives the branches again: $K=1/c_*^2>0$ is the hyperbolic one. For $K>0$ the condition $a^2=1+Kc^2$ admits both signs of $a$, and for the shears $a=\pm1$: the members with $a>0$ are those of II.02.T02, the others are their negatives; for $K<0$ both signs belong to one circle. (The shear with $c=0$ for every member and $b\ne0$ is not of the form $b=Kc$ and stands beside them.) The full hyperbolic family is obtained from an interval of parameters, because a set of real numbers closed under addition that contains an interval about zero is the whole line (formal: `additive_set_with_interval_is_line`; for the members themselves, `closed_family_with_interval_is_hyperbolic_family`). Composition alone leaves this sign open. If moreover $a>0$ is required of every member, and not only near the identity (every member preserves the order of events at one place), then $K\ge0$. Indeed, for $K<0$ a member has the entry $a=\cos\theta$ with $0<|\theta|<\pi/2$, the parameters of its powers are the multiples of $\theta$, and for the least $n$ with $n|\theta|\ge\pi/2$ the power has $a=\cos n\theta\le0$ (formal: `circular_member_reaches_nonpositive`). The circular branch is excluded by that requirement, which is a further condition and not part of K2. There is a further criterion: a one-parameter group over the whole line with $a>0$ throughout and $pq\ne0$ has $K>0$, because the circular branch reaches $a<0$ (II.02.T02). This paper only records the criterion and retains the alternatives.

### Rates within the hyperbolic branch

**II.02.T03 (Theorem; formal).** In the hyperbolic branch let $u=c/a=c_*\tanh\zeta$ be the ratio of the two entries of the first column: the rate of place, in the second description, of a point at rest in the first. Then

1. $|u|<c_*$;
2. for two members in succession, $u_{31}=\dfrac{u_{32}+u_{21}}{1+u_{32}u_{21}/c_*^2}$;
3. the two rates $\pm c_*$ are fixed by composition with every member;
4. $\cosh\zeta=1/\sqrt{1-u^2/c_*^2}$.

*Proof.* (1) $|\tanh|<1$. (2) The addition formula of $\tanh$, or directly $c_3/a_3$ from II.02.C02 (3). (3) Put $u_{21}=\pm c_*$ in (2). (4) $\cosh^2=1/(1-\tanh^2)$. ∎ *(Formal: `speed_bound`, `velocity_composition`, `collinear_group`, `cosh_from_velocity`, `factor_from_velocity`, `hyp_add`; for (3) with the denominator of a member, `fixed_rates_of_member`.)*

**What the bound is and is not.** Statement 1 says that the members of *this* family are labelled by ratios below *its* constant. It is a statement about a parametrization. It does not say that a process described by another family of actions, with another constant, has its rates bounded by $c_*$; and it does not say that all families share one constant.

### Readings of time and of frequency

The figure below shows the relation between frequency and wave number that the family preserves. It illustrates the following statement.

<!-- figure: hyperbolic_family -->

**II.02.T04 (Theorem; formal).** In the hyperbolic branch:

1. $c_*^2dt'^2-dx'^2=c_*^2dt^2-dx^2$;
2. the dual vector $(\omega,-k)$ of the phase $\omega\,dt-k\,dx$ transforms by the inverse transpose of $J$ (equivalently, the pair $(\omega,k)$ transforms by $J^{\mathsf T}$), so that the phase is preserved; and the form $\omega^2-c_*^2k^2$ is preserved.

*Proof.* (1) Expand with the members of II.02.T02. (2) The phase is the pairing of an increment with a dual vector and is preserved by construction. For a member $J$, the matrix $J^{\mathsf T}$ is of the same form with $c_*$ replaced by $1/c_*$ in the off-diagonal entries, and the expansion is the same. ∎ *(Formal: `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `quadratic_form_kept`, `hyperbolic_phase_kept`.)*

**II.02.T05 (Theorem, the map written by frequency and wave number; formal).** Let a process have the frequency $\omega_0\ne0$ in the description in which it stays at one place, and the pair $(\omega,k)$, $k\neq0$, in another, the pair being defined by the phase: $\omega\,dt-k\,dx=\omega_0\,dt_0$ for all increments. Under reciprocity the map between the two descriptions is

$$a=\frac{\omega}{\omega_0},\qquad b=\frac{k}{\omega_0},\qquad c=\frac{\omega^2-\omega_0^2}{\omega_0\,k},\qquad d=a .$$

It is fixed by $(\omega_0;\omega,k)$ alone. Consequently:

1. *Time.* For a process that stays at one place, $dt=(\omega/\omega_0)\,dt_0$.
2. *Length.* The length, along the direction, of a body at rest in the first description, read at one time of the second, is multiplied by $\omega_0/\omega$, where $a=\omega/\omega_0>0$ (as it is throughout the hyperbolic branch through the identity). Lengths across the direction are taken as unchanged; this is a premise, not a consequence.
3. *The constant.* Two such maps along one direction compose to a map with equal diagonal entries exactly when $(\omega^2-\omega_0^2)/k^2$ is the same for both. Under closure this ratio is one constant of the family; where it is not zero it is $1/K$. In the hyperbolic branch, $K>0$, it is written $c_*^2$, and
$$\omega^2=\omega_0^2+c_*^2k^2 .$$

*Proof.* By the definition of the pair, the first row of the inverse map is $(\omega,-k)/\omega_0$; with determinant one (under reciprocity determinant $-1$ forces $b=0$, that is $k=0$, which is excluded) and equal diagonal entries (II.02.C02 (1)) the first row of the map is $(\omega,k)/\omega_0$, and $c=(a^2-1)/b$. (1) and (2) are read off from the entries. (3) is II.02.C02 (2) with $K=b/c$. ∎ *(This derivation, with the pair defined by the phase, is made here. Formal: `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `entry_d`, `phase_all_increments`, `contraction`, `composite_diag`, `common_ratio`, `every_species`, `closure_gives_K`; the condition of (3) for two maps with different $\omega_0$, `common_ratio_two_rest_frequencies`.)*

The characteristic constant is therefore a ratio between a temporal and a spatial spectral scale, defined from frequencies and wave numbers. No velocity enters its definition.

**II.02.C03 (Conditional theorem, the matching condition; formal).** *Conditions.* The ratios are defined where both frequencies and both increments of time are non-zero; otherwise the statement is taken in the cross-multiplied form, $\omega_1\,dt_2=\omega_2\,dt_1$, with $dt_1\ne0$. The member that joins the two descriptions has a parameter $\zeta\ne0$. The ratio of two readings of time of one process and the ratio of its two readings of frequency are equal, $dt_2/\omega_2=dt_1/\omega_1$, for every direction of comparison exactly when $k=\omega u/c_*^2$ with $u$ the rate of place of the process. *Proof.* With $dx=u\,dt$: $dt'=dt\,(\cosh\zeta+(u/c_*)\sinh\zeta)$ and $\omega'=\omega\cosh\zeta+c_*k\sinh\zeta$; the difference $\omega\,dt'-\omega'\,dt=dt\,\sinh\zeta\,(\omega u/c_*-c_*k)$ vanishes for $\zeta\ne0$ exactly when $k=\omega u/c_*^2$. Along a unit vector $\mathbf n$ in space the same holds with $\mathbf n\cdot\mathbf u$ and $\mathbf n\cdot\mathbf k$ in place of $u$ and $k$, and $\mathbf n\cdot(\mathbf k-\omega\mathbf u/c_*^2)=0$ for every $\mathbf n$ exactly when $\mathbf k=\omega\mathbf u/c_*^2$. ∎

On the branch $\omega^2=\omega_0^2+c_*^2k^2$ of II.02.T05 (3), $\partial\omega/\partial k=c_*^2k/\omega$ (formal: `branch_packet_rate`), so the matching condition $k=\omega u/c_*^2$ is $u=\partial\omega/\partial k$: the process advances at the packet rate of its own branch, a condition in spectral readings alone. *(Formal, with both readings computed from the member and its transpose: in the form $dt_2/\omega_2=dt_1/\omega_1$, for every member at which $\omega_2\ne0$, `matching_condition_ratio_form`, and in the cross-multiplied form, `matching_condition_cross_multiplied`, both for the members along one direction; for every unit vector as direction of comparison, with $\mathbf k$ and $\mathbf u$ in space, `matching_from_map_iff` in the cross-multiplied form and `matching_ratios_from_map_iff` for the two ratios; for $\omega_1\ne0$: `time_frequency_difference`, `conservation_iff_matching`, `conservation_under_matching`, `temporal_law_matched_modes`, for the difference $\omega_2/\omega_1-dt_2/dt_1$; the packet rate, for the positive root, `branch_packet_rate`.)*

The relation between time and frequency therefore concerns a *matched* process and clock: a mode at rest, or a free mode that advances at its own rate of place. It does not hold for every pair of readings.

### Three dimensions

**II.02.C04 (Conditional theorem; one constant for all directions is assumed; formal).** *(Proof: Appendix M.8.)* *Conditions.* The statement on non-commutation applies to members with non-zero parameters along two distinct axes among the three. With each member extended by the identity on the two transverse components and the same constant for every direction, the generators $B_i$ of the transformations along the three directions, with respect to the parameter $\zeta$, and the generators $J_{ij}$ of the rotations satisfy

$$[B_i,B_j]=J_{ij},\qquad[J_{ij},B_k]=\delta_{jk}B_i-\delta_{ik}B_j,$$

and the composite of two transformations along different directions preserves $\omega^2-c_*^2|\mathbf k|^2$. Two transformations along different directions do not commute. *(Formal, for one constant $c\ne0$ and every direction: the brackets, `boost_brackets_general_constant`; the members as the exponentials of $\zeta B_i$, `exp_boost_generator`; what a member and a composite preserve, `member_along_keeps_relation`, `composite_members_keep_relation`; the non-commutation, `members_distinct_directions_do_not_commute`, `generated_members_distinct_directions_do_not_commute`. For unit constant, `bracket_boost_boost`, `bracket_turn_boost`, `bracket_turn_turn`, `boosts_do_not_commute`, and for the first and the second axis `exp_boost_first_axis`, `exp_boost_second_axis`, `members_two_axes_do_not_commute`, `generated_members_do_not_commute`; for the entries of two members, `relation_kept`, `composite_two_directions_keeps_relation`.)*

**II.02.X01 (Counterexample: one constant is needed, along a direction and across directions; formal).** (a) *One direction.* Two maps with $\omega_0=1$, $(\omega,k)=(5/4,3/4)$ and $(5/4,3/8)$ have the ratios $(\omega^2-\omega_0^2)/k^2=1$ and $4$. Their product has the diagonal entries $59/32$ and $43/16$: it is not a member (II.02.T05 (3)). (b) *Two perpendicular directions.* Apply the first map along $x$ and the second along $y$ to a process with $\omega_0=1$. In the order $x$, $y$ the result is $(\omega,k_x,k_y)=(25/16,\,3/4,\,15/32)$, which would need $c_*^2=164/89$; in the order $y$, $x$ it is $(25/16,\,15/16,\,3/8)$, which would need $c_*^2=41/29$. No single constant serves both composites: isotropy is lost, while each map still preserves the anisotropic form $\omega^2-k_x^2-4k_y^2$. *(Formal, that each map preserves its form, `relation_kept`; the arithmetic of (a) and of the composites of (b): `two_constants_one_direction`, `two_constants_two_directions`; that the matrices are the maps of II.02.T05, that each map of (b) leaves the other component unchanged and keeps $\omega^2-k_x^2-4k_y^2$, and the entries of the composites of (b), `two_constants_maps_and_composites`.)*

**II.02.C05 (Conditional theorem; under an assignment of two readings that is not derived; formal).** Let the two directions of a reciprocal block of scale, $\mathrm{diag}(e^\sigma,e^{-\sigma})$, be assigned the sum and the difference of a converted time and a length. In that basis the block is the hyperbolic member with parameter $\sigma$. A scalar second-order operator with constant coefficients that is preserved by one such block with $\sigma\neq0$ has no squared term in either direction; its principal part is a multiple of $\partial_T^2-\partial_x^2$. *(Proof: Appendix M.8. Formal: the block in the basis of sum and difference, `reciprocal_block_in_sum_difference`, and the vanishing of the two squared terms of a quadratic symbol, `principal_part_from_invariance`, `principal_part_reciprocal`. For an operator with terms of second order only, that it is preserved exactly when it has no squared term, `operator_preserved_iff_no_squared_term`, from its form under the block, `operator_under_reciprocal_block`; the form of the remaining term, `mixed_term_is_wave_operator`. For an operator that also has terms of lower order (`fullSecondOrderOperator`), its form under the block, `full_operator_under_reciprocal_block`; that it is preserved exactly when the squared terms and the two terms of first order vanish, `full_operator_preserved_iff`; that its second-order part is then preserved by itself, `principal_part_of_preserved_operator`. The operators act on functions of class $C^2$.)*

The assignment is a choice; with it the kinematics of this chapter is one reading of the scale block of I.21. The conversion constant is, in the first place, a conversion of units. That electromagnetic wave fronts follow these characteristic directions is a further identification, which this paper does not make (II.11.P01).

**II.02.T06 (Theorem, the hyperbolic members as the reciprocal action of a change of scale; formal).** In the theory a change of scale acts on a pair of directions of weights $1$ and $-1$ by the reciprocal block $\mathrm{diag}(e^\sigma,e^{-\sigma})$, and the pairing of the two directions is kept (I.10.T04). Let $y=c_*\,\Delta t$ and $\xi$ be a converted increment of time and an increment of length along one direction, read on the two directions as $u=y+\xi$ and $v=y-\xi$ (the correspondence of II.02.C05), and let $u'=e^\sigma u$, $v'=e^{-\sigma}v$. Then

$$y'=\cosh\sigma\,y+\sinh\sigma\,\xi,\qquad\xi'=\sinh\sigma\,y+\cosh\sigma\,\xi,\qquad y'^2-\xi'^2=u'v'=uv=y^2-\xi^2 .$$

The actions compose by addition of $\sigma$, with inverse $-\sigma$. With $p,q>0$, $\lambda=\sqrt{pq}$ and $c_*=\sqrt{q/p}$: $\lambda/c_*=p$ and $\lambda c_*=q$, and the derivative at zero of the member with parameter $\lambda\eta$ is the generator of II.02.T01 with the constants of II.02.C01. For the line $\xi=0$ of the first description the ratio of the transformed increments is $\xi'/\Delta t'=c_*\tanh\sigma$.

*Proof.* $y'=(u'+v')/2=\tfrac12[e^\sigma(y+\xi)+e^{-\sigma}(y-\xi)]$ and $\xi'=(u'-v')/2$; collect $\cosh\sigma=(e^\sigma+e^{-\sigma})/2$ and $\sinh\sigma=(e^\sigma-e^{-\sigma})/2$. $u'v'=e^\sigma e^{-\sigma}uv$. Composition is $e^\sigma e^\tau=e^{\sigma+\tau}$. The constants follow from $\sqrt{pq}=\sqrt p\sqrt q$ and $\sqrt{q/p}=\sqrt q/\sqrt p$. ∎ *(Formal: `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`, `hyperbolic_compose`, `hyperbolic_inverse`, `hyperbolic_generator`, `branch_constants`, `derived_rate`.)*

The parameter of the family is the scale parameter $\sigma$. A rate of place does not enter the definition of the family; it is the derived ratio $c_*\tanh\sigma$ of two transformed increments, the rate of place written $u$ in II.02.T03, which is not the reading $u$ above.

### The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, $B^2=pq\,I$ | K1: a one-parameter group inverted by the reflection; one direction |
| $c_*=\sqrt{q/p}$ | $p,q>0$; a constant of the family |
| $u=c_*\tanh\zeta$, $\lvert u\rvert<c_*$; composition of rates | members of one hyperbolic family |
| $a=\omega/\omega_0$, $b=k/\omega_0$ | reciprocity; the pair defined by the phase; $k\neq0$ |
| $\omega^2=\omega_0^2+c_*^2k^2$ | closure along the direction; $K>0$; $\omega_0\ne0$ |
| $dt_2/\omega_2=dt_1/\omega_1$ | matched process and clock |
| the brackets of II.02.C04 | one constant for all directions; transverse lengths unchanged |
| $u'=e^{\sigma}u$, $v'=e^{-\sigma}v$ | every real $\sigma$; the two readings of II.02.T06 |

**Data.** The type of a family is fixed by the sign of $pq$; under K1 the family is fixed in the hyperbolic branch by $c_*$, in the circular branch by the ratio $-q/p$, and at $pq=0$ by the direction of the shear. Under K2 the same data fix the full family (in the hyperbolic branch and for the shears, its members with $a>0$) when the parameters of the members contain an interval about zero; otherwise the family can be a part of it. A member is fixed by one parameter, or, where $k\ne0$, by the pair $(\omega,k)$ of one process with its $\omega_0$.

**Units.** $p$ has the unit of time over length per unit of parameter and $q$ of length over time per unit of parameter; $c_*$ has the unit of length over time; $\zeta$ is dimensionless.

### Conditions and open points of chapter 2

**Conditional.** The hyperbolic branch depends on the sign of $pq$ (II.02.C01); the collinear family on reciprocity and closure (II.02.C02); the relation of time and frequency on matching (II.02.C03); the statement in three dimensions on one constant for all directions (II.02.C04); and the reading of the scale block on an assignment (II.02.C05).

**Alternatives retained.** The two shear branches and the circular branch are retained, as are different constants for different families and different constants for different directions (II.02.X01 shows what is then lost).

**Not shown.**
- Which branch a given family of actions realizes: the sign of $pq$ is data.
- That two families share a constant.
- The same constant for all directions: assumed in II.02.C04.
- A universal bound on rates: not derived, and not claimed.

## A.3 Gravitation: the static geometry, free fall and the field equation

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

### Free fall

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

### The pointwise lemma

**II.03.T01 (Theorem, the null-cone lemma; formal).** Let $S$ be a real symmetric matrix on $\mathbb R^{1+m}$, $m\ge1$, with $k^{\mathsf T}Sk=0$ for every $k$ with $k^{\mathsf T}\eta k=0$. Then $S=\lambda\,\eta$ with $\lambda=-S_{00}$.

*Proof.* For $i\ne0$ the vectors $e_0\pm e_i$ are null, so $S_{00}\pm2S_{0i}+S_{ii}=0$: hence $S_{0i}=0$ and $S_{ii}=-S_{00}$. For $i\ne j$, both non-zero, $5e_0+3e_i+4e_j$ is null, because $-25+9+16=0$, so
$$25S_{00}+9S_{ii}+16S_{jj}+30S_{0i}+40S_{0j}+24S_{ij}=0,$$
which with the first step is $24S_{ij}=0$. ∎ *(Formal: `null_cone`.)*

**II.03.X01 (Counterexample: the form matters; formal).** For the Euclidean form on $\mathbb R^2$ the only null vector is zero, so every symmetric $S$ satisfies the hypothesis, and the conclusion fails. The lemma therefore requires a form with null directions. *(Elementary.)* *(Formal: `euclidean_null_is_zero`, `euclidean_form_conclusion_fails`.)*

**Corollary (what the null source law contains).** Applied at each point in an orthonormal frame to $S=\mathrm{Ric}-\kappa T$, with $T$ symmetric: G3 holds exactly when

$$\mathrm{Ric}-\kappa\,T=f\,g\quad\text{for a function }f .$$

Equivalently, the trace-free parts agree: $\mathrm{Ric}-\tfrac1n\mathrm{Scal}\,g=\kappa\big(T-\tfrac1n\mathrm{tr}T\,g\big)$. The null source law supplies the trace-free content of the field equation and no information about its trace. The trace is recovered in the next step. *(Formal, in an orthonormal frame: `null_source_law_iff` at a point, `null_source_law_iff_field` at every point with a function $f$, `null_source_law_iff_trace_free` for the equivalent form; for a metric $P^{\mathsf T}\eta P$ with $P$ invertible, `null_source_law_iff_congruent`. That every metric of this signature has this form at a point is by hand.)*

### The field equation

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

### The origin of the null source law

G3 is an input. One route to it follows the known argument of Jacobson from a relation between heat and entropy on local horizons. The argument is restated here, with an indication of what is proved.

**II.03.C03 (Conditional theorem, the horizon route to leading order; formal).** Let $\mathrm{Ric}$ and $T$ stand for the values of $\mathrm{Ric}(k,k)$ and $T(k,k)$, constant on a segment $-\ell\le\lambda\le0$ of a pencil of null generators, and put $\delta Q=-a\int_{-\ell}^0\lambda\,T\,d\lambda$, $\delta S=-\eta\int_{-\ell}^0\lambda\,\mathrm{Ric}\,d\lambda$. If $\delta Q=\frac{a}{2\pi}\,\delta S$ with $a,\ell,\eta\ne0$, then $\mathrm{Ric}=\frac{2\pi}{\eta}\,T$.

*Proof.* $\int_{-\ell}^0\lambda\,d\lambda=-\ell^2/2$; the factors $a$ and $\ell^2/2$ cancel. ∎ *(Formal: `segment_weight`, `clausius_null_law`.)*

The inputs of the route are five: a geometry with local horizons; entropy proportional to area with coefficient $\eta$; local equilibrium, which enters as the equality $\delta Q=(a/2\pi)\,\delta S$; the identification of the heat flux; a temperature $a/2\pi$ on local horizons. The conclusion holds for one segment; G3, with $\kappa=2\pi/\eta$, requires the five inputs at every point and for every null direction, with the same $\eta$. The route mixes geometric and statistical inputs. The conclusion is proved to leading order in the length of the segment; no control of the remainder is proved as the segment shrinks. The origin of G3 is thus stated, and G3 remains an input of this chapter. *Units.* Here $\delta Q$ and $\delta S$ are taken per unit of transverse area, entropy has no unit, and energy is expressed in units of inverse length, as the temperature $a/2\pi$ is; $2\pi/\eta$ is then an area. For an energy in its own unit, equal to a constant $C$ (energy times length) times the energy in inverse length, the coefficient is $\kappa=2\pi/(C\eta)$, a length over an energy as in II.11.D01.

### A static exterior family

The figure below compares the two profiles of the following statement.

<!-- figure: static_profiles -->

**II.03.C04 (Conditional theorem; within a chosen family, with the flux law as an added condition; formal in part).** Consider the family $ds^2=A(r)\,dT^2-A(r)^{-1}dr^2-r^2d\Omega^2$, $T=c_*t$, $A>0$, with the torsion-free metric connection.

1. $R_{TT}=A\,(A''/2+A'/r)$, $R_{rr}=-(A''/2+A'/r)/A$, $R_{\vartheta\vartheta}=1-(Ar)'$.
2. *The flux law.* Constancy of $r^2A'$ across spheres is, within the family, $A''/2+A'/r=0$; its solutions are $C_0+C_1/r$, and $R_{\vartheta\vartheta}=1-C_0$.
3. The normalization $A\to1$ at infinity fixes $C_0=1$; the sign $C_1<0$ is a further selection, with $m=-C_1/2>0$. Then $A=1-2m/r$ for $r>2m>0$, all three components vanish, and the quadratic invariant of the curvature (the Kretschmann invariant $R_{abcd}R^{abcd}$) is $48m^2/r^6$.
4. A second profile with the same first-order form, $A=e^{-2m/r}$, has $A''/2+A'/r=2m^2A/r^4\ne0$.

*(Proof: Appendix M.8. Formal: `flux_condition_iff`, `flux_profile_curvature`, `flux_profile_derivatives`, `ricci_temporal_identity`; the general solution on an open interval of positive radii, `flux_law_general_solution_on_interval`, and for all $r>0$, `flux_law_general_solution`; the profile of (3) on the exterior radii, `flux_profile_on_exterior`, with the normalization, `flux_profile_normalized`; that every $C_0+C_1/r$ satisfies the flux law, `flux_profile_general_constants`; the second profile, `sigma_flux_profile`, `sigma_flux_profile_second`; the sums of the displayed terms of $R_{rr}$ and $R_{\vartheta\vartheta}$, as identities of numbers, `ricci_radial_identity`, `ricci_angular_identity`. The coefficients of the connection, the expression of the components of the curvature by them, and the quadratic invariant as a function of $A$ are by hand.)*

The flux law is an added constitutive condition; it is not derived from the two principles of the theory. The constant $m$ is a length; its relation to a mass is not assumed. Both profiles can be written as a reciprocal pair of scale factors $A$, $A^{-1}$ depending on the radius, so that form alone does not select the profile; a dynamics is needed. Within this paper the field equation of II.03.C01, in a region where the source reading $T$ and $\Lambda$ vanish, supplies one: $\mathrm{Ric}=0$ gives, within the family, $A''/2+A'/r=0$ and $1-(Ar)'=0$, that is the flux law with $C_0=1$. The vanishing of the source reading in a region does not imply the vanishing of the curvature there: by (3) the three components of the Ricci array vanish while the quadratic invariant of the curvature equals $48m^2/r^6\ne0$. The zero of the source reading is a zero in the sense of I.20.X01. The flux law is used here as a closure within the family, independently of the field equation.

### The kinematic and the static gravitational branch in one geometry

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

### Discussion: one geometric origin of the two branches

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

### The equations of chapter 3, with their domains and conditions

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

### Conditions and open points of chapter 3

**Conditional.** The field equation depends on G3 and G4 (II.03.C01); the geodesic motion of a pressureless source on G4 (II.03.C02); the null source law to leading order on the five inputs of the horizon route (II.03.C03); and the static profile on the family and the flux law (II.03.C04).

**Representability alone.** This is the status of universality as an instance of the first principle (II.03.P01).

**Not shown.**
- How matter determines the clock rate $N$ in the first derivation. The two derivations of this chapter are separate; joining them requires the relation between $N$ and the metric, which is given here for the static family only, where II.03.T06 has the clock rate and the spatial metric together. Paper IV, chapter 5, compares the geometric with the statistical account of the mean force for a given $N$.
- A body of finite size, a source with pressure, the limit of a concentrated source.
- That the law under G1 holds beyond leading order: not claimed. G1 changes the reading of time alone and leaves the lengths unchanged; for slow bodies it agrees with the static family of Appendix A.3 (A static exterior family) at leading order, and for the advance of an orbit and for light the static family is used (II.05.C01; Appendix O.3).
- One geometry for matter and for light: not claimed. The behaviour of a signal in the family of Appendix A.3 (A static exterior family) needs a further condition on signals, which is not among the premises of this chapter.
- The remainder of the horizon route; the origin of its inputs.
- Existence and uniqueness of solutions of the field equation.

## A.4 Stationary action and the canonical equations

**Results of Paper I used.** The chapter uses the notion of an admissible variation (I.20.D02) and the following results. A response is the differential of an action functional on a star-shaped region when it is closed (I.04.T06). For the linear response of first order in the time treated in Paper I, tests in the interior recover the equation (I.05.T06; cited for comparison). The equation does not fix the action functional; the response fixes it up to a constant on a star-shaped region (I.05.X04).

**Premises of this chapter.**

- *(L1) The action functional.* $S[q]=\int_{t_0}^{t_1}L(q,\dot q,t)\,dt$ with $L$ of class $C^2$, on histories of class $C^2$.
- *(L2) Admissible variations.* Variations $\eta$ of class $C^2$ with $\eta(t_0)=\eta(t_1)=0$, otherwise arbitrary.
- *(L3) The source of the chosen action.* For the mechanics of chapter 5, $L=\tfrac12m|v|^2-V(q)$. This is a choice of realization: by I.05.X04, other functionals give the same equation.

**Notation.** $v$ stands for the rate in $L(q,v,t)$; $L_q$, $L_v$ are the partial derivatives; $p=L_v$; $H=p\,v-L$.

**Known results.** The Euler–Lagrange equation, the Legendre correspondence, the canonical form and the Hamilton–Jacobi equation are classical: the first is in Lagrange (1788), the characteristic function in Hamilton (1834), the canonical equations in Hamilton (1835), the last in Jacobi (1837); a standard account is Arnold (1989).

### The first variation

**II.04.D01 (Definition).** The *first variation* of $S$ at $q$ in the direction $\eta$ is $dS_q[\eta]=\frac{d}{d\epsilon}S[q+\epsilon\eta]\big|_{\epsilon=0}$. A history is *stationary* if $dS_q[\eta]=0$ for every admissible $\eta$. The *canonical momentum* is $p=L_v(q,\dot q,t)$.

**II.04.T02 (Theorem, the Euler–Lagrange equation; formal).** Under L1,

$$dS_q[\eta]=\int_{t_0}^{t_1}\Big(L_q-\frac{d}{dt}L_v\Big)\eta\,dt+\Big[L_v\,\eta\Big]_{t_0}^{t_1}.$$

A history is stationary under L2 exactly when

$$\frac{d}{dt}L_v(q,\dot q,t)=L_q(q,\dot q,t)\qquad\text{on }[t_0,t_1].$$

*Proof.* Differentiating under the integral, $dS_q[\eta]=\int(L_q\eta+L_v\dot\eta)\,dt$; integrate the second term by parts. With L2 the boundary term vanishes. If the bracket vanishes the variation is zero. Conversely, if a continuous function $g$ has $\int g\,\eta\,dt=0$ for all admissible $\eta$, then $g=0$: where $g(t_*)\ne0$ take $\eta$ of one sign, supported in a neighbourhood of $t_*$ on which $g$ keeps its sign. ∎ *(Formal, for positions in a real normed space, hence for any number of degrees of freedom: the differentiation under the integral, `action_first_variation`, with the differential of $L$ as $L_q\eta+L_v\dot\eta$, `lagrangian_differential_split`; the formula with the boundary term, `first_variation_by_parts`; stationarity under L2 exactly when the equation holds on $[t_0,t_1]$, `stationary_iff_euler_lagrange`. For real functions the integration by parts with end points fixed, `first_variation_kinetic`; for a finite sum, where stationarity under interior variations is equivalent to the discrete equation at every interior index, `euler_lagrange_finite_dim`.)*

The boundary term is the response at the end points. It is $p\,\eta$: on a stationary history the canonical momentum is the response of the action functional to a displacement of an end point.

**II.04.T03 (Theorem, the mechanics of chapter 5; formal).** *(Proof: insert $L$ in II.04.T02.)* For $L=\tfrac12m|v|^2-V(q)$ with $V$ of class $C^1$ (for this $L$ the proof of II.04.T02 requires no more: along a history of class $C^2$, $L_v=m\dot q$ is of class $C^1$ and $L_q=-\nabla V(q)$ is continuous), $p=m\dot q$ and the Euler–Lagrange equation is $m\ddot q=-\nabla V$. *(Formal: the two derivatives of $L$, with the derivative of $V$ as its gradient, and the equation in both directions at an instant, `newtonian_euler_lagrange_iff`, with the parts `newtonian_lagrangian_derivatives`, `kinetic_lagrangian_gradient`, `newtonian_equation`; the insertion in II.04.T02, that the action is stationary exactly when the equation holds on $[t_0,t_1]$, for $V$ of class $C^1$, `newtonian_stationary_iff_class_one`, and with $p=m\dot q$ along the history for $V$ of class $C^2$, `newtonian_stationary_iff`; the form of II.04.T02 that this uses, for $L$ of class $C^1$ and a momentum of class $C^1$ along the history, `first_variation_by_parts_class_one`, `stationary_iff_euler_lagrange_class_one`.)*

For constant mass and a conservative force, stationarity of this functional and the equation of motion therefore select the same histories. For $V$ of class $C^2$ this is a case of I.04.T06: the response $-(m\ddot q+\nabla V)$ is closed.

### The Legendre map

**II.04.T01 (Theorem, the regular Legendre correspondence; formal).** At a fixed time, on which $L$ may also depend, let the map $v\mapsto p=L_v(q,v)$ be invertible for each $q$, with an inverse $v=\varphi(q,p)$ that is differentiable as a function of the pair $(q,p)$, $L$ being of class $C^2$ (L1), and put $H(q,p)=p\,\varphi-L(q,\varphi)$. Then

1. $\partial_pH=\varphi$ and $\partial_qH=-L_q(q,\varphi)$;
2. at each instant, the pair $p=L_v(q,\dot q)$, $\dot p=L_q(q,\dot q)$ holds exactly when $\dot q=\partial_pH$, $\dot p=-\partial_qH$.

For $L=\tfrac12mv^2-V$: $\varphi=p/m$ and $H=p^2/2m+V$.

*Proof.* (1) $dH=\varphi\,dp+p\,d\varphi-L_q\,dq-L_v\,d\varphi=\varphi\,dp-L_q\,dq$, because $L_v=p$ along $\varphi$. (2) $p=L_v(q,\dot q)$ exactly when $\dot q=\varphi(q,p)$, by invertibility; then $L_q(q,\dot q)=L_q(q,\varphi)=-\partial_qH$. ∎ *(Formal: for any number of degrees of freedom, `legendre_correspondence_several`; for one degree of freedom, `legendre_differential`, `legendre_regular`, `legendre_joint`, `hamilton_iff_lagrange`, `legendre_correspondence`; the case $L=\tfrac12mv^2-V$, `legendre_quadratic`.)*

In the formal statement positions and rates lie in a real normed space and momenta in its dual, with $L$ and the inverse differentiable everywhere as functions of the pair.

**II.04.T04 (Theorem, the action functional of pairs; formal).** For independent variations $\delta q$, $\delta p$ with $\delta q=0$ at the end points,

$$\delta\!\int(p\,\dot q-H)\,dt=\int\Big[\delta p\,(\dot q-\partial_pH)-\delta q\,(\dot p+\partial_qH)\Big]dt+\Big[p\,\delta q\Big],$$

and stationarity is equivalent to the pair of canonical equations. *(Formal: `action_variation_identity`, the identity of the integrands; the displayed formula, for $H$, histories and variations of class $C^1$ and with no condition on $\delta q$ at the end points, `pair_action_first_variation`; the equivalence of stationarity with the canonical equations, for $H$ and histories of class $C^1$, `pair_action_stationary_iff_class_one`, and of class $C^2$, `pair_action_stationary_iff`.)*

No Legendre map is used here: a function $H(q,p)$ of class $C^1$ suffices. On a solution the variation of the integrand is the exact derivative $\frac{d}{dt}(p\,\delta q)$.

### The Hamilton–Jacobi equation

**II.04.T05 (Theorem; formal in part).** *Conditions.* $H$ is of class $C^2$, so that the flow is unique. Let $s(q,t)$ be of class $C^2$. The flow of the canonical equations carries the graph $p=\partial_qs$ at one time into the graph at another exactly when $\partial_ts+H(q,\partial_qs,t)$ does not depend on $q$ (on a connected domain of configurations). A function of time alone can be absorbed into $s$ without changing the graph, which gives

$$\partial_ts+H(q,\partial_qs,t)=0 .$$

*Proof.* The graph is carried by the flow exactly when along every solution on it $\dot p=\partial_t\partial_qs+\partial_q^2s\,\dot q$, that is $-\partial_qH=\partial_q\partial_ts+\partial_q^2s\,\partial_pH$ at $p=\partial_qs$. Conversely, when this identity holds at every point of the graph, let $q$ solve $\dot q=\partial_pH(q,\partial_qs(q,t),t)$ from the place of a given point of the graph; the right side is of class $C^1$, so $q$ exists for times near the starting time. Put $p=\partial_qs(q,t)$; then $(q,p)$ satisfies the canonical equations, and by uniqueness it is the solution that starts at the given point of the graph, so this solution is on the graph for these times. The times at which the solution is on the graph thus form an open set, which is closed by continuity; so the solution stays on the graph as long as its configuration is in the domain of $s$. By the chain rule the right side of the identity minus the left is $\partial_q\big[\partial_ts+H(q,\partial_qs,t)\big]$. ∎ *(Formal, with the chain rule as a hypothesis: `hamilton_jacobi_gradient`, `hamilton_jacobi_iff`, and for several degrees of freedom `hamilton_jacobi_iff_pairs`; the chain rule for real functions, for one degree of freedom, `hamilton_jacobi_chain_rule`; the connected domain and the function of time, `hamilton_jacobi_function_of_time`. For several degrees of freedom: the chain rule, `hamilton_jacobi_chain_rule_several`; the gradient of the expression, `hamilton_jacobi_gradient_several`; that at a point of the graph the identity of the proof holds exactly when the expression has no gradient there, `graph_rate_under_flow`. Of the converse: that $(q,p)$ satisfies the canonical equations, `graph_curve_satisfies_canonical_equations`; the uniqueness, `integral_curves_eqOn_interval`; that a solution that is on the graph at one time stays on it, when $q$ exists on the whole interval of times and $s$ is given on all configurations and times, `graph_carried_into_itself`. By hand: the existence of the solutions, the continuation to the whole interval, and a domain that is not the whole space.)*

### Singular Legendre maps

**II.04.X01 (Counterexample: a momentum that vanishes identically; formal).** Let $L=\tfrac12v_1^2-V(q_1,q_2)$. Then $p_2=L_{v_2}=0$ for every rate: the Legendre map is not invertible. The Euler–Lagrange equations are $\ddot q_1=-\partial_1V$ and $0=-\partial_2V$: the second is a relation among configurations that contains no rate, that is, a constraint. No function $H(q,p)$ on all pairs reproduces these equations by II.04.T01. *(Elementary.)* *(Formal: `vanishing_momentum`; `legendre_map_not_injective`, that the map is not one-to-one; $p_1=v_1$ and the two equations, `constraint_from_vanishing_momentum`; the last clause, that no pair of functions of $(q,p)$, hence no pair of derivatives of an $H$, gives the equivalence of II.04.T01 (2), `no_hamiltonian_for_vanishing_momentum`.)*

**II.04.X02 (Counterexample: a Lagrangian of degree one; formal).** Let $L=\mu\sqrt{v\cdot v}$ on $v\ne0$. Then $p=\mu v/|v|$ depends only on the direction of $v$, so the map is not one-to-one; moreover, $p\cdot v-L=0$ identically. The action functional is invariant under a change of the parameter of the history, and the rate along the history is not fixed by the equations. *(Elementary.)* *(Formal: `degree_one_energy_zero`, `degree_one_momentum_direction`; that $p=L_v$, `degree_one_momentum`; the invariance of the action, `degree_one_action_reparametrization`; that with $q$ every history $q\circ\tau$, $\dot\tau>0$, solves the equations, `degree_one_rate_not_fixed`.)*

**The limitation.** II.04.T01 requires an invertible map $v\mapsto L_v$. Where the matrix $L_{vv}$ is singular the correspondence of this chapter does not apply: the equations can then contain relations without second derivatives (II.04.X01) or leave a rate undetermined (II.04.X02); these are two possible behaviours, not a classification (for $L=v^4/4$ the map $v\mapsto v^3$ is one-to-one and only its inverse fails to be differentiable at zero). Such systems are not treated in this paper. The Euler–Lagrange equation II.04.T02 does not need the map and remains valid for them.

### A potential from the cost of deformation

**II.04.T06 (Theorem; formal).** For $s\in\mathbb R^D$, $D\ge1$, and reciprocal blocks $F_i=\mathrm{diag}(e^{s_i},e^{-s_i})$, let $V(s)=\sum_ic_i\lVert F_i-I\rVert^2$ with $c_i\ge c_{\min}\ge0$, where $\lVert\cdot\rVert^2$ is the sum of the squares of the entries. Then

$$V(s)\ \ge\ c_{\min}\big(e^{|s|/\sqrt D}-1\big)^2 .$$

*Proof.* $\lVert F_i-I\rVert^2=(e^{s_i}-1)^2+(e^{-s_i}-1)^2\ge(e^{|s_i|}-1)^2$, and some coordinate has $|s_i|\ge|s|/\sqrt D$. ∎ *(Formal: `deformation_potential_lower`.)*

For $c_{\min}>0$ this is a potential that grows without bound in every direction, with one common lower bound. For $L=\tfrac12m|\dot s|^2-V(s)$ the motion in the scale coordinates is confined, by II.05.T03. It is an example of a source for the chosen action built from the scale blocks of I.21; it is not derived from the two principles.

### The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\frac{d}{dt}L_v=L_q$ | L1, L2: $L$ and $q$ of class $C^2$; end points fixed; variations arbitrary in the interior |
| $p=L_v$ | any $L$ of class $C^1$ in $v$ |
| $\dot q=\partial_pH$, $\dot p=-\partial_qH$ with $H=pv-L$ | $v\mapsto L_v$ invertible with differentiable inverse |
| $\partial_ts+H(q,\partial_qs,t)=0$ | $s$ and $H$ of class $C^2$, on a connected domain of configurations; up to a function of time |

**Data and uniqueness.** With $L_{vv}$ invertible the Euler–Lagrange equation can be solved for $\ddot q$, and a configuration and a rate at one time fix the solution locally when the right side is Lipschitz. The variational problem itself is posed with two end points; a stationary history between two given configurations need not exist and need not be unique. A stationary history need not be a minimizer.

**Units.** $S$ has the unit of energy times time; $p$ of $S$ over the unit of $q$.

### Conditions and open points of chapter 4

**Conditional.** The correspondence with the canonical form is proved for a Legendre map that is invertible with differentiable inverse.

**Representability alone.** The choice L3 of the action functional has this status: it is one functional with the given response.

**Not shown.**
- Systems with a singular Legendre map; they are stated as a limitation, with two examples (II.04.X01, II.04.X02).
- Existence of a stationary history between two given configurations; minimality.
- Variations that move the end points, beyond the boundary term displayed.

## A.5 Conservation along Hamiltonian trajectories

**Results of Paper I and of chapters 3 and 4 used.** The equation of motion of this chapter is that obtained from the stationary action in II.04.T03, and its canonical form is a case of II.04.T01. The chapter uses the reading of inertia at rest of a branch (I.08.D03, I.08.C01) and the energy reading with a clock rate, $H=N\varepsilon$ (premise G1 of chapter 3); for Appendix A.5 (Orbits in the static family) it uses the static family (II.03.C04).

**Premises of this chapter.**

- *(M1) Configurations and histories.* A configuration is a point $q$ of $\mathbb R^n$ (the places of the bodies together); a history is a twice differentiable map $t\mapsto q(t)$.
- *(M2) The inertial response.* The response of a body to a history is $m\,\ddot q$, with $m>0$ constant; for several bodies, $m_a\ddot{\mathbf x}_a$ for each, and the formulas below are written with one $m$ for brevity, $|p|^2/2m$ standing for $\sum_a|\mathbf p_a|^2/2m_a$. This is a constitutive choice; II.05.P01 shows where it comes from in the hyperbolic branch.
- *(M3) Conservative forces.* The force is $F=-\nabla V(q)$ for a function $V$ of class $C^1$ of the configuration. "Force" is the name of this term of the equation of motion. Where $V=m\Phi$ comes from a clock rate (II.05.P01) it is the first-order form of II.03.T02 and not an independent action of gravitation.

**Notation.** $p=m\dot q$ is the momentum; $T=\tfrac12m|\dot q|^2$ the kinetic energy; $H(q,p)=|p|^2/2m+V(q)$; $\{f,g\}=\partial_qf\,\partial_pg-\partial_pf\,\partial_qg$.

**Known results.** The canonical equations (Hamilton (1835)), the work–energy theorem, the conserved momenta and the theorem on the divergence of the flow Liouville (1838) are classical; a standard account is Arnold (1989). The connection between invariance and conserved quantities (II.05.T04) is that of Noether (1918). Existence and uniqueness of the motion are those of ordinary differential equations Coddington and Levinson (1955). The first-order advance of II.05.C01 has the form of the known relativistic advance of an orbit, Einstein (1915a), in the exterior field of Schwarzschild (1916).

### Where the Newtonian form comes from

**II.05.P01 (Proposition; formal).** In the energy reading $H=N(\mathbf x)\,\varepsilon(\mathbf p)$ of chapter 3 put $N=1+\Phi/c_*^2$ and $m=\varepsilon_0/c_*^2$, with $\varepsilon_0>0$ for the positive mass of M2. To first order in $\Phi/c_*^2$ and in $c_*^2|\mathbf p|^2/\varepsilon_0^2$,

$$H=\varepsilon_0+\frac{|\mathbf p|^2}{2m}+m\,\Phi .$$

*Proof.* $\varepsilon=\varepsilon_0\sqrt{1+c_*^2|\mathbf p|^2/\varepsilon_0^2}=\varepsilon_0+c_*^2|\mathbf p|^2/2\varepsilon_0+\dots$, and $N\varepsilon=\varepsilon+\varepsilon_0\Phi/c_*^2+\dots$ ∎ *(Formal, the expansion with its remainder and the joined estimate, with $u=c_*^2\lvert\mathbf p\rvert^2/\varepsilon_0^2$ and $\varphi=\Phi/c_*^2$: `newtonian_energy_identity`, `newtonian_energy_remainder`, `newtonian_energy_estimate`; the estimate for $H=N\varepsilon$ with $N$, $\varepsilon(\mathbf p)$ and $m$ as in the statement, `newtonian_energy_reading`.)*

In this branch, to this order, the inertial response M2 and the potential $V=m\Phi$ therefore carry the same constant $m$, the inertia at rest. The additive constant $\varepsilon_0$ does not enter the equations of motion; it enters only through $m=\varepsilon_0/c_*^2$. Outside this branch M2 and M3 are premises.

### The equation of motion in two forms

**II.05.D01 (Definition).** The *equation of motion* is $m\ddot q=-\nabla V(q)$ (Newton's equation). The *canonical equations* for a function $H(q,p)$, which may also depend on the time, are $\dot q=\partial_pH$, $\dot p=-\partial_qH$ (Hamilton's equations).

**II.05.T01 (Theorem; formal).** For $H=|p|^2/2m+V$ a pair $(q,p)$ of histories satisfies the canonical equations exactly when $p=m\dot q$ and $q$ satisfies the equation of motion. In general, for commuting derivations $\partial_q$, $\partial_p$ of a commutative algebra of observables with $\partial_qq=\partial_pp=1$ and $\partial_qp=\partial_pq=0$, and $D_Hf=\{f,H\}$: $D_Hq=\partial_pH$, $D_Hp=-\partial_qH$, and, for differentiable functions $f(q,p,t)$, along a solution $\dot f=\partial_tf+\{f,H\}$.

*Proof.* $\partial_pH=p/m$ and $\partial_qH=\nabla V$, so the canonical equations are $\dot q=p/m$, $\dot p=-\nabla V$; eliminate $p$. The bracket identities are computed from the definition; the last is the chain rule, $\dot f=\partial_tf+\partial_qf\,\dot q+\partial_pf\,\dot p$. ∎ *(Formal: the equivalence, for bodies with different masses and histories on an open set of times, `canonical_iff_newton_on_interval`, with the derivatives of $H$, `hamiltonian_partial_derivatives`; for histories defined at all times and one mass $m$, `canonical_iff_newton`, with `kinetic_energy_gradient`; `hamilton_iff_newton` for a constant force on polynomial histories; the bracket identities, `hamilton_equations` and for $n$ pairs `canonical_equations_pairs`; the chain rule along a solution, `rate_along_solution`.)*

### Momentum, work and energy

**II.05.T02 (Theorem, work and kinetic energy; formal).** *Conditions.* The integral form assumes a continuous acceleration. Along any solution of $m\ddot q=F$, for any force $F$,

$$\frac{d}{dt}\Big(\tfrac12m|\dot q|^2\Big)=F\cdot\dot q,\qquad T(t_1)-T(t_0)=\int_{t_0}^{t_1}F\cdot\dot q\,dt .$$

The integral is the *work* of the force along the history. *Proof.* $\frac{d}{dt}\tfrac12m|\dot q|^2=m\ddot q\cdot\dot q$. ∎ *(Elementary. Formal: the rate, `kinetic_energy_rate`; the integral form, `work_energy_integral`.)*

**II.05.T03 (Theorem, conservation of energy; formal).** Under M3 the work between two configurations is $V(q_0)-V(q_1)$, the same for every history joining them, and $E=T+V$ is constant along every solution. In the canonical form: $D_HH=0$.

*Proof.* $F\cdot\dot q=-\nabla V\cdot\dot q=-\frac{d}{dt}V(q(t))$; with II.05.T02, $\frac{d}{dt}(T+V)=0$. $\{H,H\}=0$ by antisymmetry. ∎ *(Formal: `Mechanics.energy_conserved`, `energy_conserved_pairs`; the work, `conservative_work`; the constancy along a solution on an open interval of times, `newtonian_energy_constant_on_interval`, and for bodies with different masses `newtonian_energy_constant_masses`; for a solution defined at all times, `newtonian_energy_constant`.)*

**II.05.T04 (Theorem, conservation conditions; formal).**

1. A differentiable observable $F(q,p)$ is constant along every solution exactly when $\{F,H\}=0$ (a solution passing through every point); for a differentiable $F(q,p,t)$, with a solution through every point at every time, the condition is $\partial_tF+\{F,H\}=0$.
2. The bracket and the product of two conserved observables are conserved (observables and $H$ of class $C^2$; the bracket is then of class $C^1$, and statement 1 applies to it).
3. *Momentum.* For bodies with places $\mathbf x_a$ and $V$ depending only on the differences $\mathbf x_a-\mathbf x_b$, the total momentum $\mathbf P=\sum_a\mathbf p_a$ is constant. With an added external force on each body, $\dot{\mathbf P}$ is the sum of the external forces.
4. *Angular momentum.* If $V$ depends only on the distances $|\mathbf x_a-\mathbf x_b|$, $\mathbf L=\sum_a\mathbf x_a\times\mathbf p_a$ is constant.

*Proof.* (1) is II.05.T01. (2) $D_H$ is a derivation of the product and of the bracket. (3) $\dot{\mathbf P}=-\sum_a\nabla_aV$; a function of differences is unchanged by a common translation, and the derivative of that invariance is $\sum_a\nabla_aV=0$. (4) The same with a common rotation: $\sum_a\mathbf x_a\times\nabla_aV=0$; and $\dot{\mathbf x}_a\times\mathbf p_a=0$. ∎ *(Formal: statement 1, with explicit dependence on time and solutions on open intervals, `conserved_iff_bracket_zero_time_dependent`, and without that dependence, for solutions defined at all times, `conserved_iff_bracket_zero`, a solution through every point being a hypothesis; for the bracket in coordinates, `bracket_is_rate_along_solution`, `conserved_iff_coordinate_bracket_zero`, and with explicit dependence on time (`timeBracket`, `totalRate`, `IsTimeCanonicalSolution`), `total_rate_along_solution`, `conserved_iff_total_rate_zero`; statement 2, for observables and $H$ of class $C^2$ in the coordinates of $n$ degrees of freedom and in the time, a solution through every point at every time being again a hypothesis, `bracket_and_product_conserved_time_dependent`, with the vanishing of the rates $\partial_t+\{\cdot,H\}$ of bracket and product, `conserved_bracket_time_dependent`, `conserved_product_time_dependent`, and the differentiability of the bracket, which is what statement 1 uses, `timeBracket_differentiable`; without dependence on time, `bracket_and_product_conserved_along_solutions`, with the vanishing of the brackets with $H$, `conserved_bracket_class_two`, `conserved_product_class_two`, and for an algebra of observables closed under the bracket, `conserved_bracket`, `conserved_product`; statement 3, `function_of_differences_translation_invariant`, `translation_invariant_forces_sum_zero`, `total_momentum_constant`, and with external forces `total_momentum_rate`; statement 4, `function_of_distances_rotation_invariant`, `rotation_invariant_moments_sum_zero`, `angular_momentum_constant`, with $\dot{\mathbf x}_a\times\mathbf p_a=0$, `moment_rate_isotropic`.)*

Each conservation law thus has its condition, and the condition is a property of $V$: independence of time for the energy, invariance under a common translation for the momentum, and invariance under a common rotation (in the statement, dependence on the distances only) for the angular momentum.

**II.05.T05 (Theorem, the flow preserves volume; formal in part).** *Conditions.* The flow is taken where it exists; $H$ is of class $C^2$; the transport equation holds for a density of class $C^1$, at the points whose solution extends back to the initial time (at the other points the density is zero; otherwise in the weak sense of II.08.T02). The vector field $(\partial_pH,-\partial_qH)$ has divergence zero. Hence the flow preserves the volume of the space of states, a density is transported by $\partial_tf+\{f,H\}=0$, and every integral $\int\Phi(f)\,dq\,dp$ of a measurable function of the density with $\Phi(0)=0$ is constant in time, when the flow exists for almost every point of the support of the density during the time considered and the integral converges absolutely.

*Proof.* $\partial_q\partial_pH-\partial_p\partial_qH=0$. For the last statement, $\Phi(f)$ is transported with $f$ and the flow preserves volume. ∎ *(Formal: `hamiltonian_flow_divergence_free`, for $H$ of class $C^2$ and $n$ degrees of freedom; `hamiltonian_divergence_free`, `hamiltonian_divergence_free_pairs`, `liouville_formula`. With the invariance of volume as a hypothesis, for a flow that maps the whole space of states one to one onto itself: the transport of a density, `density_carried_by_flow`; the constant integrals, `integral_of_density_constant`. By hand: the differential equation of the transported density, and a flow that exists only for almost every point of the support. The step from zero divergence to the invariance of volume is Liouville's classical theorem, which is used here without proof.)*

This result is used in chapter 8: the entropy $-\int f\ln f$ of a density is constant under this flow, so that the flow alone cannot increase the entropy.

**II.05.X01 (Counterexample: outside the conservative class; formal).** For $F=-\nabla V-\gamma\dot q$ with $\gamma>0$, $\frac{d}{dt}(T+V)=-\gamma|\dot q|^2\le0$: the energy is not conserved, and the work along a closed history that is not constant is not zero. The force depends on the rate and has no potential. *(Elementary; II.05.T02.)* *(Formal: `damped_energy_rate`, `damping_term_nonpos`, `damped_total_energy_rate`; the work along a closed history, `damped_work_closed_history`; that no function of the configuration gives the work along every history by its difference, `damped_force_has_no_potential`.)*

Forces that depend on the rate without doing work, and constraints, lie outside the class of this chapter. The magnetic force is of the first kind and is treated in chapter 7.

### Turning and the rigid body

**II.05.T06 (Theorem, the generator of a turning; formal).** *Conditions.* The frame $F$ is differentiable and invertible, $W$ is differentiable at the times at which $\dot W$ and $\ddot F$ are written, and $W_iv=e_i\times v$ for an oriented orthonormal basis. Let a frame $F(t)$ satisfy $\dot F=XF$. Then $\frac{d}{dt}(F^{\mathsf T}F)=F^{\mathsf T}(X^{\mathsf T}+X)F$, so lengths are kept exactly when $X=W$ is skew, and $\ddot F=(\dot W+W^2)F$. With $Wv=\boldsymbol\omega\times v$:

$$W^2=\boldsymbol\omega\boldsymbol\omega^{\mathsf T}-|\boldsymbol\omega|^2\,\mathbf 1,\qquad[W_1,W_2]=W_3\ \text{and cyclically}.$$

The source $\dot W+W^2$ has the skew part $\dot W$ and the symmetric part $W^2$; the eigenvalues of $W^2$ are $0,-|\boldsymbol\omega|^2,-|\boldsymbol\omega|^2$, and it is the centripetal term. *(Formal: `frame_metric_rate`, `lengths_kept_iff_skew`, `frame_second_rate`, `skew_symmetric_split`, `turning_square_on_perpendicular`, `crossMat_sq`, `crossMat_sq_apply_axis`, `crossMat_sq_trace`, `crossMat_bracket`, `deformation_second_rate`; that $\dot W$ is skew and $W^2$ symmetric, `skew_family_rate_skew`, `skew_square_symmetric`; the second eigenvalue with an eigenspace of dimension two for $\boldsymbol\omega\ne0$, `turning_square_eigenvalue_double`; one value of $F^{\mathsf T}F$ on an interval of times, `frame_lengths_constant`; the second rate for a frame on an interval, `frame_second_rate_local`.)*

This is the bridge of I.02.T02 for a frame: the second-order relation follows from the first-order one without division.

**II.05.T07 (Theorem, the free rigid body; formal).** Take as given the equation of a free rigid body in the frame of the body, $\dot{\mathbf L}=\mathbf L\times\boldsymbol\omega$ with $\mathbf L=I\boldsymbol\omega$, $I$ constant and symmetric. Along a solution, both $|\mathbf L|^2$ and $\boldsymbol\omega\cdot I\boldsymbol\omega$ are constant.

*Proof.* $\frac{d}{dt}|\mathbf L|^2=2\mathbf L\cdot(\mathbf L\times\boldsymbol\omega)=0$. $\frac{d}{dt}(\boldsymbol\omega\cdot I\boldsymbol\omega)=2\boldsymbol\omega\cdot I\dot{\boldsymbol\omega}=2\boldsymbol\omega\cdot\dot{\mathbf L}=2\boldsymbol\omega\cdot(\mathbf L\times\boldsymbol\omega)=0$, the first step by the symmetry of $I$. ∎ *(Formal: `rigid_body_constants`, the two rates along a solution; `rigid_body_momentum`, `rigid_body_energy`, `rigid_body_energy_rate`; one value of each on an interval of times, `rigid_body_constants_on_interval`.)*

### The equation of motion and the first principle

**II.05.P02 (Proposition, representation; formal).** On histories $q\in\mathbb Q[t]$ let $Aq=m\ddot q$ and $Bq=f$, a constant force, with $m,f\in\mathbb Q$, $m\ne0$. The two actions are distinct (for $f\ne0$ they differ on $q=0$, for $f=0$ on $q=t^2$, where $Aq=2m$); $q=ft^2/2m$ satisfies $Aq=Bq$, and $q=0$ does not when $f\ne0$. The equation of motion is therefore an instance of $AG\doteq BG$, $A\ne B$, and the solutions are the objects on which the two actions agree. *(Formal: `newton_solution`, `newton_nonsolution`; that the two actions are distinct for every $f$, `newton_actions_distinct`.)*

Inserting the two sides of the equation into the first principle shows that the equation can be *represented* by this form. The insertion derives nothing: the content is in M2 and M3.

### Orbits in the static family

**II.05.C01 (Conditional theorem; under the family and flux law of II.03.C04 and geodesic motion of a test body; formal in part).** *(Proof: Appendix M.8.)* In this statement $m$ is the length of II.03.C04 and $p=h^2/m$ a length of the orbit; they are not the mass and momentum of the rest of the chapter. In the family with $A=1-2m/r$, with $E=A\dot T$ and $h=r^2\dot\varphi\ne0$ constant (the dot is the derivative in $\ell=c_*\tau$, the proper time $\tau$ of the body read as a length; $h$ is written $j$ in chapter 3), $y=1/r$ and a prime for the derivative in $\varphi$, a body on a geodesic in the plane $\vartheta=\pi/2$ satisfies

$$y''+y=\frac{m}{h^2}+3my^2 .$$

To first order in $m/p$, with $p=h^2/m$, the pericentre of a bound orbit of eccentricity between zero and one advances by $6\pi m/p$ per revolution. *Proof of the equation.* The normalization of the proper time is $E^2-h^2y'^2=(1-2my)(1+h^2y^2)$; differentiate in $\varphi$ and divide by $2h^2y'$ where $y'\ne0$; where $y'=0$, at a turning point or along a circular orbit, it is the radial equation of the geodesic (the equation for $\ddot r$), written in $y$ with the normalization; at an isolated turning point it also follows by continuity. ∎ *(Formal, from the normalization: the equation where $y'\ne0$, `orbit_equation_from_normalization`, and at an isolated turning point, `orbit_equation_at_turning_point`; the linearization about $y=1/p$, `orbit_equation_linearization`; the solution of the linearized equation, `advance_general_eccentricity`, and its advance to first order, `advance_first_order`. By hand: the normalization and the radial equation from the geodesic, and that the quadratic remainder does not change the advance at this order; the first-order value is confirmed numerically.)*

Geodesic motion of a single test body in this family is assumed (a premise here); II.03.C02 gives geodesic motion only for a conserved pressureless continuum, and a concentrated source is not treated. Moreover, this law of free motion differs from that of II.03.T02: the energy reading $N\varepsilon$ gives (Appendix M.8, by hand) geodesics of $-N^2dt^2+|d\mathbf x|^2/c_*^2$, which is not the static family with $A=N^2$. The term $3my^2$ is the term that the family adds to the Newtonian equation $y''+y=m/h^2$. The comparison with a measured advance is in Appendix O.

### The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $m\ddot q=-\nabla V$ | M1 to M3: constant $m>0$, $V$ of class $C^1$ |
| $\dot q=\partial_pH$, $\dot p=-\partial_qH$ | $H$ of class $C^1$; equivalent to the line above for $H=\lvert p\rvert^2/2m+V$ |
| $T(t_1)-T(t_0)=\int F\cdot\dot q\,dt$ | any force, constant mass, continuous acceleration |
| $T+V$ constant | conservative force, $V$ independent of time |
| $\mathbf P$ constant; $\mathbf L$ constant | $V$ unchanged by a common translation; by a common rotation |
| volume preserved by the flow | $H$ of class $C^2$ |

**Data and uniqueness.** Where $\nabla V$ is locally Lipschitz, a configuration and a rate at one time fix the solution on an interval about that time; this is the standard theorem on ordinary differential equations. Without the Lipschitz condition uniqueness can fail.

**Units and signs.** The force is minus the gradient of $V$. Work done *by* the force on the body is counted positive in II.05.T02.

### Conditions and open points of chapter 5

**Conditional.** The orbit equation and the advance depend on the static family, the flux law and geodesic motion (II.05.C01).

**Representability alone.** The Newtonian form from the hyperbolic branch to first order (II.05.P01) shows where the premises come from in one branch. The equation of motion is represented as an instance of the first principle (II.05.P02).

**Not shown.**
- Forces that are not conservative, beyond II.05.T02, II.05.X01 and the force of chapter 7.
- Constraints and their responses. No result on them is claimed in this paper.
- A mass that varies.
- Existence of solutions for all times.

## A.6 The electromagnetic field and its sources

**The standing of the field here.** In the theory the electromagnetic field is a reading of a deformation, namely of the order of a generator in a selected sector. The source functions $\rho$, $\mathbf C$, $\mathbf M$ are data of the state of matter at the selected scale. The equations of this chapter are relations between the field and these data; they are not read as a production of one by the other.

**Results of Paper I used.** The chapter uses the field as an indexed family with a field strength and the two identities of a field strength (I.07.T03), the stationarity of an action functional (as in II.04.T02), and evolution with a generator and its conserved readings (I.06).

**Premises of this chapter.** 

- *(E1) The functional.* For a vector generator $\mathbf a$ and a scalar $\psi$,
$$\mathcal S_{\rm EM}[\mathbf a,\psi]=\int\Big[\frac{\rho_s}{2}|\partial_t\mathbf a+\nabla\psi|^2-\frac H2|\nabla\times\mathbf a|^2+\gamma\big(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot(\nabla\times\mathbf a)\big)\Big]dV\,dt,$$
with constants $\rho_s>0$ (inertia of the generator), $H>0$ (stiffness), $\gamma\ne0$ (conversion), and given source functions $\rho$, $\mathbf C$, $\mathbf M$. The requirement is $\delta\mathcal S_{\rm EM}=0$.
- *(E2) The dictionary.* $\mathbf X=\partial_t\mathbf a+\nabla\psi$, $\mathbf Y=\nabla\times\mathbf a$; $\mathbf E=-\gamma\mathbf X$, $\mathbf B=\gamma\mathbf Y$; $\epsilon_s=\rho_s/\gamma^2$, $\kappa=\gamma^2/H$.

The functional E1 is one mathematical realization, not a new universal variational principle. The functional, its linear coupling and the dictionary are constitutive choices. No field equation of established electromagnetism is among the premises. In the variables of the dictionary, with $\Phi=\gamma\psi$, $\mathbf A_s=\gamma\mathbf a$ it is identically $\int\big[\tfrac{\epsilon_s}2|\mathbf E|^2-\tfrac1{2\kappa}|\mathbf B|^2-\rho\Phi+\mathbf C\cdot\mathbf A_s+\mathbf M\cdot\mathbf B\big]$, the standard action of the electromagnetic field with sources. The field equations are therefore contained in the choice of E1, as the equations of any variational theory are in its functional. The theory adds the reading: $\mathbf a$ is a generator of deformation with an inertia $\rho_s$ and a stiffness $H$, and the electric and magnetic fields are its rate and its rotation.

**Notation.** $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$. A *mode* is a field of the form $f_0\,e^{\mathbf k\cdot\mathbf r+st}$, for which $\nabla f=\mathbf kf$ and $\partial_tf=sf$.

**Known results.** The four equations of II.06.C01 have the form of Maxwell's equations Maxwell (1865), and the functional from which they are obtained is the standard action of the electromagnetic field in other variables; the balance of II.06.T06 is the theorem of Poynting (1884). A standard account is Jackson (1999).

### The two identities

**II.06.T02 (Theorem, the field identities; formal).** For every $\mathbf a$ and $\psi$ of class $C^2$ and constant $\gamma$, with no equation assumed,

$$\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B .$$

*Proof.* $\nabla\cdot(\nabla\times\mathbf a)=0$. $\nabla\times\mathbf E=-\gamma\nabla\times(\partial_t\mathbf a+\nabla\psi)=-\partial_t(\gamma\nabla\times\mathbf a)$, because the curl of a gradient vanishes and the derivatives commute. ∎ *(Formal, for $\mathbf a$ and $\psi$ of class $C^2$ on time and space: `magnetic_divergence_zero`, `faraday_identity`; for modes, `div_fieldB`, `curl_fieldE`, with no hypothesis; in general form `potential_closed`: for commuting additive maps $D_i$ and $F_{ij}=D_iP_j-D_jP_i$, the cyclic sum $D_iF_{jk}+D_jF_{ki}+D_kF_{ij}$ vanishes.)*

These are the homogeneous equations. They are properties of the representation by a generator and hold also for histories that are not stationary.

**II.06.T03 (Theorem, the freedom of the representation; formal in part).** The replacement $\mathbf a\to\mathbf a+\nabla\chi$, $\psi\to\psi-\partial_t\chi$ leaves $\mathbf X$, $\mathbf Y$ and hence $\mathbf E$, $\mathbf B$ unchanged. For $\rho$ and $\mathbf C$ of class $C^1$ the functional E1 changes under this replacement by $\gamma\int(\rho\,\partial_t\chi+\mathbf C\cdot\nabla\chi)=-\gamma\int\chi\,(\partial_t\rho+\nabla\cdot\mathbf C)$ plus boundary terms: for $\chi$ of compact support the functional is unchanged for every such $\chi$ exactly when the source data obey continuity (II.06.T01); for other $\chi$, under continuity, it changes by a boundary term. *(Formal: `representation_freedom`, for functions on time and space with $\chi$ of class $C^2$; for modes, `genX_representation`, `genY_representation`, `fields_representation`; the change of the integrand of the functional, `lagrangian_change_under_representation`, and for $\chi$ of compact support the change of the functional, `functional_change_under_representation`, and its vanishing exactly under continuity, `functional_unchanged_iff_continuity`. For every $\chi$ of class $C^2$, with the functional over a box of time and space: the change with its boundary term, `functional_change_on_box`, which vanishes when $\chi$ vanishes on the faces, `functional_change_on_box_vanishing_boundary`. The boundary term for a region of another shape is by hand.)*

### The two sourced equations

**II.06.T04 (Theorem, the first variation and stationarity; formal in part).** For $\mathbf a$ and $\psi$ of class $C^2$, $\rho$ and $\mathbf C$ continuous and $\mathbf M$ of class $C^1$, and for variations $\delta\psi$, $\delta\mathbf a$ whose boundary terms vanish,

$$\delta\mathcal S_{\rm EM}=\int\Big(\big[-\rho_s\nabla\cdot\mathbf X-\gamma\rho\big]\delta\psi+\big[-\rho_s\partial_t\mathbf X-H\nabla\times\mathbf Y+\gamma\,\mathbf J_{\rm eff}\big]\cdot\delta\mathbf a\Big)dV\,dt,$$

and $\delta\mathcal S_{\rm EM}=0$ for all such variations exactly when

$$-\rho_s\nabla\cdot\mathbf X=\gamma\rho,\qquad\rho_s\partial_t\mathbf X+H\nabla\times\mathbf Y=\gamma\,\mathbf J_{\rm eff}.$$

*Proof.* $\delta_\psi\mathbf X=\nabla\delta\psi$, $\delta_\psi\mathbf Y=0$; $\delta_{\mathbf a}\mathbf X=\partial_t\delta\mathbf a$, $\delta_{\mathbf a}\mathbf Y=\nabla\times\delta\mathbf a$. Insert and integrate by parts, using $\mathbf u\cdot(\nabla\times\mathbf w)=\mathbf w\cdot(\nabla\times\mathbf u)-\nabla\cdot(\mathbf u\times\mathbf w)$. The terms discarded are
$$\partial_t\big[\rho_s\mathbf X\cdot\delta\mathbf a\big]+\nabla\cdot\big[\rho_s\,\delta\psi\,\mathbf X+H\,\mathbf Y\times\delta\mathbf a-\gamma\,\mathbf M\times\delta\mathbf a\big].$$
The converse follows by the argument of II.04.T02. ∎ *(Formal, for general fields and variations of class $C^2$ with compact support: the first variation, `field_first_variation`, from `generatorX_variation`, `fieldCurl_variation`, `integralZero_curl_pairing`; the converse step, `continuous_eq_zero_of_integral_mul_eq_zero`; stationarity exactly when the two equations hold at every point, `field_stationary_iff`. For a field mode and a variation mode: `density_expansion`, `firstVariationGeneral_eq`, `stationary_iff`. The formula for other variations whose boundary terms vanish is by hand.)*

**II.06.C01 (Conditional theorem, the Maxwell form; formal).** For a stationary pair $(\mathbf a,\psi)$ under the regularity of II.06.T04, with $\rho_s$, $H$, $\gamma$ constant:

$$\nabla\cdot\mathbf E=\rho/\epsilon_s,\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E .$$

*Proof.* The second and third are II.06.T02. Multiply the first equation of II.06.T04 by $\gamma/\rho_s$ and the second by $\gamma/H$ and use the dictionary. ∎ *(Formal: for a pair that is stationary under variations of class $C^2$ with compact support, `stationary_pair_maxwell_form`; from the two sourced equations, `maxwell_form`, for $\mathbf a$ and $\psi$ of class $C^2$; for modes, `first_field_equation`, `fourth_field_equation`, `four_equations`.)*

These have the form of Maxwell's equations with a total effective source, when $\epsilon_s$ and $\kappa$ are identified with the measured electric and magnetic constants of established electromagnetism and $\rho$, $\mathbf J_{\rm eff}$ with total charge and current. That identification is outside the derivation. Of the four, two are identities of the representation and two are conditions of stationarity. The formal statements reflect this division: the two identities, the second and the third equation, are proved for every pair of class $C^2$, with no condition of stationarity.

### Continuity

**II.06.T01 (Theorem, continuity as a consequence of the sourced equations; formal).** If the two sourced equations hold, with $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$, then

$$\partial_t\rho+\nabla\cdot\mathbf C=0 .$$

*Proof.* Take the divergence of the second sourced equation: $\rho_s\partial_t(\nabla\cdot\mathbf X)=\gamma\nabla\cdot\mathbf C$, since the divergence of a curl vanishes. With the first, $-\gamma\partial_t\rho=\gamma\nabla\cdot\mathbf C$, and $\gamma\ne0$. ∎ *(Formal: `continuity_of_sources_class_two`, for $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$ on time and space; `continuity_of_sources`, for $\mathbf a$, $\psi$ of class $C^3$ and $\mathbf M$ of class $C^2$; for modes, `continuity`; in general form `Dynamics.source_conserved`: for an antisymmetric field strength and commuting additive maps, the source defined by its divergence has divergence zero. In integrated form, with no interchange of derivatives: `interval_continuity`, for an interval of the line, where the content changes at the rate of the flux through the two ends; `chain_continuity`, for a chain of cells.)*

The step uses the interchange of $\partial_t$ and $\nabla$ (for fields of a class in which it holds, for instance $\mathbf X$ of class $C^2$) and the constancy of $\rho_s$, $H$, $\gamma$. The part $\nabla\times\mathbf M$ of the effective source drops out identically, so that the statement constrains only $\rho$ and $\mathbf C$.

Continuity is a condition on the source data: the two sourced equations have no solution for data that violate it. It is not an equation of motion for matter.

### Waves

**II.06.C02 (Conditional theorem, the uniform source-free linear branch; formal).** For solutions $\mathbf E$, $\mathbf B$ of class $C^2$ of the four equations of II.06.C01 with constant coefficients and $\rho=\mathbf C=\mathbf M=0$:

$$\nabla^2\mathbf E-\epsilon_s\kappa\,\partial_t^2\mathbf E=0,\qquad\nabla^2\mathbf B-\epsilon_s\kappa\,\partial_t^2\mathbf B=0,\qquad\epsilon_s\kappa=\rho_s/H .$$

A plane wave with frequency $\omega$, wave vector $\mathbf k$ and non-zero amplitude exists exactly when

$$\omega^2=c_{\rm EM}^2\,|\mathbf k|^2,\qquad c_{\rm EM}^2=\frac H{\rho_s}=\frac1{\epsilon_s\kappa};$$

its amplitudes satisfy $\mathbf k\cdot\mathbf E_0=0$ and $\omega\mathbf B_0=\mathbf k\times\mathbf E_0$.

*Proof.* Take the curl of the third equation of II.06.C01 and insert the fourth: $\nabla\times\nabla\times\mathbf E=-\epsilon_s\kappa\,\partial_t^2\mathbf E$; and $\nabla\times\nabla\times\mathbf E=\nabla(\nabla\cdot\mathbf E)-\nabla^2\mathbf E$ with $\nabla\cdot\mathbf E=0$. The argument for $\mathbf B$ is the same. For a plane wave the equation is $(|\mathbf k|^2-\epsilon_s\kappa\,\omega^2)\mathbf E_0=0$. The amplitude relation is the third equation evaluated on the wave. Conversely, when the relation holds, a non-zero $\mathbf E_0$ orthogonal to $\mathbf k$ with $\omega\mathbf B_0=\mathbf k\times\mathbf E_0$ solves the four equations (for $\mathbf k=0$ and $\omega=0$, a constant field). ∎ *(Formal: the wave equations for fields of class $C^2$, `wave_equations_of_maxwell_form`, `wave_equations_fields_class_two`, and for $\mathbf a$, $\psi$ of class $C^3$, `wave_equations_generator`, `wave_equations_fields`; for modes, `wave_equation_E`, `wave_equation_B`, `dispersion`, `nonzero_amplitude_dispersion`, `planeWave_amplitudes`, `epsS_mul_kappa`, `free_transverse_solves`, `free_scalar`, `transverse_fields`; for plane waves $\mathbf E_0\cos(\mathbf k\cdot\mathbf r-\omega t)$, $\mathbf B_0\cos(\mathbf k\cdot\mathbf r-\omega t)$ as fields, the four equations in the amplitudes, `plane_wave_equations_iff_amplitudes`, and the existence of amplitudes that are not both zero exactly under the relation, the constant field at $\omega=0=\mathbf k$ included, `plane_wave_exists_iff`. For a plane wave whose components have different phases (a complex amplitude), $\mathbf E_c\cos\theta+\mathbf E_s\sin\theta$ and $\mathbf B_c\cos\theta+\mathbf B_s\sin\theta$ with $\theta=\mathbf k\cdot\mathbf r-\omega t$: the four equations hold exactly when the parts in the cosine and in the sine each satisfy the relations of the amplitudes, `phased_wave_equations_iff_amplitudes`, and such a wave exists exactly under the relation, `phased_wave_exists_iff`.)*

**What the constant is.** The constant $c_{\rm EM}$ is fixed by the two constants of the functional, that is, by the ratio of stiffness to inertia of the generator, or equivalently by the two static responses. It is the characteristic constant of *this* branch. The relation $\omega^2=c_{\rm EM}^2|\mathbf k|^2$ is the limiting form $\omega_0\to0$ of the relation in II.02.T05 (3); that $c_{\rm EM}$ equals the constant $c_*$ of a kinematic family of chapter 2 is an identification between two branches, not a consequence of either. In this uniform linear branch the phase rate and the packet rate both equal $c_{\rm EM}$; the front rate is not derived here, and with dispersion the rates can differ.

**II.06.T05 (Theorem, the equations with sources as wave equations; formal).** *(Proof: Appendix M.8.)* *Conditions.* The two sourced equations of II.06.T04 are assumed. Under the condition $\rho_s\partial_t\psi+H\nabla\cdot\mathbf a=0$ on the representation,

$$\rho_s\partial_t^2\mathbf a-H\nabla^2\mathbf a=\gamma\,\mathbf J_{\rm eff},\qquad\frac1{c_{\rm EM}^2}\partial_t^2\psi-\nabla^2\psi=\frac{\gamma\rho}{\rho_s}.$$

*(Formal: `sourced_wave_equations`, for $\mathbf a$ and $\psi$ of class $C^2$ on time and space; for modes, `sourced_vector_equation`, `sourced_scalar_equation`. That the condition can be attained by II.06.T03 is not part of the statement; it requires a solution of a wave equation and is not formalized.)*

### Energy and its flux

**II.06.T06 (Theorem, the balance of field energy; formal).** On solutions of the four equations of II.06.C01 with constant coefficients,

$$\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff},\qquad u=\frac{\epsilon_s}2|\mathbf E|^2+\frac{|\mathbf B|^2}{2\kappa},\qquad\mathbf P=\frac{\mathbf E\times\mathbf B}{\kappa}.$$

In terms of the generator, $u=\frac{\rho_s}2|\mathbf X|^2+\frac H2|\mathbf Y|^2\ge0$ and $\mathbf P=-H\,\mathbf X\times\mathbf Y$.

*Proof.* $\nabla\cdot(\mathbf E\times\mathbf B)=\mathbf B\cdot(\nabla\times\mathbf E)-\mathbf E\cdot(\nabla\times\mathbf B)=-\mathbf B\cdot\partial_t\mathbf B-\kappa\epsilon_s\,\mathbf E\cdot\partial_t\mathbf E-\kappa\,\mathbf E\cdot\mathbf J_{\rm eff}$, by the third and fourth equations. Divide by $\kappa$; the first two terms are $-\partial_tu$. ∎ *(Formal: the balance with its product rules, for differentiable fields on time and space, `energy_balance_fields`; $u\ge0$, `energyDensity_nonneg`; $u$ and $\mathbf P$ in terms of the generator, `kinetic_density`, `distortion_density`, `energy_flux`; for the values of the fields and of their derivatives at a point, `Electromagnetism.energy_balance`, `energy_flux_divergence`, `energy_balance_with_sources`.)*

The flux $\mathbf P$ is fixed, up to a field of divergence zero, by the requirement that the rate of $u$ on solutions be a divergence plus the exchange term. The right side is the exchange with the source data. Integration over a region gives

$$\frac{d}{dt}\int_\Omega u\,dV+\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS=-\int_\Omega\mathbf E\cdot\mathbf J_{\rm eff}\,dV .$$

With no source and no flux through the boundary the field energy is constant. The integrated form is by hand.

### The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\nabla\cdot\mathbf B=0$, $\nabla\times\mathbf E=-\partial_t\mathbf B$ | every $\mathbf a$, $\psi$ of class $C^2$ |
| $\nabla\cdot\mathbf E=\rho/\epsilon_s$, $\nabla\times\mathbf B=\kappa\mathbf J_{\rm eff}+\epsilon_s\kappa\partial_t\mathbf E$ | stationary pairs; constant $\rho_s$, $H$, $\gamma$; variations with vanishing boundary terms |
| $\partial_t\rho+\nabla\cdot\mathbf C=0$ | necessary for the source data |
| $\omega^2=c_{\rm EM}^2\lvert\mathbf k\rvert^2$ | no sources; uniform coefficients; linear |
| $\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff}$ | solutions; constant coefficients |

**Variable coefficients.** If $\rho_s$ and $H$ vary in space, with $\gamma$ constant, the same variation gives $\nabla\cdot(\epsilon_s\mathbf E)=\rho$ and $\nabla\times(\mathbf B/\kappa)=\mathbf J_{\rm eff}+\partial_t(\epsilon_s\mathbf E)$; this is not formalized.

**Data and uniqueness.** For given source data obeying continuity, the fields are fixed by their values at one time, which must themselves satisfy $\nabla\cdot\mathbf E=\rho/\epsilon_s$ and $\nabla\cdot\mathbf B=0$. On all of space the argument by the total energy uses a condition at infinity, and without one the balance of II.06.T06 on balls whose radius shrinks at the rate $c_{\rm EM}$ gives uniqueness, since $|\mathbf P|\le c_{\rm EM}\,u$; on a bounded region it suffices to have conditions on its boundary under which the flux of the difference of two solutions through the boundary vanishes. Uniqueness for the source-free problem follows from II.06.T06, since the difference of two solutions with the same data has an energy that is zero at one time and constant. The pair $(\mathbf a,\psi)$ is fixed only up to the replacement of II.06.T03, on a region where every curl-free field is a gradient. *(Formal, the bound $|\mathbf P|\le c_{\rm EM}\,u$: `flux_le_speed_mul_energy`. The arguments for uniqueness are by hand.)*

**Units and signs.** With the dictionary above, $\mathbf a$ is a length and $\psi$ a length squared over time; $\mathbf E$ is measured in volts per metre and $\mathbf B$ in tesla. The sign convention is contained in $\mathbf E=-\gamma\mathbf X$.

### Conditions and open points of chapter 6

**Conditional.** The Maxwell form depends on E1, E2 and constant coefficients (II.06.C01). Waves with the constant $c_{\rm EM}$ are derived in the uniform source-free linear branch (II.06.C02).

**Representability alone.** This is the status of the identification of $\epsilon_s$, $\kappa$ with measured responses, and of $\rho$, $\mathbf J_{\rm eff}$ with total charge and current.

**Not shown.**
- That E1 follows from the core forms of the deformation theory. It does not follow from them: it is a selected realization.
- The formal statements on general fields are for generators of class $C^2$ on all of time and space, with the derived fields (and $\mathbf M$) also of class $C^2$ for continuity and the wave equations. The first variation and stationarity (II.06.T04) are formal for variations of class $C^2$ with compact support, with the difference of the functional between the varied pair and the pair in place of the functional; the statements on plane waves are formal for components with arbitrary amplitudes and phases; the existence of the action integral is not formalized.
- Phase, packet and front rates in a dispersive medium.
- A law of evolution for the source data: chapter 7.
- A comparison of $c_{\rm EM}$ with a measured speed: the identification of the two constants is used as a calibration in Appendix O and is not tested there.
- How the equations of this chapter behave under the transformations of chapter 2; the transformation of $\mathbf E$, $\mathbf B$ is not derived in this paper.

## A.7 The force on a charge and the momentum of the field

**Results used.** The chapter uses the Euler–Lagrange equation (II.04.T02); the field equations, continuity and the balance of field energy (II.06.C01, II.06.T01, II.06.T06); and the relation of work and kinetic energy (II.05.T02).

**Premises of this chapter.**

- *(C1) The particle realization of the source term.* For a particle of charge $q$ at the place $\mathbf r(t)$, the source functions of chapter 6 are $\rho=q\,\delta(\mathbf x-\mathbf r)$, $\mathbf C=q\,\dot{\mathbf r}\,\delta(\mathbf x-\mathbf r)$, $\mathbf M=0$, and the interaction term of the functional E1 becomes
$$L_{\rm int}=q\big(\mathbf A_s(\mathbf r,t)\cdot\dot{\mathbf r}-\Phi(\mathbf r,t)\big),\qquad\Phi=\gamma\psi,\ \mathbf A_s=\gamma\mathbf a .$$

- *(C2) A law for matter.* The particle has a Lagrangian $L_m(\mathbf r,\dot{\mathbf r})$ of its own before the interaction is added; for the mechanics of chapter 5, $L_m=\tfrac12m|\dot{\mathbf r}|^2$. Its form is not fixed by the coupling.

*The separate treatment.* Under C1 and C2 the matter has a law of its own and the field is discussed apart from it; the balances of this chapter are written for that division, which is part of the premises and is not asserted beyond them. What the division does not affect is the joint balance (II.07.T04).

The rate $\dot{\mathbf r}$ enters only through C1: it is the reading of the transport of the particle in the source data. It is not a basic descriptor of the coupling.

**Notation.** The quantities $u$, $\mathbf P$ are as in II.06.T06. The vector $\mathbf g=\epsilon_s\,\mathbf E\times\mathbf B$ is the momentum density of the field and $T_{ij}=\epsilon_s\big(E_iE_j-\tfrac12\delta_{ij}|\mathbf E|^2\big)+\kappa^{-1}\big(B_iB_j-\tfrac12\delta_{ij}|\mathbf B|^2\big)$ its stress. In terms of the generator these are $\mathbf g=-\rho_s\mathbf X\times\mathbf Y$ and $T_{ij}=\rho_s(X_iX_j-\tfrac12\delta_{ij}|\mathbf X|^2)+H(Y_iY_j-\tfrac12\delta_{ij}|\mathbf Y|^2)$.

**Known results.** The force of II.07.T01 has the form of the Lorentz force, and the balances of momentum and energy of field and charges are those of classical electrodynamics Jackson (1999); the growth of the field energy of a shrinking charge (II.07.X01) is the classical problem of the self-energy of a point charge.

### The force on a charge

**II.07.T01 (Theorem, the force law; formal).** *Conditions.* The term $-\partial L_m/\partial\mathbf r$ on the left is present when $L_m$ depends on the place. Under C1 and C2 the Euler–Lagrange equation of the particle is

$$\frac{d}{dt}\frac{\partial L_m}{\partial\dot{\mathbf r}}-\frac{\partial L_m}{\partial\mathbf r}=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big).$$

For $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the left side is $m\ddot{\mathbf r}$. The fields are taken of class $C^1$ at the place of the particle: its own field is excluded (Appendix A.7 (Matter and field together)).

*Proof.* $\partial L_{\rm int}/\partial\dot r_i=qA_{s,i}$ and $\frac{d}{dt}A_{s,i}(\mathbf r(t),t)=\partial_tA_{s,i}+\dot r_j\partial_jA_{s,i}$; $\partial L_{\rm int}/\partial r_i=q(\dot r_j\partial_iA_{s,j}-\partial_i\Phi)$. Hence
$$\frac{\partial L_{\rm int}}{\partial r_i}-\frac{d}{dt}\frac{\partial L_{\rm int}}{\partial\dot r_i}=q\big[-\partial_i\Phi-\partial_tA_{s,i}+\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})\big],$$
and $\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})=(\dot{\mathbf r}\times(\nabla\times\mathbf A_s))_i$. With the dictionary E2 this is $q(\mathbf E+\dot{\mathbf r}\times\mathbf B)_i$. ∎ *(Formal: the derivatives of $L_{\rm int}$, `coupling_rate_derivative`, `coupling_place_derivative`; the Euler–Lagrange equation of $L_m+L_{\rm int}$ holds exactly when the equation of the statement does, `euler_lagrange_iff_force_law`; for $L_m=\tfrac12m|\dot{\mathbf r}|^2$, `kinetic_lagrangian_partial_derivatives`, `euler_lagrange_kinetic_iff_force_law`, `kinetic_lagrangian_gradient`; the steps, `rate_along_history`, `force_law_along_history`, `lagrange_expression`, `lorentz_form`.)*

This has the form of the Lorentz force. It was obtained from the coupling term of the functional and the Euler–Lagrange equation; no transformation between descriptions was used. The term of the functional that introduces the source data into the field equations also gives the force on the matter: the two are one coupling, read from two sides.

**II.07.T02 (Theorem, the power; formal).** The part $q\,\dot{\mathbf r}\times\mathbf B$ does no work: $\mathbf F\cdot\dot{\mathbf r}=q\,\mathbf E\cdot\dot{\mathbf r}$. For $L_m=\tfrac12m|\dot{\mathbf r}|^2$, $\frac{d}{dt}\tfrac12m|\dot{\mathbf r}|^2=q\,\mathbf E\cdot\dot{\mathbf r}$. *(II.05.T02. Formal: `lorentz_power`, `particle_energy_rate`, `kinetic_energy_rate`; with the force inserted, `charged_particle_kinetic_rate`.)*

This force depends on the rate and has no potential of the kind used in chapter 5; it is the case mentioned after II.05.X01.

### Momentum of the field

**II.07.T03 (Theorem, the balance of field momentum; formal).** On solutions of the four equations of II.06.C01 with constant coefficients and $\mathbf M=0$,

$$\partial_tg_i-\partial_jT_{ij}=-\big(\rho\,\mathbf E+\mathbf C\times\mathbf B\big)_i .$$

*Proof.* $\partial_t\mathbf g=\epsilon_s(\partial_t\mathbf E\times\mathbf B+\mathbf E\times\partial_t\mathbf B)$. Insert $\epsilon_s\partial_t\mathbf E=\kappa^{-1}\nabla\times\mathbf B-\mathbf C$ and $\partial_t\mathbf B=-\nabla\times\mathbf E$:
$$\partial_t\mathbf g=-\mathbf C\times\mathbf B-\kappa^{-1}\mathbf B\times(\nabla\times\mathbf B)-\epsilon_s\mathbf E\times(\nabla\times\mathbf E).$$
For any field $\mathbf V$, $-[\mathbf V\times(\nabla\times\mathbf V)]_i=\partial_j\big(V_iV_j-\tfrac12\delta_{ij}|\mathbf V|^2\big)-V_i\nabla\cdot\mathbf V$. With $\nabla\cdot\mathbf B=0$ and $\epsilon_s\nabla\cdot\mathbf E=\rho$ the statement follows. ∎ *(For uniform coefficients. Formal: `momentum_balance_fields`, for differentiable fields on time and space that satisfy the four equations; at a point, `momentum_density_rate`, `stress_divergence`, `momentum_balance`.)*

The momentum density and the stress are a choice, made here: adding to both a pair that cancels in the balance changes the split, not the exchange term. With this choice $T$ is symmetric, so, up to its flux through the boundary, the moment of momentum of the field about a point balances with the moment of the exchange term (this is neither formalized nor a numbered statement).

### Matter and field together

**II.07.T04 (Theorem, the joint balances for particles; formal in part).** *Conditions.* In (4) the support of each charge, connected or not, lies during the time considered wholly inside $\Omega$ or wholly outside its closure, and the sums run over the charges inside; a bounded $\Omega$ has a piecewise smooth boundary, and the fields are of class $C^1$ up to it. Let particles $a$ with energies $K_a(\mathbf p_a)$, rates $\dot{\mathbf r}_a=\partial K_a/\partial\mathbf p_a$ and charges $q_a$ obey $\dot{\mathbf p}_a=q_a(\mathbf E+\dot{\mathbf r}_a\times\mathbf B)$, with the source data of C1, and let the fields solve the four equations of II.06.C01 with these sources and constant coefficients; for charges of an extended rigid shape (statement 4) the source data are $\rho=\sum_aq_aw_a(\mathbf x-\mathbf r_a)$ and $\mathbf C=\sum_aq_a\dot{\mathbf r}_aw_a(\mathbf x-\mathbf r_a)$ with fixed normalized profiles $w_a$, without rotation, internal current or moment density, and the fields in this law are averaged with the same profile. For point charges the fields in (2) and (3) are fields regular at the particle, the singular field of the particle itself being excluded (II.07.X01); for them (2) and (3) give the rates of gain in that regular field, and that these rates are the whole loss of the field is stated only for extended charges, with the averaged fields. Here $\mathbf p_a$ is the kinetic momentum $\partial L_m/\partial\dot{\mathbf r}$, not the canonical one, which is $\mathbf p_a+q_a\mathbf A_s$, with $\mathbf A_s$ averaged with the same profile for an extended charge. Then:

1. the source data satisfy continuity identically;
2. $\dot K_a=q_a\,\dot{\mathbf r}_a\cdot\mathbf E$: each particle gains energy at the rate at which the field loses it in II.06.T06;
3. each particle gains momentum at the rate at which the field loses it in II.07.T03;
4. for charges of a fixed extended shape, in a region $\Omega$ that contains the support of each charge wholly or not at all (for profiles without bounded support, on all of space with convergent integrals and vanishing flux at infinity),
$$\frac{d}{dt}\Big[\int_\Omega u\,dV+\sum_aK_a\Big]=-\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS,\qquad\frac{d}{dt}\Big[\int_\Omega g_i\,dV+\sum_ap_{a,i}\Big]=\int_{\partial\Omega}T_{ij}n_j\,dS .$$

*Proof.* (1) $\partial_t\delta(\mathbf x-\mathbf r(t))=-\dot{\mathbf r}\cdot\nabla\delta(\mathbf x-\mathbf r)$. (2) $\dot K=\partial_{\mathbf p}K\cdot\dot{\mathbf p}=\dot{\mathbf r}\cdot q(\mathbf E+\dot{\mathbf r}\times\mathbf B)$. (3) and (4): integrate II.06.T06 and II.07.T03 over $\Omega$; $\int\mathbf C\cdot\mathbf E\,dV=\sum_aq_a\dot{\mathbf r}_a\cdot\mathbf E$ and $\int(\rho\mathbf E+\mathbf C\times\mathbf B)dV=\sum_a\dot{\mathbf p}_a$, the fields being averaged over the shape of each charge. ∎ *(Formal: `lorentz_power`, `particle_energy_rate`, `particle_total_energy_rate`, for the rates of one particle; statement 1 for charges of fixed extended shapes with differentiable profiles, `extended_charge_continuity`, `extended_charges_continuity`. Statement 1 for point charges, against test functions, `point_charges_continuity_weak`. By hand: the reading of the rates in (2) and (3) as the losses of the field, and the integrals of (4).)*

**Signs and boundary flux.** $\mathbf P\cdot\mathbf n$ is the energy leaving $\Omega$ per unit area and time; $T_{ij}n_j$ is the momentum entering. If the fields fall off so that both surface integrals vanish in the limit of a large sphere, the total energy and the total momentum of matter and field are constant. Statement 2 holds for any $K(\mathbf p)$: the joint balance does not depend on the law of inertia of the matter.

**II.07.X01 (Example: the limit of a point depends on the background; formal in part).** A charge at rest of Gaussian shape of standard deviation $w$ has, for uniform $\rho_s>0$, in its own static field on all of space ($\psi\to0$ at infinity, $\mathbf B=0$), the field energy $\gamma^2q^2/(8\pi^{3/2}\rho_sw)$: finite for every $w>0$ and, for $\gamma q\ne0$, unbounded as $w\to0$. Statement 4 is therefore restricted to extended charges; for point charges in a uniform background the integral of $u$ has no meaning, and the statement holds only for the mutual terms of different charges (by polarization, for smooth charges; the point limit is not proved here). *(The value is derived in Appendix M and confirmed numerically. Formal, the value from the radial integral and its growth: `gaussian_charge_energy`, `gaussian_charge_energy_unbounded`. By hand: the reduction of the field energy to that integral (Appendix M.8), and the clause on point charges and mutual terms.)*

**II.07.C01 (Conditional theorem, matter as a charged wave; formal at a point).** Let $a>0$ and $b>0$ be two constants of the wave (its action constant and its kinetic coefficient) and let $V_0$ be a real potential. Let matter be a complex wave $\psi_m$ with the covariant derivatives $\mathcal D_t=\partial_t+\tfrac{iq}a\Phi$, $\boldsymbol{\mathcal D}=\nabla-\tfrac{iq}a\mathbf A_s$, obeying $ia\,\mathcal D_t\psi_m+b\,\boldsymbol{\mathcal D}^2\psi_m-V_0\psi_m=0$, with $n=|\psi_m|^2$, $\rho=qn$, $\mathbf C=q\,\tfrac{2b}a\mathrm{Im}(\psi_m^*\boldsymbol{\mathcal D}\psi_m)$, and for the joint balances with the field let $\mathbf M=0$. On solutions with $\psi_m$ of class $C^3$, potentials $\Phi$, $\mathbf A_s$ of class $C^2$ and $V_0$ of class $C^1$:

$$\partial_tu_m+\nabla\cdot\mathbf S_m=\mathbf C\cdot\mathbf E+n\,\partial_tV_0,\qquad\partial_tg_{m,i}+\partial_jT^m_{ij}=(\rho\mathbf E+\mathbf C\times\mathbf B)_i-n\,\partial_iV_0,$$

with $u_m=b|\boldsymbol{\mathcal D}\psi_m|^2+V_0n$, $\mathbf S_m=-2b\,\mathrm{Re}\big((\mathcal D_t\psi_m)^*\boldsymbol{\mathcal D}\psi_m\big)$, $\mathbf g_m=a\,\mathrm{Im}(\psi_m^*\boldsymbol{\mathcal D}\psi_m)$ and $T^m_{ij}=2b\,\mathrm{Re}\big((\mathcal D_i\psi_m)^*\mathcal D_j\psi_m\big)-\delta_{ij}\tfrac b2\nabla^2n$. (The stress of the wave is written with the sign convention opposite to that of the field: $\partial_tg_{m,i}+\partial_jT^m_{ij}$.) Added to II.06.T06 and II.07.T03, these balances show that the energy of field and wave is conserved locally when $\partial_tV_0=0$, and their momentum when $\nabla V_0=0$. *(Proof: Appendix M.8. Formal: `wave_number_balance`, `wave_energy_balance`, `wave_momentum_balance`; the commutators of the covariant derivatives are hypotheses.)*

The force density on the wave has the form of II.07.T01, now for densities and not for a point. The wave is used here as a classical field of matter; no quantum reading of it is used in this paper.

### A background of deformation

**II.07.C02 (Conditional theorem; coefficients that depend on states; formal at a point).** Let $\rho_s$ and $H$ depend on time and place only through finitely many states $\xi$ of the deformation, differentiably, with $\gamma$ constant; let the states be differentiable and be held fixed when E1 is varied in $\mathbf a$ and $\psi$, and let the fields be a classical solution of the equations so obtained. Put $R_\xi=\tfrac12(\partial_\xi\rho_s)|\mathbf X|^2-\tfrac12(\partial_\xi H)|\mathbf Y|^2$. With $\mathbf M=0$:

$$\partial_tu+\nabla\cdot\mathbf P=-\sum_\xi R_\xi\,\partial_t\xi-\mathbf C\cdot\mathbf E,\qquad\partial_tg_i-\partial_jT_{ij}=+\sum_\xi R_\xi\,\partial_i\xi-(\rho\mathbf E+\mathbf C\times\mathbf B)_i .$$

If the only such state is a scalar $\sigma$ of deformation, of class $C^2$, obeying the equation $-K_s\nabla^2\sigma=g_m\rho_m+R_\sigma$, with $K_s>0$ a constant stiffness, $\rho_m$ a given density of matter and $g_m$ its coupling, then with $u_\sigma=\tfrac{K_s}2|\nabla\sigma|^2$, $\mathbf P_\sigma=-K_s\partial_t\sigma\nabla\sigma$ and $S_{ij}=K_s(\partial_i\sigma\partial_j\sigma-\tfrac12\delta_{ij}|\nabla\sigma|^2)$:

$$\begin{aligned}\partial_t(u+u_\sigma)+\nabla\cdot(\mathbf P+\mathbf P_\sigma)&=-\mathbf C\cdot\mathbf E+g_m\rho_m\partial_t\sigma,\\ \partial_tg_i-\partial_j(T_{ij}-S_{ij})&=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i-g_m\rho_m\partial_i\sigma .\end{aligned}$$

*(Proof: Appendix M.8. Formal, for values at a point: `energy_balance_with_sources`, `momentum_balance_background`, `stress_divergence`, `scalar_stress_divergence`, `joint_momentum_balance`, `joint_balance_light_scalar`, `energy_flux_divergence`, `momentum_density_rate`. The time derivative of the density of energy, `field_energy_density_rate`; the chain rule through the states that turns the coefficient terms into $R_\xi$, `coefficient_rates_through_states`; for the scalar, the product rule for the stress, `scalar_stress_product_rule`, and the rate of $u_\sigma$ with the divergence of $\mathbf P_\sigma$, `scalar_energy_rates`. Joined for functions of time and place, at a point: the balances of the field in $\mathbf X$ and $\mathbf Y$, with its equations as hypotheses, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`; the equality $\partial_t\nabla\sigma=\nabla\partial_t\sigma$, `scalar_mixed_derivatives`, and the balances of the scalar, `scalar_balances_of_function`; the addition of the balances of field and scalar, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`. By hand: the equations of the field with varying coefficients from the functional, and the rewriting of the balances of the field in $\mathbf E$, $\mathbf B$, $\mathbf C$ by the dictionary E2.)*

The same response $R_\xi$ exchanges energy through the rate of the state in time and momentum through its rate in place, with opposite signs. When $\sigma$ is the only variable state, no term with $R$ remains in the joint balance: the scalar takes up what the field gives to the background. The scalar sector is stated for a fixed distribution of matter and a scalar without dynamics of its own in time; moving matter is not treated here.

### When the system is closed

**II.07.P01 (Proposition, conditions for a closed system).** The equations of this chapter and of chapter 6 specify a system in which the fields and the motion are to be solved for together when:

1. *a law for matter is given* — $L_m$ or $K(\mathbf p)$ in C2, regular, so that its equations determine the accelerations; the coupling does not supply this law;
2. *the source data are functions of the state of matter* as in C1, so that continuity holds identically (II.07.T04 (1)) and is not an extra condition;
3. *the charges are extended* as in II.07.T04, or only mutual terms are kept, with the regular field at each particle prescribed (II.07.X01);
4. *no further state of the background varies*, or those that do have independent equations of their own (II.07.C02);
5. *data are given*: the fields and the states of matter at one time, the fields satisfying $\nabla\cdot\mathbf E=\rho/\epsilon_s$ (for a coefficient that varies in place, $\nabla\cdot(\epsilon_s\mathbf E)=\rho$) and $\nabla\cdot\mathbf B=0$ at that time, with conditions at the boundary or at infinity; $\mathbf B$ is at that time the curl of a field on the whole region, as the representation by a generator requires (that is, its flux through every closed surface in the region vanishes, which on a contractible region follows from $\nabla\cdot\mathbf B=0$).

Then the unknowns are $(\mathbf a,\psi)$ up to the replacement of II.06.T03 (on a region where every curl-free field is a gradient, Appendix A.6 (The equations of chapter 6, with their domains and conditions)), $(\mathbf r_a,\mathbf p_a)$, and the states of the background that vary; the equations are the two sourced equations, which with continuity satisfy one differential identity corresponding to that replacement, and the equations of motion. Existence and uniqueness of solutions of this coupled system are not proved here.

With prescribed source data the field equations, with compatible data at one time and boundary conditions under which the flux $\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS$ of the difference of two solutions vanishes, fix the fields (Appendix A.6 (The equations of chapter 6, with their domains and conditions)); on smooth sources they impose locally only continuity: it is necessary by II.06.T01, and conversely the two equations with a curl give $\partial_t(\epsilon_s\nabla\cdot\mathbf E-\rho)=-(\partial_t\rho+\nabla\cdot\mathbf C)$ and $\partial_t(\nabla\cdot\mathbf B)=0$, so that under continuity the two divergence equations hold at all times when they hold at one (that the two equations with a curl have a smooth solution locally, for smooth sources and smooth data, is the standard theorem on linear symmetric hyperbolic systems and is used here without proof); boundary data can add an integral condition, such as the total charge fixed by the flux of $\mathbf E$. These assertions, that the fields are fixed and that locally only continuity is imposed, are by hand and are not formalized.

### The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dot{\mathbf p}=q(\mathbf E+\dot{\mathbf r}\times\mathbf B)$ | C1, C2; $L_m$ independent of the place; a point charge with no moment; fields of class $C^1$ at its place |
| $\partial_tg_i-\partial_jT_{ij}=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i$ | solutions of chapter 6; constant coefficients; $\mathbf M=0$ |
| joint balances with boundary fluxes | extended charges, each wholly inside or wholly outside the region |
| balances with $R_\xi$ | coefficients depending on place and time through states only; $\mathbf M=0$ |

**Signs.** The right sides of II.06.T06 and II.07.T03 are the negatives of the losses of the field; those of II.07.T04 (2), (3) are the gains of the matter. For $\mathbf M=0$ and extended charges they are equal and opposite, term by term, when the terms of the field are integrated over the charge.

**Units.** The unit of $u$ is the joule per cubic metre, that of $\mathbf P$ the watt per square metre, that of $\mathbf g$ the newton second per cubic metre, and that of $T$ the pascal.

### Conditions and open points of chapter 7

**Conditional.** The balances of field and charged wave together (II.07.C01), the balances in a background of deformation, and those of field and scalar together (II.07.C02) are conditional.

**Representability alone.** The conditions of a closed system (II.07.P01) are a list of what must be supplied; that they suffice for existence and uniqueness is not shown.

**Not shown.**
- A moment density $\mathbf M\ne0$ in the momentum balance and in a background.
- A scalar of deformation with its own dynamics in time.
- The moment of momentum of an extended charge, which needs the turning of the charge about its centre.
- Self-force and radiation reaction of one charge.
- One geometry for matter and for light: not claimed (Appendix A.3 (Conditions and open points of chapter 3)).
- The behaviour of the coupled system under the transformations of chapter 2. With $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the system of matter and field is not expected to preserve its form under the hyperbolic or the shear family (this is not shown here, and for the hyperbolic family it depends on the relation of $c_{\rm EM}$ to $c_*$, which is not assumed); a law for matter of the hyperbolic branch, $K(\mathbf p)=\sqrt{c_*^2|\mathbf p|^2+\varepsilon_0^2}$, is admitted by II.07.T04 and is not examined further.
- A complete formalization of the joint balances: the balances of the field for constant coefficients are formal (II.06.T06, II.07.T03), those of the matter at a point; their sum and the integrals over space are not formalized.

## A.8 Gibbs equilibrium and relaxation

**Results of Paper I and of chapter 5 used.** The chapter uses states as positive normalized functionals and the covariance $\Gamma$ (I.13.D01); the covariance of an aggregate and the criterion of concentration (I.13.T01, I.13.T02); and the preservation of volume by the flow (II.05.T05). These are restated with their proofs where the proofs are short. II.08.C01, II.08.X01 and II.08.T01 restate I.13.T05 and I.13.T06, and II.08.C02 restates the first part of I.13.C01; statistical generation (I.13.T03) is used in Appendix A.8 (Equilibrium).

**Premises of this chapter.**

- *(S1) Finite levels.* A system has levels $E_1,\dots,E_n$ and a state is a list of weights $p_i\ge0$ with $\sum_ip_i=1$. The reading of a weight as a probability is the named input of Paper I (I.15) and is used as such.
- *(S2) The entropy functional.* $S(p)=-\sum_ip_i\ln p_i$, in units with Boltzmann's constant one. It counts each level once: this is the reference measure of equal weights, and it is a choice (I.13.X01 shows the dependence on the measure).
- *(S3) Equilibrium as the largest entropy* at fixed normalization and mean energy. This is a selection principle and an input.
- *(S4) Exchange by jumps in detailed balance*, for the processes of Appendix A.8 (Relaxation by exchange) and Appendix A.8 (Transport in finite models). II.08.C06 and II.08.C07 name their own rates and do not use S4. The models of these sections are not derived from the two principles.

No quantum statistics is used in this chapter: carriers are independent or are described by mean occupations, and no exchange symmetry enters.

**Notation.** $Z(\beta)=\sum_ie^{-\beta E_i}$; $U=\sum_ip_iE_i$; $\beta=1/T$.

**Known results.** The weights of II.08.C01 are the canonical weights of Gibbs (1902), obtained here from the principle of largest entropy as in Jaynes (1957). The statements on rates in detailed balance (II.08.C02) are standard for master equations Schnakenberg (1976); II.08.C05 is the relation of Einstein (1905b) between mobility and diffusion; II.08.C06 is the theorem of Boltzmann (1872) on the collision functional in a discrete model.

### Ensembles and the dynamics of a distribution

**II.08.D01 (Definition).** An *ensemble* is a state in the sense of S1, or a density $f(q,p)\ge0$ with $\int f\,dq\,dp=1$ on the space of states of chapter 5. The *mean* of an observable $F$ is $\sum_ip_iF_i$, or $\int Ff\,dq\,dp$.

**II.08.T02 (Theorem, the dynamics of a density without collisions; formal in a model).** *Conditions.* For the pointwise equation the initial density is of class $C^1$ (for $H$ of class $C^2$ the flow is of class $C^1$); for a density that is only integrable the equation holds in the weak sense, $\frac{d}{dt}\int f\chi=\int f\{\chi,H\}$ for $\chi$ of class $C^1$ with compact support. The flow exists on the support of the density during the time considered (II.05.T05); for the integrals, existence for almost every point of the support suffices. The pointwise equation holds at the points whose solution extends back to the initial time (at the other points no initial point arrives and the density is zero); it holds on the whole space when the support of the initial density is compact and the flow exists at every point of it, or when the flow is complete; otherwise the equation is understood in the weak sense. The integrals are assumed finite; for the mean, $F$ is of class $C^1$, does not depend on time, and $\lvert\{F,H\}\rvert$ along the flow is bounded, locally uniformly in time, by a function integrable against the initial density, so that the mean may be differentiated under the integral. Under the flow of the canonical equations a density obeys $\partial_tf+\{f,H\}=0$; the mean of an observable obeys $\frac{d}{dt}\langle F\rangle=\langle\{F,H\}\rangle$; and $-\int f\ln f\,dq\,dp$ is constant.

*Proof.* The density is transported by a flow that preserves volume (II.05.T05), so it is constant along solutions: $\frac{d}{dt}f(q(t),p(t),t)=0$, which is the equation. For the mean, $\langle F\rangle(t)=\int F(\phi_t(z))f_0(z)\,dz$ by the invariance of volume, with $\phi_t$ the flow; differentiate under the integral, $\frac{d}{dt}F(\phi_t)=\{F,H\}(\phi_t)$. The weak form is the statement on the mean for $F=\chi$; the bound holds because $\{\chi,H\}$ is bounded. A function of $f$ is transported with $f$. ∎ *(Formal: `liouville_solution`, an instance on polynomials; `hamiltonian_divergence_free`; with the invariance of volume as a hypothesis, for a flow that maps the whole space of states one to one onto itself, the transport of the density, `density_carried_by_flow`, and the constant entropy, `integral_of_density_constant`. By hand: the differential equation and its weak form, the equation of the mean, and a flow that does not exist everywhere.)*

This dynamics alone therefore produces no increase of entropy and no approach of the density itself to an equilibrium of larger entropy, although means of selected observables may still relax. An increase of entropy and such an approach both require an additional element: an exchange (Appendix A.8 (Relaxation by exchange)) or collisions with an assumption of independence (Appendix A.8 (An equation with collisions)).

### Means and fluctuations

**II.08.T03 (Theorem; formal).** *Conditions.* Concentration is understood in mean square. For observables $X_1,\dots,X_N$ in a state, with no assumption of independence:

1. $\Gamma\big(\sum_iX_i,\sum_jX_j\big)=\sum_{i,j}\Gamma(X_i,X_j)=:C_N\ge0$;
2. the centred mean $Z_N=N^{-1}\sum_i(X_i-\langle X_i\rangle)$ has $\langle Z_N^*Z_N\rangle=C_N/N^2$, which tends to zero exactly when $C_N=o(N^2)$;
3. if $\Gamma(X_i,X_j)=\sigma^2\delta_{ij}$, the mean has variance $\sigma^2/N$;
4. if all $X_i$ are equal to one observable $X$, the mean has variance $\Gamma(X,X)$ for every $N$.

*Proof.* (1) $\Gamma$ is additive in each argument. (2) $Z_N$ is $N^{-1}$ times a centred sum. (3), (4) Insert into (1). ∎ *(Formal: `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `centred_mean_tendsto_iff`, `cov_mean_identical`, `centred_mean_sq`, `cov_self_im`, `centred_mean_sq_re`.)*

**Where independence enters.** Statement 3 uses that the $X_i$ are uncorrelated, which independence implies, and that their variances are equal, which is a separate condition. Statement 4 shows what happens without it: perfectly correlated copies of a reading with positive variance do not concentrate, whatever their number. The criterion (2) is the exact condition and, for bounded variances, it is weaker than independence. The law $\sigma/\sqrt N$ is therefore a statement about correlations, not about aggregation as such.

### Equilibrium

**II.08.C01 (Conditional theorem, the Gibbs weights; under S2, S3; formal).** Let $p_i=e^{-\beta E_i}/Z(\beta)$ and let $q$ be any weights with $q_i\ge0$ (with $0\ln0=0$), $\sum_iq_i=1$ and $\sum_iq_iE_i=\sum_ip_iE_i$. Then $S(q)\le S(p)$, with equality only for $q=p$. If the levels are not all equal, then for every $U$ strictly between the least and the greatest level there is exactly one real $\beta$ with $\sum_ip_i(\beta)E_i=U$.

*Proof.* For weights $q_i\ge0$ and $p_i>0$, $\sum_iq_i\ln(q_i/p_i)\ge0$ with equality only for $q=p$ (terms with $q_i=0$ contribute zero; since $\sum_ip_i=1$ the bound still holds): this is $\ln x\le x-1$ applied to $x=p_i/q_i$ (Gibbs' inequality). Since $\ln p_i=-\beta E_i-\ln Z$,
$$S(q)\le-\sum_iq_i\ln p_i=\beta\sum_iq_iE_i+\ln Z=\beta\sum_ip_iE_i+\ln Z=S(p).$$
For the last statement, $U(\beta)$ is continuous and strictly decreasing (II.08.T01 below: its derivative is minus a variance, which is positive when the levels are not all equal), and tends to the greatest level as $\beta\to-\infty$ and to the least as $\beta\to+\infty$. ∎ *(Formal: among weights with zeros, the maximum, `reservoir_gibbs_inequality`, and its uniqueness, `gibbs_maximizer_unique_with_zeros`; for strictly positive weights `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`; the existence and uniqueness of $\beta$, `exists_beta_of_mean_energy`, `beta_of_mean_energy`, `existsUnique_beta_of_mean_energy`.)*

The result has three ingredients: normalization, the fixed mean energy, and the concavity of the entropy, which is expressed by Gibbs' inequality. With finitely many levels $\beta$ may have either sign; $\beta>0$ is the case in which the lower levels carry more weight.

**II.08.X01 (Example: aggregation alone does not select weights; formal).** Every list of weights is a state, and the statements of Appendix A.8 (Means and fluctuations) hold for all of them. With normalization as the only condition, S2 and S3 give equal weights $p_i=1/n$; with a fixed mean of another observable $F$ in place of the energy, strictly between its least and greatest value, they give weights proportional to $e^{-\lambda F_i}$. The weights therefore come from the selection principle and from the quantities held fixed, not from the formation of means. *(Elementary; II.08.C01 with $E$ replaced. Formal for strictly positive weights: `uniform_maximizes_entropy`, `uniform_entropy`; for $F$, `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`; among weights with zeros the maximum, `reservoir_gibbs_inequality`, `entropy_max_uniform`, and its uniqueness, `gibbs_maximizer_unique_with_zeros`; the existence of $\lambda$, `existsUnique_beta_of_mean_energy`; that every list of weights is a state to which II.08.T03 applies, `weights_are_state`.)*

**II.08.T01 (Theorem, the partition function, the mean energy and its variance; formal).** For finitely many levels and real $\beta$:

$$Z'(\beta)=-\sum_iE_ie^{-\beta E_i},\qquad U=-\frac{d}{d\beta}\ln Z,\qquad\frac{dU}{d\beta}=-\big(\langle E^2\rangle-\langle E\rangle^2\big)=-\frac{d^2}{d\beta^2}\ln Z .$$

*Proof.* Differentiate the finite sum term by term. With $A=\sum_iE_ie^{-\beta E_i}$ and $B=\sum_iE_i^2e^{-\beta E_i}$: $Z'=-A$, $A'=-B$, and $(A/Z)'=-B/Z+A^2/Z^2$. ∎ *(Formal: `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy`, `moment_deriv`, `finite_levels_assembled`, `log_partition_second_derivative`.)*

In terms of temperature, $dU/dT=\mathrm{Var}(E)/T^2\ge0$: the heat capacity at fixed levels is a variance. This is the statistical generation of I.13.T03 for the generating function $Z$: $(\ln Z)''=-dU/d\beta$, and the second principle $\mathcal L(X)+\mathcal R(X^2)=K$ holds with $X=Z'/Z$ and $K=Z''/Z$.

### Relaxation by exchange

**II.08.C02 (Conditional theorem; under S4; formal).** Let the weights change by jumps, $\dot p_i=\sum_j(W_{ij}p_j-W_{ji}p_i)$, with rates $W_{ij}>0$ for all $i$ and $j$ (the terms with $j=i$ cancel in the equation, and the proof keeps them in its sums), constant in time, in detailed balance at $\beta$: $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$. Let $\dot Q=\sum_i\dot p_iE_i$ be the heat absorbed per unit time. Then:

1. the Gibbs weights at $\beta$ are stationary;
2. for positive weights (with all rates positive, weights that are non-negative with total one at the start are positive for $t>0$), $\dot S-\beta\dot Q=\tfrac12\sum_{i,j}(W_{ij}p_j-W_{ji}p_i)\ln\dfrac{W_{ij}p_j}{W_{ji}p_i}\ \ge0$, with equality exactly at the Gibbs weights;
3. every solution converges to the Gibbs weights. For two levels with rates $a$ up and $b$ down, and $p$ the weight of the upper level, $p(t)=\pi+(p_0-\pi)e^{-(a+b)t}$ with $\pi=a/(a+b)$.

*Proof.* (1) Each bracket vanishes. (2) *Positive weights.* With $m_i=\min(p_i,0)$ the rate equation gives $\frac{d}{dt}\sum_im_i^2\le c\sum_im_i^2$ with a constant $c$, since $m_ip_i=m_i^2$ and $m_ip_j\le m_im_j$; so weights that are non-negative at the start stay non-negative. Then, with $\lambda_i=\sum_jW_{ji}$, $\frac{d}{dt}\big(p_ie^{\lambda_it}\big)=e^{\lambda_it}\sum_jW_{ij}p_j>0$, because the total stays one, and $p_i(t)>0$ for $t>0$. *The inequality.* $\dot S=-\sum_i\dot p_i\ln p_i$ and, by detailed balance, $\beta(E_i-E_j)=\ln(W_{ji}/W_{ij})$; antisymmetrize the double sum. Each term is of the form $(x-y)\ln(x/y)\ge0$, and vanishes only for $x=y$; with all rates positive, equality $x=y$ on every pair gives the Gibbs form. (3) The quantity $\sum_ip_i\ln(p_i/\pi_i)$, with $\pi_i$ the Gibbs weights, decreases strictly away from $\pi$ and is bounded below. With $a_i=\min_jW_{ij}>0$ one has $\dot p_i\ge a_i-\lambda_ip_i$, so $p_i(t)\ge a_i(1-e^{-\lambda_it})/\lambda_i$, and every limit point of a solution has positive weights. By continuity the quantity is constant along the solution that starts at a limit point, so its rate of decrease is zero there, which by (2) holds only at $\pi$; since the weights stay in a compact set, the solution converges to $\pi$. The two-level formula solves $\dot p=a(1-p)-bp$. ∎ *(Formal: `entropy_production_nonneg`, `two_level_relaxation`, `two_level_relaxation_tendsto`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`, `split`, `antisymmetric_sum_half`; (1), `gibbs_weights_stationary`; the displayed form of the sum in (2), `entropy_production_displayed_form`; the logarithmic form $\ln W_{ij}-\ln W_{ji}=\beta(E_j-E_i)$ of the balance, in which the declarations for (2) take it, `detailed_balance_log_form`; that every two-level solution is the one stated, `two_level_solution_unique_from_start` for $t\ge0$ and `two_level_solution_unique` for all times; that each current vanishes at the Gibbs weights, `currents_vanish_at_equilibrium`; the inequality of (2) with equality exactly at the Gibbs weights, from the balance as displayed, `population_entropy_production`; that the weights stay non-negative, `weights_stay_nonneg`, and are positive for $t>0$, with the bound $p_i(t)\ge p_i(0)e^{-\lambda_it}$, `weights_positive_after_start`, for one function `positivity_kept'`; the convergence of (3) for any finite number of levels, `solutions_converge_to_gibbs`, whose proof uses $\sum_i(p_i-\pi_i)^2/\pi_i$ in place of the relative entropy.)*

*Remark (formal: `relative_entropy_rate`).* With $\pi$ the Gibbs weights and all $p_i>0$, $\dot S-\beta\dot Q=-\frac{d}{dt}\sum_ip_i\ln(p_i/\pi_i)$: the entropy production is the rate of decrease of the relative entropy with respect to the Gibbs weights (from $\sum_i\dot p_i=0$ and $\ln\pi_i=-\beta E_i-\ln Z$).

All rates are taken to be positive, so every level is joined to every other; if the rates leave a level isolated, there are further cases of equality. That $-\beta\dot Q$ is the rate of change of the entropy of the reservoir is assumed. Detailed balance itself can be obtained, for a joint step of system and reservoir that is symmetric and conserves the total energy, with the reservoir in its Gibbs weights and uncorrelated with the system before the step (II.10.C02 (1)). Independence enters here through the absence of correlation before the step.

### Transport in finite models

**II.08.C03 (Conditional theorem, a contact between two reservoirs; formal).** *(Proof: Appendix M.8.)* *Conditions.* Both temperatures are positive and finite, and the gap and the couplings are positive; in general the sign of the current is that of $\beta_2-\beta_1$. A system of two levels with gap $\Delta$ in contact with reservoirs at $\beta_1$, $\beta_2$, with downward rates $b_1$, $b_2$ and upward rates $a_r=b_re^{-\beta_r\Delta}$, has a stationary state with

$$\dot Q_1=-\dot Q_2=\frac{\Delta\,b_1b_2\,(e^{-\beta_1\Delta}-e^{-\beta_2\Delta})}{a_1+a_2+b_1+b_2}.$$

The current runs from the hotter reservoir to the colder and vanishes exactly when $\beta_1=\beta_2$. At equal temperatures the conductance, the derivative of $\dot Q_1$ in $T_1$ at given $b_1$, $b_2$, is $G=\Delta^2b_1b_2\,e^{-\beta\Delta}\beta^2/(a_1+a_2+b_1+b_2)>0$. *(Formal: `two_level_heat_current`, `two_level_contact`, `two_level_heat_currents_opposite`; the conductance, `two_level_conductance`.)*

**II.08.C04 (Conditional theorem, diffusion along a chain; formal in part).** *(Proof: Appendix M.8.)* *Conditions.* Statement (3), on spreading, refers to the infinite lattice; statements (1) and (2) refer to a finite uniform chain between two reservoirs. Independent carriers hop between neighbouring sites of equal energy at the rate $k>0$; the mean occupations obey $\dot n_x=k\sum_{y\sim x}(n_y-n_x)$. Between two reservoir layers with occupations $n_L$, $n_R$ and $N$ layers between:

1. the profile $n_j=n_L+(n_R-n_L)\,j/(N+1)$ is stationary, it is the only stationary profile, and every initial profile relaxes to it;
2. the stationary current per site of a layer is $J=k\,(n_L-n_R)/(N+1)$: it is proportional to the difference and inversely proportional to the length. With spacing $s$ this is $-D$ times the gradient of the density $n/s$ along the chain, $D=ks^2$;
3. without reservoirs, on the simple cubic lattice of spacing $s$ in three dimensions, the mean square displacement of one carrier that starts at a site is $6Dt$.

*(Formal: `linear_profile_stationary`, `stationary_unique_ends`, `stationary_unique_graph`, `deviation_decays`, `chain_bound`; for (3), along one direction, the sum of $x^2$ times the rates of the weights, `mean_square_place_rate`. The lower bound of the Dirichlet form, `chain_dirichlet_bound`, and the decay of every deviation on the chain, `chain_deviation_decays`; in (3) the derivative of a mean as the sum of the reading times the rates, when these terms have a summable bound on an interval of times, `mean_derivative_is_sum_of_rates`, with it the derivative $2ks^2$ along one direction, `mean_square_place_derivative`, and the sum $6ks^2$ in three dimensions, `mean_square_place_rate_three_directions`. By hand, in (3): that the weights of a carrier that starts at one site have such a bound (Appendix M.8), and the insertion of the sum in three dimensions into the derivative.)*

The equation of the means is exact for independent carriers. For sites of equal energy, equal rates in the two directions express detailed balance; the absence of a current at equal occupations is assumed with them.

**II.08.C05 (Conditional theorem, the response to a force; formal in part).** *(Proof: Appendix M.8.)* For independent carriers on the sites $sj$, $j\in\mathbb Z$, of a line without ends, with energies $-Fsj$ and rates, the same at every site, in detailed balance at $\beta$, $k_r(F)=k_l(F)\,e^{\beta Fs}$, with $k_l$ continuous at $F=0$ and $k_l(0)=k$: the current at uniform occupation $n$ is $(k_r-k_l)\,n$, and to first order in the force the mean place of a carrier that starts at one site changes at the rate $\beta D\,F$. The mobility is $\beta D$, for every such choice of the two rates. *(Formal: `mobility_general_split`, `mobility_eq_beta_D`; the sum over the sites of the place times the rates of the weights, `mean_place_rate_summable`. The derivative of the mean place, when the terms of that sum have a summable bound on an interval of times, `mean_place_derivative`; the current at uniform occupation as the net number of hops across a link, `link_current_uniform_occupation`. By hand: that the weights of a carrier that starts at one site have such a bound, Appendix M.8.)*

Beyond the first order the drift depends on how the ratio is divided between the two rates. With at most one carrier at a site, and occupations that are independent from site to site with density $n$, the mobility per carrier becomes $\beta D(1-n)$ (this is stated without proof); independence enters here.

### An equation with collisions

**II.08.I01 (Input, independence of colliding carriers).** The mean number of pairs of carriers with labels $a$, $b$ is the product $f_af_b$ of the mean occupations. This is the only place in the equation below where independence is assumed. It is not derived.

**II.08.C06 (Conditional theorem; under II.08.I01; formal).** Carriers carry a label $a$ from a finite set with momentum $\mathbf p_a$ and energy $e_a$. Collisions take $(a,b)$ to $(c,d)$ at rates $w(ab\to cd)=w(cd\to ab)=w(ba\to dc)\ge0$ that vanish unless momentum and energy are conserved. For $f_a>0$ let

$$\dot f_a=C_a[f]=\sum_{b,c,d}w(ab\to cd)\,(f_cf_d-f_af_b).$$

1. For every function $\varphi$ of the label, $\sum_a\varphi_aC_a=\tfrac14\sum_{abcd}w\,(f_cf_d-f_af_b)(\varphi_a+\varphi_b-\varphi_c-\varphi_d)$. Hence the totals of the number, of each component of momentum and of the energy are constant.
2. $\frac{d}{dt}\sum_af_a\ln f_a\le0$, with equality exactly when $f_cf_d=f_af_b$ on every collision that occurs.
3. If the only functions conserved in every collision are the linear combinations of the constant one, the components of momentum and the energy, the occupations with zero rate in (2) are exactly $f_a=\exp(\alpha+\boldsymbol\gamma\cdot\mathbf p_a-\beta e_a)$, and two such occupations with equal totals are equal. For strictly positive occupations the rate in (2) is zero exactly when the occupation is stationary.

*Proof.* (1) Rename the summation indices by the three symmetries of $w$ and average the four forms. (2) Put $\varphi=\ln f$ in (1), noting $\sum_aC_a=0$: the rate is $-\tfrac14\sum w\,(f_cf_d-f_af_b)\ln\frac{f_cf_d}{f_af_b}\le0$, each term being of the form $(x-y)\ln(x/y)$. (3) Zero rate means that $\ln f$ is conserved in every collision and hence is such a combination. For uniqueness, if $f$, $f'$ of this form have equal totals then $\sum_a(f_a-f'_a)(\ln f_a-\ln f'_a)=0$, because $\ln f-\ln f'$ is a combination of functions whose totals agree; each term is non-negative, so $f=f'$. ∎ *(Formal: `collision_weak_form`, `collision_keeps`, `h_functional_rate`, `h_theorem`, `h_equality`, `equilibrium_unique`, `stationary_of_products_equal`; the occupations of zero rate in (3), for any finite set of conserved functions of which every conserved function is a combination, `zero_rate_iff_equilibrium_form`, and zero rate exactly for a stationary occupation, `zero_rate_iff_stationary`.)*

With the input II.08.I01 the direction of (2) follows from the symmetry of the rates alone; for rates that are not symmetric the statement is not proved. Under the condition of (3), the occupations of zero rate have the Gibbs form in the energy, which is characterized here from a dynamics and not from S3. That every solution converges to them is not proved (it is observed numerically in one model). They are mean occupations of labels of one carrier, not weights of the levels of a system. Multiplying all rates by $\lambda$ replaces the solution $f(t)$ by $f(\lambda t)$: every relaxation rate is proportional to the collision rate. Occupations that are positive at one time stay positive, and the solution exists, at all later times (by hand): while they are positive, each is at most the total number, which is constant, so $\dot f_a\ge-\Lambda f_a$ with a constant $\Lambda$ and $f_a(t)\ge f_a(0)\,e^{-\Lambda t}$. Statement (2) therefore holds along the whole solution.

**II.08.C07 (Conditional theorem, a diffusion coefficient with a prescribed reversal rate; formal in part).** *(Proof: Appendix M.8.)* A carrier with place $x$ and label $\sigma=\pm1$ has two transitions and no other: $(x,\sigma)\to(x+s\sigma,\sigma)$ at the rate $k$, and $(x,\sigma)\to(x,-\sigma)$ at the rate $\nu>0$. Half the asymptotic growth rate of its mean square displacement is

$$D=\frac{ks^2}{2}+\frac{k^2s^2}{2\nu}.$$

*(The derivation is confirmed numerically. Formal, the action of the generator on the two readings, the moments and the asymptotic rate: `reversal_generator`, `reversal_moments`, `reversal_late_rate`. The sums of the two readings times the rates of the weights on the line are the right sides of the two equations of the moments, `reversal_process_moment_rates`; such a sum is the derivative of the mean when its terms have a summable bound on an interval of times, `mean_derivative_is_sum_of_rates`. By hand: that the weights of a carrier that starts at one site have such a bound, Appendix M.8, and the insertion of the sums into the derivatives.)*

The second part is inversely proportional to the reversal rate; it expresses the persistence between reversals. The rate $\nu$ is prescribed here; it is not computed from the rates $w$ of II.08.C06.

**II.08.N01 (Numerical result, transport of momentum between layers).** In the model of II.08.C06 on a row of sites between two reservoirs with opposite mean momentum along the layers, the stationary flow of that momentum is the same across every link and runs from the layer with more of it to the layer with less. For small differences it is proportional to the difference between neighbouring inner sites, with one coefficient on every inner link and for two lengths. At the four collision rates computed, which span a factor of sixteen, the coefficient agrees within $0.02\,\%$ with the sum of a constant part and a part inversely proportional to the collision rate. *(Computed in floating point; Appendix R; the full data of the model, its collision rates and the criterion of stationarity are those of program P18.)*

This is a transport coefficient computed from collision rates in one model. No formula for it is derived.

### The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\partial_tf+\{f,H\}=0$ | no collisions, no exchange; $H$ of class $C^2$; the flow exists on the support of the density; at points for a density of class $C^1$ where the solution reaches back to the initial time, otherwise the weak sense |
| variance of a mean $=C_N/N^2$ | any state; $\sigma^2/N$ for uncorrelated terms of equal variance |
| $p_i=e^{-\beta E_i}/Z$ | finitely many levels; S2, S3; $U$ strictly between the extreme levels |
| $U=-\partial_\beta\ln Z$, $\partial_\beta U=-\mathrm{Var}(E)$ | finitely many levels; fixed levels |
| $\dot S-\beta\dot Q\ge0$ | jumps with positive rates in detailed balance |
| $J=k(n_L-n_R)/(N+1)$ | independent carriers; sites of equal energy; a finite uniform chain |
| mobility $\beta D$ | independent carriers; a line without ends; site energies $-Fsj$; rates in detailed balance; first order in $F$ |
| $\frac{d}{dt}\sum f\ln f\le0$ | II.08.I01; symmetric rates |

**Infinitely many levels.** The sums of Appendix A.8 (Equilibrium) then require convergence, and $Z(\beta)$ may exist only for some $\beta$ (I.13.T04). The statements here are restricted to finitely many levels.

**Units.** Entropy is measured in units of Boltzmann's constant, and $\beta$ in units of inverse energy.

### Conditions and open points of chapter 8

**Conditional.** The Gibbs weights depend on the entropy functional and the principle of its maximum (II.08.C01); relaxation and non-negative entropy production on detailed balance (II.08.C02); the contact, diffusion and mobility on their models (II.08.C03 to II.08.C05); the equation with collisions on independence of the colliding carriers (II.08.C06); and one diffusion coefficient on a prescribed reversal rate (II.08.C07).

**Where independence or equal weights enter.**
- Equal weights: in the reference measure of the entropy functional S2.
- Zero covariance of the terms and equal variances (independence gives the first): in the variance $\sigma^2/N$ (II.08.T03 (3)).
- Independence: in the absence of correlation between system and reservoir before a joint step (after II.08.C02); in the mean equations for hopping carriers, without and with a force (II.08.C04, II.08.C05); in the product $f_af_b$ (II.08.I01).

**Not shown.**
- A derivation of, or a formula for, transport coefficients in terms of the collision rates: the one coefficient computed is numerical (II.08.N01).
- Conduction of energy by collisions; carriers that move freely between collisions.
- The response of carriers that interact, or whose own source data enter the field equations.
- A derivation of the models of Appendix A.8 (Relaxation by exchange) and Appendix A.8 (An equation with collisions) from the two principles.
- Why the largest entropy selects the equilibrium: S3 is an input.

## A.9 Work and heat in equilibrium

**Results used.** The chapter uses the Gibbs weights and the relations of the partition function (II.08.C01, II.08.T01). The statements on the Gibbs family restate I.13.T05 and I.13.T06; the criterion of I.16.T01 is used in II.09.X01.

**Premises of this chapter.**

- *(Q1) A differentiable finite Gibbs family.* Finitely many levels $E_i(y)$ depending differentiably on external parameters $y$, with the weights $p_i=e^{-\beta E_i}/Z$ of II.08.C01 at each $(\beta,y)$, $\beta>0$.
- *(Q2) Macroscopic variables.* $U=\sum_ip_iE_i$, $S=-\sum_ip_i\ln p_i$, $T=1/\beta$, and the parameters $y$. Entropy is in units of Boltzmann's constant.

The selection of the Gibbs weights is the input S3 of chapter 8; this chapter adds none.

**Known results.** The identities of this chapter are those of equilibrium thermodynamics derived from the canonical weights Gibbs (1902); a standard account is Callen (1985).

**II.09.D01 (Definition).** Along a differentiable path of states and levels, the *work done on the system* and the *heat absorbed* are

$$\delta W_{\rm on}=\sum_ip_i\,dE_i,\qquad\delta Q=\sum_iE_i\,dp_i .$$

The first is the change of the energy due to the change of the levels at fixed weights; the second is that due to the change of the weights at fixed levels. The *temperature* of a Gibbs state is $T=1/\beta$.

These are definitions. That a change of the levels is brought about by an external agent, and a change of the weights by exchange with a reservoir, is an assignment; the models of chapter 10 realize it.

**II.09.T01 (Theorem, the differential of the energy at equilibrium; formal).** *Conditions.* The temperature is defined on the Gibbs family; off it the equality $\delta Q=T\,dS$ is not asserted.

1. For any differentiable weights and levels, $dU=\delta W_{\rm on}+\delta Q$.
2. Along a Gibbs family, $\delta Q=T\,dS$. Hence
$$dU=\delta W_{\rm on}+T\,dS .$$

*Proof.* (1) The product rule on the finite sum $\sum_ip_iE_i$. (2) $dS=-\sum_i(\ln p_i+1)\,dp_i$. Since $\sum_idp_i=0$ and $\ln p_i=-\beta E_i-\ln Z$, this is $\beta\sum_iE_i\,dp_i$. ∎ *(Formal: `energy_differential_split`, `heat_term_is_T_dS`, `gibbs_entropy_rate`, `gibbs_energy_rate`, `rates_sum_zero`.)*

**Signs.** $\delta W_{\rm on}$ is positive when the agent raises the levels of occupied states; the work done *by* the system is its negative. $\delta Q$ is positive when weight moves to higher levels. Statement 1 holds for every path. Equilibrium enters in statement 2, which identifies the heat of a change through equilibrium states (reversible heat) with $T\,dS$. Off the Gibbs family the equality is not asserted (a temperature needs a reservoir there); chapter 10 gives the inequality.

**II.09.T02 (Theorem, the free energy and its derivatives; formal).** With $F=U-TS$:

$$F=-T\ln Z,\qquad dF=-S\,dT+\delta W_{\rm on},\qquad S=-\frac{\partial F}{\partial T},\qquad\frac{\partial F}{\partial y}=\Big\langle\frac{\partial E}{\partial y}\Big\rangle .$$

The generalized force conjugate to $y$ is $f=-\partial F/\partial y$.

*Proof.* $S=\beta U+\ln Z$ from $\ln p_i=-\beta E_i-\ln Z$, so $U-TS=-T\ln Z$. Then $dF=dU-T\,dS-S\,dT$ with II.09.T01. At fixed $T$, $\delta W_{\rm on}=\sum_ip_i\,\partial_yE_i\,dy$. ∎ *(Formal: `gibbs_free_energy`, `gibbs_entropy_eq`, `free_energy_temperature_derivative`, `log_partition_rate`; the total differential along a path on which temperature and levels change together, `free_energy_total_differential`.)*

**II.09.T03 (Theorem, the heat capacity and the response of the entropy; formal).** At fixed $y$:

$$\frac{\partial U}{\partial T}=\frac{\mathrm{Var}(E)}{T^2}\ \ge0,\qquad\frac{\partial S}{\partial\beta}=-\beta\,\mathrm{Var}(E),\qquad T\frac{\partial S}{\partial T}=\frac{\partial U}{\partial T}.$$

The entropic part of the force, $f_S=T\,\partial_yS$, satisfies $\partial_\beta(\beta f_S)=-\beta\,\partial_y\mathrm{Var}(E)$.

*Proof.* $\partial_\beta U=-\mathrm{Var}(E)$ is II.08.T01 and $\partial_T=-\beta^2\partial_\beta$. $S=\ln Z+\beta U$ gives $\partial_\beta S=-U+U+\beta\,\partial_\beta U$. For the last, $\beta f_S=\partial_y\ln Z+\beta\,\partial_yU$; differentiate in $\beta$, with $\partial_\beta\partial_y\ln Z=-\partial_yU$. ∎ *(Formal: `gibbs_energy_rate`, `gibbs_entropy_rate`, `gibbs_entropy_response`, `gibbs_entropic_force`, `finite_levels_assembled`, `variance_pos`, `temperature_derivative`; the second derivative of $\ln Z$, `log_partition_second_derivative`; the three displayed relations for finitely many levels, `heat_capacity_is_variance`, `gibbs_entropy_parameter_derivative`, `entropy_temperature_derivative`. The relation for $f_S$, for finitely many levels differentiable in $y$, with the interchange of $\partial_\beta$ and $\partial_y$, `entropic_force_of_levels`; for commuting derivations, `gibbs_entropic_force`.)*

The heat capacity is a variance and is not negative; the entropy of a Gibbs state increases with the temperature, strictly when the levels are not all equal.

**II.09.T04 (Theorem, temperature as a function of the energy; formal).** *(Proof: by II.08.T01: the mean energy decreases strictly in $\beta$.)* At fixed levels, not all equal, $U$ is a strictly decreasing function of $\beta$. The mean energy therefore fixes $\beta$, and with it the Gibbs state. *(Formal: `mean_energy_strictAnti`, `beta_of_mean_energy`.)*

For a Gibbs family with levels not all equal, the temperature is thus not an additional variable: it is a reading of the state, determined by the energy and the parameters.

**II.09.X01 (Example: off the Gibbs family the thermal readings do not close; formal).** On four levels $0,1,2,3$ the weights $(3,1,2,4)/10$ and $(1,3,4,2)/10$ are different and have the same mean energy and the same entropy. Under the driven step that exchanges the weights of the first two levels, no map of pairs gives the pair (mean energy, entropy) after the step from the pair before it, over all positive weights. On the Gibbs family of given levels, not all equal, the mean energy alone is one-to-one, and every map of the parameter $\beta$ to itself induces a map of the mean energy to itself. *(Formal: `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `gibbs_reading_induces_evolution`, `beta_of_mean_energy`.)*

This is the criterion of I.16.T01 applied to the passage from a state to its macroscopic variables: thermodynamic variables, which are not constant, close under every step only on a family for which they are complete; under a particular step, such as the identity, they can also close outside such a family.

### The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $dU=\delta W_{\rm on}+\delta Q$ | any differentiable weights and levels; finitely many levels |
| $\delta Q=T\,dS$ | along a Gibbs family |
| $F=-T\ln Z$; $S=-\partial_TF$; $f=-\partial_yF$ | a Gibbs family; $T>0$ |
| $\partial_TU=\mathrm{Var}(E)/T^2$ | fixed levels |

**Units.** With Boltzmann's constant restored, $S$ is multiplied by $k_B$ and $\beta=1/k_BT$.

**What is not a law here.** The relation $dU=\delta W_{\rm on}+T\,dS$ is an identity of a family of states. It does not say that a process passes through such states, nor how fast.

### Conditions and open points of chapter 9

**Conditional.** The decomposition of $dU$ into work and heat (II.09.T01 (1)) holds for any differentiable weights and levels. The other results are conditional on Q1: a finite system in Gibbs states.

**Representability alone.** This is the status of the names "work" and "heat" for the two terms (II.09.D01).

**Not shown.** Infinitely many levels, and phases, are not treated.

## A.10 Entropy production in thermal processes

**Scope.** An explanation of macroscopic irreversibility requires testable conditions, such as the discarding of correlations and the repeated application of a doubly stochastic mixing step. Concavity then ensures that the Shannon entropy does not decrease. On the premise P1 and the discarding of correlations the chapter builds finite models: reservoirs in Gibbs weights, steps that conserve the energy, and the statements on contact, work and low temperature. The models are not derived from the two principles. The claim is that, under these stated conditions, each law holds in the stated form. Nothing is claimed outside these conditions.

**Results used.** The chapter uses relaxation and entropy production under detailed balance (II.08.C02); the contact between two reservoirs (II.08.C03); and the equilibrium identity (II.09.T01). II.10.C02 and II.10.C06 restate parts of I.13.C01, and II.10.C05 uses I.13.T05.

**Premises of this chapter.**

- *(P1) A step.* Weights $w_{ab}\ge0$ on pairs of levels with all row sums and all column sums equal to one; the weights after the step are $q_b=\sum_ap_aw_{ab}$. A mixture of permutations of the levels is such a step. In II.10.C02 the kernel is written with the level after the step first, as the rates of chapter 8; since both sums are required, nothing depends on the order.
- *(P2) A reservoir.* A finite system in Gibbs weights at one number $\beta>0$, uncorrelated with the system before a step.
- *(P3) A joint step* of system and reservoir: a step in the sense of P1 on the pairs of levels that is symmetric and conserves the sum of the two energies.
- *(P4) Continuous exchange.* Jumps with positive rates in detailed balance at the reservoir's $\beta$, as in II.08.C02.

**Notation.** $F=-T\ln Z$. The words heat and work are used in two settings, which are kept apart. *Along a path* (II.09.D01, II.10.T01): heat is $\sum_iE_idp_i$ and work $\sum_ip_idE_i$. *In a step* (II.10.C03 to II.10.C05, II.10.C07): $Q$ is the energy the system receives from the reservoir, $Q=-\Delta E_R$, and $W=\Delta U_S-Q$ is the rest of the change of its energy, supplied by an outside agent; with no reservoir, $Q=0$ and $W$ is the whole change of energy. The two settings agree when the weights change only by exchange at fixed levels and the levels change only at fixed weights. A step that mixes the weights without a reservoir counts as work in the second setting and has no counterpart in the first.

**Known results.** The four statements correspond to the laws of thermodynamics, for which see Callen (1985); the first and the second law in the form of energy and entropy are in Clausius (1865); the limiting entropy (II.10.T03) corresponds to the heat theorem of Nernst (1906), and unattainability (II.10.C08 to II.10.C10) to Nernst (1912). That a step with row and column sums one does not lower the entropy (II.10.T02) is the classical result on doubly stochastic matrices (Hardy, Littlewood and Pólya (1934)); that no work is obtained from a Gibbs state by a cyclic change (II.10.C04) is the property known as passivity (Pusz and Woronowicz (1978); Lenard (1978)); the inequalities for a system and an initially uncorrelated reservoir in its Gibbs state (II.10.C05, II.10.C07) and bounds on reaching the lowest level with finite resources (II.10.C08, II.10.C09) are known in the literature on the thermodynamics of finite systems (Esposito, Lindenberg and Van den Broeck (2010); Reeb and Wolf (2014)). They are derived here in the finite models of this paper, each with the condition under which it holds, and are not claimed as new.

### Thermal contact (the zeroth law)

**II.10.C01 (Conditional theorem, a system between two reservoirs; under P4; formal).** A system with levels not all equal, in contact with two reservoirs at $\beta_1$, $\beta_2$, has in a stationary state

$$\dot Q_1+\dot Q_2=0,\qquad(\beta_2-\beta_1)\,\dot Q_1\ge0,\qquad\dot Q_1=0\ \text{exactly when}\ \beta_1=\beta_2 .$$

*Proof.* In a stationary state the energy and the entropy of the system are constant, so $\dot Q_1+\dot Q_2=0$ and, by II.10.C06 below, $0=\dot S\ge\beta_1\dot Q_1+\beta_2\dot Q_2=(\beta_1-\beta_2)\dot Q_1$. Equality forces the weights to be Gibbs weights at both $\beta_1$ and $\beta_2$, hence $\beta_1=\beta_2$ when the levels are not all equal. Conversely, at $\beta_1=\beta_2$ the stationary state is the Gibbs state, unique by II.08.C02 (3) for the summed rates, and in this state the current to each reservoir vanishes term by term. ∎ *(Formal: `stationary_no_heat_iff`, `stationary_heat_direction`, `two_level_contact`, `stationary_total`; the three conclusions for every stationary state, with the balance in its logarithmic form (II.08.C02), `two_reservoirs_stationary_state`, its weights being positive, `stationary_weights_positive`; the existence of a stationary state for positive rates, here the sums of the rates of the two reservoirs, `stationary_state_exists`.)*

Heat flows from the hotter reservoir to the colder, and the flow vanishes exactly at equal parameters. The implication from equal parameters to no flow is close to what is assumed, since each reservoir leaves its own Gibbs state stationary; the converse, from no flow to equal parameters, is the content.

**II.10.C02 (Conditional theorem, detailed balance from a joint step; two finite systems; under P2, P3; formal).** *Conditions.* Statement (3) concerns the equality of the parameters; a test by absence of flow is equivalent to it only for pairs of systems that can exchange energy.

1. The kernel of the system induced by a joint step, $M_{ij}=\sum_{r,s}T_{(i,s),(j,r)}\,e^{-\beta\varepsilon_r}/Z_R$, satisfies $M_{ij}e^{-\beta E_j}=M_{ji}e^{-\beta E_i}$. Here $T$ is the symmetric matrix of the joint step on pairs of a level of the system and a level of the reservoir, the pair after the step written first, $\varepsilon_r$ are the levels of the reservoir and $Z_R=\sum_re^{-\beta\varepsilon_r}$.
2. For two finite systems joined by such a step without a reservoir, a product of Gibbs weights at $\beta_A$, $\beta_B$ is unchanged if $\beta_A=\beta_B$; if the step moves energy between them at all, the product is unchanged only in this case, and otherwise energy passes to the colder system.
3. Equality of the parameter is an equivalence relation, so this rule of contact is transitive.

*Proof of (1).* The step is symmetric and vanishes unless $E_i+\varepsilon_s=E_j+\varepsilon_r$; on its support $e^{-\beta\varepsilon_r}e^{-\beta E_j}=e^{-\beta\varepsilon_s}e^{-\beta E_i}$. Sum over $r$, $s$. ∎ *(Formal: `reduced_kernel_detailed_balance`, for (1); `contact_of_two_systems`, for (2); `equal_parameter_equivalence`, for (3). Statement 2 is proved in Appendix M.8 and also tested by exact computation.)*

Detailed balance, the premise S4 of chapter 8, is thus derived here for the kernel of one step (the positive rates of S4 in continuous time are not derived). It is a consequence of the symmetry of the joint step, of the conservation of energy by the step, and of the reservoir being in Gibbs weights and uncorrelated with the system.

**What the zeroth law rests on, in the model.** The law rests on a reservoir characterized by one number, on levels that are not all equal, and on a step that does move energy between the two systems compared. On a collection of systems any two of which admit such a step, "no net exchange" is the equality of the parameter and hence an equivalence relation with one parameter, which is the temperature.

### The general exchange of energy (the first law)

**II.10.T01 (Theorem, heat and work along a process; an identity; formal).** With levels that change in time and weights that change by exchange, $\dot U=\dot Q+\dot W$ with $\dot Q=\sum_i\dot p_iE_i$ and $\dot W=\sum_ip_i\dot E_i$; with several reservoirs $\dot Q=\sum_r\dot Q_r$. This holds for any weights and levels, with or without detailed balance. *(II.09.T01 (1). Formal: `energy_differential_split`, `heat_rate_several_reservoirs`.)*

As a law of processes this is the product rule under the definitions. A model adds the assignment: exchange with a reservoir changes the weights, and driving changes the levels.

**II.10.C03 (Conditional theorem, the balance with the reservoir; under P2, P3; formal).** In a joint step at fixed levels the change of the mean energy of the system is exactly the energy lost by the reservoir: $\Delta U_S=-\Delta E_R=Q$, and $W=0$. *(The step conserves the sum of the energies.)* *(Formal, for finitely many joint levels: `joint_step_keeps_mean_energy`, `joint_mean_energy_split`, `joint_step_balance`.)*

Here the first law has content beyond an identity: it is the conservation of energy by the joint step, which is assumed in P3. In the model of P4 the energy of the reservoir is not represented, and no balance for the whole is proved there.

**II.10.C04 (Conditional theorem, the least work; under P1; formal).** Let the weights before a step be the Gibbs weights at $\beta>0$ for levels $E$, and let the levels after be $E'$. For every step,

$$W=\sum_bq_bE'_b-\sum_ap_aE_a\ \ge\ F'-F .$$

With the levels unchanged, $W\ge0$: a cyclic change extracts no work from a system in equilibrium at one temperature.

*Proof.* By Gibbs' inequality for $q$ relative to the Gibbs weights $p'$ of $E'$: $\sum_bq_bE'_b\ge F'+T\,S(q)$. A step with row and column sums one does not lower the entropy (II.10.T02 below), so $S(q)\ge S(p)$, and $\sum_ap_aE_a=F+T\,S(p)$. ∎ *(Formal: `work_lower_bound`, `no_work_at_one_temperature`.)*

For weights that are not Gibbs weights at $\beta$ the inequality can fail: work can be extracted from inverted weights with the levels unchanged (by hand).

**II.10.C05 (Conditional theorem, work with a reservoir; under P1, P2; formal).** For a system in any weights and a reservoir in Gibbs weights at $\beta$, uncorrelated, and any step in the sense of P1 on the pairs of levels, with the levels of the system changed from $E$ to $E'$:

$$\Delta S_S\ge\beta\,Q,\qquad W\ge\Delta\big(U_S-T\,S_S\big).$$

If the states of the reservoir also carry a number of quanta, with weights $e^{-\beta(\varepsilon-\mu n)}$, and the step conserves the total number, $W\ge\Delta(U_S-TS_S-\mu N_S)$. *Proof.* The joint step does not lower the joint entropy (II.10.T02), which at the uncorrelated beginning is $S_S+S_R$ and at the end is at most the sum of the entropies of the two parts; so $\Delta S_S+\Delta S_R\ge0$. By Gibbs' inequality for the reservoir, $\Delta S_R\le\beta\,\Delta E_R=-\beta Q$. Then $W=\Delta U_S-Q\ge\Delta U_S-T\Delta S_S$. With quanta, Gibbs' inequality reads $\Delta S_R\le\beta(\Delta E_R-\mu\,\Delta N_R)=\beta(-Q+\mu\,\Delta N_S)$, and the same step gives the second bound. ∎ *(Formal, the two inequalities in the finite model: `joint_step_entropy_heat_of_matrix`, from `entropy_subadditive`, `reservoir_gibbs_inequality`, `entropy_of_product`; `work_bound_of_heat_bound`; the case with exchange of quanta, `work_bound_with_quanta`.)*

### Non-negative production of entropy (the second law)

**II.10.T02 (Theorem, a step does not lower the entropy; formal).** Under P1, $S(q)\ge S(p)$.

*Proof.* $q_b=\sum_aw_{ab}p_a$ is, for each $b$, a mean of the $p_a$ with weights summing to one (the column sums). The function $-x\ln x$ is concave, so $-q_b\ln q_b\ge\sum_aw_{ab}(-p_a\ln p_a)$; sum over $b$ and use the row sums. ∎ *(Formal: `doubly_stochastic_entropy`.)*

**II.10.C06 (Conditional theorem, entropy production with exchange of heat; under P4; formal).** *(Proof: as for II.08.C02 (2), summed over the reservoirs.)* With several reservoirs, each with positive rates in detailed balance at its own $\beta_r$, for positive weights on finitely many levels,

$$\dot S-\sum_r\beta_r\,\dot Q_r\ \ge0,$$

with equality, for one reservoir, exactly at the Gibbs weights. With levels that move in time the inequality holds with detailed balance at the levels of each moment. *(II.08.C02. Formal: `entropy_production_nonneg`, `two_reservoir_entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`; the equality for one reservoir exactly at the Gibbs weights, `zero_production_iff_gibbs`; the logarithmic form of the balance, in which these declarations take it, `detailed_balance_log_form`; any finite number of reservoirs, `entropy_production_nonneg_reservoirs`; levels that move in time, `entropy_production_nonneg_moving_levels`.)*

**II.10.C07 (Conditional theorem, one joint step; under P2, P3; formal).** In one joint step $\Delta S_S-\beta Q\ge0$, and the entropy of the reservoir changes by at most $-\beta Q$.

*Proof.* As for II.10.C05, at fixed levels. ∎ *(Formal, for a step with row and column sums one on the joint levels: `joint_step_entropy_heat_of_matrix`.)*

**What the second law rests on, in the models.** Three assumptions are made, the third for continuous exchange only.

1. *The step has row and column sums one*: it leaves equal weights unchanged. A permutation of the levels is such a step and preserves the entropy; a proper mixture of permutations does not lower it (II.10.T02) and can raise it, as from $(1,0)$ to $(\tfrac12,\tfrac12)$. A step that is not a permutation is therefore already a first place where irreversibility enters: it represents an evolution whose details are not followed.
2. *Correlations are discarded*: the reservoir is uncorrelated with the system before each step. The inequality with a reservoir is for the entropy of the system together with $-\beta Q$, after the correlations created by the step are no longer followed. This is the second place where irreversibility enters. For steps that are permutations of the joint levels the excess is $\Delta S_S-\beta Q=I+D$ (not formalized; from the proof of II.10.C05 with the joint entropy constant): the correlation created by the step plus the departure of the reservoir from its Gibbs weights (item 3).
3. *The entropy of a reservoir changes by $-\beta_r\dot Q_r$*: an identification. For a finite reservoir with fixed levels and weights $r$, and $\pi$ its Gibbs weights at $\beta_r$, $\dot S_R=-\beta_r\dot Q_r-\frac{d}{dt}\sum_ir_i\ln(r_i/\pi_i)$, so it is exact when the last term vanishes, in particular for a reservoir that stays in its Gibbs weights. (Formal, for the rate of the relative entropy of positive weights: `relative_entropy_rate`; that $\dot Q_r=-\sum_i\dot r_iE_i$ for the levels $E_i$ of the reservoir is the convention of sign.)

With joint steps that are permutations and with the correlations retained, the joint entropy is constant and the step can be undone; the inequality for the system with $-\beta Q$ still holds, as the sum $I+D$ above. The second law is here a theorem about a description that omits either the details of a mixing step or the correlations with a reservoir, and its direction is the direction in which they are omitted. Whether that omission is always legitimate is not decided by the model.

**II.10.X01 (Example: where irreversibility enters; formal in part).** For the closed flow of chapter 5, $-\int f\ln f$ is constant (II.08.T02). For the same system read through a partition of its states into cells, the entropy of the weights of the cells does not decrease under a step that is a mixture of permutations of the cells, and it can increase. (For a flow to induce such a step on the cells it suffices that the cells are finitely many and of equal volume, that the flow carries their union onto itself, and that the density is uniform inside each cell before each step; this is assumed in the example and itself discards detail.) The increase of entropy belongs to the coarser reading. *(II.10.T02 with II.08.T02. Formal: `doubly_stochastic_entropy`, `entropy_permutation_invariant`, `shannon_point_mass`, `uniform_entropy`; a mixture of permutations is a step and does not lower the entropy, `mixture_of_permutations_is_step`; an instance of increase, from a point weight to equal weights, `uniform_step_point_to_equal`; the fractions of the cells carried into one another by a map that keeps the volume have row and column sums one, `flow_induces_step`. For a density uniform inside each cell these fractions give the weights after the map, `weights_after_flow`; every step with row and column sums one is a mixture of permutations, `step_is_mixture_of_permutations`, and the step to equal weights is the mean of the cyclic permutations, `uniform_step_is_mean_of_cyclic`; a map that keeps the volume keeps $-\int f\ln f$, `integral_of_density_constant`. By hand: that the closed flow keeps the volume, the cited theorem of Liouville.)*

### The limiting entropy and unattainability (the third law)

**II.10.T03 (Theorem, the limiting entropy; formal).** *(Proof: Appendix M.8.)* As $\beta\to\infty$ the Gibbs weight of every level above the lowest tends to zero, and the entropy of the Gibbs state tends to $\ln g_0$, with $g_0$ the multiplicity of the lowest level. *(Formal: `excited_weight_le`, `excited_weight_vanishes`; the limit of the entropy, `gibbs_entropy_tendsto_log_multiplicity`; the limit of each weight above the lowest level, `excited_weight_tendsto_zero`.)*

The limit is zero exactly when the lowest level is simple. This limit is a property of the Gibbs family of a finite system; no process is involved.

**II.10.C08 (Conditional theorem, the lowest level is not reached exactly; under P1, P2 with finite reservoirs; formal).** If every joint weight of system and reservoir is at least $m>0$ before a step, every joint weight is at least $m$ after it. Hence for a system with a level above the lowest, whose weights are all positive, and finite reservoirs in Gibbs weights at positive temperatures, no step, and no finite sequence of steps each with a fresh reservoir, brings the system exactly into its lowest level.

*Proof.* $q_b=\sum_aw_{ab}p_a\ge m\sum_aw_{ab}=m$, by the column sums. After a step every weight of the system is at least $m$ times the number of levels of the reservoir, so the joint weights with the next reservoir are again bounded from below. ∎ *(Formal: `weights_stay_bounded_below`, `lowest_level_not_reached`, `upper_levels_keep_weight`; the sequence of steps: every weight of the system stays positive, for reservoirs with positive weights whose sets of levels may differ from step to step, `system_weights_stay_positive_any_reservoirs`, and for one set of levels `system_weights_stay_positive`; for reservoirs in Gibbs weights and a lowest level that is simple, the weights are never those of that level alone, `lowest_level_not_reached_by_steps`.)*

**II.10.C09 (Conditional theorem, the cost of approaching the lowest level; under P1, P2; formal).** *(Proof: Appendix M.8.)* *Conditions.* The least weight of the system, the number of upper levels and $\epsilon$ are positive. With one reservoir at $\beta$, the weight above the lowest level after any step is at least $p^S_{\min}\,e^{-\beta(E^R_{\max}-E^R_{\min})}$ times the number of upper levels, $p^S_{\min}$ being the least weight of the system before the step. To bring the weight above the lowest level below $\epsilon$, the spread of the levels of the reservoir must be at least $T\ln(1/\epsilon)-T\ln\big(1/(n_{\rm up}\,p^S_{\min})\big)$, with $n_{\rm up}$ the number of upper levels. *(Formal: `reservoir_spread_bound`, `upper_levels_keep_weight`; the bound on the weight above the lowest level, `weight_above_lowest_after_step`; the spread that is needed, `reservoir_spread_needed`.)*

**II.10.C10 (Conditional theorem, unattainability and the limiting entropy; for families with one number of levels; formal).** *(Proof: Appendix M.8.)* Consider a family of sets of $n$ levels, none with all levels equal, and changes at constant entropy between its equilibrium states. If the multiplicity $g$ of the lowest level is the same for all members, a change at constant entropy from a positive temperature ends at a positive temperature. If $g$ is larger at the end, there is a positive starting temperature from which the change ends at the limit in which the temperature tends to zero. Hence, when changes between any two members are admitted in either direction, unattainability in this form is equivalent to the limiting entropy being the same along the family. Between two given members, the limit is reached from no positive starting temperature exactly when $g$ does not increase (if $g$ increases to $g'$, it is reached from the one starting temperature at which the entropy is $\ln g'$; from a higher entropy the change ends at a positive temperature, and from a lower one no equilibrium end state exists). *(Formal, the entropy strictly above $\ln g$: `gibbs_entropy_gt_log_ground`; its limit $\ln g$: `gibbs_entropy_tendsto_log_multiplicity`; the limit $\ln n$, the continuity and the strict monotonicity in the temperature: `gibbsEntropy_in_temperature`; the values at positive temperatures, which are exactly those between $\ln g$ and $\ln n$, each at one temperature: `gibbsEntropy_values`; the sentences of the statement: `constant_entropy_change_same_multiplicity`, `constant_entropy_change_reaches_limit`, `unattainability_iff_common_limiting_entropy`, `limit_reached_iff_multiplicity_increases`.)*

**What is and is not shown about the third law.** The claim of II.10.C08 and II.10.C09 is about the *weight above the lowest level*, not about a temperature of the system; it holds for finite reservoirs. A second statement is weaker than it appears and is recorded for that reason: with bounded rates an occupied level stays occupied at every finite time, $p_i(t)\ge p_i(0)e^{-\lambda_it}$ ($\lambda_i$ is a bound on the total rate out of the level $i$; the estimate is elementary, from $\dot p_i\ge-\lambda_ip_i$; formal: `positivity_kept'`). Temperature plays no part in this estimate. The estimate bounds the weight above the lowest level from below at every finite time, but not uniformly in time, and it is not a statement about the unattainability of a temperature.

### The equations of chapter 10, with their domains and conditions

| Law | Form proved | Conditions |
|---|---|---|
| zeroth | no heat exactly at equal $\beta$; heat to the colder; transitive | reservoirs in Gibbs weights at one number; levels not all equal; a step that moves energy between the systems compared |
| first | $\dot U=\dot Q+\dot W$ (identity); $Q=-\Delta E_R$; $W\ge F'-F$ | definitions; a joint step keeping the energy; a start in Gibbs weights; for the last, a step with row and column sums one |
| second | $\dot S-\sum_r\beta_r\dot Q_r\ge0$; $\Delta S_S\ge\beta Q$ | detailed balance, or a joint step with an uncorrelated reservoir |
| third | $S\to\ln g_0$; the lowest level not reached; the cost | a finite system with a level above the lowest and all weights positive before; finitely many steps, each with a fresh finite reservoir at a positive temperature |

**Restriction to equilibrium, stated explicitly.** Statement II.10.C04 starts from equilibrium. II.10.C10 is about the function $S(T,y)$ of equilibrium states. II.10.T03 concerns the Gibbs state, II.10.C02 (2) products of Gibbs states, II.10.C01 a stationary state, and II.10.C08 and II.10.C09 weights with positive support. The remaining statements hold for arbitrary weights of the system (positive weights in II.10.C06), with the reservoirs in equilibrium.

### Conditions and open points of chapter 10

**Conditional.** Each law holds in its model: thermal contact (II.10.C01, II.10.C02); the balance with a reservoir and the least work (II.10.C03 to II.10.C05); entropy production (II.10.C06, II.10.C07); the lowest level, its cost, and the equivalence with the limiting entropy (II.10.C08 to II.10.C10).

**Representability alone.** This is the status of the identification of $-\beta_r\dot Q_r$ with the rate of change of the entropy of a reservoir.

**Not shown.**
- A derivation of the models from the two principles. The models are added assumptions and are marked as such.
- Why correlations may be discarded: the place where irreversibility enters is named, not derived.
- Repeated contact with one reservoir; reservoirs of infinitely many levels; the time a step takes; a sharp bound in II.10.C09.
- Unattainability of a temperature, as distinct from the weight above the lowest level, beyond changes at constant entropy between equilibrium states (II.10.C10).

## A.11 Exchange terms and characteristic constants

### Constants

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

### Signs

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

### Sources and exchange terms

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

### Readings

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

### Domains of validity, side by side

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

### The equations of chapter 11, with their domains and conditions

The equation that opens the chapter, $\int\mathbf C\cdot\mathbf E\,dV=q\,\dot{\mathbf r}\cdot\mathbf E=\dot K$, joins the first row of II.11.T01 with II.07.T04 (2); it holds for $\mathbf M=0$ and a charge of fixed extended shape, with the field averaged over the shape. Appendix A.11 (Domains of validity, side by side) gives the table of domains.

### Conditions and open points of chapter 11

**Representability alone.** The tables of constants, signs and readings (II.11.D01 to II.11.D03) are the shared vocabulary that Paper IV takes from this paper.

**Not shown.**
- The equality of the two characteristic constants (II.11.P01).
- One geometry for matter and for light.
- A joint treatment of the geometric and the statistical account of gravitation: Paper IV, chapter 5.

**Conventions that differ between chapters.** Several letters have more than one meaning; two signatures are used in one chapter; there are two conventions for the sign of the stress, two settings for heat and work (chapter 10, notation) and two laws of free motion. Each is kept as it stands in its chapter and is listed above.
