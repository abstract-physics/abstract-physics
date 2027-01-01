# Self-contained foundations

**Order.** The concrete realizations of time and space come first (chapters 2, 3); mechanics (4, 5), fields (6, 7), statistics (8) and thermodynamics (9, 10) follow. Statistical readings of gravitation are not treated in this paper; they are reserved for Paper IV, chapter 5.

## The two principles

The theory starts from two principles.

- **A0.** Two distinct actions $A\ne B$ on one object have equivalent outcomes: $AG\doteq BG$. (I.02.F01.)
- **A1.** An action on an object together with an action on its self-composition equals a source given independently: $\mathcal L(X)+\mathcal R(X^2)=K$. (I.02.F02.)

In this paper A0 appears as the statement that an equation of motion, or a law of exchange, is the set of objects on which two actions agree (II.05.P02, II.03.P01). Each such appearance is marked as a *representation*: writing a law in the form A0 does not derive the law. A1 appears through the following lemma.

**The bridge (I.02.T02).** Let $D$ be an additive map of an algebra with $D(ab)=D(a)\,b+a\,D(b)$. If $DG=BG$ then $D^2G=(DB+B^2)\,G$.

*Proof.* $D(BG)=D(B)\,G+B\,D(G)=D(B)\,G+B\,BG$. ∎

No inverse of $G$ is used. In this paper the lemma is the step from a first-order to a second-order relation: for a turning frame (II.05.T06), and for the partition function, where $X=Z'/Z$ and $K=Z''/Z$ (II.08.T01). In the second case the source is defined from the generating function; the relation then organizes the quantities and makes no prediction.

**Where the two principles enter, chapter by chapter.** *Chapter 2:* the action of a change of scale on two directions of opposite weight, which keeps their pairing (I.10.T04; II.02.T06). *Chapter 3:* the reduction to a configuration of scale (I.11.T02; II.03.T06), and A0 as a representation of free fall (II.03.P01). *Chapter 4:* a closed response and its action functional (I.04.T06; II.04.T02). *Chapter 5:* A0, the equation of motion as the agreement of two actions (II.05.P02), and the bridge (II.05.T06). *Chapter 6:* again a functional and its stationarity, and the identities of a field strength (I.07.T03; II.06.T02). *Chapter 7:* the functional of chapter 6, realized for particles. *Chapter 8:* states (I.13.D01) and, through the bridge, A1 in the partition function (I.02.T02, I.13.T03; II.08.T01). *Chapter 9:* the Gibbs family (I.13.T05, I.13.T06) and the criterion for an evolution to close on a reading (I.16.T01). *Chapter 10:* exchange with reservoirs (I.13.C01). A0 and A1 stand in the equations themselves in chapters 3, 5 and 8; the other chapters use the results of Paper I named here. In each chapter the constitutive choices of II.01.H01 are added.

## Variation

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

**Admissible variation (I.20.D02).** In Paper I an admissible variation is a change of the object, of the actions or of the correspondence under which both outcomes and their comparison stay defined. In this paper only the history is varied, and the class is restricted further, by a choice of this paper: fixed end points (premise L2 of chapter 4) or vanishing boundary terms (chapter 6).

**A closed response has an action functional (I.04.T06).** A continuously differentiable response $\alpha$, a rule that assigns to a history $c$ a linear function $\alpha_c$ of variations, is the differential of a functional $S$ on an open region star-shaped about $c_0$ when $D\alpha_c[u](v)=D\alpha_c[v](u)$; then $S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau$.

*Proof.* The derivative of $S$ in the direction $v$ is $\int_0^1\big(\alpha(v)+\tau\,D\alpha[v](c-c_0)\big)d\tau$; by the symmetry the integrand is $\frac{d}{d\tau}\big[\tau\,\alpha_{c_0+\tau(c-c_0)}(v)\big]$. ∎

The equation does not fix the functional (I.05.X04); a closed response fixes it up to a constant on a star-shaped region. Chapters 4 and 6 each choose one functional.

## Readings and reduction

**A reading** is a map from states to values. A relation $C(G,J)=0$ between an object and a response is a *constitutive relation* (I.08.D01); the readings of rest energy and of inertia at rest of a branch $\omega(\mathbf k)$ are $a\,\omega(0)$ and $a$ divided by the second derivative of $\omega$ at $\mathbf k=0$ (I.08.D03), and in the branch $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ they are in the ratio $c_*^2$ when the additive constant of the rest energy is set to zero (I.08.C01).

**When an evolution closes on a reading (I.16.T01).** Let $U$ be a map of states and $r$ a reading onto its values. A map $V$ of values with $r\circ U=V\circ r$ exists exactly when $r(x)=r(y)$ implies $r(Ux)=r(Uy)$.

*Proof.* If $V$ exists, equal readings give equal $V(r(x))$. Conversely define $V(r(x))=r(Ux)$; the condition says this does not depend on the choice of $x$. ∎

This result is used in chapter 9: macroscopic variables that are not constant have an evolution of their own under every map of a family of states into itself only when they distinguish its states; for given steps the criterion decides.

## Time, space and the effective geometry

- There is one direction of history, when the increments form a non-zero real normed space of finite dimension and the forward increments a closed pointed set that with its negative is the whole space (I.09.C01), and there are three directions of space, under a non-zero alternating bilinear product of directions that is equivariant under rotations (I.09.C02). Both are conditional selections. This paper works in one time and three space dimensions and says where a statement holds in any dimension.
- An increment $(dt,d\mathbf x)$ and the pair $(\omega,\mathbf k)$ are paired by the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$; the dual vector $(\omega,-\mathbf k)$ transforms by the inverse transpose of the map of increments, so that the phase is preserved (I.12.T02; for the dual vector on a configuration see I.10.T01). Frequency and wave number are the basic spectral readings; a rate of place is a ratio derived from them.
- The effective geometry is a metric with its torsion-free connection, a selected realization (I.12.D01). The null source law and the conservation of the source are inputs (I.12.I01, I.12.I02).

## Fields

A field is a family of values indexed by places and times. For commuting derivatives $D_i$ and a potential $P$, the field strength $F_{ij}=D_iP_j-D_jP_i$ satisfies the cyclic identity, and the source defined as its divergence is conserved (I.07.T03).

*Proof.* Each term $D_iD_jP_k$ occurs twice with opposite signs in the cyclic sum. $D_iD_jF_{ij}=0$ because $F$ is antisymmetric and the $D_i$ commute. ∎

## Statistical inputs

- A *state* assigns to each observable a mean, linearly, with non-negative means of squares and mean one of the unit; for finitely many levels it is a list of weights (I.13.D01). $\Gamma(X,Y)$ is the mean of the product of the centred observables.
- The covariance of sums is the sum of the covariances, with no assumption of independence, and the mean of $N$ observables concentrates exactly when the sum of all their covariances is $o(N^2)$ (I.13.T01, I.13.T02). The proofs are given in II.08.T03.
- Sums over infinitely many levels need convergence, and an entropy depends on the reference measure (I.13.T04, I.13.X01).
- The reading of a weight as a probability is an input of Paper I (I.15.I01) and is used in chapters 8 to 10.
- *Statistical generation* (I.13.T03): for a generating function $M(t)=\langle e^{tX}\rangle$ of a self-adjoint $X$, the logarithmic derivative $m=M'/M$ is the mean in the tilted state, for real $t$ and on the commutative algebra generated by $X$, and $m'=M''/M-m^2$ is its variance; this is the bridge with $D=d/dt$. The result is used in II.08.T01 with $M=Z$.
- The selection of equilibrium by the largest entropy at fixed mean is an input (S3 of chapter 8).

## The results of Paper I used, by chapter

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

## The equations of chapter 0, with their domains and conditions

The equations displayed above hold under the conditions stated with them; a result cited without its equation has the domain given in Paper I.

## Conditions and open points of chapter 0

**What a reader needs from Paper I.** Only the longer proofs are needed: those of the selection theorems for the dimensions (I.09) and of the theorem on periods of a closed response (I.04, I.05.T07), which this paper does not use beyond star-shaped regions.

**Geometric premises of this paper, in one list.** The premises are: one time and three space dimensions (conditional selections); the flat Euclidean space of chapters 4 to 8, apart from Appendix A.5 (Orbits in the static family); pairing of increments with dual vectors; a one-parameter group of transformations inverted by the reflection, or reciprocity and closure, with transverse lengths unchanged and, in three dimensions, one constant for all directions (chapter 2); the assignment of two readings to a scale block (II.02.C05); the measures $d\tau=N\,dt$ and $g_{ij}dx^idx^j+h\,ds^2$ of the scale-dependent form of the theory with its configurations $s=f$ (Paper I, *The deformation theory and its scale-dependent form*, C2 and C5; I.11.T02), and the data of the static geometry on them (chapter 3, G5); one clock rate for every process, in flat space (chapter 3, G1); a metric with its torsion-free connection, the null source law and conservation (chapter 3); a geometry with local horizons, for the horizon route (II.03.C03); a static family with a flux law, and geodesic motion of a test body in it (II.03.C04, II.05.C01). The list of the principal constitutive choices is II.01.H01.

**What is reserved.** Statistical and entropic readings of gravitation are treated in Paper IV, chapter 5. Quantum statistics is treated in Paper III and is not used here.
