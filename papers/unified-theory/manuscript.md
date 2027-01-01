# Abstract Physics IV: Shared Structures and Correspondences

*Paper IV of the series Abstract Physics.*

**Zhoumin Xie**

## Abstract

Abstract Physics is a physical theory that rests on two principles about actions on objects; this paper determines how its classical and quantum branches are related. A single geometry on time, space and scale gives the kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations: this is the one common origin shown between the branches of Abstract Physics. On each configuration of the scale one quadratic form on covectors occurs three times: its temporal and radial part is preserved by the dual of the reciprocal action of a change of scale, the form is, up to its sign, the principal symbol of the free scalar equation, and it is the square of the first-order symbol. Other relations between two descriptions are treated as maps: a reduced evolution exists exactly when equal images stay equal. The mean amplitude of a field mode with a prescribed source obeys the classical equation, while states with the same mean amplitude can differ in energy. In finite dimension the limit of the time average and the state of largest entropy with the same sector weights give the same mean, for every preparation, exactly for the observables whose compression to each sector is scalar. Two-way equivalences are proved, one of them from cited hypotheses, only inside single models or branches; between branches the other relations shown are one-way reductions under conditions, equalities of selected readings, and agreements to a stated tolerance; for some pairs only a common form, a difference, or no relation is shown. Relations between branches are compared with observations in an appendix. Every theorem and conditional theorem of the paper is verified in Lean 4, twenty of them in part. The theory was conceived by the author and developed with the assistance of an AI system.

## Principles of Abstract Physics

Abstract Physics is a physical theory whose primitive concept is the action: an operation $A$ that is applied to an object $G$ and gives an outcome $AG$. The word does not denote the action functional $S$. The theory rests on two principles, which are stated and explained in Paper I.

**Principle 1 (Abstract Equivalence Equation).** *Two distinct actions on one object have equivalent outcomes:*

$$AG\doteq BG,\qquad A\neq B .\tag{1}$$

Here $A$ and $B$ are actions, $G$ is an object, and $\doteq$ is the abstract equality action: the comparison of the two outcomes gives zero, where zero is itself an action and not a fixed number (Paper I, chapter 20).

**Principle 2 (Abstract Generative Equation).** *An action on an element together with an action on its self-composition equals a source:*

$$\mathcal L(X)+\mathcal R(X^2)=K .\tag{2}$$

Here $X$ is an element, $X^2$ its composition with itself, $\mathcal L$ and $\mathcal R$ are actions, and $K$ is a source, given independently of the solution. Equations (1) and (2) are called the first and the second principle.

## Introduction

This paper determines in what sense the parts of Abstract Physics are one theory.

Papers II and III derive the equations of the branches by means of the two principles above, each branch with its stated choices. The two principles are thus a common form of the branches; a common origin is a stronger relation, a derivation of two descriptions from one set of premises that is not the union of their premises. Chapter 1 gives the one that is shown: kinematics, static gravitation and the free quantum equations read from one geometry; it also reads mass from the frequency at rest. Every other relation is examined as a map from one description to another, and chapter 2 gives the condition under which the second has an evolution of its own. Chapters 3 to 8 compare quantum means with classical motion and fields, time averages with the state of largest entropy, two accounts of the gravitational force, the static fields of charge and of mass, descriptions at different scales, and discrete with continuous descriptions. Chapter 9 classifies the relations between the eight branches, and chapter 10 states what a comparison is and in what sense a reading vanishes. The equations used most often are collected in *The equations of both sides*.

The proofs, the conditions in full, the examples and the formal declarations are in Appendix A, section by section.

## Common geometry and condition for a reduced evolution

Papers II and III derive the classical and the quantum equations from the two principles, each branch with its choices and inputs. This paper determines how the branches are related. It has two main results.

**Common geometry.** Kinematics, static gravitation and the free quantum equations are read from one geometry on time, space and scale:

$$G_f=c_*^2N_f^2\,dt^2-q_f,\qquad\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I,\qquad Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta .$$

Here $f$ is a configuration of the scale, $N_f$ its clock rate, $q_f$ its spatial form, $G_f^{\alpha\beta}$ the components of the inverse of $G_f$, $c_*>0$ the constant of the conversion of time into length, $\gamma_f^\alpha$ the first-order symbols, with $\gamma_f^\alpha\gamma_f^\beta+\gamma_f^\beta\gamma_f^\alpha=2G_f^{\alpha\beta}I$, $I$ the identity and $p$ a covector.

**Condition for a reduced evolution.** A description obtained by a map has an evolution of its own exactly when states with equal images still have equal images after the evolution:

$$\exists\,V:\ F\,U=V\,F\quad\Longleftrightarrow\quad\big(\forall\,x,y:\ F(x)=F(y)\ \Rightarrow\ F(Ux)=F(Uy)\big) .$$

Here $F$ is a map of the states of one description onto those of another, $U$ the evolution of the first and $V$ a reduced evolution on the second.


## 1. A common geometry for motion, gravitation and quantum fields

*Paper IV, chapter 1.*

### 1.1 One quadratic form on each configuration of scale

$$G_f=c_*^2N_f^2\,dt^2-q_f,\qquad\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I,\qquad Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta . \qquad\text{(IV.01.T06)}$$

$f$ is a configuration of the scale, $N_f$ its clock rate, $q_f$ its spatial form, $p$ any covector, and $\gamma_f^\alpha$ the first-order symbols on the configuration. The model is the geometry on time, space and scale with its two configurations (II.03.T06; section E.11), the reciprocal action of a change of scale, $u'=e^{\sigma}u$, $v'=e^{-\sigma}v$ (II.02.T06), and the phase of the model restricted to a configuration (I.10.T01); the quantum equations rest in addition on the scalar response and the Clifford relations supplied in chapter 6 of Paper III.

The hyperbolic transformations of kinematics are the reciprocal action of a change of scale, and the flat reference and the static gravitational family are the two configurations (II.03.T08). On each configuration the one form occurs three times: its temporal and radial part is preserved by the dual of the reciprocal action (II.03.T07); $Q_f$ is, up to its sign, the principal symbol of the free scalar equation; and it is the square of the first-order symbol, for every covector (III.06.C05), because $\gamma_f^\alpha\gamma_f^\beta+\gamma_f^\beta\gamma_f^\alpha=2G_f^{\alpha\beta}I$. The action is local: at a point it multiplies the readings $c_*N_f\,dt\pm\sqrt{q_{rr}}\,dr$ by $e^{\pm\sigma}$ respectively and preserves their product, $c_*^2N_f^2\,dt^2-q_{rr}\,dr^2$; the dual action preserves

$$\frac{p_t^2}{c_*^2N_f^2}-\frac{p_r^2}{q_{rr}} .$$

The covector of a wave is the restriction of the phase covector of the model, with the scale frequency $\kappa$:

$$\omega_{\rm eff}=\omega-\kappa f_t,\qquad k_{{\rm eff},i}=k_i+\kappa\,\partial_if ,$$

with $f_t=\partial_tf$.

The square of the first-order symbol is an instance of the second principle, $\mathcal L(X)+\mathcal R(X^2)=K$ with $\mathcal L=0$, $\mathcal R=\mathrm{id}$, $X=\gamma_f^\alpha p_\alpha$ and the source $K=Q_f(p)\,I$, which is given by the geometry independently of the $\gamma_f^\alpha$. Required for every covector $p$, it is equivalent, by polarization, to the relations of the $\gamma_f^\alpha$ stated above.

On the flat configuration, in the Cartesian frame and with $c_*=1$, the equations are those of III.06.C01 and III.06.C02. On the static family the first-order equation is formed with the torsion-free metric connection of the frame (III.06.C05), and with $A=1-2m/r$, $m>0$ the length parameter of the static family (II.03.C04; in sections 1.2 and 1.3 $m$ is an inertia), $r>2m$, $\Delta_{S^2}$ the Laplacian of the unit sphere and $\mu$ the frequency at rest divided by $c_*$, the scalar equation is (III.06.C04)

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0 .$$

### 1.2 Kinematics in frequency and wave number

The basic quantities of the model are the components $(\omega,-\mathbf k,-\kappa)$ of the phase covector; the kinematic family is defined by a scale parameter acting on two readings, and the rate of place is the derived ratio $c_*\tanh\sigma$ (IV.01.P01). The uncertainty relation holds in these variables, and for a branch with inertia $m>0$ and the rate $V=P/m$, in a normalized state of the common domain of the place $Q$ and the momentum $P$, with $a>0$ the action constant,

$$\Delta Q\,\Delta V\ge\frac{a}{2m}$$

(III.02.T11): a rate of place determined exactly excludes a finite spread of place. A body at rest with an exact place, by which special relativity defines a frame, is therefore not described by any state of the quantum theory, and the model does not use such a body. Two modes of scale frequencies $\kappa_1$, $\kappa_2$ carry on a configuration the relative factor $e^{i(\kappa_1-\kappa_2)f}$ (III.06.T04), which is one on the flat configuration, where $f=0$.

### 1.3 Mass from the frequency at rest

Mass is read as inertia, $m=a/\omega''(0)$, the derivatives taken in $\lvert\mathbf k\rvert$, under the force rule, an input: the rate of change of $a\mathbf k$ is the force, and the rate of place of a packet is $\nabla_{\mathbf k}\omega$. For the branch $\omega=\sqrt{c^2\lvert\mathbf k\rvert^2+\Omega^2}$ with $\Omega>0$ and $c>0$, and the energy $E=a\omega$ with the reference value zero (IV.01.C01),

$$m=\frac{a\,\Omega}{c^2},\qquad E^{\rm rest}=m\,c^2 .$$

For a branch in general, with the same reference and with $c>0$ the limit of the rate of place at large wave numbers, $E^{\rm rest}=mc^2$ holds exactly when $\omega(0)\,\omega''(0)=c^2$ (IV.01.T02).

Two such square-root branches with the same $a$ and the same $c$ have distinct masses exactly when their frequencies at rest differ, the difference of the masses being $a/c^2$ times that of the frequencies (IV.01.T01); the two branches are assumed. Free fall does not read this mass: in a background of clock rates bodies with the same $c_*$, at the same place and with the same rate of place, have the same acceleration (IV.01.T04).

Appendix A.1 holds the proofs, the premises of the readings (IV.01.D01), a rest level that carries no mass (IV.01.X01), and the difficulties of combining special relativity with quantum mechanics.


## 2. Existence of reduced dynamics

*Paper IV, chapter 2.*

### 2.1 When a reduced evolution exists

$$\exists\,V:\ F\,U=V\,F\quad\Longleftrightarrow\quad\big(\forall\,x,y:\ F(x)=F(y)\ \Rightarrow\ F(Ux)=F(Uy)\big) .\qquad\text{(IV.02.T02)}$$

$F$ is a map of the states of one description onto those of another, $U$ the evolution of the first and $V$ an evolution of the second: a reduced evolution exists exactly when equal images stay equal. The statement is that of Paper I (I.16.T01, I.16.T02). The construction is one line,

$$V(F(x))=F(Ux),$$

which is well defined on the image of $F$ under the condition, and the condition is necessary because $V(F(x))$ depends on $F(x)$ only. For $F$ onto, $V$ is unique, and for a family $U_t$ that composes, the $V_t$ compose as well. A single pair of states whose images are equal before the evolution and different after it shows that no reduced evolution exists.

The relation $F\,U=V\,F$ is an instance of the first principle. The object is the map $F$, and the two actions on maps $H$ between the two sets of states are $H\mapsto H\,U$ and $H\mapsto V\,H$; where the second description has at least two states and $U$ or $V$ is not the identity, these are distinct actions, and they have the same outcome on $F$. (If they agreed on every $H$, the constant maps would give $V=\mathrm{id}$, and the maps that separate two states $U=\mathrm{id}$.)

### 2.2 Agreement of readings under a map

Let $O_1$, $O_2$ be readings in common units. If a map intertwines the evolutions and preserves the readout, the readings agree at every $t$ at which both evolutions are defined (IV.02.T01, restating I.18.T01):

$$F\,U_t=V_t\,F,\quad O_1=O_2\,F\ \Longrightarrow\ O_1\,U_t=O_2\,F\,U_t=O_2\,V_t\,F .$$

The converse fails (IV.02.X01): two evolutions can differ in a component that is not read, so agreement of the chosen readings at all times does not show that the map intertwines the evolutions, and still less that the two descriptions are equivalent. The converse holds when the readings separate states (IV.02.T08): for a family $O_2^\alpha$ that separates the states of the second description, with $O_1^\alpha=O_2^\alpha F$,

$$O_1^\alpha U_t=O_2^\alpha V_tF\ \text{ for every }\alpha\ \Longrightarrow\ F\,U_t=V_t\,F .$$

### 2.3 Reduction, embedding and two-way equivalence

A map with the two hypotheses of IV.02.T01 is a *reduction* when it is not one-to-one and an *embedding* when it is one-to-one and not onto. It is a *two-way equivalence* when it has an inverse, on the specified structures or on declared classes of states that no admitted reading separates, and the inverse satisfies the two hypotheses as well. Where only the conclusion of IV.02.T01 is known, for the readings named, the relation is an *equality of selected readings* (IV.02.D01). Of the maps examined in these terms (IV.02.T06), two are two-way: a positive semidefinite matrix $R\ne0$ of size two with its readings of shape and size, and a state of two components with the vector $r$ of its readings, $\rho=\tfrac12(1+r\cdot\sigma)$, $\lvert r\rvert\le1$, with $\sigma$ the Pauli matrices. The projection that forgets the scale, the map from a wave to its mean place and momentum, the map from a state of a mode to its mean amplitude, the removal of a reservoir and the passage to uniform coefficients are reductions, each under a stated condition. None of the maps between two branches of physics is a two-way equivalence.

Appendix A.2 holds the proofs, the thirteen maps with their domains and losses (IV.02.T06), and agreement to a tolerance (IV.02.T05).


## 3. Classical motion and fields from quantum means

*Paper IV, chapter 3.*

### 3.1 The mean force on a wave

$$\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle,\qquad\big|\langle F(x)\rangle-F(\bar x)\big|\le\frac M2\,\big\langle|x-\bar x|^2\big\rangle .\qquad\text{(IV.03.T02)}$$

$\bar x=\langle x\rangle$ is the mean place of a normalized wave under a force $F$, in any dimension, and $M$ bounds the norm of the second derivative of $F$, as a bilinear map, on the whole space or on a convex region that carries the wave; the second moment is finite, and the domain is one on which the equation of the means (III.02.T05) holds. The bound is Taylor's formula about the mean place,

$$F(x)=F(\bar x)+F'(\bar x)(x-\bar x)+R,\qquad|R|\le\frac M2|x-\bar x|^2,$$

in which the mean of the middle term is zero. For a force of first degree, that is, affine in the place, the error is zero, and the map from a wave to its mean place and momentum is a reduction. Otherwise, for a body of mass $m>0$ with $m\,d\langle x\rangle/dt=\langle p\rangle$, a force with Lipschitz constant $L>0$ on a region that contains both trajectories, and an error of the mean force that stays below $\varepsilon$ up to the time $t$, the mean place stays within $\frac\varepsilon L\big(\cosh(\sqrt{L/m}\,t)-1\big)$ of the classical one with the same initial place and momentum (IV.03.C01); $\varepsilon$ depends on the width of the wave along the motion, a quantity that the classical description does not contain.

### 3.2 The mean field of a quantum state

The field is taken in a periodic box with uniform constant coefficients $\rho_s>0$, $H>0$, no charge density, and finitely many modes with wave vectors $\mathbf k\ne0$; the source is prescribed, transverse, of zero mean over the box, and in the span of these modes. Each mode, of frequency $\omega=\lvert\mathbf k\rvert\sqrt{H/\rho_s}$, is assumed to carry a lowering operator $b$ and its adjoint $b^\dagger$ with $[b,b^\dagger]=1$ (III.05.T05) and the energy $a\omega\,b^\dagger b-\gamma c\,(b+b^\dagger)\sqrt{a/2\rho_s\omega}$, with $a>0$ the action constant, $\gamma$ the conversion constant of the field and $c$ the real coefficient of the source; this input is an added premise. For any state with finite mean amplitudes, on a domain on which the equation of the means holds, the mean amplitude $\alpha=\langle b\rangle$ then obeys the equation of the classical mode (IV.03.C02, IV.03.T03),

$$i\dot\alpha=\omega\alpha-\frac{\gamma c}{\sqrt{2\rho_s\omega a}},$$

because the equation of the mean is linear in the mode operators, the case of first degree of section 3.1. So the mean field obeys the field equations of Paper II with the same prescribed source.

### 3.3 The energy beyond the mean field

With the energy of a mode taken as $a\omega\,(b^\dagger b+\tfrac12)$, the field energy of a vector state $\psi$ of unit norm with a finite mean number of quanta in each of finitely many modes is, with $U$ the classical field energy (IV.03.T04),

$$U[\text{mean field}]+\sum_ja\omega_j\,r_j+\sum_j\tfrac12a\omega_j,\qquad r_j=\lVert(b_j-\alpha_j)\psi\rVert^2\ge0,$$

which follows from the mean of $b^\dagger b=(b-\alpha)^\dagger(b-\alpha)+\bar\alpha b+\alpha b^\dagger-|\alpha|^2$. The remainders $r_j$ all vanish exactly when the state is a joint eigenvector of the lowering operators. The map from a state to its mean field is a reduction that loses this part: a state of exactly $n\ge1$ quanta and the state without quanta have the same mean amplitude, zero, and energies that differ by $n\,a\omega$ (IV.03.X02). The sums are over finitely many modes: in the state without quanta the mean square of the field at a point grows without limit as the cut-off on the wave vectors is raised.

Appendix A.3 holds the proofs, the conditions in full, the three occupation laws with their two classical limits (IV.03.T05, IV.03.T06), and the backgrounds of the quantum branch (IV.03.P01).


## 4. Time averages and maximum entropy

*Paper IV, chapter 4.*

### 4.1 The time average against the state of largest entropy

$$\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)\ \text{ for every }\rho\quad\Longleftrightarrow\quad P_EAP_E=c_EP_E\ \text{ for every }E .\qquad\text{(IV.04.T01)}$$

In finite dimension and in units with the action constant one, $H$ is self-adjoint with eigenvalues $E$, $P_E$ is the projection on the sector of $E$ and $d_E$ the dimension of the sector, $\rho$ is a preparation with weights $w_E=\mathrm{Tr}(\rho P_E)$, $A$ is self-adjoint, and the $c_E$ are numbers. On the analysis side $\bar\rho=\sum_EP_E\rho P_E$ is the limit of the time average $\bar\rho_T=\frac1T\int_0^Te^{-iHt}\rho\,e^{iHt}dt$. On the statistics side $\sigma=\sum_E\frac{w_E}{d_E}P_E$ is the state of largest entropy, the maximum-entropy state, among all states with these weights (IV.04.D01), a law chosen for this comparison and obtained without solving the evolution.

The element of $\rho_t$ between levels $E\ne E'$ carries the phase $e^{-i(E-E')t}$, whose average over $[0,T]$ has modulus at most $2/(T|E-E'|)$; with $g$ the least distance between two distinct values of $E$, in the Hilbert–Schmidt norm (for a single value $\bar\rho_T=\rho$),

$$\lVert\bar\rho_T-\bar\rho\rVert\le\frac{2\lVert\rho-\bar\rho\rVert}{T\,g},\qquad\mathrm{Tr}(\bar\rho A)=\sum_E\mathrm{Tr}(P_E\rho P_E\,P_EAP_E),\qquad\mathrm{Tr}(\sigma A)=\sum_E\frac{w_E}{d_E}\mathrm{Tr}(P_EAP_E).$$

For scalar compressions both traces are $\sum_Ec_Ew_E$, which depends on the shared weights alone: the readings on which the two sides agree for every preparation are exactly those whose time-averaged value the shared weights already fix, so the law is not tested on them. As states, $\bar\rho=\sigma$ exactly when every block $P_E\rho P_E$ is a multiple of $P_E$, and the von Neumann entropies are ordered, $S(\rho)\le S(\bar\rho)\le S(\sigma)$. The law need not be compatible with the composition of systems: for two uncoupled systems the product of their states $\sigma$ is in general not the state $\sigma$ of the whole when the total energy is its only label (IV.04.X01).

### 4.2 Correlations averaged over the starting time

For operators inserted at fixed times relative to a starting time $s$, with ordered product $M$ in the Heisenberg picture, the bound on the time average and the Cauchy–Schwarz inequality give, in Hilbert–Schmidt norms (IV.04.T03),

$$\Big|\frac1T\int_0^T\mathrm{Tr}(\rho_sM)\,ds-\mathrm{Tr}(\bar\rho M)\Big|\le\frac{2\lVert\rho-\bar\rho\rVert\,\lVert M\rVert}{T\,g},$$

and the limit equals $\mathrm{Tr}(\sigma M)$ for every preparation exactly when the compressions of $M$ are scalar. The correlation at a fixed starting time is in general not given by $\sigma$.

### 4.3 Counted weights and the Gibbs weights

A system with one state for each number $k$ of quanta exchanges them with a reservoir of $M$ two-level units, with $n$ quanta in total, $k<n<M$, and every joint configuration counted once. The weight of the system is $\binom{M}{n-k}$, and its successive ratio lies below the constant ratio $n/(M-n)$ of the Gibbs weights $e^{-\beta k}$, with $\beta$ taken from the filling of the reservoir, $e^{-\beta}=n/(M-n)$, by the gap in the last term below, which is exact and of order $1/M$ at fixed filling and bounded $k$ (IV.04.T02):

$$\frac{w_{k+1}}{w_k}=\frac{n-k}{M-n+k+1}=\frac{n}{M-n}-\frac{kM+n}{(M-n)(M-n+k+1)} .$$

Both sides of this comparison are statistical.

Appendix A.4 holds the proofs, the conditions in full, two routes to correlations in one model (IV.04.C01), and time averages on the cycles of an invertible map (IV.04.T04).


## 5. Gravitational force from clock rates and statistical weights

*Paper IV, chapter 5.*

### 5.1 The mean force by two accounts

$$\frac1\beta\nabla\ln z=-\langle\varepsilon\rangle\,\nabla N,\qquad z=\sum_{\mathbf p}e^{-\beta N\varepsilon(\mathbf p)} .\qquad\text{(IV.05.T01)}$$

Bodies have the energy $N(\mathbf x)\,\varepsilon(\mathbf p)$ of Paper II, in flat space with $N$ the clock rate and $\varepsilon$ the local energy reading; only the clock rate depends on the place, unlike the static configuration of chapter 1, in which the radial length changes too; $z$ is the partition function over the momentum states at a place and $\langle\varepsilon\rangle$ the mean with the canonical weights $e^{-\beta N\varepsilon}/z$. The left side is the statistical account of the force; the right side is the geometric account, the mean of the force $-\varepsilon\,\nabla N$ on a body. The identity holds at every place and for every $N$, for $\beta\ne0$ the same at every place and the same set of momentum states with the same measure at every place, the sum being convergent and differentiable term by term. It follows by one differentiation of the sum,

$$\partial_N\ln z=-\beta\langle\varepsilon\rangle .$$

The energy $N\varepsilon$, whose gradient gives the force, is put into the weights, so the identity expresses one quantity in two ways and is a reformulation: nothing is calibrated and nothing is tested. In the terms of the first principle the two accounts are two distinct actions on a state with equal outcomes on canonical states, an equality of selected readings under shared inputs (IV.05.P02).

### 5.2 The entropic part of the force

At fixed $\beta$, with $\sum_{\mathbf p}(1+\varepsilon^2)e^{-b\varepsilon}$ convergent for $b$ in an interval about $\beta N$, the mean force splits as $f=-\nabla\mathcal E+T\nabla S$, with $\mathcal E$ the mean energy, and from $\partial_N\mathcal E=\langle\varepsilon\rangle-\beta N\,\mathrm{Var}(\varepsilon)$ the entropic part is (IV.05.T02)

$$T\,\nabla S=-\beta N\,\mathrm{Var}(\varepsilon)\,\nabla N .$$

For slow bodies in three dimensions, $\beta E_0N\gg1$, with energy $E_0N+Nc_*^2p^2/2E_0$, $E_0>0$ the energy reading at rest, and states counted per volume, $\langle\varepsilon\rangle=E_0+3/(2\beta N)$: the entropic part is the part of the force due to the mean kinetic energy, which is $3/(2\beta E_0N)$ times the part due to the rest reading. Whatever the form of $\varepsilon$, the entropic part is the whole mean force, where $\nabla N\ne0$, exactly when $\langle\varepsilon\rangle=\beta N\,\mathrm{Var}(\varepsilon)$, as for $\varepsilon=c_*|\mathbf p|$ in three dimensions.

### 5.3 A beam and the canonical preparation

Consider a beam in which all bodies have the same momentum, chosen, where such a momentum is available, with $\varepsilon=\langle\varepsilon\rangle_A$, so that the force on the beam equals the canonical mean force in a background $N_A$ with $\nabla N_A\ne0$. Let the sums converge as in section 5.2, for $b$ in an interval about $\beta N_A$. In a background $N_B$ at the same $\beta$ the force on the beam differs from the canonical mean force, to first order in $N_B-N_A$, by (IV.05.T03)

$$\big(\langle\varepsilon\rangle_B-\langle\varepsilon\rangle_A\big)\nabla N_B\approx-\beta\,\mathrm{Var}_A(\varepsilon)\,(N_B-N_A)\,\nabla N_B .$$

Where $\mathrm{Var}(\varepsilon)>0$ and $\nabla N\ne0$ the variances of the force differ already in one and the same background: zero for the beam, $\mathrm{Var}(\varepsilon)|\nabla N|^2$ for the canonical preparation. Off the canonical states the two actions have in general different outcomes.

Appendix A.5 holds the proofs, the conditions of convergence, the inputs of the horizon and screen routes (IV.05.P01), and the calibration of a rule of superposition (IV.05.C01).


## 6. Static fields of charge and of mass

*Paper IV, chapter 6.*

### 6.1 Two static fields with opposite signs of energy

$$\rho_s\nabla^2\psi=-\gamma\rho,\qquad-K_s\nabla^2\sigma=g_m\rho_m . \qquad\text{(IV.06.T01)}$$

$\psi$ is the static electric potential, with charge density $\rho$ and coupling $\gamma$; $\sigma$ is the scalar of deformation, with mass density $\rho_m$ and coupling $g_m$; $\rho_s>0$ and $K_s>0$ are constant, the couplings are not zero, space has three dimensions, and the fields vanish at infinity with finite energies. The first equation is that of the electric sector (II.06.C01); the second is that of the static scalar sector with matter held fixed, a constitutive model.

The two equations have one form, and the energies on their solutions have opposite signs. For the scalar the energy is $E_\sigma=\int\big(\tfrac{K_s}2\lvert\nabla\sigma\rvert^2-g_m\rho_m\sigma\big)$, and an integration by parts of its equation gives $\int K_s\lvert\nabla\sigma\rvert^2=g_m\int\rho_m\sigma$; for the potential, which is fixed by a constraint, the energy is the gradient term alone:

$$E_\sigma=-\tfrac{K_s}2\int\lvert\nabla\sigma\rvert^2,\qquad E_\psi=+\tfrac{\rho_s}2\int\lvert\nabla\psi\rvert^2 .$$

For two sources the cross terms are $-K_s\langle\nabla\sigma_1,\nabla\sigma_2\rangle$ and $+\rho_s\langle\nabla\psi_1,\nabla\psi_2\rangle$: two separated round sources of one sign attract in the scalar sector and repel in the electric one. The gradient term enters the energy density positively in both; the difference is the source term, which in the scalar sector outweighs it. Charge is conserved as a consequence of the field equations (II.06.T01), while the scalar sector gives no conservation law for its source: the two sectors share a form, but the conservation of the source has no counterpart in the scalar sector.

### 6.2 The kinematic constant and the rate of the electromagnetic wave

The constant of the hyperbolic family and the rate of the wave are derived separately, each in its branch (IV.06.T02):

$$\frac{\omega^2-\omega_0^2}{k^2}=c_*^2,\qquad\omega^2=c_{\rm EM}^2\lvert\mathbf k\rvert^2,\quad c_{\rm EM}^2=\frac{H}{\rho_s},$$

the first for a closed reciprocal family with $\omega_0\ne0$ and $k\ne0$ (II.02.T05), the second for plane waves of the generator functional with inertia $\rho_s>0$ and stiffness $H>0$, without sources (II.06.C02). The first bounds the rates $c_*\tanh\zeta$ that label the members of one family, while their parameter $\zeta$ is not bounded; the second is the rate of a wave of one branch. Read with one clock and one unit of length, in one background, and with $c_*$ calibrated independently of the wave, their equality is the matching condition $H/\rho_s=c_*^2$, which can hold or fail (IV.06.P01).

### 6.3 A ray and a slow body in one background

In the background $\sigma$ of a centre, a ray in a medium of rate $c_0e^{-\lambda\sigma}$, $c_0$ its rate at $\sigma=0$, and a slow body are both read, for every $\lambda$ and $g_m$, from one static pair of a clock rate $N$ and a factor of lengths $A$ (IV.06.T03):

$$N=e^{-\kappa\sigma/c^2},\qquad A=e^{(\lambda-\kappa/c^2)\sigma},\qquad\kappa=\frac{g_mm}{m_i},$$

to first order in $\sigma$ and for small angles, the body by the term in $1/v^2$ of its angle, which leads for small $v$ where $g_m\ne0$, with $c$ the constant $c_*$ of the body, $m$ the mass by which it couples to $\sigma$ and $m_i>0$ its inertia. The ray has the rate $c_0N/A$ and is deflected by the angle $\lambda D$. A body of rate of place $v$, $0<v<c$, is deflected by $\big(\frac{d\ln A}{d\sigma}-\frac{c^2}{v^2}\frac{d\ln N}{d\sigma}\big)D=\big(\lambda-\kappa/c^2+\kappa/v^2\big)D$, with $D=\int\partial_\perp\sigma\,dl$ along the undeflected path. The two readings therefore force no relation between $\lambda$ and $g_m$ unless the factor of lengths is given independently; the test is then the comparison of $\lambda-\kappa/c^2$ with the coefficient $d\ln A/d\sigma$ of the given factor. If the background is identified with the static configuration of chapter 1, a further premise, that factor is given, and the comparison yields $\lambda=2\kappa/c^2$ to first order (Appendix A.6). One geometry for all bodies requires the same $\kappa$ for all of them, that is, for $g_m\ne0$, the same ratio $m/m_i$.

Appendix A.6 holds the table of the two sectors with its proof, the comparison of the two constants (IV.06.P01), and the exchange of energy in the coupled model (IV.06.T04).


## 7. Renormalization and closure under aggregation

*Paper IV, chapter 7.*

### 7.1 Successive changes of scale

$$\mathscr R_T(S)=-\ln T(e^{-S}),\qquad\mathscr R_{T_{32}}\big(\mathscr R_{T_{21}}S\big)=\mathscr R_{T_{32}T_{21}}S . \qquad\text{(IV.07.T01)}$$

$S$ is a functional on a finite set and $T$ a kernel with positive entries from a finer to a coarser set; $\mathscr R_T$ is the map that carries a functional of the finer description to that of the coarser one under the aggregation $T$. The composition is one line:

$$e^{-\mathscr R_{T_{21}}S}=T_{21}\,e^{-S}\ \Longrightarrow\ e^{-\mathscr R_{T_{32}}(\mathscr R_{T_{21}}S)}=T_{32}T_{21}\,e^{-S}.$$

A change of scale given as an aggregation thus composes by construction, and a reading that depends only on the coarsest description has the same weighted mean at every finer level, when the weight of a cell is the sum of the weights in it. What is not settled by this is whether the parameters of a model of fixed form are carried to parameters of the same form.

### 7.2 Decimation of a chain of two-valued variables

For a chain of variables $\pm1$ with weight $e^{Kss'}$ for neighbours, $K$ real, keeping every $b$-th variable, $b\ge1$, gives, up to a constant factor, a weight of the same form (IV.07.C03):

$$\tanh K_b=\tanh^bK ,$$

because $e^{Kss'}=\cosh K\,(1+ss'\tanh K)$, and in the product of $b$ bonds, summed over the variables between the ends, only $1+s_0s_b\tanh^bK$ remains, up to a constant factor. A change by the factor $a$ followed by a change by the factor $b$ is the direct change by the factor $ab$. Changes by integer factors alone define no derivative in the scale; for $K>0$ the continuation $t_l=t^{\,e^l}$ of $t=\tanh K$, with $l$ the logarithm of the factor, is the only one that is defined for every positive factor, composes and is continuous, and that changes by other than integer factors exist is an additional input. That a rule composes is necessary, and not sufficient, for it to be the change of scale of the model: the rule $K\mapsto K/b$ composes but is not the change of the chain (IV.07.X01).

### 7.3 The average over an unobserved coupling

In the two-mode model (section E.6) the coupling $g$ enters the connected correlation through a phase $e^{-ig\theta}$, with $\theta$ the time divided by the action constant, and the average with equal weights over the unobserved couplings $g_0\pm d$ is (IV.07.T02)

$$\tfrac12\big(e^{-i(g_0+d)\theta}+e^{-i(g_0-d)\theta}\big)=\cos(d\theta)\,e^{-ig_0\theta}.$$

A phase has modulus one; where $\lvert\cos(d\theta)\rvert<1$ no single real coupling gives the averaged phase at that $\theta$. The aggregation of the readings composes, but at such $\theta$ the coarser description is not a model of the same form with a changed parameter.

Appendix A.7 holds the proofs, the Gaussian parameters that close (IV.07.C01, IV.07.C02), and the condition under which a scale action passes to aggregated readings (IV.07.T03).


## 8. Discrete and continuous dynamics at finite resolution

*Paper IV, chapter 8.*

### 8.1 Exact correspondence of a discrete and a continuous readout

$$P_c=T\,P_d,\qquad T\,U_d=U_c\,T . \qquad\text{(IV.08.T02)}$$

$P_d$ and $P_c$ are two readouts, a discrete and a continuous one, of one family of states onto their images; $U_d$ and $U_c$ are the evolutions that one evolution of the family induces on them. A bijection $T$ with $P_c=TP_d$ exists exactly when the two readouts have the same fibres, and it is then unique; the second relation follows for this $T$. In general, two models are fully equivalent exactly when there is a bijection of their quotients by indistinguishability that keeps every reading and intertwines every action (I.21.T01). When the two evolutions are not induced from common data, the second relation must be proved separately.

Three correspondences are exact, each on its domain: binary records modulo boundary pairs (the two expansions of one number) and the unit interval, with prepending a symbol $i$ acting on the reading $R$ as $R\mapsto(i+R)/2$ (IV.08.T03); the integral weights of a scale action with their projections and its response $r\mapsto\sum_kr^kP_k$ (IV.08.C01); the exponents of a positive rational and its logarithm (IV.08.T04).

### 8.2 A wave sampled on a chain

The samples of $\cos kx$ on a chain of spacing $a$, at the sites $x_n=na$ with $n$ an integer, are eigenvectors of minus the second difference divided by $a^2$, and the eigenvalue differs from that of the continuous wave by at most $k^4a^2/12$ (IV.08.T05),

$$\Big\lvert\frac{2(1-\cos ka)}{a^2}-k^2\Big\rvert\le\frac{k^4a^2}{12},$$

and the two eigenvalues are equal for no $k\ne0$. The sampling is one-to-one on $0\le ka\le\pi$; beyond it $k$ and $k+2\pi/a$ have the same samples. A standing wave $\cos(kx)\cos(c\lvert k\rvert t)$ and the nearest-neighbour chain started at rest from its samples, of frequency $2c\lvert\sin(ka/2)\rvert/a$, differ at the sites at the time $t\ge0$ by at most $t\,c\,\lvert k\rvert^3a^2/24$, with $c$ the wave rate (IV.02.T06, map 13). On pairs of a displacement and its rate in the span of the waves with $0\le ka<\pi$, an exactly intertwined evolution of the samples exists, $V_t=FU_tF^{-1}$ with $F$ the sampling; it is not local on the chain, and it is obtained by transport from the continuous side.

### 8.3 The type of a spectrum under finite observation

The average over $[-T,T]$ of the squared modulus of the return amplitude differs from its limit, for each pair of energies $E\ne E'$, by terms of modulus at most (IV.08.T07)

$$\frac{\lvert a\rvert}{T\,\lvert E-E'\rvert}$$

times the two weights, with $T>0$ and $a$ here the action constant; replacing each level by a band of the same weight and of half-width $\delta$ changes the return amplitude for $\lvert t\rvert\le T$ by at most $T\delta/\lvert a\rvert$. At a positive tolerance a finite window therefore does not distinguish close levels from a continuous band, while exact readings over all times do; the discrete description needs a separate hypothesis.

Appendix A.8 holds the proofs and domains, counterexamples showing that finite checks do not give full equivalence (IV.08.X01), and the response extended from dense sample scales under cited hypotheses (IV.08.T01).


## 9. Correspondences among the eight branches

*Paper IV, chapter 9.*

### 9.1 The classes of relation

The eight branches are classical mechanics, electromagnetism, thermodynamics, statistical mechanics, hyperbolic kinematics, gravitation, quantum mechanics and quantum field theory. One relation between their descriptions is a common origin: the kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations are derived from one model on time, space and scale, through the one reciprocal action and the one quadratic form

$$\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I \qquad\text{(IV.01.T06)}$$

on each configuration; the law that selects the configuration is not derived. The other principal relations, classified by the statements that support them (IV.09.P01), are listed below; one further class of IV.09.P01, *distinguishability*, in which the two descriptions differ in a named reading, is the subject of section 9.2:

| Class | Relations |
|---|---|
| two-way equivalence, each on its domain | a positive semidefinite matrix of size two, not zero, and its readings; a state of two components and its vector; binary records modulo boundary pairs and the unit interval; integral weights and the response of a scale action; the exponents of a rational and its logarithm; a response on dense scales and on all scales, under cited hypotheses |
| one-way reduction or embedding that carries the evolution, each under its condition | an evolution and its projection without the scale; a wave and its mean motion; a state of a mode and its mean amplitude; a joint preparation and its marginals; a system with a reservoir and the system alone; a field in a background and with uniform coefficients; a point of a finite set and the weights concentrated on it; a scale action and an aggregation |
| equality of selected readings | two routes to correlations; the time average and the state of largest entropy; the two accounts of the gravitational force; frequencies at rest and masses; a coupling averaged over unobserved values and its readings |
| agreement to a tolerance (indistinguishability at finite resolution) | the three occupation laws; counted and Gibbs weights; a wave and its samples on a chain |
| open | the independent test of the two accounts of gravitation; the null source law and the entropy of horizons; a discrete and a continuous description of a system with its evolution |

No two branches as wholes are shown to be equivalent. The electric and the scalar static sector have a common form and are distinguished by the sign of their interaction. The two principles of the theory are likewise a common form of the branches; a common origin is a derivation of two descriptions from one set of premises that is not the union of their premises.

### 9.2 A state of a field mode and a classical amplitude

For one mode of a linear field in a uniform constant background, with lowering operator $b$, $[b,b^\dagger]=1$, and a unit vector $\psi$ with a finite mean number of quanta, the identity of chapter 3 (IV.03.T04) gives (IV.09.T02)

$$\langle b^\dagger b\rangle=\lvert\langle b\rangle\rvert^2\quad\Longleftrightarrow\quad b\psi=\langle b\rangle\psi .$$

The energy of a state equals the classical energy of its mean amplitude, up to an additive constant that is the same for all states, exactly for the eigenvectors of the lowering operator. A state of exactly $n\ge1$ quanta has mean amplitude zero and the energy $n\,a\omega$ above the state without quanta, with $a$ the action constant; hence no map from states to single classical amplitudes keeps both the mean amplitude and the energy. The premise is that the classical side is one amplitude: an ensemble of amplitudes can match the mean energy.

Marginals do not determine a joint reading either: the equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ of two coupled modes have equal marginals, and their two-point functions differ wherever $g\theta$ is not a multiple of $2\pi$, with $g$ the coupling and $\theta$ the time divided by the action constant (IV.09.T03).

Appendix A.9 holds the table of all relations examined, within and between branches, with their classes (IV.09.P01), the statements of difference (IV.09.T03) and the open questions (IV.09.Q01).


## 10. The descriptions that are compared

*Paper IV, chapter 10.*

### 10.1 Two sides and the zero of a reading

$$Z=\mathcal E_\lambda(AG,BG),\qquad F=P_\lambda(Z) .\qquad\text{(I.20.D01)}$$

Each comparison sets two descriptions side by side, with what they share and the map examined between them; the dynamics on each side is that of the paper cited. The comparison of two outcomes is an element $Z$, formed by the rule $\mathcal E_\lambda$, that keeps the data of the comparison, and compatibility is the vanishing of a reading $F$ of it, formed by the rule $P_\lambda$; $\lambda$ is a parameter on which both rules may depend. Where this paper states that a quantity is zero or vanishes, what is zero is a named reading, under the conditions of the statement, and a zero of the reading does not mean the absence of structure (I.20.X01).

Appendix A.10 holds the criteria in their general form, the two sides of each comparison with their shared inputs, and the rules common to all comparisons.


## The equations of both sides

The chapters of this paper cite statements of Papers I to III by their identifiers. So that the argument of this paper can be followed on its own, the equations most often used are collected here, each in the form given in the paper named and with its conditions. Nothing in this section is new, and nothing is proved here.

### E.1 Motion in a background of clock rates (chapters 1, 3, 5, 6)

For a body with local energy reading $\varepsilon$ at a place where the clock rate is $N$, under the premises G1 and G2 of the gravitational chapter of Paper II (the space is flat and only the clock rate depends on the place; the energy of the body is $N\varepsilon$ with $N>0$, and $\varepsilon^2=E_0^2+c_2|\mathbf p|^2$ on the positive branch; the canonical equations), the equations of motion are $\dot x_i=Nc_2p_i/\varepsilon$ and $\dot p_i=-\varepsilon\,\partial_iN$, with $c_2=c_*^2$. The acceleration at rest, the limit of small rates of place (II.03.T02 (2)), is $-c_2N\,\partial_iN$; for a body in motion, with $N$ independent of time,

$$\dot v_i=-c_2N\,\partial_iN+\frac{2\,v_i\,(\mathbf v\cdot\nabla N)}{N};$$

two bodies with the same constant $c_*$ and different rest readings, at the same place with the same $\mathbf v$, have the same acceleration (II.03.T02).

### E.2 The law of time and frequency (chapter 3)

For one process in two descriptions related by the kinematic family with parameter $\zeta$, the relation $dt_2/\omega_2=dt_1/\omega_1$ holds for every direction of comparison and $\zeta\ne0$ exactly when $k=\omega u/c_*^2$, with $u$ the rate of place of the process; the ratios are meant where both frequencies and both increments of time are not zero (II.02.C03). This law is a statement about a matched process and clock; IV.03.T07 distinguishes it from the comparison of the local frequencies at two places.

### E.3 The electromagnetic generator and its four field equations (chapters 3, 6)

The generator of deformation is a pair $(\mathbf a,\psi)$, a vector and a scalar function of place and time, with constants $\rho_s$ (inertia), $H$ (stiffness) and $\gamma$ (conversion). Put $\mathbf X=\partial_t\mathbf a+\nabla\psi$, $\mathbf Y=\nabla\times\mathbf a$, $\mathbf E=-\gamma\mathbf X$, $\mathbf B=\gamma\mathbf Y$, $\epsilon_s=\rho_s/\gamma^2$, $\kappa=\gamma^2/H$. With the source data of Paper II, chapter 6, the given functions $\rho$, $\mathbf C$, $\mathbf M$ that enter the action through $\gamma(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot(\nabla\times\mathbf a))$, and $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$, the first variation of the action is

$$\delta\mathcal S_{\rm EM}=\int\Big(\big[-\rho_s\nabla\cdot\mathbf X-\gamma\rho\big]\delta\psi+\big[-\rho_s\partial_t\mathbf X-H\nabla\times\mathbf Y+\gamma\,\mathbf J_{\rm eff}\big]\cdot\delta\mathbf a\Big)dV\,dt$$

(II.06.T04). The variations are those whose boundary terms vanish. For a stationary pair

$$\nabla\cdot\mathbf E=\rho/\epsilon_s,\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E$$

(II.06.C01). The second and third are identities of the representation; the first and fourth are conditions of stationarity. The equations relate a field to source data. The wave rate is $c_{\rm EM}=\sqrt{H/\rho_s}$.

### E.4 The coupled model of field, scalar and matter (chapter 6)

Let $\rho_s$ and $H$ depend on place and time only through a scalar $\sigma$ of deformation, of class $C^2$, which is held fixed when the functional is varied in $\mathbf a$ and $\psi$, and put $R_\sigma=\tfrac12(\partial_\sigma\rho_s)|\mathbf X|^2-\tfrac12(\partial_\sigma H)|\mathbf Y|^2$. The equation for the scalar is $-K_s\nabla^2\sigma=g_m\rho_m+R_\sigma$, with $K_s>0$ a constant stiffness, $\rho_m$ a given density of matter and $g_m$ its coupling. With $u$, $\mathbf P$ the density and flux of field energy, $\mathbf g$, $T_{ij}$ the density of field momentum and the stress, $u_\sigma=\tfrac{K_s}2|\nabla\sigma|^2$, $\mathbf P_\sigma=-K_s\partial_t\sigma\nabla\sigma$, $S_{ij}=K_s(\partial_i\sigma\partial_j\sigma-\tfrac12\delta_{ij}|\nabla\sigma|^2)$ and $\mathbf M=0$:

$$\begin{aligned}\partial_t(u+u_\sigma)+\nabla\cdot(\mathbf P+\mathbf P_\sigma)&=-\mathbf C\cdot\mathbf E+g_m\rho_m\partial_t\sigma,\\ \partial_tg_i-\partial_j(T_{ij}-S_{ij})&=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i-g_m\rho_m\partial_i\sigma.\end{aligned}$$

(II.07.C02). These are the balances that IV.06.T04 states in words. The treatment of moving matter is a further step.

### E.5 The horizon route (chapter 5)

Let $\mathrm{Ric}$ and $T$ stand for the values of $\mathrm{Ric}(k,k)$ and $T(k,k)$, constant on a segment $-\ell\le\lambda\le0$ of a pencil of null generators, and put $\delta Q=-a\int_{-\ell}^0\lambda\,T\,d\lambda$, $\delta S=-\eta\int_{-\ell}^0\lambda\,\mathrm{Ric}\,d\lambda$. If $\delta Q=\frac a{2\pi}\delta S$ with $a,\ell,\eta\ne0$, then $\mathrm{Ric}=\frac{2\pi}\eta T$: the null source law (II.03.C03). There are five inputs: a geometry with local horizons; entropy proportional to area with coefficient $\eta$; local equilibrium; the identification of the heat flux; a temperature $a/2\pi$ on local horizons. The law is proved to leading order in the length of the segment; no control of the remainder is proved.

### E.6 Modes and the two-mode model (chapters 3, 4, 7, 9)

On the space with basis $|n\rangle$, $n=0,1,2,\dots$: $a|n\rangle=\sqrt n\,|n-1\rangle$, $a^\dagger|n\rangle=\sqrt{n+1}\,|n+1\rangle$, so $[a,a^\dagger]=1$ and $a^\dagger a|n\rangle=n|n\rangle$, on vectors with finitely many non-zero components; for finitely many modes $[a_i,a_j^\dagger]=\delta_{ij}$, $[a_i,a_j]=0$ (III.05.T05).

The two-mode model is $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$, with $N_j=a_j^\dagger a_j$, $\theta=t/\hbar$ and the state without quanta as preparation. Then $a_1(t)=e^{-i\theta(\epsilon_1+gN_2)}a_1$; by the direct route $\langle a_j(t)a_j^\dagger\rangle=e^{-i\theta\epsilon_j}$ and $\langle(a_1a_2)(t)\,a_2^\dagger a_1^\dagger\rangle=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$; the sums over the spectrum give the same values (III.10.T01).

### E.7 Operations that keep the identity (chapter 4)

For $\Phi(\rho)=\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=1$: if also $\sum_iK_iK_i^\dagger=1$, then $S(\Phi(\rho))\ge S(\rho)$ for every state; conversely, in finite dimension and for an operation of a space to itself, an operation that preserves the trace and lowers the entropy of no state preserves the identity (III.09.T02). (A remark that is not part of III.09.T02: in infinite dimension the converse fails, as the one-sided shift shows.)

### E.8 The Gaussian aggregation (chapter 7)

The weight is $e^{-kx^2/2}$ and $y=1/k$. Under the aggregation $T_s$, which composes, $T_uT_s=T_{s+u}$, the parameter obeys $y'=2cy+2D$ with $D\ge0$, solved by $y\mapsto e^{2cs}y+\tfrac Dc(e^{2cs}-1)$ for $c\ne0$ and $y+2Ds$ for $c=0$. The aggregation acts on a function $f$ of one real variable by $f\mapsto\mathbb E\,f(e^{-cs}x+\sqrt v\,Z)$, $\mathbb E$ the mean over $Z$, with $v=\tfrac Dc(1-e^{-2cs})$ ($v=2Ds$ for $c=0$) and $Z$ a standard Gaussian variable.

### E.9 The loss of a placed tensor (chapter 8)

From a preprint cited and not verified (I.21.K01): for a non-zero tensor with algebraic-integer entries whose indices are placed at points of the plane, and with the geometric and the local value in the sense defined there, the *loss* $L(\lambda)$ at a positive scale $\lambda$ is the difference between a geometric value of the tensor and its local value at a prime at that scale, a function on the samples of the support. The hypotheses used are: (H1) $L\ge0$ and non-decreasing in the scale; (H2) $L(\lambda)/\lambda$ non-increasing; (H3) $\int L(\lambda)\le\lambda h$, with $h$ a constant of the tensor and the integral over the samples. Then for $0<a<b$

$$0\le L(b)-L(a)\le\frac{b-a}a\,L(a)\ \text{ at every sample},\qquad\int|L(b)-L(a)|\le(b-a)\,h$$

(I.21.C02). The bounds are derived in Paper I and are not in the preprint.

### E.10 The two geometric premises, the bound for commuting readings, the screen route (chapters 3, 5)

*The premises of the gravitational chapter of Paper II.* (G3) the null source law: $\mathrm{Ric}(k,k)=\kappa\,T(k,k)$ for every null direction $k$ at every point, with $T$ symmetric and $\kappa$ a non-zero constant; (G4) conservation of the source: $\nabla\!\cdot T=0$. Under them $\mathrm{Ric}-\kappa T=f\,g$ and the field equation with one constant on each connected component follows (II.03.C01).

*The bound for commuting readings.* Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Then $C^2=4-[A_1,A_2][B_1,B_2]$; if the $A_i$ commute every state has $|\varphi(C)|\le2$; and for two systems of two components there are such $A_i$, $B_j$ and a state with $\varphi(C)=14/5$ (III.04.T05).

*The screen route.* Its three inputs are a number of degrees of freedom $4\pi r^2c^3/G\hbar$ on a sphere of radius $r$, equipartition of the energy $Mc^2$ over them, which gives a temperature with $k_BT=G\hbar M/2\pi r^2c$, and a gradient of entropy $2\pi k_Bmc/\hbar$ for a body of mass $m$; the product $T\,dS/dx$ of this temperature and this gradient is $GMm/r^2$ (IV.05.X01).

### E.11 The one geometry and its two configurations (chapter 1)

The geometry on time, space and scale has the measures $d\tau=N\,dt$ and $d\Sigma^2=g_{ij}dx^idx^j+h\,ds^2$, here with the flat spatial base $g=dr^2+r^2d\Omega^2$, $h=1$ and, for a fixed $m>0$ and $r>2m$, the clock

$$N_m(r,s)=\Big(1+\frac{s^2}{4(r-2m)^2}\Big)^{-1/2}.$$

On a configuration $s=f$ the clock rate is $N_f=N_m|_{s=f}$ and the spatial form is $q_f=g+h\,\nabla f\,\nabla f^{\mathsf T}$ (I.11.T02). The two configurations are $f=0$, with $N_f=1$ and $q_f=g$, and $f_m(r)=2\sqrt{2m(r-2m)}$, for which $f_m'^2=2m/(r-2m)$ and therefore, with $A=1-2m/r$,

$$N_f^2=A,\qquad q_f=A^{-1}dr^2+r^2d\Omega^2,\qquad N_f\sqrt{q_{rr}}=1$$

(II.03.T06). The clock $N_m$ is part of the data of the geometry; the law that selects the configuration is not derived.

### Equations cited and not written here

The following are cited but not written out: the first-order static scalar equation in the normalization of Paper II, the first-order equation with its connection terms on the static family (III.06.C05), and the field Hamiltonian and effective coupling of map 4 of IV.02.T06. For these the reader needs Papers II and III.


## Common geometry and the limits of reduction

One geometry on time, space and scale gives the kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations (IV.01.T06). On each configuration $f$ of the scale, with clock rate $N_f$ and spatial form $q_f$,

$$G_f=c_*^2N_f^2\,dt^2-q_f,\qquad\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I,\qquad Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta .$$

The hyperbolic transformations are the reciprocal action of a change of scale, the flat reference and the static family are two configurations, and $Q_f$ is, up to its sign, the principal symbol of the free scalar equation and the square of the first-order symbol. The quantum equations rest in addition on the scalar response and the Clifford relations supplied in Paper III, and the law that selects the configuration is not derived. This is the one common origin shown among the relations examined (IV.09.P01).

Every relation is examined as a map $F$ between two descriptions. A reduced evolution exists exactly when equal images stay equal (IV.02.T02),

$$\exists\,V:\ F\,U=V\,F\quad\Longleftrightarrow\quad\big(\forall\,x,y:\ F(x)=F(y)\ \Rightarrow\ F(Ux)=F(Uy)\big),$$

and under a map that intertwines two evolutions and preserves a readout the readings agree at all times at which both evolutions are defined, while agreement of readings does not give intertwining (IV.02.T01, IV.02.X01). Two-way equivalences hold inside single models, families or branches; between branches the other relations shown are reductions under conditions, equalities of selected readings under shared inputs, and agreements to a tolerance. The mean force on a wave differs from the classical force at the mean place by at most $\frac M2\langle|x-\bar x|^2\rangle$, with $\bar x$ the mean place and $M$ a bound on the second derivative of the force (IV.03.T02). The mean amplitude of a field mode with a prescribed source obeys the classical equation, while states with the same mean amplitude can differ in energy (IV.03.C02, IV.09.T02). In finite dimension the limit of the time average agrees with the state of largest entropy with the same sector weights, for every preparation, exactly on the readings $A$ with $P_EAP_E=c_EP_E$ for every $E$ (IV.04.T01). For canonical preparations the statistical and the geometric account of the gravitational force give the same mean force, $\beta^{-1}\nabla\ln z=-\langle\varepsilon\rangle\nabla N$, a reformulation (IV.05.T01). The electric and the scalar static sector share one form and have opposite signs of interaction (IV.06.T01). Under aggregation the weight of a chain keeps its form, with the coupling given by $\tanh K_b=\tanh^bK$ (IV.07.C03), while a correlation averaged over unobserved couplings is in general not that of a model of the same form (IV.07.T02). A wave and its samples on a chain agree to a stated tolerance for a stated time (IV.08.T05).

The nine open questions are collected in IV.09.Q01; among them are a common origin of two branches as wholes, with their dynamics, the independent test of the two accounts of gravitation, and a renormalization map for the field models. Appendix B gives the full account of what is conditional and what is open.


## Statements, verification and the role of AI

### The numbered statements and how to read them

Each chapter opens with its equation, except chapter 9, whose principal result is a table, and shows at most three results. The section of Appendix A with the number of the chapter gives every statement in full, with its conditions, its proof or the place of the proof, and its formal declarations. The identifier of a numbered statement gives the paper, the chapter, a letter for its class (F an original form of the theory, D a definition, T a theorem, P a proposition, C a conditional theorem, I an input, H a choice, X an example or counterexample, N a numerical result, K a known result, Q an open question) and a number in the order of writing. The table of statements in the Supplemental Material gives for each its evidence and its state of formal verification. Where a statement restates a statement of Papers I to III, the identifier of the latter is given, and the restatement is not a new claim.

**Principal and supporting statements.** The four principal results rest on the following statements, which can be read first: for the common geometry, IV.01.T06; for the criterion for maps, IV.02.D01, IV.02.T01, IV.02.X01, IV.02.T08 and IV.02.T02; for the classification, IV.02.T06 and IV.09.P01; for the statements of difference, IV.09.T02 and IV.09.T03. The other numbered statements are supporting material: definitions, examples and counterexamples, statements of detail, and comparisons. A statement of detail holds within the range and under the conditions that it names; a comparison with an established result is a comparison of results within the domain stated, and does not decide between them.

### The sense in which the parts are one theory

The parts are stated in one language and related by maps that are examined by one criterion, with the kind of each relation recorded. As wholes, with their dynamics, they are not derived from one set of premises; one common origin is shown, for the objects named in IV.01.T06.

Chapters 4, 5, 6, 8 and 9 are partial: the section of Appendix A for each states what is proved and what remains open.

### Known results and existing work

The known results on which the comparisons rest, or which they recover, are named in the sections of Appendix A under *Known results*, with their references: the relations of Ehrenfest between quantum means and classical motion; coherent states and the mean field; the dilute limit of the quantum distributions; the equivalence of ensembles for a large reservoir; time averages and the state of largest entropy; entropic accounts of gravitation and the derivation of a field equation from horizons; decimation of a chain and the composition of changes of scale; sampling and aliasing. No priority is claimed for the results named as known; the tools of the proofs are standard (Jensen's functional equation for affine maps, Wiener's theorem on time averages, majorization under unital operations, that is, operations that preserve the identity, subspaces invariant under a group), and an elementary proof is given where it is short. What is offered as new is the common geometry of the kinematic transformations, the static gravitational geometry and the free quantum equations (IV.01.T06), the criterion applied in one form to every relation, with each relation placed in a stated class or recorded as having none, and the statements of difference with their premises.

### Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in brief written form and gave them to an AI system (Claude, Anthropic).

From these texts the AI system developed the detailed derivations under the author's direction and wrote the formal text. The literature was collected by both.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program of the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.


## Symbols of Paper IV

This table gives the principal symbols of the paper. The letters are those of Papers I to III. Several letters have more than one meaning; the chapters in which each meaning occurs are given, and each chapter states which meaning is intended.

| Symbol | Meaning | Chapters |
|---|---|---|
| $F$; $U_t$, $V_t$ | a map between two descriptions; the evolutions of the first and of the second. In section 10.1 $F=P_\lambda(Z)$ is the reading of a comparison $Z=\mathcal E_\lambda(AG,BG)$, and $\lambda$ a parameter of the two rules | 2, 10 |
| $O_1$, $O_2$ | readings of the two descriptions | 2 |
| $\varepsilon$, $\delta$, $L$ | a tolerance; the mesh of a set of samples, and in section 8.3 the half-width of a band; a Lipschitz constant (chapters 2, 3); in chapter 8 $L(\lambda)$ is the loss at the scale $\lambda$ | 2, 3, 8 |
| $P$; $P_E$, $d_E$ | a projection; the projection on the sector of the value $E$ of the generator and its dimension | 2, 4 |
| $\rho$, $\bar\rho_T$, $\bar\rho$, $\sigma$ | a preparation; its average over $[0,T]$; the limit of the average; the state of largest entropy with the weights $w_E=\mathrm{Tr}(\rho P_E)$ (chapter 4); $\rho_s$ is there the state at the starting time $s$. In chapters 5 and 6 $\sigma$ is the scalar of deformation, and in $r\cdot\sigma$ the Pauli matrices (2) | 4, 5, 6 |
| $M$ | the size of a counted reservoir (4); an ordered product of readings (4); a bound on the second derivative of a force (3); a real matrix of size two (7) | 3, 4, 7 |
| $k$, $n$ | quanta of the system and in all (4); elsewhere $k$ is a wave number and $n$ a number of particles or of quanta; in chapter 7 $k$ is also the parameter of a Gaussian weight, and in chapters 7 and 8 an integral weight of a scale action | 3, 4, 7, 8 |
| $\beta$, $T$ | inverse temperature and temperature; $T$ is also a time of observation (4, 8), the kernel of an aggregation (7) and the bijection of two readouts (8), and $\mathcal T_r$ is a map (7) | 3 to 5, 7, 8 |
| $a$ | the action constant of the quantum branch, denoted by $\hbar$ in the literature (1, 3, 8, 9; written $\hbar$ in section E.6); in section E.6, and as $a_1$, $a_2$ in the two-mode model, the lowering operator of a mode, elsewhere written $b$ (3, 9); the spacing of a chain (2, 8); the acceleration on a local horizon (5); a sample scale, with $b$ (8) | |
| $x=\beta(\epsilon-\mu)$; $n_F$, $n_c$, $n_B$ | the argument of the occupation laws ($\beta a\omega$ for the oscillator of IV.03.T06); the three laws | 3 |
| $\alpha$ | the mean of the lowering operator in a state | 3, 9 |
| $R$ | a positive semidefinite matrix of size two (2); the reading of a string (8) | 2, 8 |
| $\bar x$ | the mean place of a wave | 3 |
| $r$; $m$ | the vector of a state of two components and a direction of reading (2, 9); elsewhere $r$ is a ratio of scales or a radius, $m$ a mass; in Appendix A.1 (One model for the kinematic branch, the static gravitational branch and free quantum propagation) $m$ is also the length of the static family, $V$ the rate of place, $\mu$ the rest term and $u$, $v$ the two readings of the reciprocal action | |
| $N$; $\varepsilon$, $E_0$ | the clock rate at a place; the local energy reading of a body and its value at rest (1, 5). In chapter 4 $N$ is a number of steps; in chapter 7 an inverse transport | |
| $c_*$, $c_{\rm EM}$, $c_0$ | the kinematic constant; the wave rate $\sqrt{H/\rho_s}$ of the electromagnetic generator; the rate of a ray in the medium of chapter 6. They are not identified | 1, 3, 5, 6 |
| $H$ | a Hamiltonian or generator (2 to 4); the stiffness of the electromagnetic generator (3, 6) | |
| $\rho_s$, $\gamma$; $\mathbf a$, $\psi$; $\mathbf X$, $\mathbf Y$, $\mathbf E$, $\mathbf B$ | inertia and conversion constant of the generator; the generator and its scalar; its derived fields | 3, 6 |
| $K_s$, $g_m$, $\rho_m$; $\lambda$ | stiffness, coupling and density of matter of the scalar sector; the coefficient of the rate of a ray, $c_0e^{-\lambda\sigma}$ | 6 |
| $G_f$, $Q_f$; $\kappa$; $\sigma$ | the form of a configuration and its quadratic form on covectors; the scale frequency; the scale parameter of the reciprocal action (1). Elsewhere $\kappa$ is a coupling, a response or a coefficient, as stated at the place | |
| $A$ | the factor of lengths of a static pair (6); $1-2m/r$ in the static family (1) | |
| $K$ | the strength of a round source (5); the coupling of neighbours in a chain (7) | |
| $\omega(\mathbf k)$, $\omega_0$; $m$ | the frequency of a branch as a function of the wave number; its value at rest; the inertia read from it | 1 |
| $c$, $D$; $y=1/k$; $s$, $l$ | drift and diffusion of the Gaussian aggregation (in chapter 6 $D=\int\partial_\perp\sigma\,dl$, in chapter 8 a map from a discrete to a continuous description); its parameter; the interval and the logarithm of the factor of a change of scale (7). In chapter 3 $c$ is the coefficient of the source of a mode, in chapters 6 and 1 the constant of a branch, in chapters 2 and 8 the wave rate of a chain | |
| $g$, $\theta$ | a coupling; a phase $t/\hbar$ or $g\theta$ of the two-mode model. In chapter 4 $g$ is also the least distance between two distinct values of $E$ | 4, 7, 9 |
| $\eta$, $S$, $h$ | the parameter of a relative scale action; the arithmetic reading $\tfrac12\ln\lvert\det(h(M-1))\rvert$; the positive number $h$ in it (7). In section 7.1 $S$ is a functional, in chapters 2 to 5 the entropy, and in chapter 5 $\eta$ is the entropy per area of a horizon. In chapter 8 $h$ is the constant of a tensor in (H3) | 7, 8 |
| $F(r)$, $P_k$; $n_p$, $D(n)$ | a scale action and its projections; the exponents of a rational and their logarithmic sum | 7, 8 |


## References

### Literature

- Bell (1964) — J. S. Bell, On the Einstein Podolsky Rosen paradox, *Physics* 1 (1964) 195–200.
- Bloch (1946) — F. Bloch, Nuclear induction, *Physical Review* 70 (1946) 460–474.
- Bose (1924) — S. N. Bose, Plancks Gesetz und Lichtquantenhypothese, *Zeitschrift für Physik* 26 (1924) 178–181.
- de Broglie (1925) — L. de Broglie, Recherches sur la théorie des quanta, *Annales de Physique* (10) 3 (1925) 22–128.
- Busch (2008) — P. Busch, The time–energy uncertainty relation, chapter 3 of *Time in Quantum Mechanics*, vol. 1, 2nd ed., edited by J. G. Muga, R. Sala Mayato and Í. L. Egusquiza, Lecture Notes in Physics 734, Springer, Berlin, 2008.
- Clauser et al. (1969) — J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, Proposed experiment to test local hidden-variable theories, *Physical Review Letters* 23 (1969) 880–884.
- Deutsch (1991) — J. M. Deutsch, Quantum statistical mechanics in a closed system, *Physical Review A* 43 (1991) 2046–2049.
- Ehrenfest (1927) — P. Ehrenfest, Bemerkung über die angenäherte Gültigkeit der klassischen Mechanik innerhalb der Quantenmechanik, *Zeitschrift für Physik* 45 (1927) 455–457.
- Einstein (1924) — A. Einstein, Quantentheorie des einatomigen idealen Gases, *Sitzungsberichte der Preußischen Akademie der Wissenschaften* (Berlin, 1924) 261–267.
- Fermi (1926) — E. Fermi, Zur Quantelung des idealen einatomigen Gases, *Zeitschrift für Physik* 36 (1926) 902–912.
- Feynman, Morinigo and Wagner (1995) — R. P. Feynman, F. B. Morinigo and W. G. Wagner, *Feynman Lectures on Gravitation*, Addison-Wesley, Reading, 1995.
- Gibbs (1902) — J. W. Gibbs, *Elementary Principles in Statistical Mechanics*, Charles Scribner's Sons, New York, 1902.
- Glauber (1963) — R. J. Glauber, Coherent and incoherent states of the radiation field, *Physical Review* 131 (1963) 2766–2788.
- Gross and Wilczek (1973) — D. J. Gross and F. Wilczek, Ultraviolet behavior of non-Abelian gauge theories, *Physical Review Letters* 30 (1973) 1343–1346.
- Haag (1955) — R. Haag, On quantum field theories, *Matematisk-fysiske Meddelelser* 29 (12) (1955) 1–37.
- Hegerfeldt (1998) — G. C. Hegerfeldt, Instantaneous spreading and Einstein causality in quantum theory, *Annalen der Physik* (8) 7 (1998) 716–725.
- Hepp (1974) — K. Hepp, The classical limit for quantum mechanical correlation functions, *Communications in Mathematical Physics* 35 (1974) 265–277.
- Jacobson (1995) — T. Jacobson, Thermodynamics of spacetime: the Einstein equation of state, *Physical Review Letters* 75 (1995) 1260–1263.
- Jaynes (1957) — E. T. Jaynes, Information theory and statistical mechanics, *Physical Review* 106 (1957) 620–630.
- Kadanoff (1966) — L. P. Kadanoff, Scaling laws for Ising models near $T_c$, *Physics* 2 (1966) 263–272.
- The mathlib Community (2020) — The mathlib Community, The Lean mathematical library, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381.
- de Moura and Ullrich (2021) — L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, Springer, Cham, 2021, pp. 625–635.
- Nelson and Fisher (1975) — D. R. Nelson and M. E. Fisher, Soluble renormalization groups and scaling fields for low-dimensional Ising systems, *Annals of Physics* 91 (1975) 226–274.
- von Neumann (1929) — J. von Neumann, Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik, *Zeitschrift für Physik* 57 (1929) 30–70.
- OpenAI (2026) — OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, OpenAI Math Release preprint, edition of 14 December 2026, identifier OAI:Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026, https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf (preprint; its statements are cited and not verified here).
- Peters et al. (1999) — A. Peters, K. Y. Chung and S. Chu, Measurement of gravitational acceleration by dropping atoms, *Nature* 400 (1999) 849–852.
- Politzer (1973) — H. D. Politzer, Reliable perturbative results for strong interactions?, *Physical Review Letters* 30 (1973) 1346–1349.
- Rainville et al. (2005) — S. Rainville et al., A direct test of $E=mc^2$, *Nature* 438 (2005) 1096–1097.
- Ruelle (1969) — D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, New York, 1969.
- Schrödinger (1926b) — E. Schrödinger, Der stetige Übergang von der Mikro- zur Makromechanik, *Die Naturwissenschaften* 14 (1926) 664–666.
- Schüssler et al. (2020) — R. X. Schüssler et al., Detection of metastable electronic states by Penning trap mass spectrometry, *Nature* 581 (2020) 42–46.
- Shannon (1949) — C. E. Shannon, Communication in the presence of noise, *Proceedings of the IRE* 37 (1949) 10–21.
- Srednicki (1994) — M. Srednicki, Chaos and quantum thermalization, *Physical Review E* 50 (1994) 888–901.
- Teschl (2009) — G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99, American Mathematical Society, Providence, 2009.
- Uhlenbeck and Ornstein (1930) — G. E. Uhlenbeck and L. S. Ornstein, On the theory of the Brownian motion, *Physical Review* 36 (1930) 823–841.
- Verlinde (2011) — E. Verlinde, On the origin of gravity and the laws of Newton, *Journal of High Energy Physics* 04 (2011) 029.
- Wilson (1971) — K. G. Wilson, Renormalization group and critical phenomena. I. Renormalization group and the Kadanoff scaling picture, *Physical Review B* 4 (1971) 3174–3183.


## Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

### A.1 A common geometry for motion, gravitation and quantum fields

**Results used.** For Appendix A.1 (One model for the kinematic branch, the static gravitational branch and free quantum propagation) the chapter uses I.02.F01, I.02.F02, I.09.C01 to I.09.C03, I.10.T01; II.02.C01, II.02.T06, II.03.T06 to II.03.T08; III.02.T07, III.02.T11, III.06.C01, III.06.C02, III.06.C04, III.06.C05, III.06.T04. It uses the readings of a branch (I.08.D03, I.08.C01, I.08.X02), the relation $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (II.02.T05), the wave functional and its relation of frequency and wave number (III.02.C01, III.02.T02), the force on a charge (II.07.T01), free fall (II.03.T02), the vector of two components (III.01.T06), and the classes of quantum numbers (chapter 1 of Paper III).

**The question on mass.** The question examined is whether two branches have distinct masses, that is, for real masses, whether $|m_i-m_j|>0$ for some pair. An answer needs an independently calibrated mass reading that responds to the frequency at rest; a reading that does not respond to the level at rest gives none (IV.01.X01).

**Premises of this chapter.**

- *(Q1) A branch of modes* with a relation $\omega(\mathbf k)$ depending on $|\mathbf k|$ only, twice differentiable at rest with $\omega''(0)\ne0$, and an action constant $a\ne0$.
- *(Q2) The force rule* (input): the rate of change of $a\mathbf k$ is the force; the rate of place of a packet is $\nabla_{\mathbf k}\omega$.
- *(Q3) Calibration:* one action constant, one characteristic constant and one reference of energy for the branches compared.

**Known results.** The relation $\omega^2=\omega_0^2+c^2|\mathbf k|^2$ with an energy proportional to the frequency and a momentum proportional to the wave number is that of de Broglie (1925); the inertia read from the second derivative of the frequency at rest is the effective mass of band theory; the statement that free fall does not read the mass is the classical universality of free fall.

#### The readings and their constitutive relations

**IV.01.D01 (Definition, the readings; formal).**

| Reading | Taken from | Constitutive relation |
|---|---|---|
| phase | the argument of the wave, written $e^{-i\theta}$ | $d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x$: its rates in time and place are $\omega$ and $-\mathbf k$ |
| frequency and wave number | the rates of the phase | $E=a\omega$, $\mathbf p=a\mathbf k$ |
| charge | the rate of the wave number in a uniform electric field | $a\dot{\mathbf k}=q\mathbf E$ |
| mass (inertia at rest) | the acceleration of a packet at rest under a force | $m=a/\omega''(0)$ |
| rest energy | the frequency at rest | $E^{\rm rest}=a\,\omega(0)$, relative to a reference |
| a limiting rate $c$ | the limit of the rate of place at large wave numbers, where there is one; it is a bound only where no rate of place exceeds it | — |



None of these readings uses a relation between energy and mass. The mass is read as an inertia: by Q2, a force $\mathbf F$ changes the wave number at the rate $\mathbf F/a$, and the rate of place of a packet is $\nabla_{\mathbf k}\omega$; hence the acceleration of a packet at rest is $\omega''(0)\,\mathbf F/a$. *(Formal, for a relation in $|\mathbf k|$ alone with the derivative $u=\omega'$ and $u(0)=0$: that $\nabla_{\mathbf k}\omega=(u(|\mathbf k|)/|\mathbf k|)\,\mathbf k$, `radial_relation_gradient`; its derivative at rest and the acceleration, `radial_rate_of_place_derivative`, `rate_of_place_acceleration_at_rest`, `radial_acceleration_at_rest`; that $u(0)=0$ follows from Q1, by which $\omega$ is differentiable at $\mathbf k=0$ as a function of the vector, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable`.)*

**In the classes of the theory.** Frequency and wave number are readings tied to time and space: quantum characteristics of spacetime. Mass and rest energy are readings of the structure of matter. Charge is the coefficient of a coupling. The label of III.01.C03 and the weights of a scale action (III.01.C04) are further labels, of a representation; nothing in this chapter relates them to mass or charge.

#### Mass from a spectral value

**IV.01.C01 (Conditional theorem, the square-root branch; restates I.08.C01; formal).** *(Proof: as for I.08.C01.)* For $\omega=\sqrt{c^2|\mathbf k|^2+\Omega^2}$ with $\Omega>0$ and $c>0$, under Q2: the rate of place is $c^2\mathbf k/\omega$, of magnitude below $c$; $\omega''(0)=c^2/\Omega$; hence

$$m=\frac{a\,\Omega}{c^2},\qquad E^{\rm rest}=m\,c^2,$$

and with a reference $C$ of energy, $E^{\rm rest}=C+mc^2$. *(Formal: `inertia_at_rest`, `rest_energy_from_second_derivative`, `rest_energy_with_reference` along one direction; `rate_of_place_space`, `rate_gap_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit` in any dimension, with the derivative $c^2/\Omega$ of the rate of place at rest, `sqrt_branch_rate_derivative_at_rest`, and the acceleration, `rate_of_place_acceleration_at_rest`; $m=a\Omega/c^2$ and the rest energy, `sqrt_branch_mass`; the magnitude below $c$, `sqrt_branch_rate_norm_below`.)*

The square-root relation, multiplied by $a$, is the relativistic relation of energy and momentum; the result is a consequence of that input alone. It expresses the fact that one constant $c^2$ multiplies $|\mathbf k|^2$ at rest and at large wave numbers alike. The constant $c$ belongs to the branch.

**IV.01.T01 (Theorem, a pair of distinct masses with the spectral difference preserved; formal).** For two branches of the form of IV.01.C01 with one $a$ and one $c$ (Q3):

$$m_1-m_2=\frac{a\,(\Omega_1-\Omega_2)}{c^2},\qquad m_1\ne m_2\ \text{exactly when}\ \Omega_1\ne\Omega_2 .$$

The map $\Omega\mapsto a\Omega/c^2$ from spectral values at rest to masses is of first degree: it preserves every difference up to the factor $a/c^2$. Branches with equal $\Omega$ have equal mass and may differ in charge or in other labels: degeneracy is allowed. *(Formal: `mass_difference_from_readings`, `mass_difference_from_rest_energies`, `M4_iff_positive_difference`, `mass_difference_preserved`, `sqrt_branch_along_unit`, `norm_sq_along_unit`; the inertia $a\Omega/c^2$ of a branch from $\omega''(0)=c^2/\Omega$, `deriv2_omegaC_zero`, and in any dimension `sqrt_branch_rate_derivative_at_rest`; and the reading at rest, `rest_energy_with_reference`.)*

The question is thus answered by a conditional statement: *given* two branches of the square-root form with different frequencies at rest and a common calibration, there is a pair of distinct masses, read as inertias, and the difference of the masses is the difference of the spectral values times a constant. Inertia and frequency at rest are two readings of one assumed function $\omega(\mathbf k)$, and the preserved difference is the linearity of the map: the statement is a consequence of the assumed form of the branch. The existence of two such branches in the theory is not derived here; the two species are assumed.

**IV.01.X01 (Counterexample: a rest level that carries no mass; restates I.08.X02; formal).** For the branch of the wave functional, $a\omega=b|\mathbf k|^2+V$, with $a\ne0$, $b\ne0$, the inertia is $a^2/(2b)$ for every level $V$. Two species with one $a$, one $b$, a common reference of energy and different $V$ have different rest energies and the same mass. *(Formal in any dimension: `quadratic_branch_any_dimension`, and for a radial rate of place `radial_rate_of_place_derivative`; along one direction of the wave number, with the value $V/a$ at rest: `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`; the rest energies $V$, different exactly when the levels are, `quadratic_branch_rest_energies`.)*

The example illustrates a caution of the theory: an arbitrary level carries no rest-mass label by itself. A map from energies to masses must be a reading that responds to the structure — here, the curvature of the branch at rest — and not a relabelling of levels.

**IV.01.T02 (Theorem, the exact condition for $E^{\rm rest}=mc^2$; formal).** *(Proof: Appendix M.5.)* *Conditions.* The reference of the energy is zero, and $c>0$ is the limit of the rate of place at large wave numbers. With the readings of mass, rest energy and limiting rate of IV.01.D01, $E^{\rm rest}=mc^2$ holds exactly when $\omega(0)\,\omega''(0)=c^2$: this is a condition on the relation at rest and at large wave numbers only, and not on the range between them. That $\omega^2$ be of first degree in $|\mathbf k|^2$ is sufficient and not necessary: $\omega=1+\ln\cosh k$ has $\omega(0)=\omega''(0)=1$, a rate of place below one that tends to one, and a square that is not of first degree. *(Formal: the equivalence, `rest_energy_mass_iff`; the sufficiency, `first_degree_sufficient`, with the coefficient $c$ as the limit of the rate of place, `sqrt_branch_rate_tends_to_bound`, `sqrt_branch_rate_norm_tends_to_bound`; the example, with the bound and the limit of its rate, `softRelation_rate_below_one_tends`, `softRelation_sq_not_first_degree`, `softRelation_rate`, `softRelation_second`, `softRelation_rate_below`, `softRelation_gap_tends`, `softRelation_rest_relation`.)*

#### What a reading of energy does and does not fix

**IV.01.T03 (Theorem, the free zero and the lost sign; formal in part).** Let an energy $H$ be identified from a calibrated unitary group $e^{-itH/a}$. Adding a constant to $H$ shifts every level and changes no difference of levels: no zero of energy is fixed by the evolution of the rays (the group itself changes by a phase). The reading of second order, $-H^2/a^2$, is even in $H$ and does not distinguish $H$ from $-H$. *(Formal, on each level: `shift_leaves_gap`, `shift_is_phase_and_second_order_even`; for the eigenvectors of an operator $H$: `shift_moves_every_level`; for a bounded $H$ and its group: `shift_is_phase_of_group`, and that the rays do not change, `shift_leaves_rays`. For the group and the square of an unbounded $H$ by hand.)*

Hence a map to masses can preserve a spectral *difference*, whereas a spectral value needs a reference (Q3). For this reason the question is asked of a pair.

**IV.01.T04 (Theorem, free fall and the reading of mass; formal in part).** In a background of clock rates (premises G1 and G2 of Paper II: flat space, in which only the clock rate depends on the place; not the static configuration of IV.01.T06, in which the radial length changes too) the acceleration of a body does not contain its rest reading (II.03.T02). Hence free fall reads no mass: two species of different mass, with one common constant $c_*$, at the same place and with the same rate of place, have the same acceleration, and the pair of IV.01.T01 cannot be distinguished by free fall. Mass is read from the response to a known force that is not proportional to the mass, for example one force applied to each body at rest. In matrix form: bodies with different inertia $M$ and coupling $B$ and the same $M^{-1}B$ have the same acceleration. *(II.03.T02. Formal: the canonical equations from $H=N\varepsilon$, `free_fall_hamiltonian_gradients`; the acceleration, which does not contain the rest reading, `free_fall_acceleration_local`; `free_fall_universal_motion`, `free_fall_universal_motion_local`, `free_fall_universal`; the matrix form, `free_fall_criterion`; the application to the pair of IV.01.T01, `free_fall_does_not_distinguish_pair`. By reading: that mass is read from the response to a known force that is not proportional to the mass.)*

#### A discrete label with its continuous object

**IV.01.T05 (Theorem; restates III.01.T06 and map 11 of chapter 2; formal).** *(Proof: as for III.01.T06.)* For two components a pure state corresponds to exactly one unit direction, the one along which the two-valued reading is $+1$ with certainty, and the state as a whole corresponds one-to-one to a vector of length at most one, with evolution $\dot r=b\times r$ for the generator $\tfrac12b\cdot\sigma$. *(III.01.T06; IV.02.T06, map 11. Formal: `dirMatrix_bracket`, `direction_state`, `dirMatrix_injective`, `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_reading`, `state_rate` for the evolution, `projection_vector_unit` and `state_purity` for the pure states; `state_posSemidef_iff`, with `state_hermitian` and `state_trace`, that the matrix of $r$ is a state exactly for $\lvert r\rvert\le1$.)*

The theorem concerns the label of a representation. It says nothing about phase, frequency, charge or mass.

#### One model for the kinematic branch, the static gravitational branch and free quantum propagation

This subsection is the discussion of the results II.02.T06, II.03.T06 to II.03.T08, III.02.T11, III.06.C04, III.06.C05 and III.06.T04, with their consequence for quantum theory. The discussion without quantum theory is in the discussion of one geometric origin of the two branches in Appendix A.3 of Paper II, and is not repeated. Each assertion below carries its formula and the statement that supports it; the characterizations of the difficulties are those of the literature cited.

**IV.01.T06 (Theorem, the kinematic transformations, the static gravitational geometry and the free quantum equations from one model; formal in part).** Take the geometry of II.03.T06 on time, space and scale, with its two configurations (section E.11 gives the data), the reciprocal action of a change of scale of II.02.T06, and the phase of the model with its restriction to a configuration (I.10.T01). On each configuration let $G_f=c_*^2N_f^2\,dt^2-q_f$ and $Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta$. Then:

1. the hyperbolic transformations of the kinematic branch are the reciprocal action of scale, and the flat reference and the static gravitational family are the two configurations (II.03.T08);
2. the free scalar equation and the first-order equation, with the form $G_f$ of the configuration, are, under the premises F2 and F3 of Paper III, those of III.06.C01 and III.06.C02 on the flat configuration (in the Cartesian frame, with $c_*=1$) and their forms on the static family (III.06.C04, III.06.C05), the first-order equation there with the torsion-free metric connection of the frame, as III.06.C05 specifies;
3. on each configuration one quadratic form occurs three times: its temporal and radial part is preserved by the dual of the reciprocal action (II.03.T07), $Q_f$ is, up to its sign, the principal symbol of the scalar equation, and
$$\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I$$
for every covector $p$ (III.06.C05);
4. the covector of a wave on a configuration is identified with the restriction of the phase covector of the model, with the scale frequency: $\omega_{\rm eff}=\omega-\kappa f_t$, $k_{{\rm eff},i}=k_i+\kappa\,\partial_if$ (I.10.T01 and the remark after it), and a scale mode carries the factor $e^{i\kappa f}$ (III.06.T04).

*(Formal, in the statements named, whose conjunction the theorem is: for (1) `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`, `scale_configuration_profile`, and for the clock `scale_configuration_clock`; for (2) `static_scalar_coefficients`, and on the flat configuration `factorization_on_smooth_fields`, `smooth_first_order_solution_second_order`; for (3) `dual_reciprocal_form`, `frame_clifford_square`; for (4) `effective_dual_vector_on_graph`, `phase_factor_derivative`. By hand: the action and the scalar equation, the assembly of the static equation in four variables and the connection terms; and that $Q_f$ is the principal symbol.)*

**IV.01.P01 (Proposition, kinematics in spectral variables; assembled from the statements it cites).**

1. The two principles (I.02.F01, I.02.F02) are stated without a chart, a clock, a world line or a rate of place; time, space and scale are obtained under the conditions of I.09.C01 to I.09.C03.
2. The kinematic family is the action $u'=e^\sigma u$, $v'=e^{-\sigma}v$ on two readings; its parameter is a scale parameter, and the rate of place is the derived ratio $c_*\tanh\sigma$ (II.02.T06).
3. The basic quantities are the frequency, the wave number and the scale frequency, the components of the phase covector $(\omega,-\mathbf k,-\kappa)$ (I.10.T01).
4. The uncertainty relation holds in these variables, $\Delta x\,\Delta k\ge\tfrac12$ (III.02.T07 with $p=ak$), and is kept by every linear isometric correspondence that carries the two observables (III.02.T11 (4)).
5. For the rate laws $V=P/m$ and $V=c_*^2P/E$ and on the domains of III.02.T11, a rate of place determined exactly excludes a finite spread of place (III.02.T11 (3)).

*What a relativistic quantum equation uses of special relativity.* The free scalar equation $(c_*^{-2}\partial_t^2-\Delta+\mu^2)\phi=0$ and the first-order equation use the quadratic form $p_t^2/c_*^2-|\mathbf p|^2$ on phase covectors and a representation of its Clifford relations; these are the premises F2 and F3 of Paper III, chapter 6, with $\mu$ the rest term, from which III.06.C01 and III.06.C02 are derived, and the derivations use nothing else of special relativity.

*Special relativity takes exact kinematic quantities as basic, and this does not agree with the uncertainty relations.* The premise of the argument is the definition of a frame in special relativity by bodies at rest in it: each has a place and a rate of place equal to zero, both exact. For a branch with the rate $V=P/m$, $m>0$, and for the square-root branch with $c_*>0$ and a rest reading $\varepsilon_0>0$, with $a>0$ (III.02.T11),

$$\Delta Q\,\Delta V\ge\frac{a}{2m},\qquad\Delta Q\,\Delta V\ge\frac a2\Big\langle\frac{c_*^2\varepsilon_0^2}{E^3}\Big\rangle>0$$

where $Q$ is the place, $P$ the momentum, $V$ the rate of place and $m$ the inertia; in $A=1-2m/r$ below, $m$ is the length of II.03.C04. A rate determined exactly therefore excludes a finite spread of place: the body at rest by which a frame is defined is not described by any state of the quantum theory. A branch without a rest reading, or with another rate law, is outside this statement.

*The model does not make this presupposition.* By IV.01.P01 its kinematic family is defined by a scale parameter acting on readings, with no place or rate of a body in the definition; its basic quantities are the frequency and the wave number, the spectral variables of the quantum theory, with the scale frequency; the uncertainty relation is derived in them; and the two principles presuppose no fixed system of coordinates, the chart of II.03.T06 being that in which the data of one geometry are written.

*The model provides the geometric input of the quantum equations, and the same construction gives the equations on the gravitational configuration.* On the flat configuration, in the Cartesian frame and with $c_*=1$, the equations are those of III.06.C01 and III.06.C02. On the static family,

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0,\qquad A=1-\frac{2m}{r}$$

(III.06.C04), with the first-order equation of III.06.C05. The kinematic transformations, the static gravitational geometry and the free quantum equations, under F2 and F3 and with the connection of III.06.C05, are thus derived from one model and related by the identity of IV.01.T06 (3), valid for every covector. In the foundation of the quantum equations the definition of the kinematics by exact kinematic quantities is thus replaced by the action of a scale parameter on readings; the family of transformations and its invariant are kept, and are derived; the flat equations are recovered.

*A new element.* Two modes of scale frequencies $\kappa_1$, $\kappa_2$ carry on a configuration the relative factor $e^{i(\kappa_1-\kappa_2)f}$ (III.06.T04), which is one on the flat configuration, where $f=0$.

*The difficulties known in the literature*, see Busch (2008), Hegerfeldt (1998) and Haag (1955), fall into three classes.

<!-- caption: Difficulties of joining special relativity to quantum mechanics, and the model -->
| Difficulty | Class | Reason |
|---|---|---|
| time as a parameter, place as an operator | the premise is absent | the difficulty comes from the demand to treat time and place alike; in the model, under the conditions of I.09.C01 and I.09.C02, time is one ordered direction and space three directions, with distinct structures |
| strict localization and immediate spreading | the premise is absent | the contradiction is with one universal limiting speed; the constant $c_*$ is that of a branch (II.02.C01) |
| a frame defined by a body at rest | the premise is absent | III.02.T11; the family is defined by $\sigma$ acting on readings (II.02.T06) |
| the single-particle description | absent under a condition | for a free branch with a real spectral function the evolution $b(k)\mapsto e^{-it\omega(k)}b(k)$ of an amplitude keeps $\lvert b(k)\rvert$ at every $k$, hence the norm |
| the order of two measurements at a distance | absent under a condition | the condition is that the two operations commute, $MN=NM$; then the order does not enter, $\lVert MN\psi\rVert=\lVert NM\psi\rVert$ |
| the representation of the non-compact family on states; the theorem of Haag for interacting fields | further questions | not addressed by the results above |

In the first two rows no operator of time and no operator of place with further properties is constructed, and none is demanded. *(Formal, for the fourth row: `spectral_evolution_modulus`, and for the norm, the integral of $\lvert b(k)\rvert^2$, `evolved_amplitude_norm`.)*

*What the result does not address.* It does not address the law that selects the configuration, the action of matter on the geometry, or interacting fields.

#### The equations of chapter 1, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $m=a/\omega''(0)$ | Q1, Q2 |
| $m=a\Omega/c^2$, $E^{\rm rest}=mc^2$ | the square-root branch; no additive constant in the frequency |
| $m_1-m_2=a(\Omega_1-\Omega_2)/c^2$ | two such branches; Q3 |
| $E^{\rm rest}=mc^2$ | exactly when $\omega(0)\,\omega''(0)=c^2$; Q1, Q2; the reference of the energy zero |
| $(\gamma_f^\alpha p_\alpha)^2=Q_f(p)\,I$ | F3 of Paper III; the two configurations of II.03.T06; every covector $p$ |

**The three kinds of statement distinguished.** *Mathematical lemmas:* IV.01.C01, T01 to T06, X01. *Model choices:* the square-root branch; the force rule; a common calibration; two species; for IV.01.T06, the premises listed after the table of IV.09.P01. *Observational evidence:* none used; no mass of any particle is computed or compared; differences of masses are compared in Appendix O.

#### Conditions and open points of chapter 1

**Conditional.** The derivation of mass from the frequency at rest in the square-root branch is conditional (IV.01.C01).

**Representability alone.** This label (Appendix A.9) applies to the assignment of the readings to the classes of quantum numbers of the theory. A mapping identity does not establish a physical interpretation of mass.

**The kind of relation.** Between spectral values at rest and masses, in the square-root branch with a common calibration, there is an invertible correspondence of first degree; it is classed in chapter 9 as an equality of selected readings because it is a consequence of the assumed form of the branch. Outside that branch there is none in general (IV.01.X01).

**Not shown.**
- The law that selects the configuration of scale, the action of matter on the geometry, and interacting fields on a configuration.
- Two species derived and not assumed: why there are branches with different frequencies at rest.
- Phase, charge and mass read together in the branch that has the pair.
- A relation of the label of a representation, or of the weights of scale, to mass or charge.
- A mass gap: the question of this chapter concerns a distinct pair, not the exclusion of an interval of low energies.

### A.2 Existence of reduced dynamics

**The standing of the criterion.** The criterion is a way of examining a claimed relation. It is not a premise of the theory and adds no axiom to it.

**Results used.** The chapter uses results of Paper I, chapters 16 to 19, which are restated here with proofs. The particular maps use results of Papers II and III, each cited where it enters.

**Terms.** A *realization* consists of a set of states, an evolution on it, and readings with units. $F$ is a map of the states of one realization into those of another; $U_t$ and $V_t$ are the two evolutions; $O_1$ and $O_2$ are readings in common units.

**Known results.** The condition of IV.02.T02 is the classical condition for a map of states to carry a dynamics to a quotient. The vector of map 11 is that of Bloch (1946); the sampling of map 13 is that of Shannon (1949).

#### The criterion

**IV.02.T01 (Theorem, readings agree when the map intertwines the evolutions and preserves the readout; restates I.18.T01; formal).** If $F\,U_t=V_t\,F$ and $O_1=O_2\,F$, then $O_1\,U_t=O_2\,V_t\,F$ for every $t$ at which both evolutions are defined: the reading of the first description after its evolution equals the reading of the second after its evolution of the image.

*Proof.* $O_1U_t=O_2FU_t=O_2V_tF$. ∎ *(Formal: `readings_agree_of_compatible`, `readings_agree_iterate`.)*

**IV.02.X01 (Counterexample: the converse fails; restates I.18.X01; formal).** There are maps $F$, evolutions $U$, $V$ and readings $O_1$, $O_2$ on a set of four states with $O_1=O_2F$ and the readings in agreement after every number of steps, while $FU\ne VF$. For instance: states are pairs of bits; $F$ and $U$ are the identity; $V$ flips the second bit; both readings read the first bit. The two evolutions differ in a component that is not read. *(Formal: `compatible_not_of_readings_agree`.)*

Hence agreement of the chosen readings at all times does not show that the map intertwines the evolutions, and still less that the two descriptions are equivalent.

**IV.02.T08 (Theorem, a converse when the readings separate states; formal).** Let $O_2^\alpha$ be a family of readings of the second description that separates its states, and $O_1^\alpha=O_2^\alpha F$. If $O_1^\alpha U_t=O_2^\alpha V_tF$ for every $\alpha$, then $FU_t=V_tF$.

*Proof.* $O_2^\alpha(FU_tx)=O_1^\alpha(U_tx)=O_2^\alpha(V_tFx)$ for every $\alpha$, and the family separates. ∎ *(Formal: `intertwines_of_separating`.)*

The separation of states is exactly what fails in the counterexample, where one component is not read by any reading.

**IV.02.D01 (Definition, the kinds of relation).** For a map $F$ with the two hypotheses of IV.02.T01:

- a *reduction* when $F$ is not one-to-one: several states of the first description have one image;
- an *embedding* when $F$ is one-to-one and not onto;
- a *two-way equivalence* when there is a map $G$ back with $GF$ and $FG$ the identity on the specified structures, or on declared classes of states that no admitted reading separates, and $G$ satisfies the two hypotheses as well.

Where classes are declared, *one-to-one* and *onto* are said of the map of the classes. Apart from these, a relation is an *equality of selected readings* when only the conclusion of IV.02.T01 is known, for the readings named, with or without a map of states. Where no evolution is involved (a change of coordinates, a reading, a comparison of formulas) the same words are used for the map alone, and the table says so in the column on the evolution. The same convention applies where an evolution is involved but is shown not to be carried by the map; the word then refers to the map of data only.

Without a shared parameter of time the same definitions are used with explicitly paired transformations in place of $U_t$, $V_t$.

**IV.02.T02 (Theorem, when a reduced evolution exists; restates I.16.T01, I.16.T02; formal).** Let $F$ be onto. A map $V$ with $FU=VF$ exists exactly when $F(x)=F(y)$ implies $F(Ux)=F(Uy)$; it is then unique, and for a family $U_t$ that composes, the $V_t$ compose. A single pair of states whose images are equal before the evolution and different after it shows that no reduced evolution exists.

*Proof.* Define $V(F(x))=F(Ux)$; the condition says this is well defined, and it is necessary because $V(F(x))$ depends on $F(x)$ only. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `no_reduced_evolution_of_distinguishing_pair`; `factor_unique`, `reduced_family_composes`, by which at each $t$ the reduced map is the one of the family, so that the $V_t$ compose.)*

**IV.02.T03 (Theorem, a compression; restates I.18.T02; formal).** For an orthogonal projection $P$ and a unitary group $U(t)$: the compressed evolution $PU(t)P$ preserves the norm of every vector of the range of $P$ at all times of both signs exactly when $P$ commutes with every $U(t)$. *(Proof: Appendix M.5. Formal: `compression_iff_commutes`.)*

**IV.02.T04 (Theorem, the mean as a map; restates I.17.T02, I.18.T03; formal).** A map $f$ of the line satisfies $f(\text{mean})=\text{mean of }f$ for all distributions on two points exactly when it is affine (of degree at most one, constants included). So the map "take the mean" commutes with a law applied to every member only for affine laws. *(Proof: Appendix M.5. Formal: `mean_commutes_iff_affine`.)*

#### Agreement to a tolerance

**IV.02.D02 (Definition).** Two descriptions *agree to the tolerance $\varepsilon$ on a domain* for a reading when, for every preparation of the domain, the two readings differ by at most $\varepsilon$; the relation is also called *indistinguishability at finite resolution*. The preparations, the protocols, the range of scales and the tolerance are fixed in advance. Differences between models, uncertainties of measurement and residuals of data are reported separately; a result that has not been tested is labelled a prediction.

**IV.02.T05 (Theorem, what agreement to a tolerance gives; restates I.19.T01, I.19.T02; formal).** Agreement to tolerance zero on a domain is equality of the readings there; a two-way equivalence implies it, but it can hold without one. Agreement says nothing outside the domain. Agreements compose, and their tolerances add, when the second agreement holds on the image of the first domain. If the first set of states carries a distance, $O_1$ and $O_2\circ F$ are Lipschitz with constant $L$ on a set containing the domain and the samples, and every point of the domain is within $\delta$ of a sample, agreement to $\varepsilon$ on a set of samples of mesh $\delta$ becomes agreement to $\varepsilon+2L\delta$ on the domain. *(Proof: Appendix M.5. Formal: `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `exact_agreement_no_bijection`; the passage from samples as stated, with the Lipschitz bounds on a set: `agree_of_net_on`.)*

#### The criterion applied to actual maps

**IV.02.T06 (Theorem, thirteen maps examined by four items, domain, evolution, inverse and loss; formal in part, for the items named as evidence).**

| Map | Domain | Preserves the evolution | Inverse | Loss (an example) | Kind | Evidence |
|---|---|---|---|---|---|---|
| 1. the projection that forgets the scale, $(x,s)\mapsto x$ | states with a scale | exactly when equal projections stay equal (IV.02.T02) | none | for $\dot x=-ax+bs$, $\dot s=-cs$: with $b\ne0$, two states with the same $x$ and different $s$ have different $x$ afterwards | reduction; none where the condition fails | I.16; `reduced_evolution_iff`; the example, `forgotten_scale_separates`, `forgotten_scale_no_reduced_evolution` |
| 2. a positive matrix of size two $\mapsto$ its readings $(x,s)$ | positive matrices $R\ne0$ of size two | — (a change of coordinates) | yes, exactly | none | two-way | (In the domain, with $r=\sqrt{\mathrm{Tr}\,R^2}$ and $Q=R/r$, so that $\mathrm{Tr}\,Q^2=1$; $x$ the traceless part of $Q$, with $\mathrm{Tr}\,x^2\le\tfrac12$ on the positive forms (I.09.P01); $s$ the logarithm of the size.) I.09.T02; `model_inverse`, `model_readings_inverted`, `model_posSemidef_two_iff` for real matrices; `model_form_complex`, `model_readings_inverted_complex`, `model_domain_two_matrix`, `traceless_selfAdjoint_two_form` for complex ones |
| 3. data of the deformation theory $\mapsto$ a lift with a scale | metric and clock data on a slice | not examined | a right inverse of the reduction; not unique | what happens off the slice is not fixed | embedding, with a free choice | I.11.T03; `lift_recovers_metric`, `lift_not_unique` |
| 4. continuum fields $\mapsto$ two modes, the projection on the space $S$ spanned by the occupation vectors of two modes | states of the continuum | only if $S$ is invariant; no single mode is kept by the free evolution with $h_0=\epsilon+\kappa(-\Delta)^s$, $\kappa\ne0$, $s>0$, on the whole space $\mathbb R^d$, $d\ge1$ | none | the channels outside the two modes; for the two lowest modes $\phi_0$, $\phi_1$ of a harmonic oscillator on the line, with $u=v=\phi_0$ the mode kept for each species and a constant weight $w$, the channel $00\to11$ has the strength $w\int\phi_0^2\phi_1^2=g_{\rm eff}/2$ (by the Gaussian integrals; the factor depends on the modes) | no exact reduction; on the span the matrix elements of the compressed evolution and of the two-mode model agree to first order in time, for modes in the form domain | III.10.T02; `compression_iff_commutes`, `no_invariant_single_mode`, `no_mode_kept_by_free_evolution` in the variable of the Fourier transform, `offdiagonal_half_overlap` |
| 5. a wave $\mapsto$ its mean place and momentum | wave functions with finite means of place, momentum and force, on a domain on which the equations of the means hold | exactly for forces of first degree and, for continuous forces on a domain that contains every smooth normalized wave of compact support, only for these (Appendix M.3); otherwise within a bound (chapter 3) | none | the width: under a force not of first degree two waves with the same means and different widths can have different means afterwards | reduction for first degree | IV.02.T04; chapter 3; `first_degree_of_two_point_means` for the means over two points; `bump_mean_force_tendsto`, `two_point_means_of_bumps`, `first_degree_of_bump_means` for the limit of small widths |
| 6. a state of a field mode $\mapsto$ its mean amplitude | states of one mode with a finite mean amplitude, under the conditions of IV.03.C02 | for every evolution of that mode that is linear in its operators, with a prescribed drive; when modes mix, only for the mean amplitudes together of a set of modes that are coupled to no mode outside the set | none | the number of quanta beyond the mean field | reduction | chapter 3 |
| 7. the occupation law of a mode $\mapsto$ its dilute form | $e^{-x}$ small | — (formulas, not evolutions) | none: three laws, one image | the second order, a product of two occupations | indistinguishability at finite resolution | III.08.C01; IV.03.T05 |
| 8. system with reservoir $\mapsto$ the system alone | all joint states, the step beginning with a reset of the reservoir | if before each step the reservoir is in its Gibbs weights and uncorrelated (a sufficient condition; an evolution that is a product also reduces); the joint evolution need not keep this, so it is a model with a fresh reservoir at each step | none | the correlations | reduction in that model only | II.10.C02; III.04.T06 |
| 9. a branch of modes $\mapsto$ its frequency at rest, inertia and rest energy | branches $\omega(\mathbf k)$, with $a$, $c$ and the reference of energy fixed; the charge is no reading of $\omega(\mathbf k)$ | — (a reading) | on the square-root branch | off it the readings do not fix the branch: $1+\lvert\mathbf k\rvert^2$ and $1+\lvert\mathbf k\rvert^2+\lvert\mathbf k\rvert^4$ have the same ones; nor is the rest level recovered from the inertia | invertible on one branch; an equality of selected readings (chapter 9), because the result is a consequence of the assumed form | I.08.C01 |
| 10. the field in a background of deformation $\mapsto$ the field with uniform coefficients | pairs of a field and a scalar of deformation, the scalar being forgotten | when the gradient and the rate of the scalar vanish, or the coefficients do not depend on the scalar, the coefficients having one common value on the domain | none | the exchange terms of energy and momentum | reduction under that condition | II.07.C02 |
| 11. a state of two components $\mapsto$ the vector of its three readings | Hermitian matrices of trace one and size two | exactly: $\dot r=b\times r$ for the generator $\tfrac12b\cdot\sigma$ | yes | none for one system; for a pair, the correlations | two-way for one system | `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_rate`, `state_posSemidef_iff`, `state_reading`, `pair_marginals_equal`, `pair_correlation_differs` |
| 12. a point of a finite set $\mapsto$ the weights concentrated on it | all points; any step | exactly | on the image only | none in this direction; for a set of more than one point a mixture is the weights of no point | embedding, for a set of more than one point | `push_point`, `point_reading`, `point_criterion`, `point_injective`, `mixture_not_point` |
| 13. a wave on the line $\mapsto$ its samples on a chain of spacing $a$ | waves $\cos kx$; the sites are $x_n=na$, $n$ an integer | approximately: the eigenvalue of minus the second difference divided by $a^2$ differs from $k^2$ by at most $k^4a^2/12$, and by zero for no $k\ne0$ | on the first band $0\le ka\le\pi$ | wave numbers $k$ and $k+2\pi/a$ have the same samples | agreement to a tolerance for a stated time | `sample_second_difference`, `chain_symbol_bound`, `chain_symbol_strict`, `standing_wave_chain_bound`, `sampling_injective`, `sampling_alias` |



Three of the entries are worked out here; the others are treated in the chapters cited.

*Map 11.* For a real vector $r$ put $\rho(r)=\tfrac12(1+r\cdot\sigma)$, and for a matrix $r(\rho)_k=\mathrm{Re}\,\mathrm{Tr}(\rho\sigma_k)$. Then $r(\rho(r))=r$ and $\rho(r(\rho))=\rho$; $\rho(r)$ is positive semidefinite exactly when $|r|\le1$, because its trace is one and its determinant is $\tfrac14(1-|r|^2)$. The evolution $-i[\tfrac12b\cdot\sigma,\rho(r)]=\tfrac12(b\times r)\cdot\sigma$ is the turning of $r$ about $b$. Every traceless reading is a scalar product, $\mathrm{Tr}(\rho(r)\,m\cdot\sigma)=r\cdot m$, to which a multiple $q$ of the identity adds the constant $q$. But the square of a reading is not carried to the square of its value: $\mathrm{Tr}(\rho\,(m\cdot\sigma)^2)=|m|^2\ne(r\cdot m)^2$ in general. So the vector is not a state in which the readings have definite values: if $r\cdot m$ is read as the value of the quantity, its square is not the value of the squared quantity. A classical variable with a spread also has a mean square different from the square of its mean, so this alone does not separate the two-component system from every classical model; it shows only that the map is a change of coordinates of one system together with its readings of first degree. *(Formal: `state_posSemidef_iff`, `state_trace`, `state_det`, `state_reading`, the square of the matrix $m\cdot\sigma$, `dirMatrix_sq`, and the mean of the square, `state_square_reading`.)*

*Map 12.* This is the finite form of the relation of a deterministic and a statistical description of one step: $f_*\delta_x=\delta_{f(x)}$ and $\sum_y\delta_x(y)g(y)=g(x)$ are the two hypotheses of IV.02.T01.

*Map 13.* $\cos k(x+a)+\cos k(x-a)-2\cos kx=-2(1-\cos ka)\cos kx$, and $0\le k^2-2(1-\cos ka)/a^2\le k^4a^2/12$, strictly positive for $k\ne0$. For $\ddot u=c^2u''$ on the line and its chain, a standing wave started at rest and the chain started from its samples at rest differ at the sites by at most $t\,c\,|k|^3a^2/24$: for a tolerance $\varepsilon$ fixed in advance they agree for $0\le t\le24\varepsilon/(c|k|^3a^2)$ (for $k=0$, at all times). *(Formal: `sample_second_difference`, `chain_symbol_bound`, `chain_symbol_strict`; the frequency and the solution of the chain, `chainFrequency_sq`, `chain_solution`; the bound in time, `standing_wave_chain_bound`.)*

**IV.02.T07 (Theorem, from a statistical state to its thermal readings; formal).** *(Proof: Appendix M.5.)* Let $F$ send a state on finitely many levels to the pair (mean energy, entropy).

1. On the Gibbs family of given levels, not all equal, with $\beta$ ranging over all real numbers, the mean energy alone is one-to-one; its values fill the open interval between the least and the greatest level; every evolution of the family induces one of the reading; and, when the levels are also moved, $\dot S=\beta\,(\dot U-\sum_ip_i\dot E_i)$.
2. On all states with three levels or more there is no inverse, whatever the levels (some direction $v\ne0$ has $\sum_iv_i=0$ and $\sum_iv_iE_i=0$; on the segment of states through the uniform state in this direction the mean energy is constant and the entropy is continuous and largest at the uniform state, which lies inside the segment, so the entropy takes equal values at two points, one on each side of it). For example, on the levels $0,1,2,3$ the weights $(3,1,2,4)/10$ and $(1,3,4,2)/10$ have the same mean energy $17/10$ and the same entropy. Under the exchange of the weights of the first two levels their mean energies become $19/10$ and $15/10$, so no evolution of the pair exists for that step.

*(Formal: `variance_pos`, `mean_energy_strictAnti`, `beta_of_mean_energy`, `gibbs_reading_induces_evolution`, `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `gibbs_energy_rate`; that every value in the open interval is attained and no other, `existsUnique_beta_of_mean_energy`, `gibbs_mean_energy_strictly_between`; the relation of the rates for every $\beta$, zero included, `gibbs_thermal_relation_every_parameter`, from the rate of the entropy, `gibbs_entropy_rate`, and that of the mean energy, `energy_differential_split`, and for $\beta\ne0$ also `gibbs_thermal_relation`; the absence of an inverse, `thermal_reading_no_inverse`; the values $17/10$, $19/10$ and $15/10$ of the example, `thermal_example_mean_energies`.)*

This is a map from a state to readings defined from it. It is not an equivalence of the statistical and the thermodynamic branch: thermodynamics has macroscopic variables with their own postulates of contact and exchange (Paper II, chapter 10).

#### The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $O_1U_t=O_2V_tF$ | where both evolutions are defined; $FU_t=V_tF$; $O_1=O_2F$ |
| a reduced evolution exists | exactly when equal images stay equal |
| agreement to $\varepsilon$ | on the domain fixed in advance; nothing is claimed elsewhere |

#### Conditions and open points of chapter 2

**What the table shows.** Of the thirteen maps, two are two-way (2; 11 for one system), one is invertible on one assumed branch (9), two are embeddings (3, 12), two are agreements to a stated order or tolerance (7, 13), one is not an exact reduction (4), and the remaining five (1, 5, 6, 8, 10) are reductions that hold under a stated condition. No map between two *branches* of physics in the table is a two-way equivalence.

**Not shown.**
- A map between every pair of branches: the studies of chapters 1 and 3 to 8 take selected pairs.
- Electromagnetism and quantum fields beyond the mean field.
- The conditional branch of gravitation against the quantum branch, beyond the free equations of IV.01.T06.

### A.3 Classical motion and fields from quantum means

**Results used.** The chapter uses, from Paper III, the equations of the means (III.02.T05), the mode operators (III.05.T05), the occupation distributions (III.08.C01), density matrices (III.03.T01) and the bound for commuting readings (III.04.T05); from Paper II, the equation of motion (II.05.T01), the field equations and the energy of the field (II.06.C01, II.06.T06) and the Gibbs weights (II.08.C01); the reading of energy at two places and the matching condition (II.03.T04, II.02.C03); from Paper I, the classical sum in a shared diagonal basis and its limitation (I.15.T08, I.15.X01); and the criterion of chapter 2.

**The shared part.** One statement is common to the four comparisons of this chapter (motion, fields, statistics, deformation) and is given first.

**Known results.** The relations between quantum means and the classical motion (IV.03.T02) are those of Ehrenfest (1927); bounds of the kind of IV.03.C01 on the distance from the classical trajectory are known in many forms, see Hepp (1974). The states for which the remainder of IV.03.T04 vanishes are the coherent states of Schrödinger (1926b) and Glauber (1963). The three occupation laws (IV.03.T05, IV.03.T06) are those of Bose (1924), Einstein (1924) and Fermi (1926) with the classical dilute limit. The bound cited for joint distributions is that of Clauser et al. (1969), after Bell (1964).

#### Where quantum and classical expectations coincide

**IV.03.T01 (Theorem, trace expectations and classical sums in a shared diagonal basis; restates I.15.T08; formal).** In finite dimension, if a quantity $Q$ and a state $\rho$ are diagonal in one orthonormal basis, with entries $q_i$ and $p_i$, then

$$\mathrm{Tr}(\rho\,Q)=\sum_ip_iq_i,$$

and the same holds for every function of $Q$. *(Formal: `shared_basis_expectation`.)*

**IV.03.X01 (Counterexample: the limitation without commutation; restates I.15.X01; formal).** For the state $\mathrm{diag}(1,0)$ and the quantity with rows $(0,1)$, $(1,0)$, which do not commute: the expectation of the quantity equals the sum of weights times diagonal entries (both are zero), but for its square the expectation is $1$ and the sum of weights times squared diagonal entries is $0$. *(Formal: `noncommuting_expectation_example`.)*

For one quantity $Q$ the classical form is always available: with $p(q)=\mathrm{Tr}(\rho E_q)$ the weights of its values, $\mathrm{Tr}(\rho f(Q))=\sum_qp(q)f(q)$ for every $f$, whether or not $Q$ commutes with $\rho$ (formal in finite dimension: `spectral_weights_read_functions`; where $Q$ has a continuous spectrum the sum is replaced by the integral $\int f\,d\mu_\rho$ over the measure $\mu_\rho(B)=\mathrm{Tr}(\rho E_Q(B))$, with $E_Q$ the spectral projections of $Q$ and $f$ integrable for $\mu_\rho$). What needs a shared basis is the use of the *eigenvalues of the state* as the weights with the diagonal entries of $Q$ as values: in an eigenbasis of $\rho$, and in infinite dimension under the conditions of IV.09.T03 (7), $\mathrm{Tr}(\rho Q^2)-\sum_ip_iQ_{ii}^2=\sum_ip_i\sum_{j\ne i}|Q_{ij}|^2$, which vanishes only if $Q$ commutes with $\rho$ (formal in finite dimension: `eigenvalue_weights_identity`, and for positive eigenvalues `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`; for a bounded $Q$ in any dimension, for each vector of the eigenbasis `eigenvalue_weights_identity_hilbert`, `eigenvalue_weights_zero_iff_hilbert`, and for the sum with positive weights $p_i$ `eigenvalue_weights_weighted_zero_iff_hilbert`, `diagonal_iff_commutes_hilbert`; by hand: that this sum is the trace in infinite dimension, an unbounded $Q$, and the case of eigenvalues zero). For two quantities that do not commute, the product of their two distributions gives every function of each; what can fail is a joint distribution that also gives the expectations of their products and of quantities built from several such pairs (III.04.T05 is a bound that any such joint distribution implies and that is exceeded). The four comparisons below are four ways of proceeding in view of this limitation.

#### Quantum motion and classical mechanics

*Readings compared:* the mean place $\langle x\rangle$, the mean momentum $\langle p\rangle$, and the trajectory of the means, against a classical trajectory with the same initial place and momentum.

**IV.03.T02 (Theorem, the error of the mean force; formal in part).** For a wave with mean place $\bar x=\langle x\rangle$ in a force $F$, in any dimension, on a domain on which the equation of the means III.02.T05 holds (in particular without a flux of momentum at a boundary): $\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle$, and

$$\big|\langle F(x)\rangle-F(\bar x)\big|\le\frac M2\,\big\langle|x-\bar x|^2\big\rangle$$

whenever the second derivative of $F$, as a bilinear map, is bounded in norm by $M$ on the whole space, or on a convex region that carries the wave, and the second moment is finite. For a force of first degree the error is zero. For a term $x^3$ in one dimension the error is exactly $3\bar x\sigma^2+\mu_3$, with $\sigma^2$, $\mu_3$ the second and third central moments, both finite.

*Proof.* Taylor's formula with remainder about $\bar x$: $F(x)=F(\bar x)+F'(\bar x)(x-\bar x)+R$ with $|R|\le\frac M2|x-\bar x|^2$; the mean of the middle term is zero. For the cubic, $\langle x^3\rangle=\bar x^3+3\bar x\sigma^2+\mu_3$. ∎ *(Formal: `ehrenfest_rates`, `mean_force_error`, `mean_force_error_vec`, `affine_force_exact`, `cubic_force_mean`, for finitely many weighted points; for a wave, that is, for a probability measure, `mean_force_error_measure`, `first_degree_force_exact_measure`, `cubic_force_mean_measure`, with the remainder of Taylor's formula, `second_order_remainder_bound`; the rate of a mean from a commutator on a common invariant domain, `mean_rate_from_commutator`, and $\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle$ from the commutator of the energy with the momentum, `mean_momentum_rate`; this commutator for the energy operator of the wave (`waveEnergy`, `waveMomentum`), on smooth waves and for a potential of class $C^1$, `wave_energy_momentum_commutator`. By hand: the bound on a convex region in place of the whole space, by the same formula; a common domain of the wave on which the energy is symmetric, and the differentiability of $\hat p\psi$ in the time there.)*

The figure below shows the growth of the bound and illustrates the statement that follows.

<!-- figure: trajectory_bound -->

**IV.03.C01 (Conditional theorem, the distance of the mean trajectory from the classical one; formal).** If, moreover, $m>0$ and $F$ is Lipschitz with a constant $L>0$ on a region containing the mean place and the classical trajectory, $m\,d\langle x\rangle/dt=\langle p\rangle$, the mean and the classical trajectory start with the same place and momentum, and the error of IV.03.T02 stays below $\varepsilon$ up to the time $t$, then

$$\big|\langle x\rangle(t)-x_{\rm cl}(t)\big|\le\frac\varepsilon L\Big(\cosh\big(\sqrt{L/m}\,t\big)-1\Big),\qquad\big|\langle p\rangle(t)-p_{\rm cl}(t)\big|\le\varepsilon\sqrt{m/L}\,\sinh\big(\sqrt{L/m}\,t\big).$$

*Proof.* The difference $\delta=\langle x\rangle-x_{\rm cl}$ satisfies $m\ddot\delta=\big(F(\langle x\rangle)-F(x_{\rm cl})\big)+e(t)$ with $|e|\le\varepsilon$ and $\delta(0)=\dot\delta(0)=0$, so $m|\ddot\delta|\le L|\delta|+\varepsilon$; the comparison equation $m\ddot y=Ly+\varepsilon$ with zero data has the solution displayed, and $|\delta|\le y$. ∎ *(Formal: the solution of the comparison equation, `comparison_solution`; the comparison, `comparison_bound`; the statement, `mean_trajectory_distance`.)*

*The map and its kind.* The map of chapter 2 (map 5) from a wave to its mean place and momentum is a reduction for forces of first degree and, on a domain that contains every smooth normalized wave of compact support, for no other continuous force. Otherwise the correspondence is an inequality with a stated error. The bound is a posteriori: $\varepsilon$ depends on the width of the wave along the motion, which the classical side does not have. *Failure condition:* the factor $\cosh(\sqrt{L/m}\,t)-1$ is $2.8$, $73$, $1.1\cdot10^4$ at $\sqrt{L/m}\,t=2,5,10$: the bound is useful only for short times or small $\varepsilon$. *Limitation:* the mean of a force that is not of first degree can differ from the force at the mean place; IV.03.T02 concerns this difference.

#### Quantum fields and classical electromagnetism

*Readings compared:* modes, the mean field, the energy, and the fluctuations.

*Conditions.* The field is taken in a periodic box of volume $V$, with uniform constant coefficients $\rho_s$, $H$, no charge density, a prescribed transverse source with zero mean over the box, and finitely many modes. *Input.* Each mode of the field is assumed to carry a lowering operator $b$ and a raising operator $b^\dagger$ with the relations of III.05.T05 (written $a$, $a^\dagger$ there and in section E.6; here $a$ is the action constant) and the energy below. This assumption is an addition: the joint construction of wave and field in Paper II, chapter 7 (II.07.C01) is not a quantization of the field.

**IV.03.T03 (Theorem, the modes of the classical field; formal in part).** *(Proof: Appendix M.5.)* *Conditions.* $\rho_s>0$, $H>0$; $\mathbf k_j\ne0$; the modes are distinct and orthonormal; the source lies in the span of the modes kept (for a source with a part outside it the equations below are those of the projection on the span, and the field equation is not solved). In the representation with $\psi=0$, the generator $\mathbf a=\sum_jq_j(t)\,\mathbf e_j\sqrt{2/V}\,s_j(\mathbf x)$, with $s_j$ the cosine or sine of $\mathbf k_j\cdot\mathbf x$ and $\mathbf e_j\perp\mathbf k_j$, solves the four field equations of II.06.C01 exactly when each coordinate obeys

$$\rho_s\ddot q=-H|\mathbf k|^2q+\gamma\,c(t):$$

an oscillator of frequency $\omega=|\mathbf k|\sqrt{H/\rho_s}$ driven by the coefficient $c$ of the source $\mathbf J_{\rm eff}$ (section E.3). The field energy is $\sum_j\big(\tfrac{\rho_s}2\dot q_j^2+\tfrac{\rho_s}2\omega_j^2q_j^2\big)=\sum_ja\,\omega_j|\alpha_j|^2$ with $\alpha=(\rho_s\omega q+i\rho_s\dot q)/\sqrt{2\rho_s\omega a}$ for an action constant $a>0$, and $i\dot\alpha=\omega\alpha-\gamma c/\sqrt{2\rho_s\omega a}$. *(Formal: `mode_equation`, `mode_energy`, `energy_of_modes`; the reduction of the field equations and of the field energy to the modes is by hand.)*

**IV.03.C02 (Conditional theorem, the mean field of a state obeys the classical equations; under the input on the modes; formal in part).** For the energy $a\omega\,b^\dagger b-\gamma c\,(b+b^\dagger)\sqrt{a/2\rho_s\omega}$ of each mode and any state with finite mean amplitudes, on a domain on which the equation of the means III.02.T05 holds, the mean amplitude $\langle b\rangle$ obeys the equation of $\alpha$ in IV.03.T03. So the mean field obeys the field equations of Paper II with the same prescribed source. *(The equation of the mean is linear in the mode operators: III.02.T05 for a force of first degree.)* *(Formal, for a vector state: the commutator for one mode, `lowering_commutator`; the rate of a mean from a commutator, `mean_rate_from_commutator`; the equation of the mean amplitude, for one mode, `mean_amplitude_equation`, and for finitely many modes together with the relations of III.05.T05, `mean_amplitude_equation_several_modes`. By hand: a density matrix, and the field equations.)*

**IV.03.T04 (Theorem, the energy of a state against the energy of its mean field; formal in part).** *Conditions.* The state has a finite mean number of quanta in each mode kept; the expectation of the number is read as a quadratic form. The energy of a mode is taken as $a\omega\,(b^\dagger b+\tfrac12)$, the form $\tfrac12\rho_s\dot q^2+\tfrac12\rho_s\omega^2q^2$ of its coordinate; where a statement of this paper writes $a\omega\,b^\dagger b$, the constant is omitted. For one mode in a vector state $\psi$ of unit norm (for a density matrix the remainder is $\mathrm{Tr}\,\rho\,(b-\alpha)^\dagger(b-\alpha)$, zero exactly for the projection on one eigenvector, in the representation with one state without quanta): $\langle b^\dagger b\rangle=|\langle b\rangle|^2+\lVert(b-\langle b\rangle)\psi\rVert^2$. Hence for finitely many modes the field energy of a state is

$$U[\text{mean field}]+\sum_ja\omega_j\,r_j+\sum_j\tfrac12a\omega_j,\qquad r_j=\lVert(b_j-\alpha_j)\psi\rVert^2\ge0,$$

and $r_j=0$ for all $j$ exactly when the state is a joint eigenvector of the lowering operators. In such a state with value $\alpha$, in the representation with one state without quanta, whose number states span a dense set, and with the mode operators on a common invariant domain (they are not bounded, so not defined on the whole of a complete space), the number of quanta has the weights $e^{-|\alpha|^2}|\alpha|^{2n}/n!$, with mean $|\alpha|^2$, variance $|\alpha|^2$ and relative fluctuation $1/|\alpha|$ for $\alpha\ne0$.

*Proof.* $b^\dagger b=(b-\alpha)^\dagger(b-\alpha)+\bar\alpha b+\alpha b^\dagger-|\alpha|^2$ with $\alpha=\langle b\rangle$; take the mean. ∎ *(Formal: `energy_split_of_state`, `remainder_zero_iff`, `energy_equals_mean_field_iff`; the weights in an eigenvector, `lowering_eigenvector_number_weights`, and, when they add to one, `lowering_eigenvector_poisson_weights`; that they add to one when the number states span a dense set, `number_weights_add_to_one`; their mean and variance, `poisson_normalized_mean_variance`, and the relative fluctuation, `poisson_relative_fluctuation`. The case of a density matrix is by hand.)*

**IV.03.X02 (Counterexample: equal mean fields, different energies and correlations; formal).** A state of exactly $n\ge1$ quanta and the state without quanta both have mean amplitude zero; their energies differ by $n\,a\omega$. The mean is the expectation in the state, for each mode kept; its zero is the zero of a reading in the sense of I.20.X01, and the second moments distinguish the states. A thermal mixture also has mean amplitude zero. No single classical amplitude with the same mean reproduces these energies. A classical *ensemble* of amplitudes can: for a random amplitude $\langle|\alpha|^2\rangle=|\langle\alpha\rangle|^2+\mathrm{Var}\,\alpha$, and a suitable variance reproduces the mean number of the thermal mixture, apart from the half quantum. The example therefore distinguishes a state from its mean field; it does not distinguish the quantum description from every classical statistical description. *(Formal, the existence and the mean amplitude of a state of $n$ quanta, from the commutation relation, the adjointness of the two operators and a state without quanta: `number_state_exists`, `lowering_shifts_number`, `number_state_mean_zero`, `number_state_mean_amplitude_zero`; the energies: `number_state_energy`, `no_amplitude_map_keeps_energy`; the identity for an ensemble of finitely many amplitudes: `ensemble_amplitude_identity`; for a general random amplitude: `random_amplitude_identity`; the thermal mixture: `thermal_mixture_mean_amplitude_zero`; an ensemble with its mean number, by the example of the two amplitudes $\pm\sqrt{\bar n}$ with equal weights: `ensemble_matches_mean_number`.)*

*The map and its kind.* The map from states to mean fields (map 6 of chapter 2) is a reduction; it is exact for the mean under linear evolution with a prescribed source and loses the fluctuation part entirely. *Limitation:* states with equal means can have different correlations; IV.03.X02 is an instance. *Failure condition:* at a point the sums have no limit as modes are added — in the state without quanta, in which the number readings vanish, the mean square of the field $\mathbf X$, averaged over the box, is $\sum_ja\omega_j/2\rho_sV$ (at a single point it is $\sum_j(a\omega_j/\rho_sV)\,s_j(\mathbf x)^2$, which has the same value at every point when the cosine and the sine of each wave vector are both kept) and the sum of the half quanta is $\sum_j\tfrac12a\omega_j$, both growing as the fourth power of a cut-off on all wave vectors of three dimensions (this follows by counting modes, by hand, and is not a numbered statement). That fields averaged with a smooth test function have finite mean squares is not shown here. This failure concerns the second moments at a point and not the mean; it is not removed here.

#### Quantum and classical statistics

*Readings compared:* ensembles, thermal energy, entropy and variance. *Preparation and exchange conditions:* a mode exchanges energy and quanta with a reservoir at $\beta$, $\mu$; $x=\beta(\epsilon-\mu)>0$.

**IV.03.T05 (Theorem, three occupation laws; formal).** With $n_F=1/(e^x+1)$, $n_c=e^{-x}$, $n_B=1/(e^x-1)$:

$$n_F\le n_c\le n_B,\qquad n_B-n_c=n_Bn_c,\qquad n_c-n_F=n_Fn_c .$$

The three laws agree to first order in $e^{-x}$ and differ at second order. The variances of the occupation are $n(1-n)$, $n$, $n(1+n)$ (for the middle law with the weights $p_m$ proportional to $e^{-xm}/m!$ of the number $m$, whose entropy below is $-\sum_mp_m\ln(p_mm!)$). At one mean occupation $0<n<1$ the entropies of the mode are ordered,

$$-n\ln n-(1-n)\ln(1-n)\ \le\ n-n\ln n\ \le\ (1+n)\ln(1+n)-n\ln n,$$

each differing from the middle form by $n^2/2$ to leading order. *(III.08.C01; proof of the differences, the variances and the entropies: Appendix M.5. Formal: `occupation_order`, `bose_minus_classical`, `classical_minus_fermi`, `occupation_laws_within`, `entropy_order`; the variances, `occupation_variance_first_law`, `poisson_normalized_mean_variance`, `occupation_variance_third_law`; the leading order of the entropies, `entropy_differences_leading_order`; that the three expressions are the entropies of the distributions, `entropy_first_law`, `entropy_middle_law`, `entropy_third_law`; that the laws differ at second order, `occupation_laws_second_order`.)*

**IV.03.T06 (Theorem, one oscillator at a temperature; formal).** The zero of energy is a choice. Here the half quantum is included; another convention takes the ground level as reference and gives the ratio of quantum to classical mean energy $1-\beta a\omega/2$ to first order, a deficit of first order. With the half quantum, the mean energy $a\omega(\tfrac12+n_B)$ exceeds the classical $1/\beta$ by $\beta(a\omega)^2/12$ to leading order in $\beta a\omega$, and the ratio of the variances of the energy tends to one as $\beta a\omega\to0$ (their difference tends to $-(a\omega)^2/12$ at fixed $a\omega$). *(By expansion. Formal: the excess between $0$ and $\beta(a\omega)^2/12$, `oscillator_excess_bounds`; the leading orders and the limits, `oscillator_expansions`.)*

**Two distinct classical limits.** In IV.03.T05 the classical form is the limit of small occupation of each mode. In IV.03.T06, and in Appendix A.3 (Quantum fields and classical electromagnetism) for eigenvectors of the lowering operator, it is the limit of many quanta in a mode. A statement that "the classical limit" holds must specify which limit is meant. *Preparations to be distinguished:* the order of the occupations is at equal $\beta$, $\mu$; the order of the entropies is at equal mean occupation, which needs different $\mu$. *Coarse graining:* the middle form $n-n\ln n$ is the entropy with the counting that divides by the factorial of the number; this is a statement about which configurations are identified. A choice of counting therefore enters the classical side. For the oscillator the classical entropy needs a cell of phase space; with the cell $2\pi a$ the entropies differ by $(\beta a\omega)^2/24$ to leading order (by expansion; not part of IV.03.T06).

*The map and its kind.* The relation between the occupation laws (map 7 of chapter 2) is an indistinguishability at finite resolution in $e^{-x}$; the three laws have one image, so there is no inverse. *Failure condition:* occupations of order one.

#### Quantum systems and deformation

*Readings compared:* frequency ratios, phase differences and scale readings. *Limitation:* assumed backgrounds must be distinguished from derived ones.

**IV.03.P01 (Proposition, which backgrounds of the quantum branch are assumed and which derived).**

| Item | Standing |
|---|---|
| the wave functional with its two constants | assumed: one added functional (III.02.C01, premise W1) |
| the wave equation, the relation of frequency and wave number, local conservation | derived from the functional (III.02.C01 to III.02.T04) |
| the commutators | computed in the realization of the momentum as $-ia\,\partial$; in an algebra, premise W2 (III.02.T05) |
| the ratio $a^2/2b$ | derived as a ratio; its identification with inertial mass is a correspondence, supported by the reading of inertia (I.08.D03, I.08.X02) |
| the potential $V$ | its value assumed |
| electromagnetic potentials acting on the wave | assumed as given backgrounds; the response of the wave derived |
| the wave as source of the field | the source data of the wave are specified and the balances of field and wave derived; energy is conserved locally when the potential does not depend on time, momentum when it does not depend on place (II.07.C01) |
| the law of time and frequency as a ratio of energies | an assumed correspondence for matched states in the quantum branch; II.02.C03 gives the condition under which it holds in the kinematic family |
| the square-root energy | taken as an interface in the quantum branch; its expansion to the kinetic form derived (II.05.P01) |
| a static deformed metric acting on the wave functional | assumed background; the equation of the wave functional in it is not derived in Papers I to III (the free scalar and first-order equations on the static family are III.06.C04 and III.06.C05, under F2 and F3) |
| coefficients of the wave depending on a scalar of deformation | assumed |
| wave and deformation as one joint solution | not established in Papers I to III |
| the scale direction, its measure and its constant | assumed (a setting) |
| the levels of the scale direction | not derived in Papers I to III |



**IV.03.T07 (Theorem, frequency ratios in a background of clock rates; formal in part).** Two frequencies must be distinguished. (i) For a state of conserved energy $E$, the frequency read by the local clock where the clock rate is $N$ is $E/(aN)$: $N_1\omega_1=N_2\omega_2=E/a$, so for $E\ne0$ the local frequencies at two places are in the inverse ratio of the clock rates, $\omega_1/\omega_2=N_2/N_1$, and the product of local time and local frequency is the same at both. (ii) The law of II.02.C03, $dt/\omega$ kept, concerns the pair $(\omega,\mathbf k)$ of a matched process in two descriptions related by the kinematic family; it is a different comparison and is not used here. *(II.03.T04, II.02.C03, with $E=a\omega$.)* *(Formal, the ratio of (i): `frequency_ratio`; the reading with the clock rate: `local_energy_ratio`; the product of local time and local frequency: `local_time_frequency_product`; (ii) is a remark by hand on II.02.C03.)*

This is the classical relation of Paper II read with the action constant. It uses an assumed background $N$.

*The map and its kind.* No map is constructed in this comparison, which is a list of assumed and derived backgrounds with one relation of frequencies. *Not treated here:* phase differences in a background, derived as a reading, that is, a difference of phase along two paths computed from the wave equation in a derived background. This part is open; Appendix O computes one such difference on the static configuration taken as given, which is a comparison and not this derivation.

#### The equations of chapter 3, with their domains and conditions

| Comparison | Readings | Exact when | Error or loss | Fails when |
|---|---|---|---|---|
| motion | mean place, momentum, trajectory | forces of first degree | $\frac M2\langle\lvert x-\bar x\rvert^2\rangle$ in the force; $\frac\varepsilon L(\cosh\sqrt{L/m}\,t-1)$ in the place | long times; wave functions of large width |
| fields | mean field; energy; fluctuations | the mean, under linear evolution with a prescribed source | $\sum a\omega_jr_j+\sum\tfrac12a\omega_j$ in the energy | at a point, as modes are added; for one mode taken alone, backgrounds that mix it with other modes (the vector of all means still closes under linear mixing) |
| statistics | occupations, variances, entropies | never exactly; to first order in $e^{-x}$ | $n_Bn_c$, $n_Fn_c$; $n^2/2$ in the entropy | occupations of order one |
| deformation | frequency ratios | in an assumed background | — | — |

#### Conditions and open points of chapter 3

**Conditional.** The bound on the distance between the trajectories is conditional (IV.03.C01), and so is the statement that the mean field obeys the classical equations, which rests on the input for the modes (IV.03.C02).

**Representability alone.** This label (Appendix A.9) applies to the list of assumed and derived backgrounds (IV.03.P01).

**The kind of relation, case by case.** For motion, the relation is a one-way reduction for forces of first degree and otherwise a bound on the error that depends on the motion under the conditions of IV.03.T02 and IV.03.C01. For fields, it is a one-way reduction for the mean field, with loss. For statistics, it is indistinguishability at finite resolution. For deformation, there is a list of assumed and derived backgrounds and no map is constructed. None of these relations is a two-way equivalence.

**Not shown.**
- A derivation of the mode relations and of the evolution rule for the field, which are an input here.
- Coarse graining beyond the counting named.
- Phase differences in a derived background.
- A classical limit of a composite with entanglement.

### A.4 Time averages and maximum entropy

**This chapter is partial.** Three comparisons are made. In the first the two paths share the model and agree exactly. In the second both sides are statistical. In the third a candidate statistical law chosen here — not the statistics path of the theory, from whose principles no statistical law is derived here — is set against the analysis path: the two agree for every preparation exactly on the readings whose time-averaged value the shared inputs already fix, so this comparison does not confirm the law independently. A statistical law whose own content the analysis path confirms in general, and the comparison for correlations at a fixed start, are not obtained.

**Results used.** The *analysis path* and the *statistics path* are the two paths of Paper I (I.17.D01); the *analysis side* and the *statistics side* of IV.04.D01 are the two sides of one comparison. The chapter uses the agreement of two routes to correlations in one model (III.10.T01, III.10.C01, III.10.C02), the equilibrium state and the principle of largest entropy (III.08.T01; II.08.C01), joint labels (III.01.T02), the operations that keep the identity (III.09.T02) and the time average of the return amplitude (III.03.T04).

**What a comparison must specify.** A comparison must specify the preparation, the composition, the weights and the shared inputs.

**Known results.** The agreement of counted and canonical weights for a large reservoir (IV.04.T02) is an instance of the equivalence of ensembles, see Gibbs (1902) and Ruelle (1969); the exact gap for a finite reservoir is worked out here. The time-averaged state and its comparison with a statistical state go back to von Neumann (1929); the state of largest entropy under given weights is understood in the sense of Jaynes (1957). Laws that average over a shell of energies are studied under the name of eigenstate thermalization, see Deutsch (1991) and Srednicki (1994), and are not examined here.

#### One shared model: the two routes agree

**IV.04.C01 (Conditional theorem; restates III.10.T01, III.10.C02; formal in part).** *(Proof: as for III.10.T01.)* With the preparation, the generator and the order of the insertions fixed and shared, for two modes prepared in the state without quanta the two-point functions and the four-point function computed directly from the evolution and computed by sums over the spectrum of the generator are equal (III.10.T01; for products of finitely many raising and lowering operators the same is proved by hand, by inserting the number states), and for the continuum the spectral route converges to the direct one, with an explicit bound, under the conditions of III.10.C01 (III.10.C02); for two modes the connected four-point function is $e^{-i\theta(\epsilon_1+\epsilon_2)}(e^{-ig\theta}-1)$ by both routes. *(Formal: `two_routes`, `connected_unique`, `two_point_value`, `four_point_value`, `connected_value`, `two_point_value₂`, `heis_comp`, `one_point_vanish`, `cross_pairing_vanish`, the sum over the fifteen partitions of the four insertions, `connected_four_point_partition_sum`, with the abstract chain of III.10.C02; longer products, and the rest of III.10.C02, are by hand.)*

*Shared inputs.* All inputs are shared: the space, the generator, the preparation and the insertions. The two routes are two ways of evaluating one expression: the evolution by its group, or by its spectral resolution. The agreement is therefore a check of consistency inside one model. It is not a comparison of two independently given laws, and it is recorded here so that it is not mistaken for one.

#### A counted law against the Gibbs weights

The figure below shows the gap for a reservoir at half filling and illustrates the statement that follows.

<!-- figure: reservoir_gap -->

**IV.04.T02 (Theorem, the counted weights of a system with a finite reservoir; formal).** Let a system holding $k$ quanta exchange them with a reservoir of $M$ two-level units, with $n$ quanta in all, $k<n<M$, and let every joint configuration be counted once. The weight of the system holding $k$ quanta is $\binom{M}{n-k}$, with

$$\frac{w_{k+1}}{w_k}=\frac{n-k}{M-n+k+1}.$$

Successive ratios differ by $\dfrac{M+1}{(M-n+k+1)(M-n+k+2)}$, so, for $n\ge2$, no constant ratio fits a finite reservoir. Against the constant ratio $n/(M-n)$ of Gibbs weights with $\beta$ taken from the filling of the reservoir, the counted ratio differs by exactly

$$\frac{kM+n}{(M-n)(M-n+k+1)},$$

which is of order $1/M$ at fixed filling. This gap is positive for every $k\ge0$, so the counted ratio always lies below the ratio of the Gibbs weights (formal: `counted_ratio_below`).

*Proof.* Count the ways to place $n-k$ quanta on $M$ units, form the ratio of the two binomial coefficients, and subtract. ∎ *(Formal: `reservoir_ratio`, `reservoir_ratio_gap`, `reservoir_ratio_not_constant`; the count, `reservoir_configurations_count`; the order in $1/M$, `reservoir_gap_order`; that no constant ratio fits, `no_constant_ratio_fits`.)*

*What is compared.* Equal counting of joint configurations on one side is compared with the largest entropy at fixed mean energy on the other. *Shared inputs:* the levels; the value of $\beta$, which is defined from the filling of the counted reservoir itself; and that the reservoir is large. *Conditions:* one state of the system for each $k$; $k<n<M$; $k$ bounded as $M$ grows. *Not shared:* the principle on each side. Both sides are statistical derivations; the result is an agreement of the successive ratios of two statistical laws in a limit, with the exact gap for a finite reservoir. At a fixed filling below one half the normalized weights converge as well, because each counted ratio lies below $n/(M-n)<1$; at a filling of one half or more this is not asserted, since the weights with the constant ratio cannot be normalized on all $k\ge0$. It is not a comparison with the analysis path.

#### A statistical law against the analysis path

**IV.04.D01 (Definition, the two sides; formal).** Units are such that the action constant is one. Let the dimension be finite, let $H$ be self-adjoint with sectors $P_E$ of dimension $d_E$, and let $\rho$ be a preparation.

- *Analysis side.* The evolution $\rho_t=e^{-iHt}\rho\,e^{iHt}$ and the average over a time interval, $\bar\rho_T=\frac1T\int_0^T\rho_t\,dt$.
- *Statistics side.* The weights $w_E=\mathrm{Tr}(\rho P_E)$ of the conserved label, and the law: among all states with these weights, the one of largest entropy, $\sigma=\sum_E\frac{w_E}{d_E}P_E$.

The law is a choice made here for this comparison; it is obtained without solving the evolution. It is the Gibbs state only for weights $w_E\propto d_Ee^{-\beta E}$. *(Formal, that $\sigma$ is a state with these weights and that no state with them has a larger entropy: `statState_posSemidef`, `statState_reads_functions`, `entropy_le_statState`, `sectors_eq_basisSector`, `entropy_le_statState_basis`; the comparison with the Gibbs state: `statState_eq_gibbs_iff`; that $\sigma$ is the only state of largest entropy: `statState_unique_largest_entropy`.)*

**IV.04.T01 (Theorem, the time average and the state of largest entropy; formal).**

1. *The limit of the analysis side.* $\bar\rho_T\to\bar\rho=\sum_EP_E\rho P_E$, with, in the Hilbert–Schmidt norm, $\lVert\bar\rho_T-\bar\rho\rVert\le\dfrac{2\lVert\rho-\bar\rho\rVert}{T\,g}$, where $g$ is the least distance between two distinct values of the label (with only one value, $\bar\rho_T=\rho$ for every $T$).
2. *What follows from the shared inputs alone.* For every function of the label, $\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)\,w_E$. Every state with the weights $w_E$ gives this value, so the equality is no test of the law.
3. *The exact class of readings on which the two sides agree for every preparation.* For a self-adjoint $A$, $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for all $\rho$ exactly when every compression $P_EAP_E$ is a multiple of $P_E$. The common value is then $\sum_Ec_Ew_E$, which depends on the shared weights alone.
4. *Equality as states.* $\bar\rho=\sigma$ exactly when every block $P_E\rho P_E$ is a multiple of $P_E$. This holds for every preparation exactly when no value of the label is repeated; in that case the law selects nothing beyond the removal of the elements between sectors.
5. *Entropies.* $S(\rho)\le S(\bar\rho)\le S(\sigma)$.

*Proof.* (1) In an eigenbasis the element of $\rho_t$ between levels $E\ne E'$ carries the phase $e^{-i(E-E')t}$, whose average over $[0,T]$ has modulus at most $2/(T|E-E'|)$. (2) $f(H)=\sum_Ef(E)P_E$. (3) $\mathrm{Tr}(\bar\rho A)=\sum_E\mathrm{Tr}(P_E\rho P_E\,P_EAP_E)$ and $\mathrm{Tr}(\sigma A)=\sum_E\frac{w_E}{d_E}\mathrm{Tr}(P_EAP_E)$; if $P_EAP_E=c_EP_E$ both are $\sum_Ec_Ew_E$. Conversely, if some compression is not scalar, choose $\rho$ inside that sector as the projection on an eigenvector of the compression whose eigenvalue is not the mean of the eigenvalues. (4) Likewise, with $A$ ranging over all matrices of a sector. (5) Removing elements between sectors, and replacing a block by the multiple of the identity with the same trace, are operations that preserve the identity (III.09.T02). ∎ *(Formal: `time_average_bound`, `state_reads_functions`, `dephase_reads_functions`, `statState_reads_functions`, `agree_on_scalar_compressions`, `dephase_eq_statState_of_scalar_blocks`, `dephase_ne_statState_example`, `unital_entropy_matrix`, `dephase_posSemidef`, `dephase_weights`, `entropy_dephase_le_statState`; both directions of (3), `agree_iff_scalar_compressions`, and of (4), `dephase_eq_statState_iff`; the second sentence of (4), `dephase_eq_statState_all_iff`. The bound of (1) in norm, `time_average_hilbert_schmidt_bound`, and the limit, `time_average_tends_to_dephase`; in (2) the form $f(H)=\sum_Ef(E)P_E$, `spectral_polynomial`, since in finite dimension every function of $H$ is a polynomial of $H$, and for the evolution `spectral_exponential`; in (5), $S(\rho)\le S(\bar\rho)$ is `unital_entropy_matrix` with $K_E=P_E$ and $S(\bar\rho)\le S(\sigma)$ is `entropy_dephase_le_statState`.)*

So the two orders of evolution and aggregation agree for the aggregation to the weights of the sectors (2). They can disagree for the aggregation to $\sigma$, for readings inside a repeated sector. An agreement fixed by the shared inputs is not a test. The readings of (3) are exactly those whose time-averaged value the shared weights already fix, so the law is not tested on them; and where the law has content of its own — equal weight inside a sector — the two sides agree as states only for preparations that already have it. For a generator with no repeated value, the law selects nothing beyond the removal of the elements between sectors; a law with content would average over a shell of nearby values, with compressions that are nearly scalar on the shell, which is the hypothesis studied under the name of eigenstate thermalization and is not examined here.

**IV.04.X01 (Counterexample: the law need not be compatible with the composition of systems; formal).** For two uncoupled systems of two levels each with equal gaps, with weights $0.9$ and $0.2$ on the lower levels, the product of the two statistical states gives $0.9\times0.8=0.72$ and $0.1\times0.2=0.02$ to the two states of the middle sector of the whole, while the statistical state of the whole, with the total energy as its one label, gives $0.37$ to each. With equal ratios of weights in the two systems, or with both energies kept as labels, the two orders agree. *(Formal: the arithmetic, `composition_example`; the statistical state of the whole, and that it is the product state exactly for equal ratios of weights, `largest_entropy_composition`; both energies as labels, `statState_all_labels`.)*

The result therefore depends on whether one composes first and then applies the law, or applies the law first and then composes: a condition for changing the order of aggregation and composition fails here.

**IV.04.T03 (Theorem, correlations averaged over the start; further labels; formal).** *(Proof: Appendix M.5.)* For insertions at fixed times relative to a start $s$, with ordered product $M$ in the Heisenberg picture, the average over $0\le s\le T$ of $\mathrm{Tr}(\rho_sM)$ tends to $\mathrm{Tr}(\bar\rho M)$; by IV.04.T01 (1) and the inequality of Cauchy and Schwarz the difference is at most $\dfrac{2\lVert\rho-\bar\rho\rVert\,\lVert M\rVert}{T\,g}$, in Hilbert–Schmidt norms (with only one value of the label it is zero for every $T$). It equals $\mathrm{Tr}(\sigma M)$ for every preparation exactly when the compressions of $M$ are scalar ($M$ is not self-adjoint in general; apply IV.04.T01 (3) to its self-adjoint and anti-self-adjoint parts). With a further conserved label $B$ commuting with $H$ and the law $\sigma'$ on the joint sectors: $S(\bar\rho)\le S(\sigma')\le S(\sigma)$; the statistical state depends on which family of labels is given. *(Formal, that scalar compressions are necessary and sufficient, the bound of a time-averaged phase, the largest entropy in a sector and the chain of the three entropies: `agree_iff_scalar_compressions`, `agree_on_scalar_compressions`, `time_average_bound`, `entropy_max_uniform`, `entropy_chain_further_label`; the bound for the ordered product, `ordered_product_average_bound`; the dependence on the family of labels, by an example on two levels, `statistical_state_depends_on_labels`.)*

The correlation at a fixed start, which the two routes of Appendix A.4 (One shared model: the two routes agree) compute, is in general not given by $\sigma$.

**IV.04.T04 (Theorem, a finite classical model; formal).** *(Proof: Appendix M.5.)* For an invertible map of finitely many places, the average of a reading along the map over a whole period, from any start, is its mean over the cycle that contains the start; over $N$ steps it is within $(\text{period})\cdot\max|f|/2N$ of that mean. The mean over all places is obtained for every reading exactly when the map has one cycle. *(Formal: `cycle_time_average`; for a general map and a start that returns, `cycle_sum_any_start`, `periodic_window_sum`, and the bound over $N$ steps, `cycle_average_bound`, `periodic_sum_split`; that every start returns and that a least period runs once through the cycle, `every_start_returns`; the last sentence, `cycle_mean_all_places_iff`.)*

Here invariance under the map alone fixes the weight on a cycle. In the quantum case of IV.04.T01 it does not — every block-diagonal state is invariant under the evolution — and the principle of largest entropy is an added input.

#### The test in time as a reading

**IV.04.T05 (Theorem; restates III.03.T04; formal in part).** *(Proof: as for III.03.T04.)* For one state the long average of the squared return amplitude is the sum of the squared weights of the levels. This is a reading, computed on the analysis path, that detects the weight carried by levels; a continuous part of the spectral weight contributes nothing to it. *(Formal, for a finite measure on the line: `time_average_limit`; the average of the squared amplitude and its limit as the mass of the diagonal, `time_average_return_probability`, `return_probability_average_limit`; that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$ and is zero exactly when no single value has a weight, `diagonal_mass_zero_iff`; that it is the sum of the squared weights over the values that carry a weight, so that a continuous part contributes nothing, `diagonal_mass_sum_squares`; the limit as this sum, `return_probability_average_tends_to_sum`. The spectral theorem, by which the return amplitude of a state is that of its spectral measure, is cited.)*

#### The equations of chapter 4, with their domains and conditions

| Comparison | Preparation | Composition | Weights | Shared inputs | Result |
|---|---|---|---|---|---|
| two routes to correlations | two modes in the state without quanta | one model | — | all | exact agreement at every finite order; in the continuum, convergence under the conditions of III.10.C01 |
| counted weights against Gibbs weights | every joint configuration once | system with a finite reservoir | $\binom M{n-k}$ against $e^{-\beta k}$ | levels; $\beta$; a large reservoir | agreement of the successive ratios in the limit; gap of order $1/M$, at fixed filling and bounded $k$ |
| time average against the state of largest entropy | any $\rho$ | sectors of one conserved label | $w_E=\mathrm{Tr}(\rho P_E)$ | sectors; trace; observables; the weights | agreement exactly on readings with scalar compressions |

#### Conditions and open points of chapter 4

**Conditional.** The agreement of two routes in a shared model is conditional (IV.04.C01).

**What the comparisons show.** Where the two paths share the model, they agree, and this agreement is a check of consistency. Where a candidate statistical law is given independently, the two paths agree for every preparation exactly on the readings whose time-averaged value the shared inputs fix, and inside a repeated sector, as states, only for preparations that already satisfy the law: no independent confirmation is obtained. The law need not be compatible with the composition of systems (IV.04.X01).

**Not shown — the open part of this chapter.**
- A statistical law whose own content the analysis path confirms under stated conditions that are not already the content.
- The comparison for correlations at a fixed start, with the ordered joint weights of the theory.
- The comparison of the time average with the state of largest entropy for infinite dimension or for an interacting continuum.
- A derivation of any statistical law from the two principles.

### A.5 Gravitational force from clock rates and statistical weights

**This chapter is partial.** The following is obtained: the two accounts of the mean force agree identically for the canonical preparation, which is a reformulation and no test; the dependence of the comparison on the preparation, with its size; the horizon route with its conditions; and one exercise of calibration that shows the linearity of a field equation and no more. The independent test — an entropy specified from conditions of exchange, compared with the geometry — is not carried out.

**Results used.** The chapter uses, from Paper II, free fall from the energy reading $N\varepsilon$ (II.03.T02), the field equation from the null source law (II.03.C01), the horizon route (II.03.C03), and the Gibbs family and the entropic part of a force (II.09.T03); and the criterion of chapter 2.

**The rule for this chapter:** an entropy obtained by integrating the force it is meant to predict establishes a reformulation only.

**Known results.** The horizon route is that of Jacobson (1995); the screen route (IV.05.X01) is that of Verlinde (2011). The observation that the force gives no independent calibration of the inputs of the screen route is stated here in the terms of this paper.

#### The two accounts of the mean force

Bodies have the energy reading $N(\mathbf x)\,\varepsilon(\mathbf p)$ of Paper II. *Geometric account:* the force on a body is $-\varepsilon\,\nabla N$; over an ensemble, its mean. *Statistical account:* $\frac1\beta\nabla\ln z$, with $z=\sum_{\mathbf p}e^{-\beta N\varepsilon(\mathbf p)}$ the sum over the momentum states at a place.

**IV.05.T01 (Theorem, the two accounts agree for the canonical preparation; an identity; formal).** *Conditions.* For infinitely many momentum states the sum $z$ converges and may be differentiated term by term. Let $\beta\ne0$ be the same at every place and let the momentum states counted be the same set with the same measure at every place. For weights $e^{-\beta N\varepsilon}/z$: $\partial_N\ln z=-\beta\langle\varepsilon\rangle$, so

$$\frac1\beta\nabla\ln z=-\langle\varepsilon\rangle\,\nabla N,$$

at every place and for every $N$.

*Proof.* Differentiate the sum. ∎ *(Formal: `log_partition_rate`, `counting_force`; for infinitely many momentum states, under the condition named, the rate in $N$, `counted_force_any_states`, and the gradient in the place, `counted_force_gradient`.)*

The identity expresses one quantity in two ways. The energy $N\varepsilon$, whose gradient gives the force, is put into the weights; by the rule of the chapter the identity is a reformulation, not an independent recovery. Nothing is calibrated and nothing is tested.

The space is flat in this account and only the clock rate depends on the place (G1, G2); the static configuration of IV.01.T06, in which the radial length changes too, is not the background used. The differentiation is not tied to this case: for any energy $H(\mathbf x,\mathbf p)$, with $\mathbf p$ the canonical momentum, the set of momentum states and its measure independent of the place, and the sum convergent and differentiable term by term, $\frac1\beta\nabla\ln z=-\langle\nabla_{\mathbf x}H\rangle$ (by hand). This covers a factor of lengths that depends on the place.

**IV.05.T02 (Theorem, the entropic part of the mean force; formal).** At fixed $\beta$, with the place entering through $N$ and, for infinitely many momentum states, with $\sum_{\mathbf p}(1+\varepsilon^2)e^{-b\varepsilon}$ convergent for $b$ in an interval about $\beta N$ (so that the variance of $\varepsilon$ is finite and the sums may be differentiated term by term), the force splits as $f=-\nabla\mathcal E+T\nabla S$, where $\mathcal E$ is the mean energy, with

$$T\,\nabla S=-\beta N\,\mathrm{Var}(\varepsilon)\,\nabla N,$$

and the rest of the force is minus the gradient of the mean energy. For slow bodies with energy $E_0N+Nc_*^2p^2/2E_0$ and states counted per volume: $\ln z=-\beta E_0N-\tfrac32\ln N+\text{const}$, so $-\partial_N\mathcal E=-E_0$ and $T\,\partial_NS=-3/(2\beta N)$. The total mean force is $-\langle\varepsilon\rangle\nabla N$ with $\langle\varepsilon\rangle=E_0+3/(2\beta N)$: the part $-E_0\nabla N$ is due to the rest reading, and the part $-\tfrac3{2\beta N}\nabla N$ to the mean kinetic energy, which belongs to free fall as much as the first. In the split by $T\nabla S$ this second, thermal part is what is called entropic, and it is $3/(2\beta E_0N)$ times the first.

*Proof.* Apply II.09.T03 with $y=N$: $T\partial_yS=\beta^{-1}(\partial_y\ln z+\beta\partial_y\mathcal E)$, and $\partial_N\mathcal E=\langle\varepsilon\rangle-\beta N\mathrm{Var}(\varepsilon)$. The slow-body values follow from a Gaussian integral. ∎ *(Formal: `rate_slow_body`, `entropy_part_slow_body`, `mean_energy_response`, `counting_force`; the Gaussian integral and the logarithm, `slow_body_partition`; the rate $\partial_N\mathcal E$ for finitely many levels, `mean_energy_rate_in_background`, and for any measure of the momentum states under the condition of convergence named, `mean_energy_rate_measure`, by the differentiation under the sum, `moment_integral_hasDerivAt` (from the differentiated sums, `mean_energy_rate_any_states`), with the rate of $\ln z$, `counted_force_any_states`; the mean energy of the slow bodies with the values taken from it, `slow_body_mean_energy`; the algebra of the split, `entropic_part_from_rates`; the split itself, with the gradients in the place of $\ln z$, $\mathcal E$ and $S$ from their rates in $N$, `entropic_part_gradient`, and for finitely many levels from the gradient of $N$ alone, `entropic_part_gradient_finite_levels`.)*

So in this account the isothermal entropic expression $F=T\,\partial_xS$ does not give the force of free fall for slow bodies, $\beta E_0N\gg1$: the other work term accounts for nearly all of that force. In general $T\nabla S$ equals the mean force, where $\nabla N\ne0$, exactly when $\langle\varepsilon\rangle=\beta N\,\mathrm{Var}(\varepsilon)$; the condition is $\partial_N\mathcal E=0$, and it holds for every $\varepsilon$ homogeneous of positive degree $d$ in the momentum, on the whole momentum space of $n$ dimensions with its Lebesgue measure and convergent integrals, since then $z\propto(\beta N)^{-n/d}$ and $\mathcal E=n/(d\beta)$ does not depend on $N$; $\varepsilon=c_*|\mathbf p|$ in three dimensions is one case, and the entropic part is then the whole force. *(Formal, that the entropic part equals the mean force exactly under this condition: `entropic_part_whole_force_iff`; for homogeneous $\varepsilon$, the form of $z$ and the value of $\mathcal E$, `homogeneous_energy_partition`, `homogeneous_energy_mean`.)* A general entropic force is not automatically gravitation.

**IV.05.T03 (Theorem, the comparison depends on the preparation; formal).** *(Proof: Appendix M.5.)* For infinitely many momentum states let the sums converge as in IV.05.T02, for $b$ in an interval about $\beta N_A$. A beam in which all bodies have one momentum, matched, where a momentum with $\varepsilon=\langle\varepsilon\rangle_A$ is available, to the canonical mean force in a background $N_A$ with $\nabla N_A\ne0$, has in a background $N_B$ at the same $\beta$ a force whose difference from the canonical mean force there, beam minus canonical, is $(\langle\varepsilon\rangle_B-\langle\varepsilon\rangle_A)\,\nabla N_B$, which to first order in $N_B-N_A$ is $-\beta\,\mathrm{Var}_A(\varepsilon)\,(N_B-N_A)\,\nabla N_B$. Where $\mathrm{Var}(\varepsilon)>0$ and $\nabla N\ne0$ the variances of the force differ at once: zero for the beam, $\mathrm{Var}(\varepsilon)|\nabla N|^2$ for the canonical preparation. *(Checked also by program. Formal, for any measure of the momentum states: the matched beam and the first-order difference, `beam_differs_first_order_measure`, with the differentiation under the sum, `moment_integral_hasDerivAt`; the variance of the force, `force_variance_measure`, and that it is zero for the beam, `beam_variance_zero`; that the variance as mean square deviation is the difference of the moments that stands in the first-order term, `energy_variance_two_forms`, and for the canonical preparation as a probability measure, `canonical_energy_variance`. For finitely many levels: `mean_energy_response`, `force_variance`, `finite_levels_assembled`, `beam_differs_first_order`.)*

A beam is thus distinguished from the canonical preparation not by the mean force in one background but by the response of the mean force to a change of the background and by the variance of the force; for the canonical preparation the two accounts agree in every background.

#### The inputs, traced

**IV.05.P01 (Proposition, the inputs of each account).**

| Input | Geometric account | Statistical accounts |
|---|---|---|
| source | a conserved symmetric array $T_{ab}$ (II.03, G4) | the energy enclosed by a screen, or the source of the clock rate |
| what couples | the null source law (G3), with a coupling constant | the weights $e^{-\beta N\varepsilon}$; or the heat crossing a horizon |
| contact | none | a reservoir at $\beta$ with which the bodies exchange energy; or local equilibrium of a horizon |
| temperature | none | $\beta$ of the reservoir; or a temperature $a/2\pi$ on local horizons |
| entropy | none | $-\sum p\ln p$ of the momentum states; or $\eta$ times the area of a horizon; or a count of degrees of freedom of a screen |
| what is derived | the trace term and one constant (II.03.C01); geodesic motion of a pressureless source (II.03.C02) | the mean force (IV.05.T01); the null source law to leading order (II.03.C03) |



The column on the geometric account lists the inputs of the metric account (II.03.C01, II.03.C02); of the geometric side the mean force of IV.05.T01 uses the clock rate alone, under G1 and G2.

Three statistical routes appear and must be distinguished: (i) the canonical ensemble of bodies in a clock rate (Appendix A.5 (The two accounts of the mean force)); (ii) the horizon route, which leads from a relation of heat and entropy on local horizons to the null source law (II.03.C03), has five inputs and is proved to leading order; (iii) the screen route, in which a number of degrees of freedom $4\pi r^2c^3/G\hbar$, equipartition and a gradient of entropy $2\pi k_Bmc/\hbar$ are the inputs and yield $GMm/r^2$.

**IV.05.X01 (Example: an entropy fitted to a force predicts nothing independently; formal).** In the screen route the product of the three inputs is the inverse-square force: $T\,dS/dx$ with $T$ from equipartition over the screen and $dS/dx$ as given. The constant $G$ enters through the count of degrees of freedom. The comparison with the force gives no independent calibration of the inputs: multiplying the count and the gradient of the entropy by one factor leaves the force unchanged. *(By substitution; formal: `verlinde_force`, `entropy_count_common_factor`; the temperature from equipartition, `equipartition_temperature`.)*

#### A test by calibration, and what it shows

The test is designed as follows. One fixes a region, a frame, two probes and a time window; predicts the relative displacement from the geometry; specifies weights, conditions of exchange and an entropy independently; calibrates on one distribution of sources; and compares on another.

**IV.05.C01 (Conditional theorem, a rule of superposition calibrated on one source; to first order in the field; formal in part).** *The geometric side* here is the first-order static scalar equation with one constant of acceleration, $-\gamma\nabla f$; the geometry and the equations of motion of Paper II are not used. *Protocol:* two slow probes on a line through the centre of a static source; a short window $t$ (to second order in $t$); momenta of mean zero with the variance of the canonical state; reading: the separation after the window. *Calibration:* around one round body the acceleration of slow probes is read at four radii and a power law is fitted; to first order, the fit returns the exponent two and one constant. *Rule:* the contribution of a part is proportional to its strength, and contributions add. *Comparison:* on a uniform ball, outside and inside, and on two unequal bodies, the rule gives the solution of the first-order field equation, and the shift of the mean separation predicted by the rule is the one found from the geometric side.

*What this shows.* The three assumptions — the kernel $k/r^2$, proportionality, additivity — are together equivalent, for bounded sources of compact support and for finitely many point sources, to the linear equation, taken on the whole space in the sense of distributions, with that kernel as the gradient of its fundamental solution; with a kernel of another power the agreement fails. The content of the agreement is the linearity of the first-order equation and nothing more. Additivity over the parts of a source is postulated; it is not a consequence of statistical independence. No entropy derived from conditions of exchange enters. *(Proof: Appendix M.5. Formal: `mean_relative_displacement`, the separation to second order, and `additive_account_agrees_linear`, in which additivity is a hypothesis; that the rule is the linear equation is by hand. The comparison by program: relative difference at most $8.8\cdot10^{-4}$ outside the ball, the error of the quadrature, and $6.8\cdot10^{-3}$ at the point tested inside it; $9.4\cdot10^{-5}$ in the flux around two bodies; $1.8\cdot10^{-3}$ in the shift of the mean separation of the probes.)*

**IV.05.X02 (Counterexample: beyond first order the rule is not defined by the calibration; formal).** In a model, taken here as a mathematical example, with exact exterior gradient $K/\sqrt{r^4-K^2}$ for a round source of strength $K$, at $r^4>K^2$: the rule with the first-order kernel gives $K/r^2$, which is too small by the relative amount $K^2/2r^4$ at large $r$; and a source taken as $n$ equal calibrated parts at one place gives a value that depends on $n$ ($0.965$, $0.741$, $0.705$, $0.694$ for $n=1,2,4,100$ at $K=1$, $r=1.2$). *(Formal: `exact_exterior`, `kernel_shortfall`, `kernel_ratio`, `kernel_shortfall_asymptotic`, `gradient_not_additive` for two parts; the four values, `equal_parts_four_values`.)*

#### The equivalence of the two accounts, as far as it is shown

**IV.05.P02 (Proposition, the kind of relation).** The geometric account and the canonical statistical account of the mean force are an *equality of selected readings* under shared inputs (the energy $N\varepsilon$; the preparation). They are two realizations of one form: in the terms of the first principle, two distinct actions on a state — take the mean of $-\varepsilon\nabla N$ over the bodies; take $\frac1\beta\nabla$ of the logarithm of the weighted number of momentum states — with equal outcomes on canonical states and in general different outcomes off them (IV.05.T03). No two-way equivalence is shown, nor is an independent recovery of the field equation by a statistical route.

#### The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\frac1\beta\nabla\ln z=-\langle\varepsilon\rangle\nabla N$ | canonical weights at a place; energies $N\varepsilon$ |
| $T\nabla S=-\beta N\mathrm{Var}(\varepsilon)\nabla N$ | fixed $\beta$ |
| the null source law from horizons | the five inputs; leading order |
| the rule of superposition agrees | first order in the field; kernel of exponent two |

**The three kinds of statement distinguished.** *Mathematical lemmas:* IV.05.T01 to T03, C01, X01, X02; II.03.T01, C01, C03. *Model choices:* the energy reading $N\varepsilon$; the canonical preparation; the inputs of the horizon and of the screen route; the rule of superposition. *Observational evidence:* none is used or claimed (comparisons are in Appendix O of Papers II, III and IV).

#### Conditions and open points of chapter 5

**Conditional.** The calibration exercise to first order is conditional (IV.05.C01).

**Representability alone.** This label (Appendix A.9) applies to the table of inputs (IV.05.P01) and to the kind of relation (IV.05.P02). A mapping identity does not establish a physical interpretation of gravitation.

**Not shown — the open part of this chapter.**
- The test itself: an entropy specified independently from conditions of exchange, with its weights, compared with the geometry of Paper II on a source other than the one used for calibration.
- A comparison of variances in which each account predicts a fluctuation of its own.
- A recovery of the field equation of II.03.C01 by a statistical route that does not put it in; the remainder of the horizon route.
- How matter determines the clock rate, and with it the relation between the two derivations of Paper II, chapter 3, from the clock rate and from the null source law: not treated in either paper (IV.09.Q01).

### A.6 Static fields of charge and of mass

**This chapter is partial.** The table of the two static sectors and the statement on one static pair are obtained. Joint readings of matter and light under one protocol are obtained only in part, since a test needs a factor of lengths given independently. The conditions under which the two characteristic constants may be compared are collected here in one statement.

**Results used.** The chapter uses, from Paper II, the hyperbolic family and its constant (II.02.C01, II.02.T05), the field equations and the wave relation (II.06.C01, II.06.C02, II.06.T01, II.06.T06), the balances in a background of deformation with its scalar (II.07.C02), and free fall (II.03.T02).

**Known results.** The opposite signs of the static interaction of a scalar and of the electric sector (IV.06.T01) are the known difference between static forces carried by fields of even and of odd rank (Feynman, Morinigo and Wagner (1995), lecture 3); the comparison of the bending of a ray and of a slow body in one static background is classical.

#### Two static sectors of one form

**IV.06.T01 (Theorem, sources, couplings and conservation in the two static sectors; formal in part).** *Conditions.* The coefficients $\rho_s>0$ and $K_s>0$ are constant, so that the equation for the scalar in section E.4 has no term $R_\sigma$; the space has three dimensions; the fields vanish at infinity and the energies are finite; the couplings $\gamma$ and $g_m$ are not zero; sources of one sign are compared, for the words *repel* and *attract* two separated round ones. The static scalar sector with its equation for $\sigma$, a static density of matter and the ray form the coupled model; letting the matter move — the force on a particle, the interaction energy of two sources and the slow body of IV.06.T03 — is a further step, in one constitutive model, and is not a law of force of gravitation. Under these conditions the two sectors compare as follows:

| quantity | electric sector (static) | scalar of deformation |
|---|---|---|
| field and equation | $\rho_s\nabla^2\psi=-\gamma\rho$ | $-K_s\nabla^2\sigma=g_m\rho_m$ |
| source and coupling | charge density $\rho$; $\gamma$ | mass density $\rho_m$; $g_m$ |
| conservation of the source | follows from the field equations (II.06.T01) | not given by the sector: in the coupled model matter is held fixed |
| force on a particle | $-\gamma q\nabla\psi$ | $+g_mm\nabla\sigma$ |
| static functional | $-\tfrac{\rho_s}2\lvert\nabla\psi\rvert^2+\gamma\rho\psi$ (minus the static Lagrangian; not an energy) | $\tfrac{K_s}2\lvert\nabla\sigma\rvert^2-g_m\rho_m\sigma$ (the energy) |
| energy on solutions | $+\tfrac{\rho_s}2\int\lvert\nabla\psi\rvert^2$, with $\psi$ fixed by its constraint | $-\tfrac{K_s}2\int\lvert\nabla\sigma\rvert^2$ |
| like sources | repel | attract |

The energy of two sources together is lower than that of the sources apart by $K_s\langle\nabla\sigma_1,\nabla\sigma_2\rangle$ in the scalar sector, and higher by $\rho_s\langle\nabla\psi_1,\nabla\psi_2\rangle$ in the electric sector.

*Proof.* On solutions, integrate by parts: $\int K_s|\nabla\sigma|^2=g_m\int\rho_m\sigma$, so the scalar energy is $-\tfrac{K_s}2\int|\nabla\sigma|^2$; for two sources the cross term is $-K_s\langle\nabla\sigma_1,\nabla\sigma_2\rangle$. In the electric sector the energy on solutions is $+\tfrac{\rho_s}2\int|\nabla\psi|^2$ (the field energy of II.06.T06 with $\mathbf Y=0$), with cross term $+\rho_s\langle\nabla\psi_1,\nabla\psi_2\rangle$. By the solutions of the two equations the cross terms are $-\frac{g_m^2}{4\pi K_s}$ and $+\frac{\gamma^2}{4\pi\rho_s}$ times $\iint\frac{f_1(\mathbf x)f_2(\mathbf y)}{|\mathbf x-\mathbf y|}\,d^3x\,d^3y$, with $f_1$, $f_2$ the two densities; for two separated round sources the integral is the product of their totals divided by the distance of their centres, so for totals of one sign the energy grows with the distance in the scalar sector and falls with it in the electric one. ∎ *(Formal: `interaction_from_stationarity`, `interaction_energy_scalar`, `interaction_energy_potential`, `electric_interaction_positive_energy`, `scalar_functional_completed`, `potential_functional_unbounded_below`; the integrals by parts, the conservation of the source, the force on a particle and the signs for like sources are by hand.)*

The two equations have one form. The opposite signs of interaction do not come from the sign of the gradient term, which enters the energy density positively in both sectors. In the scalar sector the source term is part of the energy and outweighs the gradient term; in the electric sector the potential is fixed by a constraint and the energy is the gradient term alone. (The electric functional of the table is not bounded below as a functional of $\psi$.)

**What is mapped and what is not.** Sources map to sources, couplings to couplings, field equations to field equations. The conservation of the source has no counterpart in the scalar sector: charge obeys continuity as a consequence of the field equations, while the scalar sector gives no law for its source. Hence the two sectors share a form; they are not shown to share an origin.

#### The two characteristic constants

**IV.06.T02 (Theorem, the two constants are derived separately; formal in part).**

1. *Kinematic.* In a closed reciprocal family of transformations of the hyperbolic branch, for $\omega_0\ne0$ and $k\ne0$, $(\omega^2-\omega_0^2)/k^2$ is one constant $c_*^2$ (II.02.T05). The labels of the members are ratios of magnitude below $c_*$; this is a bound on a parametrization of that family.
2. *Electromagnetic.* For the generator functional with inertia $\rho_s>0$ and stiffness $H>0$, on the uniform branch without sources and for $\mathbf k\ne0$, plane waves with non-zero derived fields $\mathbf X$, $\mathbf Y$ exist exactly for $\omega^2=c_{\rm EM}^2|\mathbf k|^2$ with $c_{\rm EM}^2=H/\rho_s$ (II.06.C02). This constant is the rate of a wave of one branch; it is not a bound.

Neither derivation uses the other. *(II.02.T05, II.02.T03; II.06.C02. Formal: the entries of II.02.T05, `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `entry_d`, and the constant, `common_ratio`, `common_ratio_two_rest_frequencies`, `composite_diag`, `closure_gives_K`; for a stationary pair without sources the four equations, `stationary_pair_maxwell_form`, and for plane waves of its fields with real amplitudes and one phase the relation, `plane_wave_equations_iff_amplitudes`, `plane_wave_exists_iff`, also for components with different phases, `phased_wave_equations_iff_amplitudes`, `phased_wave_exists_iff`; for modes `dispersion`, `nonzero_amplitude_dispersion`, the existence of a transverse wave, `free_transverse_solves`, `free_scalar`, with derived fields that are not zero, `transverse_wave_fields_nonzero`; and the bound on the labels, `label_below_constant`, `label_bound`.)*

**IV.06.P01 (Proposition, the conditions under which the two may be compared; formal in part).** A statement "$c_{\rm EM}=c_*$" has a meaning when the following are given, and is then the matching condition $H/\rho_s=c_*^2$:

1. *shared clocks and lengths:* the frequency and wave number of the kinematic family and of the wave are read with one clock and one unit of length;
2. *one background:* both are taken where the clock rate and the factor of lengths are the same; if the free field of the generator and matter both enter in the form with the kinetic part divided by the clock rate and the stored part multiplied by it — whether light enters in that form is not decided — then with a clock rate $N$ a wave of the generator and a body have, in the reference time, the constants $N\sqrt{H/\rho_s}$ and $Nc_*$ (when these are read with local clocks, the factor $N$ cancels); the two constants depend on $N$ in the same way and are equal exactly under the matching condition;
3. *an independent calibration of the kinematic constant:* $c_*$ is fixed from a family of actions that is not the electromagnetic wave itself, for example from the relation $\omega^2=\omega_0^2+c_*^2k^2$ of a body with $\omega_0\ne0$.

Under these conditions, equality is a relation between constants of two branches that can hold or fail. It is not derived in the theory, and it is not required. *(Formal, of condition 2: `wave_constant_in_background`, from the relation of frequency and wave number with these coefficients, and `constants_equal_iff_matching`; for the body, the limit $Nc_*$ of a rate $N\,c_*^2k/\sqrt{c_*^2k^2+\Omega^2}$, `body_constant_in_background`, and that this is its rate of place, `body_rate_in_background`. The relation of the wave from the functional is by hand.)* The two may be linked by an explicit parameter-matching condition; no common origin of the two is shown, and none is assumed here.

A wave rate and a bound are different notions: the first is a property of one branch; the second, where it holds, is a property of the labels of one family. Even under the matching condition no universal bound on rates follows.

#### Matter and light in one background

**IV.06.T03 (Theorem, one static pair reads both a ray and a slow body; formal in part).** *(Proof: Appendix M.5.)* In the background $\sigma$ of a centre, for small angles at the impact distance $b$: a ray in a medium with rate $c_0e^{-\lambda\sigma}$ is deflected by the angle $\lambda D$, and a slow body with rate of place $v$ and inertia $m_i>0$ by $g_mmD/(m_iv^2)$, both to first order in $\sigma$, with the same $D=\int\partial_\perp\sigma\,dl$ along the undeflected path. For every $\lambda$ and $g_m$ there is a static pair of factors that gives both readings, that of the body as the term in $1/v^2$ of its angle, which leads for small $v$ where $g_m\ne0$: the clock rate $N=e^{-\kappa\sigma/c^2}$ with $\kappa=g_mm/m_i$ and $c$ the constant $c_*$ of the energy relation of the body (it is not identified with the constant $c_0$ of the medium; the ray has the rate $c_0N/A$), and the factor of lengths $A=e^{(\lambda-\kappa/c^2)\sigma}$. The index of the ray is $A/N=e^{\lambda\sigma}$, and a body at rest has, to first order in $\sigma$, the acceleration $\kappa\nabla\sigma$. With this pair a body that passes with the rate $v$, $0<v<c$, is deflected, to first order in $\sigma$, by the angle $\big(\kappa/v^2+\lambda-\kappa/c^2\big)D$; where $\kappa\ne0$ the terms beside $\kappa D/v^2$ have, relative to it, the size $v^2|\lambda-\kappa/c^2|/|\kappa|$, and for $D\ne0$ they vanish exactly when $\lambda=\kappa/c^2$, that is, when $A=1$. *(Formal: `one_pair_reads_both`, for the index of the ray and the derivative of $-c^2\ln N$, which is the acceleration to first order in $\sigma$, `slow_body_acceleration_factor`, and `deflection_ratio`; with the factor of lengths, the canonical equations, that for $\dot{\mathbf p}$ at $\mathbf p=0$, `length_factor_hamiltonian_gradients`, the acceleration at rest $-c^2N\nabla N/A^2$, `acceleration_at_rest_with_length_factor`, and that its coefficient $\kappa e^{-2\lambda\sigma}$ differs from $\kappa$ by a term of first order in $\sigma$, so that the factor of lengths enters the acceleration at rest at second order only, `acceleration_at_rest_pair_of_factors`. By hand: the law of the ray, the two angles of deflection, the equation for $\dot{\mathbf p}$ at $\mathbf p\ne0$, and the angle at the rate $v$ with the pair.)*

Hence the two readings do not force a relation between the coupling of light and that of matter. A single geometry for all bodies requires that $\kappa=g_mm/m_i$ be common to them, which for $g_m\ne0$ means a common $m/m_i$; the two readings then *fix* the factor of lengths, where $D$ is known and not zero, to first order in $\sigma$ and exactly within the exponential form used here. A relation between $\lambda$ and $g_m$ is forced, at leading order for small $v$, only when the lengths are given independently, and the test is then $\lambda-\kappa/c^2$ against that factor. The factor $A$ is the same in every direction, while that of the static configuration of chapter 1 (IV.01.T06) is radial, and $\sigma$ is here the scalar of deformation and not the parameter of a change of scale; no relation between the two pairs is asserted. The ratio of the two angles, $\lambda m_iv^2/(g_mm)$ where $g_mD\ne0$, contains the rate of the body and is not a discrepancy in itself.

*Remark (the factor of lengths taken from the static configuration, proved by hand).* The static configuration of chapter 1 can serve as the factor that is given independently, if the background is identified with it, with the same clock and the same isotropic coordinates of place; this identification is a further premise. Its radial factor is first brought to an isotropic form. With $r=\varrho\,(1+w)^2$, $w=m_g/2\varrho<1$, where $m_g$ is the length parameter written $m$ in chapter 1, $dr/d\varrho=1-w^2$ and $1-2m_g/r=(1-w)^2/(1+w)^2$, so that

$$
N=\frac{1-w}{1+w},\qquad \frac{dr^2}{1-2m_g/r}+r^2d\Omega^2=A^2\,(d\varrho^2+\varrho^2d\Omega^2),\quad A=(1+w)^2,\qquad AN=1-w^2 .
$$

To first order in $m_g/\varrho$ this is $N=1-m_g/\varrho$, $A=1+m_g/\varrho$ and $AN=1$. The pair of IV.06.T03 has $AN=e^{(\lambda-2\kappa/c^2)\sigma}$. The comparison of the clock rates gives $\kappa\sigma/c^2=m_g/\varrho$, and that of the products, where $\sigma\ne0$, $\lambda=2\kappa/c^2$, both to first order; the ray is then deflected by $2\kappa D/c^2$, twice the part $\kappa D/c^2$ that the clock rate alone gives. Beyond the first order the exponential pair is not this configuration, since $AN=1-w^2$ there. Without the identification $\lambda$ and $\kappa$ remain independent.

**The standing of light in a region without matter.** The deflection of a ray where no matter is present is not, in the theory, evidence that a local field of spacetime acts on light there. In the model of IV.06.T03, with the contribution of the light to $\sigma$ neglected, the background is fixed by matter elsewhere through its equation, and the deflection is read from the assumed rate $c_0e^{-\lambda\sigma}$ (II.07.C02 for the dependence of the coefficients). Theorem IV.06.T03 concerns the values of two readings; it does not decide by what dependence these values arise.

**IV.06.T04 (Theorem, conditional as II.07.C02: exchange in the coupled model; restates II.07.C02; formal in part).** *(Proof: as for II.07.C02.)* With the coefficients of the electromagnetic generator depending on the scalar $\sigma$ alone, the energy that the field gives to the background is taken up by the scalar, and the momentum likewise with the opposite sign of the response; what leaves the field and the scalar is transferred to the charges and to matter; matter receives momentum at the rate $g_m\rho_m\nabla\sigma$ and energy at the rate $-g_m\rho_m\partial_t\sigma$ (the field and the scalar gain $g_m\rho_m\partial_t\sigma$, as the balance of section E.4 of *The equations of both sides* shows). *(II.07.C02. Formal for values at a point: `energy_balance_with_sources`, `momentum_balance_background`, `stress_divergence`, `scalar_stress_divergence`, `joint_momentum_balance`, `joint_balance_light_scalar`, `momentum_density_rate`; joined for functions of time and place, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`, `scalar_balances_of_function`, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`. By hand: as for II.07.C02.)*

Here the electromagnetic field and the scalar of deformation are coupled by an equation, and not merely compared.

#### The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| the table of IV.06.T01 | static sources; uniform coefficients; the coupled model |
| $c_*$; $c_{\rm EM}$ | each in its own branch |
| $c_{\rm EM}=c_*$ | a matching condition; meaningful under IV.06.P01 |
| one pair $(N,A)$ for a ray and a slow body | static background; small angles; slow bodies, at leading order for small $v$; $m/m_i$ common |

**The three kinds of statement distinguished.** *Mathematical lemmas:* IV.06.T01 to T04. *Model choices:* the scalar sector with matter held fixed; a ray in a medium of rate $c_0e^{-\lambda\sigma}$; the constants $\lambda$, $g_m$, whose values are not determined. *Observational evidence:* none used (comparisons are in Appendix O of Papers II, III and IV).

#### Conditions and open points of chapter 6

**Representability alone.** This label (Appendix A.9) applies to the conditions of comparison (IV.06.P01).

**The kind of relation.** The two static sectors have a common form. For the two constants no relation is shown, and a matching condition is optional. For matter and light in one background the relation is representability of two readings by one pair of factors, which, in the setting of IV.06.T03, is available for every $\lambda$ and $g_m$ and so tests nothing by itself.

**Not shown — the open part of this chapter.**
- Joint readings of matter and light under one protocol with a factor of lengths given independently.
- Anything beyond static sources, small angles and slow bodies.
- A common origin of the two sectors, or of the two constants.
- A law for the source of the scalar sector.

### A.7 Renormalization and closure under aggregation

**Results used.** The chapter uses aggregation and its order (I.03, I.17), the criterion for a reduced evolution (IV.02.T02) and for a scale action (I.16.T03), the two-mode model with its coupling (III.07.T02, III.10.T01) and the Gibbs weights (II.08.C01).

**Terms.** A *change of scale* from a finer to a coarser description is a map of the finer weights, or of the finer functional, to the coarser. An *effective parameter* is a parameter of the coarser description of the same form as one of the finer. A *flow* is a family of changes depending differentiably on the logarithm of the ratio of scales.

**Known results.** The Gaussian aggregation of IV.07.C01 and IV.07.C02 is the semigroup of Ornstein and Uhlenbeck with the equation of its covariance (Uhlenbeck and Ornstein (1930)), and the composition of IV.07.T01 is that of Chapman and Kolmogorov. The change of a coupling by summing over part of the variables is the block construction of Kadanoff (1966) and Wilson (1971); the chain of IV.07.C03, with $\tanh K'=\tanh^2K$, is the standard exactly soluble example, see Nelson and Fisher (1975). The flow of IV.07.C04 has the form of the one-loop flow of a gauge coupling, see Gross and Wilczek (1973) and Politzer (1973).

#### Scale change as aggregation; composition

**IV.07.T01 (Theorem, two successive changes equal the direct change; formal).**

1. *Sums.* For maps $\pi_2:\Omega\to X$ and $\pi_3:X\to Z$ of finite sets: summing a function over the cells of $\pi_2$ and then over those of $\pi_3$ is summing over the cells of $\pi_3\circ\pi_2$.
2. *Functionals.* For kernels with positive entries between finite non-empty sets, with the change of a functional $S$ defined by $\mathscr R_T(S)=-\ln T(e^{-S})$: $\mathscr R_{T_{32}}\big(\mathscr R_{T_{21}}S\big)=\mathscr R_{T_{32}T_{21}}S$.
3. *Readings.* A reading that depends only on the coarsest description has the same weighted mean at every finer level, the weight of a cell being the sum of the weights in it. A product of two transported readings is in general not the transport of the product.

*Proof.* (1) Regroup the finite sum. (2) $e^{-\mathscr R_{T_{21}}S}=T_{21}e^{-S}$; apply $T_{32}$. (3) Apply the defining property of a conditional mean twice; for the last sentence, note that the conditional mean of a product is in general not the product of the conditional means. ∎ *(Formal: `tower_property`, `finite_rg_composition`, `coarse_reading_mean`, `transported_product_differs`, and with positive weights `transported_product_differs_positive`.)*

Hence a change of scale given as an aggregation composes by construction. It remains to be examined whether the *parameters* of a model of fixed form are carried to parameters of the same form, and whether these changes of parameters compose.

#### Effective parameters that close

**IV.07.C01 (Conditional theorem, one parameter of a Gaussian weight; formal).** *(Proof: Appendix M.5.)* For the weight $e^{-kx^2/2}$ under the Gaussian aggregation with drift $c$ and diffusion $D\ge0$, the parameter $y=1/k$ obeys $y'=2cy+2D$, solved by

$$\Phi_s(y)=e^{2cs}y+\tfrac Dc\big(e^{2cs}-1\big)\quad(c\ne0),\qquad\Phi_s(y)=y+2Ds\quad(c=0).$$

Then $\Phi_u\circ\Phi_s=\Phi_{s+u}$. *Model:* a Gaussian weight under that aggregation. *Domain of scales:* $y>0$ and forward intervals $s,u\ge0$, a semigroup; on it $\Phi_s(y)>0$. For $D>0$ a backward interval is not an aggregation and can leave the domain: $c=D=1$, $s=-\tfrac12\ln2$, $y=\tfrac14$ gives a negative value. The rate exists at every scale of the domain, so in this case there is a flow. *(Formal: `parameter_step_composes`, `parameter_step_zero_drift`, `k_step_composes`, `k_step_is_inverse_form`, `parameter_step_pos`, `k_step_composes_on_domain`, `parameter_step_leaves_domain`; the solution of the rate equation, `parameter_step_solves`, `parameter_step_zero_drift_solves`; that the aggregation gives this change, `gaussian_aggregation`, with, for $c\ne0$, `gaussian_aggregation_parameter` and, for $c=0$, `gaussian_aggregation_zero_drift`.)*

**IV.07.C02 (Conditional theorem, several parameters without commutation; formal in part).** *(Proof: Appendix M.5.)* For a constant drift matrix, a symmetric positive semidefinite diffusion and a symmetric positive definite initial matrix, the change of $Y=K^{-1}$ over a forward interval is $Y\mapsto N(Y+Q)N^{\mathsf T}$ with $M$ the transport, $N=M^{-1}$ and $Q$ the accumulated noise; two successive changes are one change of this form with transport $M_sM_u$ and noise $Q_s+M_sQ_uM_s^{\mathsf T}$. No commutation of drift and diffusion is used. *(Formal, the composition of two changes of the stated form: `matrix_parameter_composes`, `transport_inverse_composes`. By hand: that the change of the model over a forward interval has this form, Appendix M.5.)*

**IV.07.C03 (Conditional theorem, a chain, changed by integer factors; formal).** *(Proof: Appendix M.5.)* For a chain of variables $\pm1$ with weight $e^{Kss'}$ for neighbours, $K$ real ($K>0$ for the continuation below): summing over the middle one of three gives a weight of the same form with $\tanh K'=\tanh^2K$; keeping every $b$-th variable gives $\tanh K_b=\tanh^bK$. So a change by $a$ followed by a change by $b$ is the direct change by $ab$.

The figure below shows the change of the coupling.

<!-- figure: decimation -->

*Where a flow exists.* Changes by integer factors alone define no derivative in the scale. Here, with $t=\tanh K$, a continuation exists: $t_l=t^{\,e^l}$, $0<t<1$, with $dt_l/dl=t_l\ln t_l$; if a continuation to every positive factor is required to exist, to compose and to be continuous, it is this one (the change by $1/n$ must invert the change by $n$, so the change by $p/q$ is $t\mapsto t^{p/q}$, and continuity gives the rest). The existence of changes by other than integer factors is an additional input. For $K<0$ there is no real continuation. *(Formal: `decimation_sum`, `decimation_parameter`, `decimation_tanh`, `chain_power`, `chain_power_parameter`, `decimation_composes`, `decimation_flow`, `chain_two_bonds`, `chain_parameter`; the uniqueness of the continuation, `chain_continuation_unique`. The value of $b$ bonds with the variables between the ends summed one after the other, `chainBondSum`, `chain_bond_sum`; the case $K<0$, `chain_no_continuation_negative`. The sum over all configurations of these variables, `chain_configuration_sum`. That the powers $t\mapsto t^{\,b}$, for every real factor $b=e^l>0$, map $(0,1)$ into itself, extend the integer factors, compose and are continuous in $b$, `chain_continuation_exists`; existence and uniqueness together, `chain_continuation_exists_unique`.)*

*Proof of the first step.* $\sum_{s_2=\pm1}e^{K(s_1s_2+s_2s_3)}=2\cosh\big(K(s_1+s_3)\big)$, which is $2\cosh2K$ for equal and $2$ for opposite neighbours: of the form $A\,e^{K's_1s_3}$ with $e^{2K'}=\cosh2K$. ∎

**IV.07.C04 (Conditional theorem, a truncated flow of a coupling; formal).** For the change $\mathcal T_r(g)=g/\sqrt{1+c\,g^2\ln r}$ of a coupling $g\ne0$ over a ratio $r>0$ of scales, on the domain $1+c\,g^2\ln r>0$ (the value $g=0$ is preserved; for two successive changes, both $1+c\,g^2\ln r_1>0$ and $1+c\,g^2\ln(r_1r_2)>0$): $1/\mathcal T_r(g)^2=1/g^2+c\ln r$, so the change over $r_1$ followed by $r_2$ is the change over $r_1r_2$. *(Formal: the first relation for every $g\ne0$, `truncated_flow_inverse_square`; the composition of the maps for every real $g$, `truncated_flow_composes`; for $g>0$ also the additivity of $c\ln r$ in $1/g^2$, `one_loop_composition`.)*

This is the solution of a rate equation truncated at its first term, $dg/d\ln r=-\tfrac c2g^3$; the statement is about that truncated equation, on the domain $1+c\,g^2\ln r>0$.

#### Composition is necessary and not sufficient

**IV.07.X01 (Counterexample: a change that does not compose; a rule that composes and is not the change of scale of the model; formal).** (a) The change of first order in the interval, $k\mapsto(1-2s)k$, agrees with the exact change of IV.07.C01 at $c=1$, $D=0$ to first order and does not compose: two steps differ from the direct step by $4su\,k$. (b) For the chain, the rule $K\mapsto K/b$ composes but is not the change of the chain: for $K=1$ and the factor four it gives $0.25$ against $0.3501$. Every map $y\mapsto e^{as}(y+\kappa)-\kappa$ composes, whatever $a$ and $\kappa$. *(Formal: `truncated_step_defect`, `parameter_step_composes`; the two numbers, `chain_factor_four_values`; the agreement to first order in (a), with the bound $4s^2\lvert k\rvert$ of the difference for $\lvert2s\rvert\le1$, `truncated_step_first_order`.)*

Thus a change can fail the test of composition, and a rule that is not the change of scale of the model can pass it. The coefficients are fixed by the rate equation or by the aggregation itself. A shared law of composition, or a shared notation, does not show that two changes of scale are the same.

#### An effective parameter that does not close

**IV.07.T02 (Theorem, the average over unobserved couplings composes; its coupling does not close; formal).** In the two-mode model the coupling enters the connected correlation through a phase $e^{-ig\theta}$.

1. The average over the couplings $g_0\pm d$ is $\cos(d\theta)$ times the phase of $g_0$.
2. Averaging over an independent spread $d_2$ and then over $d_1$ is the direct average over the four couplings, with the factor $\cos(d_1\theta)\cos(d_2\theta)$.
3. Where that factor has modulus below one, no single real coupling gives the averaged phase at that $\theta$.

*Proof.* The first statement is $\tfrac12(e^{-i(g_0+d)\theta}+e^{-i(g_0-d)\theta})=\cos(d\theta)e^{-ig_0\theta}$. Its repeated use gives the second. The third holds because a phase has modulus one. ∎ *(Formal: `two_stage_coupling_average`, `no_effective_coupling`, `average_over_two_couplings`; statement 3 for the factor of statement 2, `no_effective_coupling_two_spreads`; the phase in the connected correlation, `connected_value`.)*

Here the aggregation of the *readings* composes, and where the factor of the average has modulus below one there is no map of the *coupling* within the one-parameter family: the reading after aggregation is not that of the model with another coupling. A distribution of couplings, or the phase times the factor of (1), gives it; what fails is a description at the coarser scale by a model of the same form with changed parameters.

#### Scale actions and aggregation

**IV.07.T03 (Theorem; restates I.16.T03; formal).** For a scale action $F(r)=\sum_kr^kP_k$ with finitely many distinct integral weights and complementary projections, over a field of characteristic zero, and a linear aggregation $A$: the kernel of $A$ is invariant under $F(r)$ for every non-zero ratio $r$ exactly when it is invariant under every projection $P_k$, and then, and only then, an induced scale action exists on the aggregated readings. The aggregation is a reduction in the strict sense when its kernel is not zero. *(Proof: Appendix M.5. Formal: `kernel_invariant_iff_projections`, `no_quotient_action`, `reduced_evolution_iff`; in any dimension `kernel_invariant_iff_projections_linear`, `laurent_module_coefficients_zero_on`, and for the induced map at each $r$, `induced_action_on_readings_iff`; that the induced maps are linear and form a scale action, `induced_scale_action`; the last sentence, `aggregation_not_injective_iff_kernel`.)*

This is the criterion of chapter 2 for the pair "act by a change of scale" and "aggregate". It decides when the two may be exchanged for a scale action of this form and a linear aggregation.

**IV.07.T04 (Theorem, an inversion inside a stated setting; formal).** *Conditions.* $\eta\ne0$. For a real matrix $M$ of size two and determinant one, a relative scale action, and $h>0$: $\det\big(h(M-1)\big)=h^2(2-\mathrm{Tr}\,M)$. For $M$ with trace $e^{\eta}+e^{-\eta}$ (eigenvalues $e^{\pm\eta}$) this is $-4h^2\sinh^2(\eta/2)$, and if $e^{2S}$ is its absolute value then $|\eta|=2\,\mathrm{arsinh}\big(e^S/2h\big)$: the parameter of the action is recovered in magnitude, not in sign, from the one arithmetic reading $S=\tfrac12\ln\lvert\det(h(M-1))\rvert$ and the given number $h$. *(Formal: `relative_action_matrix_determinant`, `relative_action_matrix_sinh`, `relative_action_inversion_abs`.)*

#### The equations of chapter 7, with their domains and conditions

| Effective parameter | Model | Domain of scales | Composes | Flow |
|---|---|---|---|---|
| $y=1/k$ | a Gaussian weight under aggregation with drift and diffusion | $y>0$; forward intervals | yes | yes: $y'=2cy+2D$ |
| the matrix $K^{-1}$ | several variables, constant drift matrix | positive definite; forward intervals | yes | yes |
| $\tanh K$ | a chain with neighbour weights, $K$ real | integer factors; for $K>0$ any positive factor, with an added input | yes | with the added input: $dt_l/dl=t_l\ln t_l$ |
| $g$ | the truncated rate $-\tfrac c2g^3$ | $1+cg^2\ln r>0$ | yes | yes, by definition |
| a coupling under an average over unobserved couplings | the two-mode model | — | the readings: yes | no effective coupling exists where the factor of the average has modulus below one |

#### Conditions and open points of chapter 7

**Conditional.** Effective parameters close and compose, each in its model and on its domain, for one Gaussian parameter (IV.07.C01), for several (IV.07.C02), for a chain (IV.07.C03) and for a truncated flow (IV.07.C04).

**The kind of relation.** Between descriptions at two scales the relation is a one-way reduction (an aggregation) where the aggregation is many to one, with an induced map of parameters only where the form of the model is preserved. Where the form is not preserved (IV.07.T02), the relation is an equality of aggregated readings with no reduced model of the same form.

**Not shown.**
- A renormalization map for the field models of Paper III, chapter 7: no such map is specified, and there is no pair of successive changes of resolution with a map of the coupling to test.
- A flow for those models; fixed points; exponents.
- Whether a given change by integer factors embeds in a continuous family; in general it need not.
- The relation of the weights of an abstract scale action to the parameters of these statistical models.

### A.8 Discrete and continuous dynamics at finite resolution

**This chapter is partial.** Four correspondences are proved, each on its domain, and one map from dense samples to all scales under cited hypotheses. The external theorems of arithmetic tensor geometry are cited and matched, not verified. A correspondence between a discrete and a continuous description of a *system with its evolution* is not obtained from a discrete law given independently.

**Results used.** The chapter uses results of Paper I, chapter 21, which are restated with the identifiers they have there; the criterion of chapter 2 and its rules of tolerance (IV.02.T01, IV.02.T05); map 13 of chapter 2; the spectral types and the counting bound (III.01.T04, III.01.C01, III.01.X02); and the return amplitude (III.03.T04).

**Terms.** $D$ is a map from a discrete description to a continuous one; $T_d$, $T_c$ the actions on the two sides; the relation examined is $D\,T_d=T_c\,D$. For two readouts of one family (IV.08.T02) the map is written $T$ and the two evolutions $U_d$, $U_c$; in IV.08.T04 $D$ is the map of the exponents.

**Known results.** The sampling of a wave, its injectivity inside the first band and the aliasing beyond it (IV.08.T05) are those of the sampling theorem, see Shannon (1949). The correspondence of binary records and the interval (IV.08.T03) is the classical binary expansion.

#### What a full equivalence would be

**IV.08.T02 (Theorem, the criteria of full equivalence; restates I.21.T01; formal).** Two models with common names of actions and tests are *fully equivalent* when a correspondence between their states reaches every state on both sides, preserves every reading and is preserved by every action; the actions are taken to be defined on every state (for partial actions see I.21.D01).

1. A full equivalence exists exactly when there is a bijection of the quotients by indistinguishability that keeps every reading and intertwines every action.
2. For two readouts $P_d$, $P_c$ of one family onto their images, a bijection $T$ with $P_c=TP_d$ exists exactly when the two readouts have the same fibres; it is then unique.
3. If an evolution of the family induces evolutions $U_d$, $U_c$ of both readouts, then $T\,U_d=U_c\,T$ for the $T$ of (2).

*(Proof: Appendix M.5. Formal: `fullEquivalence_iff_quotient_bijection`, `bijective_factor_iff_fibers`, `factor_unique`, `conjugacy_of_common_classes`.)*

Statement 3 is the relation $D\,T_d=T_c\,D$; it applies when both actions are induced from one evolution of common data; otherwise the relation must be proved separately.

**IV.08.X01 (Counterexample: finite checks do not give full equivalence; restates I.21.X01; formal).** The strings that are eventually zero and all strings give the same records for every finite list of tests, each of which reads one coordinate, and differ in the complete records. Two pairs of fair bits, $(B,B)$ and $(B,1-B)$, have the same law of each coordinate and different joint laws. *(Formal: `finite_tests_do_not_separate`, `equal_marginals_not_joint`.)*

#### Four correspondences, each with its domain

**IV.08.T03 (Theorem, binary records and the unit interval; restates I.21.T02, I.21.T03; formal).** *(Proof: as for I.21.T02; statement 3 in Appendix M.5.)* For a word $w$ of length $n$ with rank $k(w)=\sum_jb_j2^{n-j}$ and relative rank $r_n=k/2^n$:

1. prepending a symbol $i$ acts on readings as $R\mapsto(i+R)/2$: the discrete action and a continuous one are intertwined;
2. for an infinite string the $r_n$ converge to $R=\sum_jb_j2^{-j}$ with $0\le R-r_n\le2^{-n}$;
3. the reading $R$ is a bijection of the strings modulo boundary pairs $(w0111\ldots,\ w1000\ldots)$ onto the unit interval, and an isometry for the distance $|R(\omega)-R(\eta)|$.

*(Formal: (1), `prefix_action_intertwines`, on relative ranks `prefix_action_relative_rank`, and on the readings of infinite strings `prefix_action_on_reading`; (2), `partial_readings_tendsto`, with `partial_reading_eq_relative_rank`, and `reading_bound`; (3), `reading_eq_iff_equal_or_boundary`, `reading_on_quotient_bijective_isometry`, with `reading_surjective_on_unit_interval`; also `reading_close`, `boundary_pair_adjacent`, `boundary_pair_same_reading`, `reading_mem`, `neighbours_iff_boundary`.)*

*Domain:* records modulo boundary pairs. *Preserved:* the action of prepending; the distance, which is defined from the reading. *Inverse:* the binary expansion. *Lost:* the distinction within a boundary pair.

**IV.08.C01 (Conditional theorem, integral weights against the response of a scale action; restates I.21.C01; formal).** *Conditions.* The weights are the occupied ones, $P_k\ne0$. For $F(r)=\sum_{k\in s}r^kP_k$ over a field of characteristic zero, $s$ a finite set of integers, with $F(rt)=F(r)F(t)$ for all $r$, $t$ of an infinite set of non-zero ratios and $F(1)=1$: the discrete data — the weights $k$ with their complementary projections $P_k$ — and the response $r\mapsto F(r)$, continuous when the ratios are positive real numbers, determine each other; the projections are the Lagrange polynomials of the generator $\sum_kkP_k$. *(Proof: Appendix M.5. Formal: `projections_of_composition_on`, `sum_projections_of_unit`, `scaleFamily_coefficients_unique_on`, `occupied_weights_determined`, `projection_from_generator`, for matrices; for linear maps in any dimension `projections_of_composition_linear`, `sum_projections_of_unit_linear`, `occupied_weights_determined_linear`, `projection_from_generator_linear`.)*

*Domain:* one family of scale actions of that form. *Lost:* nothing, on that family. That the exponents are integers is part of the form assumed.

**IV.08.X02 (Counterexample: composition alone does not give integral weights; restates I.21.X02; formal).** A continuous family $F(rt)=F(r)F(t)$ on the positive reals may have $F(r)=r^\alpha$ with $\alpha$ not an integer. Integrality needs a further condition, such as a holomorphic and single-valued continuation to the non-zero complex numbers, or the form above (single-valuedness alone does not suffice: $|z|^{1/2}$ is single-valued and multiplicative there). *(Formal, the example $\alpha=\sqrt2$: `sqrt_two_response`, `sqrt_two_not_laurent`, and that it is continuous and multiplicative on the positive reals and no integer power, `sqrt_two_family_continuous_multiplicative`; the example $|z|^{1/2}$: `sqrt_modulus_multiplicative_not_integral`; that a function holomorphic and multiplicative on the non-zero complex numbers and not identically zero is an integer power, `holomorphic_multiplicative_integral_weight`; that a holomorphic continuation of a family multiplicative on the positive ratios is multiplicative there, by the identity theorem, `holomorphic_multiplicative_of_positive`, and so is an integer power when it is not identically zero, `holomorphic_continuation_integral_weight`.)*

**IV.08.T04 (Theorem, exponents against the logarithm; restates I.21.T04; formal).** For a positive rational $r=\prod_pp^{n_p}$ the family of exponents $(n_p)$ is additive under multiplication, and $D(n)=\sum_pn_p\ln p$ is an additive injective map into the real line, with dense image. No single exponent extends continuously to the positive reals: the ratios $(2^n+1)/2^n$ tend to one, while their exponent of two is $-n$. *(Proof: Appendix M.5. Formal: `coordinate_map_additive`, `coordinate_map_injective`, `log_group_dense`, `valuation_not_continuous`, `valuation_sequence_tends`, `log_rationals_dense`; that no exponent, for any prime, extends continuously, `no_exponent_extends_continuously`; that the image is the set of the logarithms of the positive rationals, `coordinate_map_value`, `coordinate_map_onto_log_rationals`.)*

*Domain:* the positive rationals. *Preserved:* composition. *Inverse:* on the image, by unique factorization. *What the completion keeps and loses:* the logarithm and the distance extend to the continuum; the single exponents do not. Three objects must be distinguished: the powers of one ratio, which form a discrete subgroup; all positive rationals, which form a dense one; and integral weights, which label how components respond to any ratio.

**IV.08.T05 (Theorem, a wave and a chain; map 13 of chapter 2; formal).** *(Proof: Appendix M.3.)* The samples of $\cos kx$ on a chain of spacing $a$, at the sites $x_n=na$ with $n$ an integer, are eigenvectors of minus the second difference divided by $a^2$, with the eigenvalue $2(1-\cos ka)/a^2$, which differs from $k^2$ by at most $k^4a^2/12$ and is never equal to it for $k\ne0$. The sampling is one-to-one on $0\le ka\le\pi$; outside, $k$ and $k+2\pi/a$ have the same samples. *(Formal: `sample_second_difference`, `chain_symbol_bound`, `chain_symbol_strict`, `sampling_injective`, `sampling_alias`; the bound in time of map 13, `sin_cubic_lower`, `chainFrequency_sq`, `chain_solution`, `standing_wave_chain_bound`.)*

*Domain:* waves of one wave number. *Preserved:* the evolution, to a stated tolerance for a stated time. *Lost:* wave numbers beyond the first band.

*An exact evolution of the samples exists and is not the chain.* Consider the pairs $(u,\dot u)$ of a displacement and its rate, both in the span of the waves $\cos kx$ with $0\le ka<\pi$. Let $U_t$ be the evolution of the wave equation on pairs (which composes), and let $F$ be the sampling of both members. On this span, which is invariant under the evolution $U_t$, the sampling $F$ (from the continuous to the discrete side, the opposite direction to the map $D$ of this chapter) is one-to-one, because the sequences $n\mapsto\cos(\theta n)$ for distinct $\theta$ in $[0,\pi)$ are linearly independent (they are combinations of distinct characters of the integers), so $V_t=FU_tF^{-1}$, defined on the image of $F$, is an evolution of the samples with $FU_t=V_tF$ exactly. It is not local on the chain: a difference operator of finite range has a trigonometric polynomial as its factor on $\cos kx$, which cannot equal $k^2$ on an interval. The nearest-neighbour chain is an approximation of this exact evolution, with the error above. Hence, for this one equation, a discrete description with an exactly intertwined evolution exists on a stated domain; it is obtained by transport from the continuous one, not from a discrete law given independently. *(Formal: the linear independence, `cos_samples_linearIndependent`; that the sampling is one-to-one on the span, `sampling_injOn_firstBandSpan`; for each evolution of the pairs in the span at one time, a map of the samples that it intertwines, `exact_sample_evolution`; and that no operator of finite range has the factor $k^2$ on an interval, `finite_range_factor_not_square`; that from every pair in the span a solution of the wave equation starts which stays in the span, `wave_equation_keeps_first_band`; and that the maps $V_t$ compose on the image of $F$ when the $U_t$ compose, `exact_sample_evolution_composes`. By hand: that this solution is the only one, so that the $U_t$ are determined and compose.)*

#### The cited theorems and a map built on their hypotheses

**IV.08.K01 (Known results; cited from a preprint, not verified; restates I.21.K01).** The source is OpenAI (2026), Theorem 1.3 and Corollary 2.2. For a non-zero tensor with algebraic-integer entries whose indices are placed at points of the plane, in the sense defined there, and its loss $L(\lambda)$ at a positive scale $\lambda$: (H1) $L\ge0$ and non-decreasing in the scale; (H2) $L(\lambda)/\lambda$ non-increasing; (H3) $\int L(\lambda)\le\lambda h$ with a constant $h$ of the tensor (in the preprint the total is a sum over the primes of expected values, and $h$ the archimedean height).

**The hypotheses matched.** The theorem requires a non-zero placed tensor with algebraic-integer entries, and every positive scale. For the tensor $T_n=\mathrm{diag}(1,\dots,n)$, its two indices placed one unit apart, these hold for $n\ge1$, and (H3) is proved independently with $h=\ln(n!)/n$: at a prime $p$ put $a_k=v_p(k)\ln p$ for $k=1,\dots,n$, so that the loss at $p$ is $\ln n-\ln\sum_ke^{-\lambda a_k}$; it is non-negative because every term is at most one, and by convexity $\frac1n\sum_ke^{-\lambda a_k}\ge e^{-\lambda\bar a}$ with $\bar a$ the mean of the $a_k$, so it is at most $\lambda\bar a$; the sum of the $\bar a$ over the primes up to $n$ is $\ln(n!)/n$. *(Formal: `theorem_six`.)* The matrix case of the cited theorem is stated with the invariant factors of Smith, which are not the diagonal entries (for $n=6$: $1,1,1,2,6,60$); at each prime the valuations of the invariant factors are those of the diagonal entries in increasing order, so the sum is the same (by hand). The loss is unchanged by unimodular changes of basis, but not by a change of the lattice: as a map from $\mathbb Z^n$ onto the lattice $T_n\mathbb Z^n$ the same map has the identity as its matrix, and no loss (by hand): the comparison depends on the lattice and is a check of consistency across scales, not a classification of labels.

**IV.08.T01 (Theorem, conditional on the hypotheses of an external theorem: the response from dense sample scales, and how an error propagates; restates I.21.C02, to which items 3 and 4 are added; formal).** Let the loss $L(\lambda)$ be a family of measurable functions on a measure space, indexed by the positive scales. Under (H1) to (H3), which are hypotheses of an external theorem and are not verified, for $0<a<b$:

$$0\le L(b)-L(a)\le\frac{b-a}{a}\,L(a)\ \text{ at every point},\qquad\int|L(b)-L(a)|\le(b-a)\,h .$$

So $\lambda\mapsto L(\lambda)$ is Lipschitz with constant $h$ into the integrable functions. The consequences are as follows.

1. *The map.* The restriction of the response to a dense set of sample scales has exactly one continuous extension to all positive scales, as a map into the integrable functions.
2. *Composition.* The restriction intertwines those dilations of the scale that keep the set of sample scales.
3. *Invariants.* Monotonicity in the scale, the monotonicity of $L/\lambda$, and the bound (H3) pass to the extension, the first two as inequalities between integrable functions, that is, almost everywhere for each pair of scales.
4. *Propagation of an error.* If the response is known at a sample scale $a$ to within $\varepsilon$ in the mean, then at a scale $b$ it is known to within $\varepsilon+|b-a|\,h$; for a set of samples of mesh $\delta$ the error at any scale is at most $\varepsilon+\delta h$.

*Proof.* By (H2), $L(b)\le\frac baL(a)$, and with (H1) the pointwise bound. The loss is non-negative and measurable, so its integral is defined, possibly infinite; by (H3) it is finite, and the loss is integrable; integrate the pointwise bound and use (H3). (1) A Lipschitz map on a dense subset of the line into a complete space extends uniquely. (3) Each property is an inequality between the values at one or two scales; a pair $a<b$ is the limit of pairs of samples in the same order, and such inequalities are kept by limits in the mean. (4) The triangle inequality with the Lipschitz bound: the estimate at $b$ is the known value at a sample $a$ within the mesh, so the mesh enters once. ∎ *(Formal: `pointwise_scale_change`, `mean_scale_change`, the bounds; `extension_exists`, `extension_keeps_bound`, `agree_on_dense_scales`, the extension, its bound and uniqueness among Lipschitz extensions; `lipschitz_of_mean_bound`; `continuous_extension_unique`, uniqueness among continuous maps; `sample_scales_dense`, the density of the scales $2^i3^j$; `sample_restriction_intertwines_dilation`, for (2), with `dilation_lipschitz` for the constant of the dilated family; `error_propagation`, `error_at_mesh`, for (4); `losses_lipschitz_in_integrable_functions`, that the losses are integrable and form a Lipschitz family in the complete space of integrable functions; `invariants_pass_to_extension`, for (3); `theorem_six` for the paragraph on the hypotheses.)*

**What this map is, and is not.** The map goes from a response sampled on a dense set of scales to the response on all scales. The sample set is dense, not discrete. The map is therefore not a correspondence between a discrete and a continuous description of a system. When (H1) to (H3) are assumed, only their consequences are verified here; the theorem that supplies them is external.

**IV.08.X03 (Counterexample: density of the sample scales without the bound does not suffice; formal).** The additive reading $F(i\ln2+j\ln3)=i$ on the dense group generated by $\ln2$ and $\ln3$ changes by $84$ across a step of the logarithm of the scale of about $2\cdot10^{-3}$. No bound $\lvert F(s)\rvert\le C\lvert s\rvert$ holds: by density there are arbitrarily small non-zero steps $s=i\ln2+j\ln3$, and a step with $\lvert s\rvert<\ln3$ has $i\ne0$, so $\lvert F(s)\rvert\ge1$ on it. *(Formal, the step $0<53\ln3-84\ln2<22\cdot10^{-4}$: `dense_reading_step`; the density and that the reading is well defined: `log_group_dense`, `coordinate_map_injective`; that no bound holds: `dense_reading_no_bound`, `dense_reading_exceeds_every_bound`; the remarks on small steps: `arbitrarily_small_steps`, `small_step_first_coordinate`; that the step lies between $2\cdot10^{-3}$ and $2.2\cdot10^{-3}$: `dense_reading_step_size`.)*

**IV.08.T06 (Theorem, a check of consistency between a geometric and an arithmetic reading; formal in part).** Let $F(r)=\sum_kr^kP_k$ be a scale action with orthogonal projections of ranks $d_k$, $\sum_kd_k=d$, with integral weights. *Geometric reading:* the distance of a step in the norm of matrices, $D(\delta)^2=\lVert F(e^\delta)-F(1)\rVert^2=\sum_kd_k(e^{k\delta}-1)^2$. *Arithmetic reading:* at a prime $p$ and with an integer $N\ge\max|k|$ the matrix $p^NF(p)$ in a lattice adapted to the projections is diagonal with the entries $p^{N+k}$; its loss at $p$, for two indices one unit apart, is $L_p(\lambda)=\ln d-\ln\sum_kd_kp^{-\lambda(N+k)}$, and $\bar k=L_p'(0^+)/\ln p-N=\tfrac1d\sum_kd_kk$. Then
$$\frac1d\lim_{\delta\to0}\frac{D(\delta)^2}{\delta^2}-\bar k^2=\frac1d\sum_kd_k(k-\bar k)^2\ge0,$$
the variance of the weights, which is zero exactly when all occupied weights are equal. For $\mathrm{diag}(r,1,r^{-1})$: mean zero, variance $2/3$. *(Proof: Appendix M.5. Formal: `weighted_variance_identity`, `weighted_variance_zero_iff`, the identity and the case of equality; `geometric_reading_limit`, `arithmetic_reading_rate`, the two limits; `three_weights_example`; for one weight to each basis vector `joint_identification`, `joint_variance_pos`, `joint_variance_zero`, `loss_rate`, `level_moments_at_zero`, `geometric_reading_rate`; that the squared norm of the step is the displayed sum, `step_norm_identity`; the diagonal form of the matrix $p^NF(p)$, `scale_action_adapted_diagonal`. Its loss is by hand.)*

#### Finite observation and the type of a spectrum

**IV.08.T07 (Theorem, finite observation does not decide discreteness; formal in part).** *(Proof: Appendix M.5.)*

1. On one space with one scale action there are energies of pure point, of continuous and of mixed type (III.01.X02, where the scale action is a multiple of the identity): a scale action does not in general decide the type.
2. A test over a finite time $T$ has a limited resolution in energy, on the scale of the action constant over $T$: the average of the squared return amplitude over $[-T,T]$ differs from its limit by terms of modulus at most $|a|/(T|E-E'|)$, times the two weights, for each pair of energies, so at a fixed positive tolerance close levels and a continuous band are not distinguished at finite $T$: replacing each level by a band of half-width $\delta$ about it changes the return amplitude for $|t|\le T$ by at most $T\delta/|a|$ and its squared modulus by at most $2T\delta/|a|$ (III.03.T04); conversely the return amplitude of every state is reproduced for $|t|\le T$, within any positive tolerance, by finitely many levels (Appendix M.5). With exact readings the two differ as functions of time, though not at every time (two levels of equal weight at the distance $\Delta$ and their bands of one shape both have return amplitude zero at $t=\pi a/\Delta$): the amplitude of finitely many levels is almost periodic and returns arbitrarily near one, while that of bands with densities tends to zero. Hence exact readings over all times separate levels from bands, whereas a finite window at a positive tolerance does not.
3. Finitely many levels below every threshold follow from a cost that grows with the weight, when the projections on low weights have finite rank (III.01.C01), not from the finiteness of what is observed: for a bounded energy on a space of infinite dimension, such as $He_k=w_ke_k$ with bounded $w_k$, infinitely many states lie in one window.

*(Formal, of (2): `phase_change_le`, `time_average_limit`, the average over $[-T,T]$ as the integral of its kernel, and its limit, in units with the action constant one, `time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, the size of the terms by which it differs from its limit, `return_average_term_bound`; the bounds for bands, `band_return_amplitude_close` for finitely many levels and `band_return_amplitude_close_all_levels` for any family; the zeros, `two_levels_return_zero` for the two levels and `two_bands_return_zero` for the two bands; `band_return_amplitude_tends_to_zero`; of (3): `bounded_levels_infinite_in_window`. By hand: statement 1; in (2) the converse, by finitely many levels; in (3) the first clause. The return of the amplitude near one in (2) is cited. See III.01.X02, III.03.T04, III.01.C01.)*

Hence observations of the return amplitude in a finite window at a positive tolerance are compatible both with a discrete and with a continuous spectrum; the discrete description needs a separate hypothesis.

#### The equations of chapter 8, with their domains and conditions

| Correspondence | Domain | Preserved | Inverse | Standing |
|---|---|---|---|---|
| binary records $\to$ unit interval | records modulo boundary pairs | prepending; the distance | binary expansion | proved in one model |
| weights with projections $\leftrightarrow$ response | one family of scale actions | everything | Lagrange polynomials | proved under the form assumed |
| exponents $\to$ logarithm | positive rationals | composition | on the image | proved on one branch |
| a wave $\to$ a chain | one wave number in the first band | evolution to a tolerance | on the first band | proved with its error |
| dense samples $\to$ all scales | responses with (H1) to (H3) | monotonicity; bounds | restriction | proved from cited hypotheses |

**External theorems and hypotheses, traced.** Theorem 1.3 and Corollary 2.2 of the cited preprint supply (H1) to (H3) and are not verified. The spectral theorem behind IV.08.T07 is cited (Teschl (2009)). Everything else in the table is proved in the papers.

#### Conditions and open points of chapter 8

**Conditional.** The correspondence of weights and response is conditional on the form of the scale action (IV.08.C01), and the extension from dense samples is conditional on the cited hypotheses (IV.08.T01).

**The kind of relation.** For binary records, for weights and for exponents, the relation is two-way on a stated quotient, family or branch. For a response on dense samples and on all scales, it is two-way under cited hypotheses. For a wave and a chain, it is agreement to a stated tolerance for a stated time, since the evolution is not intertwined exactly by the nearest-neighbour chain. Beyond these cases no relation is claimed. The theory does not assert a general equivalence of discrete and continuous descriptions, and a chosen representation — a lattice, a set of sample scales — does not make its structure necessary.

**Not shown — the open part of this chapter.**
- A map between a continuous description of a system with its evolution and a discrete law given independently, with $D\,T_d=T_c\,D$ for the evolution and not only for one action.
- The verification of the external theorems.
- A map constructed for the other statements of the cited results that the theory uses.

### A.9 Correspondences among the eight branches

**This chapter is partial.** The classification covers the maps and relations listed in its table. It is not a classification of all relations between the branches, because four of the chapters it rests on are partial in content (chapters 4, 5, 6 and 8), and three relations remain open.

**The seven classes:** common origin; one-way reduction; two-way equivalence; equality of selected readings; indistinguishability at finite resolution; distinguishability; open. They are used in the senses of IV.02.D01 and IV.02.D02, and common origin in the sense stated after the table. *Distinguishability* means that a reading, a preparation and premises are given under which the two descriptions differ. *Indistinguishability at finite resolution* means agreement to a tolerance on a domain, both stated. Two further labels are used where none of the seven classes applies; they are not counted among the seven: *common form*, where two descriptions share the form of an equation and no map between them is shown; and *representability*, where one object can represent two readings and that fact tests nothing. The classes are assigned by judgement on the statements cited; the assignment is a proposition of this paper, not a theorem.

#### The classification

**IV.09.P01 (Proposition, the relations classified; each line rests on the statement named).**

| Relation | Class | Remark | Statement |
|---|---|---|---|
| projection of an evolution that forgets the scale | one-way reduction | exactly when the evolution respects the fibres | IV.02.T02 |
| a positive form of size two and its readings | two-way equivalence | a change of coordinates; no evolution involved | IV.02.T06 (map 2) |
| data of the deformation theory and their lift with a scale | one-way (an embedding with a free choice) | the lift is not unique; dynamics not compared | IV.02.T06 (map 3) |
| a wave and its mean trajectory | one-way reduction for forces of first degree; with a bounded error under the conditions of IV.03.T02 and IV.03.C01, and distinguishability, for forces not of first degree | the cubic force has the exact error $3\bar x\sigma^2+\mu_3$, $\bar x$ the mean place; the bound grows with time; not counted as indistinguishability at finite resolution, since the bound depends on the motion and is not fixed in advance (IV.02.D02) | IV.03.T02, IV.03.C01 |
| a state of one field mode and its mean amplitude | one-way reduction under linear evolution with a prescribed source, on the input for the modes; distinguishability | a state of $n\ge1$ quanta and the state without quanta have one mean amplitude and different energies | IV.03.T04, IV.03.C02, IV.03.X02 |
| a joint preparation and its single-mode marginals | one-way reduction without coupling (the evolution is then a product, by hand); distinguishability under a coupling | the equal mixtures of $(0,0),(1,1)$ and of $(0,1),(1,0)$ have equal marginals and differ in a correlation, when $g\theta$ is not a multiple of $2\pi$ | III.10.X01; IV.09.T03 (1) |
| two routes to correlations in one model | equality of selected readings | under shared inputs; equivalence of all joint weights is not claimed | IV.04.C01 |
| the three occupation laws | indistinguishability at finite resolution; distinguishability at second order | for $e^{-x}\le\delta<1$ each quantum law differs from the dilute form by at most $\delta^2/(1-\delta)$, and the two from each other by at most $2\delta^2/(1-\delta^2)$ (from the two differences of IV.03.T05; formal: `occupation_laws_within`) | IV.03.T05 |
| quantum systems in a background of deformation | — | a list of assumed and derived backgrounds, not a relation of two descriptions | IV.03.P01 |
| counted weights and Gibbs weights | indistinguishability at finite resolution, for the successive ratios with a large reservoir; distinguishability for a finite one | the ratios differ by exactly $(kM+n)/((M-n)(M-n+k+1))$, of order $1/M$ for bounded $k$ at fixed filling | IV.04.T02 |
| the time average and the state of largest entropy | equality of selected readings (those with scalar compressions to the sectors, whose time-averaged value the shared weights already fix); distinguishability otherwise | no independent confirmation; the law need not be compatible with the composition of systems | IV.04.T01, IV.04.X01 |
| system with reservoir and the system alone | one-way reduction in a model with a fresh reservoir at each step | the condition is sufficient, not necessary; the joint evolution need not keep it | IV.02.T06 (map 8) |
| a statistical state and its thermal readings | a coordinate of the state (one-to-one) on the Gibbs family, a reparametrization; reduction with loss, and distinguishability for some steps, on all states with three levels or more | readings defined from the weights; not an equivalence of branches | IV.02.T07 |
| the geometric and the canonical statistical account of the mean force | equality of selected readings; the independent test: **open** | one quantity written in two ways for the canonical preparation | IV.05.T01, IV.05.P02 |
| the null source law and a relation of heat and entropy on horizons | **open** | proved to leading order under five inputs in Paper II; not examined as a map here | II.03.C03; IV.05.P01 |
| the inverse-square force and the screen route | a reformulation: the inputs yield the force and are not calibrated independently by it | no independent content | IV.05.X01 |
| the electric and the scalar static sector | common form only; distinguishability by the sign of the interaction | the conservation of the source has no counterpart in the scalar sector | IV.06.T01 |
| the kinematic constant and the electromagnetic wave rate | no relation shown; an optional matching condition | derived separately; a wave rate is not a bound | IV.06.T02, IV.06.P01 |
| a ray and a slow body in one background | representability: one pair of factors represents both readings, that of the body at leading order for small rates of place, for every pair of constants | a test needs the lengths given independently | IV.06.T03 |
| the field in a background of deformation and with uniform coefficients | one-way reduction under a sufficient condition | when the gradient and the rate of the scalar vanish, or the coefficients do not depend on the scalar, the coefficients having one common value on the domain | IV.02.T06 (map 10) |
| continuum fields and two modes | distinguishability: not an exact reduction | no single mode is kept by the free evolution $e^{-ith_0}$, $h_0=\epsilon+\kappa(-\Delta)^s$ on the whole space, $\kappa\ne0$, $s>0$; the reading that differs is the channel out of the two modes | III.10.T02; IV.02.T06 (map 4) |
| frequencies at rest and masses | equality of selected readings, conditional, in the square-root branch with a common calibration (invertible and of first degree there); none in the branch of the wave functional | the result is a consequence of the assumed form of the branch; conditional on two branches being given | IV.01.T01, IV.01.X01 |
| changes of scale and aggregation | one-way reduction where the aggregation is many to one; parameters close and compose in the Gaussian models and a chain | composition is necessary and not sufficient | IV.07.T01, IV.07.C01 to C03, IV.07.X01 |
| a coupling under an average over unobserved couplings | equality of selected (aggregated) readings; distinguishability from every model of the same form | where the factor of the average has modulus below one | IV.07.T02 |
| a state of two components and the vector of its readings | two-way for one system and readings of first degree; for a pair, one-way: the correlations are lost | the product of readings is not carried | IV.02.T06 (map 11) |
| a point of a finite set of more than one point and its weights | one-way, without loss (an embedding) | no map back on mixtures | IV.02.T06 (map 12) |
| a wave on the line and its samples on a chain | indistinguishability at finite resolution within a stated tolerance and time; a one-way reduction of data, with loss, on all wave numbers, with no reduced evolution there | the wave numbers $0$ and $2\pi/a$ have equal samples at the start and opposite samples at $t=a/(2c)$ (formal: `alias_samples_opposite`) | IV.08.T05 |
| binary records and the unit interval | two-way on records modulo boundary pairs | in one model | IV.08.T03 |
| integral weights with projections and the response of a scale action | two-way for one family, under the form assumed | composition alone does not give integral weights; no evolution of a system is carried | IV.08.C01, IV.08.X02 |
| the exponents of a positive rational and its logarithm | two-way on the rational branch | no single exponent extends continuously | IV.08.T04 |
| a response on dense sample scales and on all scales | two-way, with a bound on the error, under cited hypotheses | the sample set is dense, not discrete | IV.08.T01 |
| a discrete and a continuous description of a system with its evolution | **open** | not constructed from a discrete law given independently; by transport from the continuous side it exists for one equation on a stated domain (chapter 8, after IV.08.T05) | Appendix A.8 (Conditions and open points of chapter 8) |
| a scale action and an aggregation | one-way reduction exactly when the projections keep the kernel, and the kernel is not zero | no induced action exactly when some projection fails to keep the kernel; a zero kernel gives an invertible transport onto the image | IV.07.T03 |
| a relative scale action and one arithmetic reading | one-way, a map of data: the magnitude of the parameter, not its sign | no evolution is involved | IV.07.T04 |
| one scale action and the spectral type of an energy | no relation: one datum does not determine the other | one scale action carries three spectral types | III.01.X02; IV.08.T07 |
| the kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations | common origin, for the objects named | derived from one model on time, space and scale: the first is the reciprocal action of scale, the second a configuration of scale, and one quadratic form occurs three times: its temporal and radial part is preserved by the dual of that action, the form is, up to its sign, the principal symbol of the scalar equation, and it is the square of the first-order symbol; the law that selects the configuration is not derived | IV.01.T06 |

**One line of the table is classed as common origin.** The kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations are derived from one model on time, space and scale (IV.01.T06). Its premises are the one model, with its action of scale and its reduction to a configuration, and the data that name the members: the correspondence of the two readings, the configuration with its clock, one constant $c_*$ for all directions, the phase of the model with the scale frequency, and the premises F2 and F3 of Paper III taken with the form of the configuration. The hyperbolic family and the metric of the static family are not among the premises, and the law that selects the configuration is not derived. That two geometries can be realized in one set of data holds in general (I.11.T04); the class rests on the one reciprocal action and the one quadratic form (IV.01.T06 (1), (3)). No other line is so classed. Where the evidence is one form of equation shared by two branches, only this is stated (the two static sectors). The two principles are a common *form*: each branch has been shown, in Papers I to III, to contain relations of the first principle (A0, I.02.F01) and, in several places, of the second (A1, I.02.F02; the bridge, I.02.T02, for a frame, for a generating function, for a stationary amplitude, for a generator). In most of those places the source of A1 is defined from the object, and by the theory's own test the relation then organizes and predicts nothing. A common origin of two branches would be a derivation of both from one set of premises that is not just the union of their premises; for the objects named this is given by IV.01.T06, and for two branches as wholes, with their dynamics, none is given.

#### Statements of difference with explicit premises

**IV.09.T02 (Theorem, a state of a field mode is not determined by a classical amplitude; formal).** *Premises:* one mode of a linear field in a uniform constant background; the mode carries lowering and raising operators, adjoint to each other, in the representation of section E.6, that is, with $[b,b^\dagger]=1$ and a state without quanta, and has the energy $a\omega\,b^\dagger b$, $a\omega\ne0$, up to a constant, $a$ being the action constant and $b$ the lowering operator, written $a$ in section E.6; a classical field of that mode is described by its amplitude alone; the state is a unit vector with a finite mean number of quanta. *Statement:* the energy of a state equals the classical energy of its mean amplitude, up to the constant, exactly when the state is an eigenvector of the lowering operator. A state of exactly $n\ge1$ quanta has mean amplitude zero, and its energy minus that of the state without quanta is $n\,a\omega$. Hence no map from states of the mode to single classical amplitudes that preserves the mean amplitude also preserves the energy. The result rests on the premise that the classical side is one amplitude: a classical *ensemble* of amplitudes has $\langle|\alpha|^2\rangle=|\langle\alpha\rangle|^2+\mathrm{Var}\,\alpha$ and can match the mean energy. A statement against classical ensembles would need more, for instance a law of counting that assigns numbers of quanta to a distribution of amplitudes, and a fluctuation of the number below what that law allows; none is proved here.

*Proof.* IV.03.T04: $\langle b^\dagger b\rangle=|\langle b\rangle|^2+\lVert(b-\langle b\rangle)\psi\rVert^2$, and the second term vanishes exactly when $b\psi=\langle b\rangle\psi$. ∎ *(Formal: `energy_equals_mean_field_iff`, `remainder_zero_iff`, `number_state_mean_amplitude_zero`, `number_state_energy`, `number_state_energy_not_classical`; the existence of a state of $n$ quanta, `number_state_exists`; that no map to single amplitudes keeps the mean amplitude and the energy, `no_amplitude_map_keeps_energy`; the identity for an ensemble of finitely many amplitudes, `ensemble_amplitude_identity`, and for a general ensemble, `random_amplitude_identity`; that $\langle b^\dagger b\rangle=\lVert b\psi\rVert^2$, `number_expectation_norm_sq`; that an ensemble can match the mean energy, by the example of two opposite amplitudes with equal weights, `ensemble_matches_mean_number`.)*

**IV.09.T03 (Theorem, further statements of difference, each with its premises; formal in part).** *(Proof: Appendix M.5.)*

1. *Marginals and joint readings.* The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ of two coupled modes have equal single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ whenever $g\theta$ is not a multiple of $2\pi$ (the joint reading $\langle N_1N_2\rangle$ differs for every $g$). The statement concerns this pair; it does not assert that every two mixtures with equal marginals differ. *(III.10.X01; `mixtures_marginals_equal`, `mixtures_two_point_differ`, `mixtures_joint_occupation_differ`.)*
2. *Two modes and the continuum.* On the square-integrable functions of the whole space $\mathbb R^d$, $d\ge1$, with $\kappa\ne0$ and $s>0$: no non-zero mode is preserved up to a factor by the free evolution with $h_0=\epsilon+\kappa(-\Delta)^s$ (in a periodic box every plane wave is so preserved, and the statement does not hold). A subspace of finite dimension invariant under a unitary group contains a common eigenvector; hence no span of finitely many modes is invariant, and the two-mode model is not an exact reduction of the continuum model at all times. *(III.10.T02; proof in Appendix M.5; `no_invariant_single_mode`, `no_mode_kept_by_free_evolution`, `exists_common_eigenvector`, `no_finite_span_kept_by_free_evolution`.)*
3. *An effective coupling.* For the two-mode model with a coupling averaged over $g_0\pm d$, where $|\cos(d\theta)|<1$ no single real coupling reproduces the averaged correlation. *(IV.07.T02; `no_effective_coupling`.)*
4. *Thermal readings.* On four levels there are two states with equal mean energy and entropy, and a step under which no evolution of that pair of readings exists. *(IV.02.T07; `thermal_reading_not_injective`, `thermal_reading_no_evolution`.)*
5. *A scale action and the type of a spectrum.* On one space with one scale action (here a multiple of the identity) there are three energies of three spectral types, each commuting with the scale action; they need not commute with one another. *(III.01.X02.)*
6. *A state of two components is not a state of definite values.* For the vector $r$ of a state, the mean of the square of a reading $m\cdot\sigma$ is $|m|^2$, which differs from $(r\cdot m)^2$ unless $|r\cdot m|=|m|$. This excludes reading $r\cdot m$ as a definite value; it does not exclude a classical variable with a spread. *(IV.02.T06, map 11; `state_reading`, `state_square_reading`.)*
7. *The eigenvalues of a state as classical weights.* In an eigenbasis $e_i$ of $\rho$ with eigenvalues $p_i\ge0$, for $Q$ self-adjoint and, in infinite dimension, either bounded or such that every $e_i$ with $p_i>0$ lies in its domain and $\sum_ip_i\lVert Qe_i\rVert^2$, as which $\mathrm{Tr}(\rho Q^2)$ is read, is finite: $\mathrm{Tr}(\rho Q^2)-\sum_ip_iQ_{ii}^2=\sum_ip_i\sum_{j\ne i}|Q_{ij}|^2$, the sums over $i$ taken over $p_i>0$ and that over $j$ over the whole basis, with $Q_{ij}=\langle Qe_i,e_j\rangle$ (the equation of Parseval for each $Qe_i$), which, when all $p_i>0$, is zero exactly when $Q$ is diagonal in that eigenbasis; this implies that $Q$ commutes with $\rho$, and is equivalent to it when the $p_i$ are distinct. (In an eigenbasis of $Q$ the diagonal of $\rho$ gives every function of $Q$: the statement concerns the basis of the state.) *(IV.03.X01; `noncommuting_expectation_example` for one pair of matrices; in finite dimension `eigenvalue_weights_identity`, `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`; in any dimension, for a bounded $Q$, for each vector of the eigenbasis, `eigenvalue_weights_identity_hilbert`, `eigenvalue_weights_zero_iff_hilbert`, and for the sum with the weights $p_i>0$ and the relation with commutation, `eigenvalue_weights_weighted_zero_iff_hilbert`, `diagonal_iff_commutes_hilbert`; for the parenthesis on an eigenbasis of $Q$, in finite dimension, `spectral_weights_read_functions`.)*

*(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `no_invariant_single_mode`, `no_effective_coupling`, `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `state_reading`, `noncommuting_expectation_example`, `dirMatrix_sq`, `invariant_mode_on_level_set`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`, `dispersion_level_sets_spheres`, `no_mode_kept_by_free_evolution`, `eigenvalue_weights_identity`, `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`, `mixtures_joint_occupation_differ`, `exists_common_eigenvector`, `no_finite_span_kept_by_free_evolution`, `state_square_reading`, `eigenvalue_weights_identity_hilbert`, `eigenvalue_weights_zero_iff_hilbert`, `spectral_weights_read_functions`, `diagonal_iff_commutes_hilbert`, `eigenvalue_weights_weighted_zero_iff_hilbert`. By hand: the Fourier transform and the step to the compression in 2; statement 5; in 7, in infinite dimension, that the sum with the weights $p_i$ is the trace, and an unbounded $Q$ under the condition stated.)*

Each statement except statement 5 asserts that two descriptions differ in a named reading under named premises; statement 5 asserts that one datum does not determine another. None of them uses an observation. Their standing differs: statements 1, 3 and 4 are inside one model or one branch; statement 2 is a standard fact with its premises; statement 6 separates a quantum state from a description by definite values, and statement 7 from the one that takes the eigenvalues of the state as weights and the diagonal entries as values; neither separates it from every classical statistical description.

#### What is open

**IV.09.Q01 (Open questions).**

1. The independent test of the geometric against the statistical account of gravitation; how matter determines the clock rate, and with it the relation between the derivations of gravitation from the clock rate and from the null source law (Paper II, chapter 3); the null source law from the entropy of horizons beyond leading order, and as a map (chapter 5).
2. A statistical law whose own content the analysis path confirms in general; the comparison for correlations at a fixed start (chapter 4).
3. Joint readings of matter and light with lengths given independently (chapter 6).
4. A map between a continuous description of a system with its evolution and a discrete law given independently; the verification of the cited external theorems (chapter 8).
5. Two species with different frequencies at rest, derived and not assumed (chapter 1).
6. A renormalization map for the field models of Paper III (chapter 7).
7. A common origin of two branches as wholes, with their dynamics. For the kinematic and the static gravitational branch the geometry is derived from one model (IV.01.T06); the law that selects the configuration is not.
8. The quantum description of matter against the conditional gravitational branch.
9. Whether the three occupation laws, which come from one factor $e^{-xm}$ for $m$ quanta with different admissible occupations and, for the middle law, the further factor $1/m!$, count as a common origin in the sense of this chapter.

#### The equations of chapter 9, with their domains and conditions

The principal result of the chapter is the table of Appendix A.9 (The classification). The equation of section 9.2 is that of IV.09.T02, for one mode of a linear field and a unit vector with a finite mean number of quanta.

#### Conditions and open points of chapter 9

**Counts.** The table has thirty-six lines. One is classed as common origin, for the objects it names. Two-way equivalence appears in six, each on a stated domain, family or branch, and none between two branches of physics as wholes; one-way reduction or embedding, exact or with loss, in fourteen; equality of selected readings in five; indistinguishability at finite resolution in three; distinguishability in ten; open in three. Five lines carry none of the seven classes: a list of backgrounds, a reformulation, a representability, and two in which no relation is shown; the line of the two static sectors carries the further label *common form* beside distinguishability. A line can carry more than one class. *Rule of counting.* A line is counted once in each class that its row names; the thirty-one classed lines thus give forty-two entries. Two rows contain, besides their class, a map that is invertible on a restricted domain and is not counted as two-way: the Gibbs coordinate of the thermal readings (one-to-one on the Gibbs family, where it is a coordinate and compares nothing), and the relation of frequencies at rest and masses (invertible on the square-root branch, where it restates the assumed formula). If these maps were counted as two-way on those domains, they would raise that class to eight (the count follows the class column; a remark in another column, such as that on the zero kernel of the induced action, is not counted). Of the fourteen lines of the one-way class, in eight a reduced or carried evolution exists under the condition named in the line, by the criterion of IV.02.T02 (equal images stay equal), among them the weights of a point, where the criterion applies on the image and the step $f_*$ of map 12 carries the mixtures as well; in six the map is of data only and no reduced evolution is asserted: the lift with a scale, the changes of scale, the thermal readings off the Gibbs family, the pair of two components, the samples of a wave on all wave numbers, and the relative scale action. A map that is many to one is not for that reason alone a reduction of an evolution. The classes are not ordered; an embedding is counted with the reductions although IV.02.D01 distinguishes the two.

The figure below shows the counts.

<!-- figure: classification -->

**What the evidence shows.** One common origin is shown, for the kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations (IV.01.T06). The branches of the theory share, as Papers I to III show, a language and two principles; and by the theory's own test the second principle, where its source is defined from the object, organizes without predicting. Between descriptions there are reductions that hold under stated conditions, equalities of selected readings under shared inputs, and agreements to a stated tolerance. Where a two-way equivalence is proved it is inside one branch or one model. Statements of difference are proved as well: a quantum state is not its mean amplitude; marginals do not fix a joint reading; a coarser description is not always a model of the same form. No independent test between two branches is carried out.

**Not shown.** The items listed in IV.09.Q01 are not shown.

### A.10 The descriptions that are compared

**The method of every study.** Each study proceeds from the statements of Papers I to III on its two sides to a concrete map, where one is constructed; then to a proof that the map preserves what is claimed, or to an obstruction; then to the scope; and finally to what is not shown. Intermediate equations are given so that each step can be checked independently.

#### The criteria

- *A map between two realizations* $F$ with $FU_t=V_tF$ and $O_1=O_2F$ gives $O_1U_t=O_2V_tF$ (I.18.T01; IV.02.T01). The converse fails (I.18.X01; IV.02.X01).
- *A reduction.* For $F$ onto, a reduced evolution exists exactly when equal images stay equal, that is, when two states with the same image still have the same image after the evolution (I.16.T01; IV.02.T02). One distinguishing pair shows that none exists (I.16.T02).
- *A two-way equivalence* needs an inverse on the specified structures or on declared classes (I.21.T01; IV.08.T02).
- *An observation* is a reading with a unit and a reference, on a preparation, by a protocol (a reading with its unit is that of I.08.D01 and I.08.D02; the preparation and the protocol are added here).
- *An error.* Two descriptions agree to a tolerance on a domain fixed in advance; agreements compose with added tolerances; nothing follows outside the domain (I.19.T01, I.19.T02; IV.02.T05).
- *The order of acting and aggregating.* Exactly the laws of first degree commute with a mean (I.17.T02; IV.02.T04); two successive aggregations equal the direct one (I.17.T03; IV.07.T01); marginals do not fix a joint reading (I.17.X01).
- *The register of core forms and of choices* (I.22) says which results of Papers I to III are conditional and on what.

#### The two sides of each study

The studies carry the numbers of the chapters; that of chapter 3 has four parts.

| Study | One side | Other side | Shared | Map examined |
|---|---|---|---|---|
| 4. the two paths (I.17.D01) | a state with its evolution $e^{-iHt}$; a joint configuration | sectors with weights and the largest entropy; Gibbs weights | sectors, trace, observables, weights of the preparation | time average against the state of largest entropy; counted against Gibbs weights |
| 3a. motion | the wave equation $ia\,\partial_t\psi=-b\nabla^2\psi+V\psi$; the equations of the means | $m\ddot q=-\nabla V$ | $V$; $m=a^2/2b$ | a wave to its mean place and momentum |
| 3b. fields | modes with lowering and raising operators, energy $a\omega\,b^\dagger b$ | the field equations of the generator with a prescribed source | the modes of a box; the source | a state to its mean field |
| 3c. statistics | occupations $1/(e^x\mp1)$ | the dilute form $e^{-x}$ | $\beta$, $\mu$, the level | between laws, to first order |
| 3d. deformation | the wave functional in a background | the clock rate $N$; the scalar $\sigma$ | the background | a list of assumed and derived backgrounds; frequency ratios |
| 5. gravitation | the energy reading $N\varepsilon$; the null source law with conservation | canonical weights $e^{-\beta N\varepsilon}$; horizons; screens | the energy $N\varepsilon$; the preparation | the mean force by the two accounts |
| 6. gravitation and electromagnetism | $-K_s\nabla^2\sigma=g_m\rho_m$; the kinematic family | $\rho_s\nabla^2\psi=-\gamma\rho$; the generator functional | the form of the static equations | sources, couplings, constants, readings |
| 1. quantum numbers | a branch $\omega(\mathbf k)$ with an action constant | readings of mass, charge, rest energy | the force rule; a calibration | frequencies at rest to masses; one model for the kinematic, the static gravitational and the free quantum geometry |
| 7. scale | a finer description | a coarser one | the form of the model, where it is kept | aggregation; maps of parameters |
| 8. discrete and continuous | records; weights; exponents; a chain | the interval; a response; the logarithm; a wave | one action on each side | four maps, each on its domain |

The equations needed on each side are restated in the chapter of the study, with the identifier of the paper in which they are derived. The dynamics on each side is that of the paper cited; no dynamics is introduced in this paper.

#### Rules common to all studies

1. The criterion of chapter 2 is a way of examining a claimed relation and adds no premise to the theory.
2. A relation is claimed in no stronger sense than the evidence supports (chapter 9).
3. A mapping identity is not a physical interpretation. Where both sides of a relation are fixed by a shared input, the relation is a reformulation.
4. No study uses a measured value.
5. The two sides of a study are discussed apart under the premises named in it; the division into sides is part of those premises and is not asserted beyond them.

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

#### The equations of chapter 10, with their domains and conditions

The equations and their domains are those given in the chapters cited.

#### Conditions and open points of chapter 10

**What a reader needs from the other papers.** The reader needs the derivations of the equations on the two sides of each study, given in Paper II for the classical side and in Paper III for the quantum side, and the criteria in their general form, given in Paper I. The statements used are named where they are used, with their conditions; the equations most often used are collected in *The equations of both sides*, which also lists those that are only cited.


## Appendix B: what is established, what is conditional and what is open

This appendix records, for the whole paper, what has been established, on what each result rests, what is not shown, and what the other papers take from this one.

### What has been established

**A method.** A relation between two descriptions is examined as a map: one determines its domain, whether it carries one evolution to the other, whether it has an inverse, and what it loses. Intertwining together with preservation of a readout gives agreement of readings at all times; agreement of readings does not give intertwining.

**Its application.** Thirteen maps are tabulated by the four items, seven studies are carried out, and the relations examined are classified in a table of thirty-six lines (IV.09.P01).

**What the classification shows.** One relation is shown to be a common origin: the kinematic transformations, the static gravitational geometry and the geometric input of the free quantum equations are derived from one model on time, space and scale and related by one quadratic form (IV.01.T06). No other relation is. Two-way equivalences hold inside single models, families or branches: a positive form and its readings; a state of two components and its vector; weights and the response of one scale action; exponents and the logarithm on the rationals; binary records and the interval; the response and its dense samples, under cited hypotheses. Between branches the relations shown are reductions under conditions, equalities of selected readings under shared inputs, and agreements to a tolerance; for some pairs only a common form, a difference, or no relation is shown. Several relations are statements of difference with explicit premises (IV.09.T02, IV.09.T03); those on a quantum state against classical values (IV.09.T02; IV.09.T03, 6 and 7) separate it from single classical values, or from its eigenvalues taken as weights of the diagonal entries, not from classical ensembles in general.

**Particular results.** The error of the mean force and the distance of the mean trajectory from the classical one are bounded. The energy of a state is the energy of its mean field plus, up to the constant of the half quanta, a non-negative remainder that vanishes exactly for eigenvectors of the lowering operator. The exact gap between the successive ratios of the counted weights and of the Gibbs weights is given for a finite reservoir. The exact class of readings on which, for every preparation, a time average agrees with the state of largest entropy is determined. The geometric and the canonical statistical account give the same mean force for the canonical preparation, and the dependence of the comparison on the preparation is given. The two static sectors are compared, with their signs of interaction. Given two branches of one assumed form with different frequencies at rest, the masses differ. Effective parameters close and compose in stated models, and one coupling does not close. The propagation of an error from dense sample scales to all scales is given under the cited hypotheses.

### What is conditional

- Every reduction is conditional on the condition named in its line of the classification.
- The comparison of quantum fields with the classical field rests on the input that the modes carry lowering and raising operators.
- The pair of masses is conditional on two given branches of the square-root form with one calibration.
- Each correspondence of discrete and continuous data is conditional on its model, family or branch, and one of them on the hypotheses of a cited theorem that is not verified.

### What is not shown

The open questions are collected in IV.09.Q01. With two further points that are not shown (a mass gap; a decision by observation), in short:

- a common origin of two branches as wholes, with their dynamics;
- the independent test of the two accounts of gravitation; how matter determines the clock rate; the null source law from the entropy of horizons beyond leading order;
- a statistical law confirmed by the analysis path in its own content; correlations at a fixed start;
- joint readings of matter and light with lengths given independently;
- two species of different mass derived and not assumed; a mass gap;
- a renormalization map for the field models;
- a correspondence between a continuous description of a system with its evolution and a discrete law given independently; the verification of the cited external theorems;
- the quantum description of matter against the conditional gravitational branch;
- whether the three occupation laws count as a common origin;
- a decision by observation between this theory and an established one: the comparisons of Appendix O test relations whose form both share.

### What the other papers take from this one

The first paper of the series Abstract Physics Topics takes the criterion for maps, IV.02.T01, with its converse, IV.02.T08, and applies it in its chapter 17 to the map that encodes a physical system. Papers I to III refer to this paper for the comparisons between branches and take no premise from it.

### Papers I to IV together

Paper I gives the language, the two principles and the conditions of each construction. Paper II derives the classical equations from stated choices. Paper III builds the quantum theory from an algebra with a state and stated selections. This paper relates the parts and records the kind of each relation. Taken together they show a theory that is unified in its language and method, that names the choices and inputs on which its results rest, and that claims an equivalence only where one is proved, in one case from cited hypotheses. Whether more is true — that the branches have one origin — is not decided by these papers.


## Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I. The proof assistant is Lean 4, see de Moura and Ullrich (2021), with the library Mathlib, see The mathlib Community (2020).

### L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 49 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 21 |
| L0 | not formalized | 0 |
| NA | outside formal proof | 9 |

Of 79 statements, 23 restate a statement of Papers I to III and are counted here again only for the completeness of this paper. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less, the entry is L2 and the gap is named. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built with the network unavailable.

**Excluded.** The following are excluded: every classification of chapter 9 (a judgement resting on the statements cited); the propositions that list or assemble inputs and statements proved elsewhere (IV.01.P01, IV.03.P01, IV.05.P01, IV.05.P02); the external theorems of chapter 8; and every physical reading of a mapping identity.

### L.2 Principal formal statements

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| IV.02.T01, IV.02.X01 | equality of readings from intertwining and preservation of the readout; a counterexample to the converse | `readings_agree_of_compatible`, `readings_agree_iterate`; `compatible_not_of_readings_agree` | maps of sets; any number of steps of one map. Reduction (`reduced_evolution_iff`), invertibility (`model_inverse`, `state_of_vector_of_state`) and equality of readings are separate statements |
| IV.04.T01 | conditions for exchanging acting and aggregating | `dephase_reads_functions`, `statState_reads_functions`, `agree_on_scalar_compressions`, `agree_iff_scalar_compressions`, `dephase_eq_statState_iff`, `dephase_eq_statState_all_iff`, `dephase_ne_statState_example`, `time_average_bound`, `time_average_hilbert_schmidt_bound`, `time_average_tends_to_dephase`; for the entropies `unital_entropy_matrix`, `entropy_dephase_le_statState`, `entropy_le_statState` | finite dimension; a family of projections that annihilate one another, over any field; for the entropies complex matrices and a complete family of self-adjoint projections. Shared inputs: the sectors, the trace, the weights. Both directions of each equivalence, over the complex numbers; the limit of the time average with its bound in the Hilbert–Schmidt norm, for self-adjoint sectors |
| IV.03.T01, IV.03.X01 | trace expectations equal classical sums in a shared diagonal basis | `shared_basis_expectation`; `noncommuting_expectation_example` | finite dimension; one basis diagonalizing both. The limitation without commutation is a formal example for one pair of matrices of size two |
| IV.07.T01 | composition of changes of scale | `tower_property`, `finite_rg_composition`; for parameters `parameter_step_composes`, `matrix_parameter_composes`, `decimation_composes`, `one_loop_composition` | finite sets and kernels with positive entries; each parameter in its model and domain |
| IV.08.T01 | invariants and propagation of an error from dense sample scales to all scales | `pointwise_scale_change`, `mean_scale_change`; the extension and its uniqueness, `extension_exists`, `continuous_extension_unique`; the propagation of an error, `error_propagation`, `error_at_mesh`, for a Lipschitz response in a metric space | from the hypotheses (H1) to (H3), which are those of an external theorem: only their consequences are verified. The sample set is dense, not discrete |

### L.3 Theorem map

The map of formal statements is in the Supplemental Material. 

### L.4 Assumptions and trust

No axiom is added; the only axioms that occur are the three of Lean's standard library with Mathlib (`propext`, `Classical.choice`, `Quot.sound`); the sources contain no `sorry`. Inputs that are not proved are hypotheses of the statements that rest on them. The details are those of Appendix L.4 of Paper I.

### L.5 Reproduction

Lean `leanprover/lean4:v4.37.0-rc1` with Mathlib `v4.37.0-rc1`; `lake build` in the folder `lean/`, with the network unavailable, on the pinned packages.

### L.6 Results and limits

- **Not formal (L0):** none. Every statement with something to prove has a formal part; what remains by hand is named in the row of each statement marked L2.
- **Reported separately for chapters 1, 5 and 6:** *mathematical lemmas* with a formal part — IV.05.C01, IV.05.T01, IV.05.T02, IV.05.T03, IV.05.X01, IV.05.X02, IV.06.T01, IV.06.T02, IV.06.T03, IV.06.T04, IV.06.P01 (its condition 2), IV.01.D01 (the acceleration at rest), IV.01.C01, IV.01.T01, IV.01.T02, IV.01.T03, IV.01.T04, IV.01.T05, IV.01.T06, IV.01.X01; *model choices* — listed in Appendix A.5 (The equations of chapter 5, with their domains and conditions), Appendix A.6 (The equations of chapter 6, with their domains and conditions) and Appendix A.1 (The equations of chapter 1, with their domains and conditions); *observational evidence* — none used in the chapters; the comparisons are in Appendix O.


## Appendix M: mathematics

This appendix gives the mappings by branch and by cross-branch study, the error bounds with their derivations, and the procedures by which the principal numbers of the paper can be recomputed.

### M.1 The branches and where each is reviewed

There are eight branches. For each, the table states where it is derived and which relations of this paper concern it.

| Branch | Derived in | Maps and relations of this paper | Class reached (principal; the full list is in IV.09.P01) |
|---|---|---|---|
| B1 classical mechanics | II.5, II.4, II.7 | a wave to its mean trajectory (IV.03.T02, IV.03.C01); a point to its weights (map 12); free fall against the counted force (IV.05.T01) | one-way reduction for forces of first degree; otherwise a bound on the error that depends on the motion, under the conditions of IV.03.T02 and IV.03.C01 |
| B2 electromagnetism | II.6, II.7 | a state of a mode to its mean field (IV.03.T04); the two static sectors (IV.06.T01); the field in a background to uniform coefficients (map 10) | one-way reduction with loss; common form |
| B3 thermodynamics | II.9, II.10; III.9 | a statistical state to its thermal readings (IV.02.T07); entropies of three occupation laws (IV.03.T05) | a coordinate of the state (one-to-one) on the Gibbs family; reduction with loss on all states with three levels or more |
| B4 statistical mechanics | II.8; III.8 | counted against Gibbs weights (IV.04.T02); the time average against the largest entropy (IV.04.T01); system with reservoir to the system (map 8); aggregation (IV.07.T01) | equality of selected readings; agreement of the successive ratios for a large reservoir; one-way reduction (map 8, IV.07.T01) |
| B5 the kinematics of the hyperbolic branch | II.2 | the kinematic constant against the wave rate (IV.06.T02, IV.06.P01); frequencies at rest to masses (IV.01.T01) | no relation shown, with an optional matching condition; for frequencies at rest and masses, equality of selected readings in the square-root branch; common origin, for the objects named in IV.01.T06 |
| B6 the conditional gravitational branch | II.3 | the two accounts of the force (chapter 5); a ray and a slow body (IV.06.T03); free fall reads no mass (IV.01.T04) | equality of selected readings; the test open; common origin, for the objects named in IV.01.T06 |
| B7 quantum mechanics | III.1 to III.5 | the wave to its means; a state of two components to its vector (map 11); the shared diagonal case (IV.03.T01) | two-way for one two-component system; for the wave, a reduction for forces of first degree |
| B8 quantum field theory | III.5 to III.7, III.10 | two routes to correlations (IV.04.C01); continuum to two modes (map 4); the averaged coupling (IV.07.T02) | equality of readings in a shared model; difference: the compression is not an exact reduction; common origin of the geometric input of the free equations (IV.01.T06) |

### M.2 The cross-branch studies

The studies of chapters 4 and 3 are taken together.

| Study | Branches | Chapter | What was constructed | What remains |
|---|---|---|---|---|
| geometric and statistical accounts of gravitation | B1, B3, B4, B6 | 5 | the identity of the two mean forces; the split into energy and entropy parts; a calibration exercise | the independent test |
| gravitation and electromagnetism | B2, B6 | 6 | the table of two static sectors; conditions of comparison of two constants; one pair of factors for a ray and a body | joint readings with lengths given |
| quantum and statistical structures | B1, B2, B4, B7, B8 | 4, 3 | the time average against the largest entropy; three occupation laws; the shared diagonal case; a wave to its means; a state of a mode to its mean field | a law confirmed in its own content |
| scale, aggregation and renormalization | B4, B8 | 7 | composition of aggregations; four models with effective parameters; a coupling that does not close | a renormalization map for the field models |
| matter, spacetime and quantum numbers | B2, B5, B6, B7, B8 | 1 | readings and their constitutive relations; a pair of masses; one model for the kinematic transformations, the static geometry and the geometric input of the free quantum equations (IV.01.T06) | two species derived |
| discrete and continuous descriptions | stated models; not taken branch by branch | 8 | four correspondences; the propagation of an error | a system with its evolution |

### M.3 Bounds of error, with their derivations

**The mean force (IV.03.T02).** For $F$ twice differentiable with $\lVert F''\rVert\le M$ on the segments from $\bar x$ to the points $x$ that carry the wave: $F(x)=F(\bar x)+F'(\bar x)(x-\bar x)+R(x)$, $|R(x)|\le\frac M2|x-\bar x|^2$. Taking the mean with $\bar x=\langle x\rangle$ gives $|\langle F(x)\rangle-F(\bar x)|\le\frac M2\langle|x-\bar x|^2\rangle$. *Necessity of the first degree for an exact reduction (map 5).* Let $F$ be continuous and suppose that the mean place and momentum determine the rate of the mean momentum for all smooth normalized waves of compact support in a region. Take a real smooth bump of width $h$ with its mean at zero; place copies at $x$ and $y$ with the weights $1-\lambda$ and $\lambda$, disjoint for small $h$, and compare with one copy at $z=(1-\lambda)x+\lambda y$. Both waves have the mean place $z$ and the mean momentum zero, so their mean forces agree; as $h\to0$ this gives $(1-\lambda)F(x)+\lambda F(y)=F(z)$, so $F$ is of first degree on every segment, and a force on the whole space with this property is of first degree (formal, in any dimension: `first_degree_of_two_point_means`; the limit $h\to0$, in finite dimension: `bump_mean_force_tendsto`, and from the equality of the mean forces for all small $h$ to the conclusion, `two_point_means_of_bumps`, `first_degree_of_bump_means`).

**The mean trajectory (IV.03.C01).** $m\ddot\delta=F(\langle x\rangle)-F(x_{\rm cl})+e$, $|e|\le\varepsilon$, $\delta(0)=\dot\delta(0)=0$. With $\omega_L=\sqrt{L/m}$ and $y(t)=\frac\varepsilon L(\cosh\omega_Lt-1)$, which solves $m\ddot y=Ly+\varepsilon$ with zero data: $|\delta(t)|\le y(t)$. (Write $\delta$ as the solution of $m\ddot\delta=g$ with $|g|\le L|\delta|+\varepsilon$, so $|\delta(t)|\le\frac1m\int_0^t(t-s)(L|\delta(s)|+\varepsilon)\,ds$; $y$ satisfies the same relation with equality, and the difference is non-positive by iteration.) Integrating $m|\ddot\delta|\le L|\delta|+\varepsilon\le m\ddot y$ once gives $m|\dot\delta|\le m\dot y=\varepsilon\sqrt{m/L}\sinh\omega_Lt$.

**The energy of a state (IV.03.T04).** $b^\dagger b-|\alpha|^2=(b-\alpha)^\dagger(b-\alpha)+\bar\alpha(b-\alpha)+\alpha(b-\alpha)^\dagger$; with $\alpha=\langle b\rangle$ the last two terms have mean zero. For a density matrix $\rho=\sum_lp_l|\psi_l\rangle\langle\psi_l|$ with $p_l>0$ the remainder is $\sum_lp_l\lVert(b-\alpha)\psi_l\rVert^2$, zero exactly when every $\psi_l$ is an eigenvector of $b$ with the value $\alpha$. In the representation of section E.6 the coefficients of such a vector obey $\sqrt{n+1}\,c_{n+1}=\alpha c_n$, so $c_n=c_0\alpha^n/\sqrt{n!}$ with $|c_0|^2=e^{-|\alpha|^2}$: the weights are those stated, the vector is determined up to a factor, and $\rho$ is the projection on it.

**Counted weights (IV.04.T02).** $\dfrac{w_{k+1}}{w_k}=\dbinom{M}{n-k-1}\Big/\dbinom{M}{n-k}=\dfrac{n-k}{M-n+k+1}$. Against $\dfrac n{M-n}$: $\dfrac n{M-n}-\dfrac{n-k}{M-n+k+1}=\dfrac{kM+n}{(M-n)(M-n+k+1)}$.

**The time average (IV.04.T01).** $\Big|\dfrac1T\displaystyle\int_0^Te^{-i\Delta t}dt\Big|=\dfrac{|e^{-i\Delta T}-1|}{T|\Delta|}\le\dfrac2{T|\Delta|}$; the elements of $\rho$ between sectors at distance at least $g$ are multiplied by such factors, and the Hilbert–Schmidt norm of the off-diagonal part is $\lVert\rho-\bar\rho\rVert$.

**A wave and a chain (IV.08.T05).** $0\le1-\cos\theta-\tfrac{\theta^2}2+\tfrac{\theta^4}{24}$ and $1-\cos\theta\le\tfrac{\theta^2}2$ give $0\le k^2-\tfrac2{a^2}(1-\cos ka)\le\tfrac{k^4a^2}{12}$; moreover $1-\cos\theta=2\sin^2(\theta/2)<\theta^2/2$ for $\theta\ne0$, so the first inequality is strict for $k\ne0$. For the frequencies, for $k>0$, $ck-\tfrac{2c}a\big|\sin\tfrac{ka}2\big|\le\tfrac{ck^3a^2}{24}$ from $\sin x\ge x-x^3/6$; two oscillations with frequencies differing by $\Delta$ differ by at most $t\Delta$ after the time $t$.

**Dense samples (IV.08.T01).** From (H2): $L(b)\le\frac baL(a)$, so $L(b)-L(a)\le\frac{b-a}aL(a)$; with (H1) the left side is non-negative; integrating and using (H3): $\int|L(b)-L(a)|\le\frac{b-a}a\cdot ah=(b-a)h$.

**The slow-body force (IV.05.T02).** $z=\int e^{-\beta N(E_0+c_*^2p^2/2E_0)}d^3p\propto e^{-\beta E_0N}(\beta N)^{-3/2}$; $\ln z=-\beta E_0N-\tfrac32\ln N+\text{const}$; $\mathcal E=-\partial_\beta\ln z=E_0N+\tfrac3{2\beta}$; $S=\ln z+\beta\mathcal E$, so $\partial_NS=\partial_N\ln z+\beta\partial_N\mathcal E=-\tfrac3{2N}$ and $T\partial_NS=-\tfrac3{2\beta N}$; $-\partial_N\mathcal E=-E_0$.

### M.4 Procedures for computing the numbers again

| Number | Where | Procedure |
|---|---|---|
| $2.8$, $73$, $1.1\cdot10^4$ | IV.03.C01 | $\cosh x-1$ at $x=2,5,10$ |
| $0.37$; $0.72$, $0.02$ | IV.04.X01 | weights $(0.9,0.1)$ and $(0.2,0.8)$; products for the two states of the middle sector; half of their sum |
| $17/10$; $19/10$, $15/10$ | IV.02.T07 | levels $0,1,2,3$ with weights $(3,1,2,4)/10$ and $(1,3,4,2)/10$; exchange the first two weights |
| $0.965$, $0.741$, $0.705$, $0.694$ | IV.05.X02 | $n\cdot\frac{K/n}{\sqrt{r^4-K^2/n^2}}$ at $K=1$, $r=1.2$, $n=1,2,4,100$ |
| $0.25$ against $0.3501$ | IV.07.X01 | $K/4$ against $\mathrm{artanh}(\tanh^41)$ |
| $84$; $2\cdot10^{-3}$ | IV.08.X03 | two elements $i\ln2+j\ln3$ of the dense group that differ by about $2\cdot10^{-3}$ and whose first coordinates differ by $84$ |
| $1,1,1,2,6,60$ | chapter 8 | the invariant factors of $\mathrm{diag}(1,\dots,6)$: $d_1\cdots d_k$ is the greatest common divisor of the products of $k$ of the entries |
| $2/3$ | IV.08.T06 | weights $1,0,-1$ with equal multiplicity: mean $0$, variance $2/3$ |

Each is also checked by a program (Appendix R), except the three values of $\cosh x-1$, which are elementary.

### M.5 Proofs of statements given in the chapters without proof

**A compression (IV.02.T03).** Here $P$ is an orthogonal projection. If $P$ commutes with every $U(t)$, then $PU(t)Pv=U(t)v$ for $v$ in the range of $P$, and the norm is preserved. Conversely, for $v$ in the range, $\lVert PU(t)v\rVert=\lVert v\rVert=\lVert U(t)v\rVert$ and $\lVert w\rVert^2=\lVert Pw\rVert^2+\lVert(1-P)w\rVert^2$ give $U(t)v$ in the range. So every $U(t)$, and with it $U(-t)=U(t)^{-1}$, maps the range of $P$ into itself, hence onto itself; being unitary it then maps the orthogonal complement onto itself, and so commutes with $P$. ∎

**The mean as a map (IV.02.T04).** Let $f((1-\lambda)x+\lambda y)=(1-\lambda)f(x)+\lambda f(y)$ for all $x$, $y$ and $0\le\lambda\le1$, and put $g=f-f(0)$. Then $g(\lambda y)=\lambda g(y)$ for $0\le\lambda\le1$, hence for all $\lambda\ge0$; $g(\tfrac{x+y}2)=\tfrac12(g(x)+g(y))$ gives $g(x+y)=g(x)+g(y)$; and $0=g(0)=\tfrac12(g(y)+g(-y))$ gives $g(-y)=-g(y)$. So $g$ is linear and $f$ of first degree. The converse is immediate. ∎

**Agreement to a tolerance (IV.02.T05).** If $|O_1-O_2F|\le\varepsilon_1$ on $D$ and $|O_2-O_3G|\le\varepsilon_2$ on $F(D)$, then $|O_1-O_3GF|\le\varepsilon_1+\varepsilon_2$ on $D$. Let $R_1=O_1$ and $R_2=O_2F$ both be Lipschitz with constant $L$ on a set containing $D$ and the samples, and let them agree to $\varepsilon$ on a set of samples such that every point $z$ of $D$ is within $\delta$ of a sample $z'$. Then $|R_1(z)-R_2(z)|\le|R_1(z)-R_1(z')|+|R_1(z')-R_2(z')|+|R_2(z')-R_2(z)|\le\varepsilon+2L\delta$. Both readings must be Lipschitz. ∎

**A scale action under an aggregation (IV.07.T03).** Let $K$ be the kernel of $A$. If every $P_k$ maps $K$ into itself, so does $F(r)=\sum_kr^kP_k$. Conversely, let the weights be $k_1,\dots,k_m$, distinct integers, and take the ratios $r_i=2^i$, $i=1,\dots,m$. The matrix $(r_i^{k_j})=((2^{k_j})^i)$ is of Vandermonde type in the distinct numbers $2^{k_j}$ and is invertible, so every $P_k$ is a linear combination of the $F(r_i)$ and maps $K$ into itself. An induced action on the aggregated readings exists exactly when $Ax=Ay$ implies $AF(r)x=AF(r)y$ (IV.02.T02), which by linearity is $F(r)K\subseteq K$. ∎

**The criteria of full equivalence (IV.08.T02).** Call two states of a model indistinguishable when every reading after every finite sequence of actions agrees on them. (1) If a full equivalence relates $s$ to $b$, the readings of $s$ and of $b$ agree after every sequence, since the correspondence is preserved by the actions and preserves the readings. Hence states related to one state are indistinguishable, the correspondence induces a map of the quotients, and it is a bijection that keeps the readings and intertwines the actions, because the correspondence reaches every state on both sides. Conversely such a bijection $\phi$ gives the correspondence of the pairs $(s,b)$ with $\phi[s]=[b]$. (2) A map $T$ with $P_c=TP_d$ exists exactly when each fibre of $P_d$ lies in a fibre of $P_c$; it is one-to-one exactly when the fibres are the same, and it is unique because $P_d$ is onto its image. (3) If $U_dP_d=P_dU$ and $U_cP_c=P_cU$, then $TU_dP_d=TP_dU=P_cU=U_cP_c=U_cTP_d$, and $P_d$ is onto. ∎

**Integral weights and the response (IV.08.C01).** $F(r)F(t)=\sum_{k,l}r^kt^lP_kP_l$ and $F(rt)=\sum_k(rt)^kP_k$ are polynomials in $r$, $t$ and their inverses, equal on a product of two infinite sets, so their coefficients are equal: $P_kP_l=\delta_{kl}P_k$; and $F(1)=1$ is $\sum_kP_k=1$. The values of $F$ on an infinite set of ratios determine its coefficients $P_k$, and so the weights. With $G=\sum_kkP_k$, which acts as $l$ on the range of $P_l$, the polynomial $\prod_{l\ne k}(G-l)/(k-l)$ is $P_k$; the differences $k-l$ are invertible in characteristic zero. ∎

**Exponents against the logarithm (IV.08.T04).** Additivity is the rule of exponents. If $\sum_pn_p\ln p=0$ then $\prod_pp^{n_p}=1$ and by unique factorization every $n_p$ is zero: $D$ is injective. Its image is the set of logarithms of the positive rationals, dense because the rationals are dense in the positive reals and the logarithm is a continuous map onto the line. ∎

**The identity (IV.08.T06).** With multiplicities $d_k$, total $d$: $\tfrac1d\sum_kd_kk^2-\big(\tfrac1d\sum_kd_kk\big)^2=\tfrac1d\sum_kd_k(k-\bar k)^2\ge0$, zero exactly when every $k$ with $d_k>0$ equals $\bar k$. For the weights $1,0,-1$: mean zero and mean square $2/3$. For the first term, $(e^{k\delta}-1)/\delta\to k$ for each $k$. For the arithmetic reading, $L_p'(\lambda)=\ln p\,\sum_kd_k(N+k)p^{-\lambda(N+k)}\big/\sum_kd_kp^{-\lambda(N+k)}$, which at $\lambda=0$ is $\ln p\,(N+\bar k)$. ∎

**Finite observation (IV.08.T07, statement 2).** For $\psi=\sum_E\psi_E$ with weights $p_E=\lVert\psi_E\rVert^2$, $\langle\psi,U(t)\psi\rangle=\sum_Ep_Ee^{-itE/a}$, and the average of its squared modulus over $[-T,T]$ is $\sum_{E,E'}p_Ep_{E'}\,\dfrac{\sin x}{x}$ with $x=(E-E')T/a$. The terms with $E=E'$ give the limit $\sum_Ep_E^2$; each other term is at most $p_Ep_{E'}\,|a|/(T|E-E'|)$ in modulus. For the tolerance: $|e^{-itE/a}-e^{-itE'/a}|\le|t|\,|E-E'|/|a|$, so (formal: `phase_change_le`) moving the weight of each level within $\delta$ of it changes the amplitude by at most $T\delta/|a|$ for $|t|\le T$, and the squared modulus by at most twice that. Conversely, for a state with any spectral measure of total weight one, choose a bounded interval outside which the weight is at most $\eta$, move that weight to one point, and collect the weight of each of finitely many cells of length at most $\delta$ in one point of the cell: the amplitude changes by at most $2\eta+T\delta/|a|$ for $|t|\le T$, and the result is that of finitely many levels. ∎

**No single mode is preserved by the free evolution (IV.09.T03, statement 2).** Let $\kappa\ne0$ and $s>0$, and suppose $e^{-ith_0}f=c(t)f$ for every $t$ with $f$ square-integrable and not zero. After the Fourier transform on $\mathbb R^d$, $e^{-ite(k)}\widehat f(k)=c(t)\widehat f(k)$ for almost every $k$, with $e(k)=\epsilon+\kappa|k|^{2s}$. Then $|c(t)|=1$. Let $t$ range over a countable dense set. The set where $\widehat f\ne0$ has positive measure; on it, outside one set of measure zero, $e^{-ite(k)}$ does not depend on $k$ for any of those $t$, and by continuity for any $t$, so $e$ is constant there. The sets on which $e$ is constant are spheres, of measure zero. For the model with the contact coupling between the two species: on vectors with one quantum that coupling vanishes, so the evolution there is the free one, and if a span built on one mode $u$ of the first species and one mode $v$ of the second were invariant under the full evolution, $u$ would be an eigenvector of $e^{-ith_0}$. ∎

**The rule of superposition (IV.05.C01).** *The reading.* For two probes on a line with accelerations $a_1$, $a_2$ and independent initial rates of mean zero, $x_i(t)=x_i+v_it+\tfrac12a_it^2+\dots$, so the mean separation after a window $t$ is $d+\tfrac12(a_1-a_2)t^2$ up to terms of fourth order in $t$, for a static acceleration that is smooth along the trajectories, with fourth derivatives in time bounded by an integrable function of the initial rates: the terms of first and of third order are of first degree in the $v_i$ and have mean zero. *The rule.* Let the source be bounded and of compact support, or consist of finitely many points, the field then being taken away from them. Let each part of a source at $\mathbf y$ with strength $dK$ contribute the gradient $dK\,(\mathbf x-\mathbf y)/|\mathbf x-\mathbf y|^3$, and let contributions add. The sum is a gradient; its divergence, on the whole space in the sense of distributions and so also at the points, is $4\pi$ times the strength (since $\nabla\cdot(\mathbf x/|\mathbf x|^3)=4\pi\delta_0$); and it vanishes far away. These properties determine the gradient of the solution, vanishing far away, of the first-order static equation $\nabla^2f=4\pi\times$ (density of strength), because the difference of two such fields is the gradient of a function harmonic on the whole space, and it vanishes far away, so it is zero. So the rule and the equation give the same accelerations, for every such distribution of strength; conversely the solution of the linear equation is the superposition of its fundamental solutions. With a kernel of another power the sum is not free of divergence away from the source and the two differ. *The calibration and the numbers.* The fit at four radii around one round body, and the comparison on a uniform ball and on two unequal bodies (relative difference at most $8.8\cdot10^{-4}$ outside the ball, which is the error of the quadrature, $6.8\cdot10^{-3}$ at the point tested inside it, $9.4\cdot10^{-5}$ in the flux around two bodies, and $1.8\cdot10^{-3}$ in the shift of the mean separation of the probes), are by program (Appendix R). ∎

**The comparison depends on the preparation (IV.05.T03).** The counted mean force is $-\langle\varepsilon\rangle_N\nabla N$ and that of a beam $-\varepsilon_{\rm beam}\nabla N$; agreement at $N_A$ fixes $\varepsilon_{\rm beam}=\langle\varepsilon\rangle_{N_A}$. For the weights $e^{-\beta N\varepsilon}$, $\partial_N\langle\varepsilon\rangle=-\beta\,\mathrm{Var}(\varepsilon)$, which gives the difference at $N_B$ to first order in $N_B-N_A$. The force $-\varepsilon\nabla N$ has the variance $\mathrm{Var}(\varepsilon)|\nabla N|^2$, zero for the beam. ∎

**The thermal readings on the Gibbs family (IV.02.T07, statement 1).** With $Z=\sum_ie^{-\beta E_i}$ and $U=-\partial_\beta\ln Z$: $\partial_\beta U=-\mathrm{Var}_\beta(E)<0$ when the levels are not all equal, so $U$ is strictly decreasing in $\beta$; as $\beta\to+\infty$ and $-\infty$ it tends to the least and the greatest level, which are not attained. So $\beta\mapsto U$ is one-to-one onto the open interval between them, and a change of $\beta$ in time is a change of $U$. With $S=\beta U+\ln Z$ and $d\ln Z=-U\,d\beta-\beta\sum_ip_i\,dE_i$: $dS=\beta\,(dU-\sum_ip_i\,dE_i)$. ∎

**The order of the entropies with a further label (IV.04.T03).** $\sigma$ is the state of largest entropy among those with the weights of $\rho$ on the sectors of $H$; $\sigma'$ is the one of largest entropy among those whose weights on the joint sectors of $H$ and $B$ are those of the preparation. The time average $\bar\rho$ has the joint weights, since $B$ commutes with $H$, so $S(\bar\rho)\le S(\sigma')$; and $\sigma'$ has the weights of $\rho$ on the sectors of $H$, which are sums of the joint ones, so $S(\sigma')\le S(\sigma)$. ∎

**The three occupation laws (IV.03.T05).** *The differences.* With $E=e^x>1$: $n_B-n_c=\frac1{E-1}-\frac1E=\frac1{E(E-1)}=n_Bn_c$ and $n_c-n_F=\frac1E-\frac1{E+1}=\frac1{E(E+1)}=n_Fn_c$, both positive and of second order in $e^{-x}$. *The distributions.* The numbers $m$ have the weights $1-n$, $n$ for $m=0,1$ in the first law; $p_m=e^{-n}n^m/m!$ in the middle one; $p_m=(1-q)q^m$ with $q=e^{-x}=n/(1+n)$ in the third. Their variances are $n(1-n)$, $n$ and $q/(1-q)^2=n(1+n)$. *The entropies.* For the first law $-\sum_mp_m\ln p_m$ is the expression on the left; $-\sum_mp_m\ln(p_mm!)=\sum_mp_m(n-m\ln n)=n-n\ln n$; and $-\sum_mp_m\ln p_m=-\ln(1-q)-n\ln q=(1+n)\ln(1+n)-n\ln n$. The middle entropy exceeds the first by $n+(1-n)\ln(1-n)=\sum_{j\ge2}\frac{n^j}{j(j-1)}=\frac{n^2}2+\dots\ge0$, and the third exceeds the middle one by $(1+n)\ln(1+n)-n=\frac{n^2}2-\frac{n^3}6+\dots$, which is not negative because $\ln(1+n)\ge n/(1+n)$. ∎

**The modes of the classical field (IV.03.T03).** Each $s_j$ satisfies $-\nabla^2s_j=|\mathbf k_j|^2s_j$, and $\mathbf e_j\perp\mathbf k_j$ gives $\nabla\cdot(\mathbf e_js_j)=0$. With $\psi=0$ the two identities hold for every generator, the equation with the divergence holds for a source without charge density, and the remaining equation is $\rho_s\ddot{\mathbf a}-H\nabla^2\mathbf a=\gamma\,\mathbf J_{\rm eff}$ with the source $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$ of section E.3. The functions $\mathbf e_j\sqrt{2/V}\,s_j$ are orthonormal, so for a source in their span the equation holds exactly when it holds for each coefficient, which is the equation of the statement with $c(t)$ the coefficient of the source. For the energy, $\mathbf X=\partial_t\mathbf a$ and $\mathbf Y=\nabla\times\mathbf a$ in $\int\big(\tfrac{\rho_s}2|\mathbf X|^2+\tfrac H2|\mathbf Y|^2\big)$: the first term is $\sum_j\tfrac{\rho_s}2\dot q_j^2$ because the functions are orthonormal; for the second, an integration by parts in the periodic box with $\nabla\cdot\mathbf a=0$ gives $\int|\nabla\times\mathbf a|^2=-\int\mathbf a\cdot\nabla^2\mathbf a=\sum_j|\mathbf k_j|^2q_j^2$, and $H|\mathbf k_j|^2=\rho_s\omega_j^2$. ∎

**A ray and a slow body in one pair of factors (IV.06.T03).** *The ray.* With the index $n=e^{\lambda\sigma}$ the ray obeys $\frac{d}{dl}(n\,\mathbf t)=\nabla n$, so to first order the direction turns by $\int\partial_\perp\ln n\,dl=\lambda D$. *The body.* The transverse acceleration is $(g_mm/m_i)\,\partial_\perp\sigma$ and the time along the path is $dl/v$, so the transverse rate gained is $g_mmD/(m_iv)$ and the angle $g_mmD/(m_iv^2)$. *The pair.* $A/N=e^{(\lambda-\kappa/c^2)\sigma}e^{\kappa\sigma/c^2}=e^{\lambda\sigma}$ exactly. Here $c=c_*$. Without a factor of lengths the acceleration at rest is $-c_*^2N\nabla N=\kappa N^2\nabla\sigma$ (section E.1 of *The equations of both sides*). With the factor of lengths the energy relation of the body is $\varepsilon^2=E_0^2+c_*^2|\mathbf p|^2/A^2$, and the canonical equations for $N\varepsilon$ give $\dot{\mathbf x}=Nc_*^2\mathbf p/(A^2\varepsilon)$ and, at $\mathbf p=0$ with $E_0>0$, $\dot{\mathbf p}=-E_0\nabla N$; so the acceleration at rest is $-c_*^2N\nabla N/A^2=\kappa N^2A^{-2}\nabla\sigma$. Since $N^2A^{-2}=e^{-2\lambda\sigma}=1+O(\sigma)$, it is $\kappa\nabla\sigma$ to first order in $\sigma$, and $A$ enters the acceleration at rest at second order only. *The body in motion with the pair.* For $\mathbf p\ne0$ the canonical equations give $\dot{\mathbf p}=-\varepsilon\nabla N+\frac{Nc_*^2|\mathbf p|^2}{A^2\varepsilon}\nabla\ln A$. Take the components perpendicular to the undeflected path. There $\mathbf p$ is itself of first order in $\sigma$, so the change of the factor $Nc_*^2/(A^2\varepsilon)$ in $\dot{\mathbf x}$ contributes at second order only. With $v=Nc_*^2|\mathbf p|/(A^2\varepsilon)$ the perpendicular acceleration is therefore, to first order, $-c_*^2\frac{N}{A^2}\partial_\perp N+v^2\partial_\perp\ln A=\big(\kappa+v^2(\lambda-\kappa/c^2)\big)\partial_\perp\sigma$. As above, with the time $dl/v$ along the path, the angle is $\big(\kappa/v^2+\lambda-\kappa/c^2\big)D$. ∎

**The condition for $E^{\rm rest}=mc^2$ (IV.01.T02).** By IV.01.D01 with the reference zero, $E^{\rm rest}=a\,\omega(0)$ and $m=a/\omega''(0)$, so $E^{\rm rest}=mc^2$ is $\omega(0)\,\omega''(0)=c^2$. For $\omega=1+\ln\cosh k$: $\omega'=\tanh k$, below one and tending to one, so $c=1$; $\omega''(0)=1=\omega(0)$; and $\omega^2$ is not of first degree in $k^2$. ∎

**The Gaussian aggregation (IV.07.C01).** For a standard Gaussian variable $Z$, $\mathbb E\,e^{-k(u+\sqrt vZ)^2/2}=(1+kv)^{-1/2}\,e^{-ku^2/(2(1+kv))}$. With $u=e^{-cs}x$ the weight $e^{-kx^2/2}$ goes to a multiple of $e^{-k'x^2/2}$ with $1/k'=e^{2cs}(1/k+v)$; with $v=\frac Dc(1-e^{-2cs})$ this is $\Phi_s(y)$, and $\frac{d}{ds}\Phi_s(y)=2c\,\Phi_s(y)+2D$. The maps compose because they solve one equation with constant coefficients. For $c=0$ take the limit. ∎

**Several parameters (IV.07.C02).** For $\xi$ Gaussian with mean zero and covariance $Q$, $\mathbb E\,e^{-\frac12(Mx+\xi)^{\mathsf T}K(Mx+\xi)}\propto e^{-\frac12x^{\mathsf T}M^{\mathsf T}(Y+Q)^{-1}Mx}$ with $Y=K^{-1}$, so the aggregation acts by $Y\mapsto M^{-1}(Y+Q)M^{-\mathsf T}$. Let $M_s$ be the transport over $s$, $N_s=M_s^{-1}$, and $Q_s$ the accumulated noise, so that the change is $Y\mapsto N_s(Y+Q_s)N_s^{\mathsf T}$. Then $N_u\big(N_s(Y+Q_s)N_s^{\mathsf T}+Q_u\big)N_u^{\mathsf T}=N_uN_s\big(Y+Q_s+M_sQ_uM_s^{\mathsf T}\big)(N_uN_s)^{\mathsf T}$, and $N_uN_s=(M_sM_u)^{-1}$. For a constant drift matrix $M_sM_u=M_{s+u}$ and $Q_{s+u}=Q_s+M_sQ_uM_s^{\mathsf T}$, so the composite is the direct change over $s+u$. No product of the drift and the diffusion is exchanged. ∎

**The chain for every factor (IV.07.C03).** With $t=\tanh K$, $e^{Kss'}=\cosh K\,(1+t\,ss')$ for $s,s'=\pm1$. In the product of $b$ successive bonds, summed over the $b-1$ variables between the ends, every term that contains one of those variables to an odd power vanishes; what remains is $2^{b-1}\cosh^bK\,(1+t^b\,s_0s_b)$. So $\tanh K_b=t^b$, and $(t^a)^b=t^{ab}$. ∎

**Binary records modulo boundary pairs (IV.08.T03, statement 3).** Every $R$ of the unit interval has a binary expansion, with $1$ given by the string of ones, so the reading is onto. Let two different strings have one reading and let $j$ be the first place where they differ, the first string having $0$ there. The first reading is at most the common part plus $2^{-j}$, with equality only when its tail is all ones; the second is at least that, with equality only when its tail is all zeros. So the two form a boundary pair. The distance on the classes is defined by the reading, so the reading is an isometry. ∎

**Time averages on a cycle (IV.04.T04).** On a cycle of period $p$ with mean $\mu$ of $f$, a sum of $N=mp+r$ successive values is $mp\mu$ plus a sum of $r<p$ values. Let $\mu_r$ be the mean of those $r$ values and $\mu'$ the mean of the other $p-r$ of the cycle; $r\mu_r+(p-r)\mu'=p\mu$ gives $\mu_r-\mu=(p-r)(\mu_r-\mu')/p$, so the sum of the $r$ values of $f-\mu$ has modulus $r(p-r)|\mu_r-\mu'|/p\le2r(p-r)\max|f|/p\le p\max|f|/2$. Dividing by $N$ gives the bound. The limit of the averages is the same for every start, for every reading, exactly when there is one cycle. ∎


## Appendix O: comparison with observations

The comparisons for the single branches are in Appendix O of Paper II (relative motion, gravitation, heat) and of Paper III (quantum mechanics, fields, statistics). This appendix concerns relations between branches: rest frequency and inertia, and a wave in the clock rate of the Earth. The comparisons are secondary to the theory: no statement of the chapters rests on them, and no equation was changed to fit a value. The computed value follows from the statement named and from constants that are measured; the constants $a=\hbar$ and $c_*$, the measured rate of light, are calibrated. The error is one standard error as the source gives it. Where the equation used has the form of one of established physics, that theory gives the same number, and the agreement does not decide between the two.

### O.1 The comparisons

<!-- caption: Relations between branches and observations -->
| Observation | Statement | Computed | Measured | Result |
|---|---|---|---|---|
| periods of revolution, in one magnetic field, of the ion $^{187}$Re$^{29+}$ in its ground state and in an excited state $202.2\pm0.5$ eV higher | IV.01.T01, IV.01.C01: the inertia changes by the change of the rest reading over $c_*^2$ | relative change $(1.161\pm0.003)\cdot10^{-9}$ | $(1.161\pm0.010)\cdot10^{-9}$ (Schüssler et al. (2020)) | agrees |
| masses before and after the capture of a neutron, and the energy of the gamma rays, in silicon and sulphur | IV.01.C01 with the reference zero for each body, and conservation of the energy | $1-\Delta m\,c_*^2/E=0$ | $(-1.4\pm4.4)\cdot10^{-7}$ (Rainville et al. (2005)) | agrees |
| fall of caesium atoms read from the phase of their waves, against the fall of a mirror | III.06.C04 for slow waves, with IV.03.T02 | equal accelerations: relative difference $0$ | $(7\pm7)\cdot10^{-9}$ (Peters et al. (1999)) | agrees |

*The ion.* The energy of the excited state is a value computed in the source by the theory of atomic structure, and an excited state is compared with the ground state of one ion; so the first row tests that an inner excitation adds to the inertia as the rest reading does, at one per cent. For a charge in a uniform magnetic field the period of revolution is proportional to the inertia, and charge and field cancel in the ratio.

*The capture of a neutron.* The bodies before and after the capture are of different number and composition, so an additive reference of the energy need not cancel between them. The second row therefore takes the relation of rest energy and mass of IV.01.C01 with the reference zero for each body, together with the conservation of the energy; $E$ is the nuclear binding energy, which the source determines from the wavelengths of the gamma rays.

*Atoms and mirror.* On the static configuration, with $A=1-2m/r$ and for a slow wave $\phi=e^{-i\mu c_*t}\psi$, the equation of III.06.C04 becomes to first order the wave equation of III.02.C01 with the potential $m_0\Phi$, $\Phi=-c_*^2m/r$ and $m_0$ the inertia. To leading order the force near the ground is constant, and by IV.03.T02 the mean place moves as a classical body. For a constant force two paths separated by a wave number $k$, exchanged after a time $T$ and joined after $2T$ differ in phase by $kgT^2$ in modulus: the phases of propagation along the two paths are equal, and the difference is that of the phases given at the three exchanges of the wave number, $k\,(\bar z(0)-2\bar z(T)+\bar z(2T))$ with $\bar z$ the mean height of the two paths (computed in program O03; not a numbered statement); the inertia cancels. The atom, described by a wave, and the mirror, described as a body, therefore fall alike, and this is what was measured. The comparison concerns both sides of map 5 of chapter 2.

### O.2 What is not compared

No observation is known to us that tests the relative factor $e^{i(\kappa_1-\kappa_2)f}$ of two scale modes (III.06.T04), which is one on the flat configuration, where $f=0$: the scale frequencies of a given system are not determined by the theory so far. It is the place where a measurement could distinguish the model. The program of the comparisons of section O.1 is O03 (Appendix R).


## Appendix R: computations

No measurement is used, except in the comparison with observations (O03, Appendix O). The computations check mathematical statements and the numbers listed in Appendix M.4. The programs use the Python standard library only. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (P11: `p11_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

### R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| P11 (relations between branches) | 2, 4, 5, 6 | counted weights against Gibbs weights for several sizes of reservoir; the counted force and its entropic part; the energies of two sources in the two static sectors; the two angles of a ray and a slow body |
| P28 (three further maps) | 2, 8 | a state of two components and its vector; points and weights; a wave on a chain with its bounds and aliases |
| P30 (a statistical state and its thermal readings) | 2 | the two states with equal readings; the step with no induced evolution |
| P25 (the time average and the statistical state) | 4 | the limit and its rate; the class of readings that agree; the law that does not compose; the cycles of a finite map |
| P09, P14 (quantum and classical descriptions; modes of the field) | 3 | the error of the mean force and the bound on trajectories for a cubic force; the energy split of states of a mode; the three occupation laws and entropies; the sums that grow with the cut-off |
| P24 (a calibration exercise) | 5 | the reading of two probes; the calibration on one source and the comparison on a ball and on two bodies; the rule beyond first order |
| P10 (a mass reading) | 1 | the three readings in the square-root branch and in the branch of the wave functional; the rate of place and its gap below the constant; the level spacing |
| R01 (one geometry on time, space and scale) | 1 | the statements of Papers II and III on which IV.01.T06 rests; its checks are listed in Appendix R of those papers |
| P29 (effective parameters) | 7 | composition for the Gaussian parameter and for matrices; decimation of a chain against powers of the matrix of weights; the two controls; the averaged coupling |
| C06, Y17 (changes of scale) | 7 | two successive aggregations against one; the truncated flow |
| P23, U18, U24, U25, U27 (discrete and continuous) | 8 | the bounds between two scales on sample families; the invariant factors and the inequality for $T_n$; weights and projections; exponents and the logarithm; the joint identification |
| O03 (observations) | App. O | the inertia of an excited ion, the energy of neutron capture, the phase of two paths in the clock rate of the Earth for three inertias |

### R.2 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.

### R.3 What is not here

Apart from the measured values quoted in Appendix O the paper contains no data; and the rules of chapter 2 for the separate reporting of discrepancies of models, uncertainties of measurement and residuals of data apply only to Appendix O, where the error of each measured value is given, and separately that of the computed value that rests on measured data; the two computed values zero are those of the relations themselves, without an estimate of the terms neglected.


## Table of statements

This table lists every numbered statement of the paper, with its class, its evidence and its state of formal verification: L3, the whole claim is formal; L2, a part is formal, and the rest is named in the row; L0, not formalized; NA, outside formal proof (an original form, a definition, an input, a cited result, an open question).

Formal state of the 79 statements: L2: 21, L3: 49, NA: 9.
An entry is marked L3 only when the declarations cited state the claim with its hypotheses (Appendix L of the paper, section L.1).

| Identifier | Class | Claim | Evidence | Formal state | Chapter |
|---|---|---|---|---|---|
| IV.01.D01 | Definition | the readings of phase, frequency, charge, mass, rest energy and limiting rate | a definition; for the acceleration at rest `radial_rate_of_place_derivative`, `rate_of_place_acceleration_at_rest`, `radial_acceleration_at_rest`, `radial_relation_gradient`, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable` | L3 | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.C01 | Conditional theorem | mass and rest energy in the square-root branch (restates I.08.C01) | `inertia_at_rest`, `rest_energy_from_second_derivative`, `rest_energy_with_reference`, `rate_gap_space`, `rate_of_place_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit`, `sqrt_branch_rate_derivative_at_rest`, `rate_of_place_acceleration_at_rest`, `sqrt_branch_mass`, `sqrt_branch_rate_norm_below` | L3 | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.T01 | Theorem | two branches have different masses exactly when their frequencies at rest differ; the difference is preserved | `mass_difference_preserved`, `mass_difference_from_readings`, `mass_difference_from_rest_energies`, `deriv2_omegaC_zero`, `rest_energy_with_reference`; `M4_iff_positive_difference` for the passage from different to a positive difference, `sqrt_branch_along_unit`, `norm_sq_along_unit`, `sqrt_branch_rate_derivative_at_rest` | L3 | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.X01 | Counterexample | a rest level that carries no mass (restates I.08.X02) | `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`, `radial_rate_of_place_derivative`, `quadratic_branch_any_dimension`, `quadratic_branch_rest_energies` | L3 | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.T02 | Theorem | $E^{\rm rest}=mc^2$ exactly when $\omega(0)\omega''(0)=c^2$; a relation that satisfies the condition and is not of first degree | `softRelation_sq_not_first_degree`, `softRelation_rate`, `softRelation_second`, `softRelation_rate_below`, `softRelation_gap_tends`, `softRelation_rest_relation`, `rest_energy_mass_iff`, `first_degree_sufficient`, `rate_gap_space`, `rate_gap_tends_to_zero`, `sqrt_branch_rate_tends_to_bound`, `sqrt_branch_rate_norm_tends_to_bound`, `softRelation_rate_below_one_tends` | L3 | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.T03 | Theorem | no zero of energy is fixed by the evolution of the rays; the second-order reading loses the sign | `shift_leaves_gap`, `shift_is_phase_and_second_order_even`, `shift_is_phase_of_group`, `shift_moves_every_level`, `shift_leaves_rays` | L2: that a constant added to a linear operator $H$ shifts the level of every eigenvector by that constant and leaves the differences of levels (`shift_moves_every_level`, `shift_leaves_gap`) is formal; for a bounded $H$, that the constant multiplies the group $e^{-itH/a}$ by one phase, and that $-H^2/a^2$ is even in $H$, are formal (`shift_is_phase_of_group`; on each level, `shift_is_phase_and_second_order_even`), and so is that the evolved vectors then differ by a factor of modulus one, so that the rays do not change (`shift_leaves_rays`); by hand: the same for the group and the square of an unbounded $H$, which needs the spectral theorem for unbounded operators | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.T04 | Theorem | free fall reads no mass | II.03.T02; `free_fall_universal_motion`, `free_fall_universal`, `free_fall_criterion`, `free_fall_hamiltonian_gradients`, `free_fall_acceleration_local`, `free_fall_universal_motion_local`, `free_fall_does_not_distinguish_pair` | L2: the equal acceleration of two bodies with different rest readings, at one place with one rate of place, is formal with derivatives along the motion (`free_fall_universal_motion`, `free_fall_universal_motion_local`; the algebra, `free_fall_universal`), and so are the derivatives of $H=N\varepsilon$ that give the canonical equations (`free_fall_hamiltonian_gradients`), the acceleration without the rest reading (`free_fall_acceleration_local`), the matrix form (`free_fall_criterion`), and the application to the pair of IV.01.T01: the masses $a\Omega_1/c^2$ and $a\Omega_2/c^2$ differ and the accelerations are equal (`free_fall_does_not_distinguish_pair`); that mass is read from the response to a known force that is not proportional to the mass is a statement on readings, by reading | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.T05 | Theorem | the two-valued label and its vector (restates III.01.T06) | III.01.T06; IV.02.T06; `dirMatrix_bracket`, `direction_state`, `dirMatrix_injective`, `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_rate`, `state_reading`, `projection_vector_unit`, `state_purity`, `state_posSemidef_iff`, `state_hermitian`, `state_trace` | L3 | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.T06 | Theorem | the kinematic transformations, the static gravitational geometry and, under the premises F2 and F3 of Paper III, the free quantum equations are derived from one model on time, space and scale and related by one quadratic form | II.02.T06; II.03.T06, II.03.T07, II.03.T08; III.06.C01, III.06.C02, III.06.C04, III.06.C05, III.06.T04; I.10.T01; `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`, `scale_configuration_profile`, `scale_configuration_clock`, `static_scalar_coefficients`, `dual_reciprocal_form`, `frame_clifford_square`, `effective_dual_vector_on_graph`, `phase_factor_derivative`, `factorization_on_smooth_fields`, `smooth_first_order_solution_second_order` | L2: the theorem is the conjunction of the statements named, formal in the following parts: of (1), the reciprocal action and its preserved product (`reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`) and the profile of the static configuration (`scale_configuration_profile`); of (2), the coefficients of the scalar equation on the static family (`static_scalar_coefficients`) and, on the flat configuration, the first-order operator as a differential operator on smooth functions, with its factorization and the second-order equation of its solutions (III.06.C02, `factorization_on_smooth_fields`, `smooth_first_order_solution_second_order`); of (3), that the dual action preserves the form (`dual_reciprocal_form`) and the square of the symbol in a diagonal frame (`frame_clifford_square`); of (4), the effective covector (`effective_dual_vector_on_graph`) and the derivative of a coefficient with the factor $e^{i\kappa f}$ (`phase_factor_derivative`). By hand: in (2) the action and the scalar equation from the response (III.06.C01), the assembly of the static scalar equation in four variables (III.06.C04) and the connection terms (III.06.C05); in (3) that $Q_f$ is, up to its sign, the principal symbol of the scalar equation | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.01.P01 | Proposition | kinematics in spectral variables: no chart and no rate of place among the basic quantities; the scale parameter; the uncertainty relation in spectral variables | the statements of the list; for the fourth row of the table of difficulties after it, `spectral_evolution_modulus`, `evolved_amplitude_norm` | NA | [A common geometry for motion, gravitation and quantum fields](#1-a-common-geometry-for-motion-gravitation-and-quantum-fields) |
| IV.02.T01 | Theorem | readings agree when the map intertwines the evolutions and preserves the readout (restates I.18.T01) | `readings_agree_of_compatible`, `readings_agree_iterate` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.X01 | Counterexample | the converse fails (restates I.18.X01) | `compatible_not_of_readings_agree` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.D01 | Definition | reduction, embedding, two-way equivalence, equality of selected readings | a definition | NA | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T02 | Theorem | a reduced evolution exists exactly when equal images stay equal (restates I.16.T01, I.16.T02) | `reduced_evolution_iff`, `quotient_dynamics_family`, `no_reduced_evolution_of_distinguishing_pair`, `factor_unique`, `reduced_family_composes` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T03 | Theorem | a compression preserves norms exactly when the projection commutes with the evolution (restates I.18.T02) | `compression_iff_commutes` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T04 | Theorem | the mean commutes exactly with laws of first degree (restates I.17.T02, I.18.T03) | `mean_commutes_iff_affine` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.D02 | Definition | agreement to a tolerance on a domain | a definition | NA | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T05 | Theorem | exact agreement, composition, and the passage from samples to a domain (restates I.19.T01, I.19.T02) | `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `exact_agreement_no_bijection`, `agree_of_net_on` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T06 | Theorem | thirteen maps examined: domain, preservation, inverse, loss | `model_inverse`, `lift_recovers_metric`, `lift_not_unique`, `no_invariant_single_mode`, `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_rate`, `pair_marginals_equal`, `pair_correlation_differs`, `push_point`, `point_reading`, `point_criterion`, `point_injective`, `mixture_not_point`, `sample_second_difference`, `chain_symbol_bound`, `sampling_injective`, `sampling_alias`, `reduced_evolution_iff`, `compression_iff_commutes`, `state_posSemidef_iff`, `state_reading`, `dirMatrix_sq`, `state_trace`, `state_det`, `chain_symbol_strict`, `chainFrequency_sq`, `chain_solution`, `standing_wave_chain_bound`, `offdiagonal_half_overlap`, `model_readings_inverted`, `model_posSemidef_two_iff`, `no_mode_kept_by_free_evolution`, `state_square_reading`, `first_degree_of_two_point_means`, `model_form_complex`, `model_readings_inverted_complex`, `model_domain_two_matrix`, `traceless_selfAdjoint_two_form`, `forgotten_scale_separates`, `forgotten_scale_no_reduced_evolution`, `bump_mean_force_tendsto`, `two_point_means_of_bumps`, `first_degree_of_bump_means` | L2: formal: maps 3 and 12 in the items named; map 11 with positivity exactly for $\lvert r\rvert\le1$, its readings of first degree and the mean of the square of a reading (`state_square_reading`); map 13 with the strict sign, the solution of the chain and the bound in time; of map 2, for real and for complex matrices, the inverse on the readings, that every positive $R\ne0$ is $r_*e^sQ(x)$ of its readings (`model_inverse`, `model_readings_inverted`; `model_form_complex`, `model_readings_inverted_complex`), and the domain $\mathrm{Tr}\,x^2\le\tfrac12$ (`model_posSemidef_two_iff`; `model_domain_two_matrix`, with `traceless_selfAdjoint_two_form`); for maps 1 and 4 the criteria; for map 1 the example: two solutions with different $s$ at the start do not keep equal $x$ (`forgotten_scale_separates`), and $x$ alone has no reduced evolution (`forgotten_scale_no_reduced_evolution`); for map 4 the overlap integral of the two lowest modes and, in the variable of the Fourier transform, the absence of a mode kept by the free evolution (`no_mode_kept_by_free_evolution`, from `no_invariant_single_mode`); for map 5, that a force whose mean over every distribution on two points is the force at the mean place is of first degree, in any dimension (`first_degree_of_two_point_means`), and, in finite dimension, that for a continuous force the mean over a copy of width $h$ at $x$ tends to $F(x)$ as $h\to0$ (`bump_mean_force_tendsto`), so that the same conclusion holds when the mean forces of two weighted copies and of one copy at the mean place agree for all small $h$ (`two_point_means_of_bumps`, `first_degree_of_bump_means`); by hand: in map 4 the Fourier transform, the reduction of the channel strength to that integral and the agreement of the matrix elements to first order in time; in map 5 that these mean forces agree, because the density of the wave of two disjoint copies is the weighted sum of theirs and both waves have the same mean place and momentum (Appendix M.3); maps 6 to 10, which rest on the chapters cited | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T08 | Theorem | if the readings separate states and agree at all times, the map intertwines the evolutions | `intertwines_of_separating` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.02.T07 | Theorem | the map from a statistical state to its thermal readings is one-to-one on the Gibbs family and loses information on all states with three levels or more | `variance_pos`, `mean_energy_strictAnti`, `beta_of_mean_energy`, `gibbs_reading_induces_evolution`, `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `gibbs_energy_rate`, `existsUnique_beta_of_mean_energy`, `gibbs_mean_energy_strictly_between`, `gibbs_thermal_relation`, `thermal_reading_no_inverse`, `gibbs_entropy_rate`, `energy_differential_split`, `gibbs_thermal_relation_every_parameter`, `thermal_example_mean_energies` | L3 | [Existence of reduced dynamics](#2-existence-of-reduced-dynamics) |
| IV.03.T01 | Theorem | trace expectations equal classical sums in a shared diagonal basis (restates I.15.T08) | `shared_basis_expectation` | L3 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.X01 | Counterexample | without commutation the classical form fails for the square (restates I.15.X01) | `noncommuting_expectation_example` | L3 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.T02 | Theorem | the error of the mean force; it is zero for forces of first degree; the exact error in the cubic case | `ehrenfest_rates`, `mean_force_error`, `mean_force_error_vec`, `cubic_force_mean`, `affine_force_exact`, `second_order_remainder_bound`, `mean_force_error_measure`, `first_degree_force_exact_measure`, `cubic_force_mean_measure`, `mean_rate_from_commutator`, `mean_momentum_rate`, `waveMomentum`, `waveEnergy`, `wave_energy_momentum_commutator` | L2: the remainder of Taylor's formula for a force whose second derivative is bounded in norm by $M$ (`second_order_remainder_bound`), the bound of the error of the mean force for a probability measure on a space of finite dimension, which for a wave is $\lvert\psi\rvert^2$ (`mean_force_error_measure`; for finitely many weighted points `mean_force_error`, `mean_force_error_vec`), that the error is zero for a force of first degree in any dimension (`first_degree_force_exact_measure`), and the cubic case (`cubic_force_mean_measure`) are formal; for a vector that moves in a common invariant domain of a symmetric $H$ and an operator $A$, the rate of $\langle A\rangle$ from the commutator is formal when $A\psi$ has the derivative $A\dot\psi$ (`mean_rate_from_commutator`), and so is $\frac{d}{dt}\langle p\rangle=\langle F(x)\rangle$, given that $[H,p]$ acts on $\psi$ as $ia$ times the gradient of the potential (`mean_momentum_rate`; the arithmetic, `ehrenfest_rates`); this commutator is formal for the energy operator $\hat p^2/2m+V$ of the wave (`waveEnergy`, `waveMomentum`), with $V$ of class $C^1$, on smooth waves in any dimension (`wave_energy_momentum_commutator`); by hand: the bound on a convex region in place of the whole space; that the wave stays in a common domain on which this operator is symmetric, and that $\hat p\psi$ may there be differentiated in the time (unbounded operators) | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.C01 | Conditional theorem | the distance of the mean trajectory from the classical one | proof in the text; `comparison_solution`, `comparison_bound`, `mean_trajectory_distance` | L3 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.T03 | Theorem | the modes of the classical field in a box; their energy and amplitude equation | `mode_equation`, `mode_energy`, `energy_of_modes` | L2: for coordinates that obey the equation of the statement, the equation of the amplitude (`mode_equation`), the energy of one coordinate and the sum over the modes (`mode_energy`, `energy_of_modes`) are formal; by hand: the reduction of the field equations to the coordinates, in both directions, and that the energy of the field, an integral over the box, is the sum over the modes (Appendix M.5) | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.C02 | Conditional theorem | the mean field of a state obeys the classical field equations with the same source | proof in the text; `lowering_commutator`, `mean_rate_from_commutator`, `mean_amplitude_equation`, `mean_amplitude_equation_several_modes` | L2: for one mode the commutator (`lowering_commutator`), the step from a commutator to the rate of a mean (`mean_rate_from_commutator`) and the equation $i\dot\alpha=\omega\alpha-\gamma c/\sqrt{2\rho_s\omega a}$ of the mean amplitude (`mean_amplitude_equation`) are formal for a unit vector $\psi$ on a common invariant domain on which $b\psi$ has the derivative $b\dot\psi$, $b$ the lowering operator; for finitely many modes together, with $[b_j,b_k^\dagger]=\delta_{jk}$ and $[b_j,b_k]=0$ as in III.05.T05, the same equation for each mode is formal under the same conditions (`mean_amplitude_equation_several_modes`); by hand: a density matrix (trace-class operators), and the field equations, by IV.03.T03 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.T04 | Theorem | the energy of a state against that of its mean field; the weights in an eigenvector of the lowering operator | `energy_split_of_state`, `remainder_zero_iff`, `energy_equals_mean_field_iff`, `poisson_normalized_mean_variance`, `lowering_eigenvector_number_weights`, `lowering_eigenvector_poisson_weights`, `poisson_relative_fluctuation`, `number_weights_add_to_one` | L2: the split and its case of equality are formal for vector states; for an eigenvector of the lowering operator with value $\alpha$, that the weight of the number $n$ is $\lvert\alpha\rvert^{2n}/n!$ times that of the number zero (`lowering_eigenvector_number_weights`), and that it is $e^{-\lvert\alpha\rvert^2}\lvert\alpha\rvert^{2n}/n!$ when the weights of the numbers add to one (`lowering_eigenvector_poisson_weights`), are formal, and so are that the weights of the numbers in a unit vector add to one when the number states span a dense set (`number_weights_add_to_one`), the mean and the variance (`poisson_normalized_mean_variance`) and the quotient $1/\lvert\alpha\rvert$ of the root of the variance by the mean (`poisson_relative_fluctuation`); by hand: the case of a density matrix, which needs trace-class operators | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.X02 | Counterexample | equal mean fields with different energies | proof in the text; `number_state_mean_amplitude_zero`, `lowering_shifts_number`, `number_state_mean_zero`, `number_state_exists`, `number_state_energy`, `no_amplitude_map_keeps_energy`, `ensemble_amplitude_identity`, `thermal_mixture_mean_amplitude_zero`, `random_amplitude_identity`; for an ensemble with the mean number of the mixture, by an example with two amplitudes, `ensemble_matches_mean_number` | L3 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.T05 | Theorem | three occupation laws: order, differences, variances, entropies | `occupation_order`, `bose_minus_classical`, `classical_minus_fermi`, `entropy_order`, `occupation_variance_first_law`, `occupation_variance_third_law`, `poisson_normalized_mean_variance`, `entropy_differences_leading_order`, `occupation_laws_within`, `occupation_laws_second_order`, `entropy_first_law`, `entropy_middle_law`, `entropy_third_law` | L3 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.T06 | Theorem | one oscillator: the excess of the mean energy over the classical value | proof in the text; `oscillator_excess_bounds`, `oscillator_expansions` | L3 | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.P01 | Proposition | which backgrounds of the quantum branch are assumed and which are derived | in the text | NA | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.03.T07 | Theorem | frequencies at two places in the inverse ratio of the clock rates | II.03.T04, II.02.C03; `frequency_ratio`, `local_energy_ratio`, `local_time_frequency_product` | L2: (i) is formal: the ratio (`frequency_ratio`), the reading with the clock rate (`local_energy_ratio`, II.03.T04) and the equal product of local time and local frequency (`local_time_frequency_product`); (ii), a remark on the law of II.02.C03, is by reading of that statement | [Classical motion and fields from quantum means](#3-classical-motion-and-fields-from-quantum-means) |
| IV.04.C01 | Conditional theorem | two routes to correlations agree in one shared model (restates III.10.T01, III.10.C02) | `two_routes`, `connected_unique`, `two_point_value`, `four_point_value`, `connected_value`, `two_point_value₂`, `heis_comp`, `one_point_vanish`, `cross_pairing_vanish`, `connected_four_point_partition_sum` | L2: for two modes the equality of the two routes for the two-point and four-point functions, the vanishing of the mean of one operator and of the pairing of the two modes in the state without quanta (`one_point_vanish`, `cross_pairing_vanish`), the connected value as an identity of phases (`connected_value`), and that the sum over all fifteen partitions of the four insertions, with the coefficients of the connected function, has this value (`connected_four_point_partition_sum`) are formal; by hand: products of more than four operators; and in the continuum all but the abstract chain of III.10.C02 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.T02 | Theorem | the counted weights of a system with a finite reservoir and their exact gap from the Gibbs weights | `reservoir_ratio`, `reservoir_ratio_gap`, `reservoir_ratio_not_constant`, `counted_ratio_below`, `reservoir_configurations_count`, `reservoir_gap_order`, `no_constant_ratio_fits` | L3 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.D01 | Definition | the analysis side and the statistics side of the comparison | a definition; for the largest entropy `entropy_le_statState`, `statState_unique_largest_entropy`, `sectors_eq_basisSector`, `entropy_le_statState_basis`, `statState_posSemidef`, `statState_reads_functions`, `statState_eq_gibbs_iff` | L3 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.T01 | Theorem | the time average against the state of largest entropy: limit, shared readings, the exact class of agreement, equality as states, entropies | `time_average_bound`, `state_reads_functions`, `dephase_reads_functions`, `statState_reads_functions`, `agree_on_scalar_compressions`, `dephase_eq_statState_of_scalar_blocks`, `dephase_ne_statState_example`, `unital_entropy_matrix`, `dephase_posSemidef`, `dephase_weights`, `entropy_dephase_le_statState`, `agree_iff_scalar_compressions`, `dephase_eq_statState_iff`, `dephase_eq_statState_all_iff`, `time_average_hilbert_schmidt_bound`, `time_average_tends_to_dephase`; for $f(H)=\sum_Ef(E)P_E$ `spectral_polynomial` (in finite dimension every function of $H$ is a polynomial of $H$) and, for the evolution, `spectral_exponential` | L3 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.X01 | Counterexample | the law of largest entropy need not be compatible with the composition of systems | proof in the text; `composition_example`, `largest_entropy_composition`, `statState_all_labels` | L3 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.T03 | Theorem | correlations averaged over the start; dependence on the family of labels | proof in the text; `agree_on_scalar_compressions`, `time_average_bound`, `entropy_max_uniform`, `entropy_chain_further_label`, `agree_iff_scalar_compressions`, `ordered_product_average_bound`; for the dependence on the family of labels, by an example on two levels, `statistical_state_depends_on_labels` | L3 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.T04 | Theorem | time averages on the cycles of an invertible map | `cycle_time_average`, `periodic_sum_split`, `cycle_average_bound`, `periodic_window_sum`, `cycle_sum_any_start`, `every_start_returns`, `cycle_mean_all_places_iff` | L3 | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.04.T05 | Theorem | the long average of the squared return amplitude (restates III.03.T04) | `time_average_limit`, `time_average_return_probability`, `return_probability_average_limit`, `diagonal_mass_zero_iff`, `diagonal_mass_sum_squares`, `return_probability_average_tends_to_sum` | L2: for a finite measure $\mu$ on the line and the amplitude $\int e^{-it\lambda}d\mu(\lambda)$, the average of the squared amplitude as the integral of the averaged kernel (`time_average_return_probability`), its limit as the mass of the diagonal for $\mu\times\mu$ (`return_probability_average_limit`, from `time_average_limit`), that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$, that it is zero exactly when no single value has a weight (`diagonal_mass_zero_iff`), that it is the sum of the squared weights over the values that carry a weight, which are countably many, so that a continuous part contributes nothing (`diagonal_mass_sum_squares`), and that the average tends to this sum (`return_probability_average_tends_to_sum`), are formal; not formal: that the return amplitude of a state is that of its spectral measure, the cited spectral theorem (for unbounded operators) | [Time averages and maximum entropy](#4-time-averages-and-maximum-entropy) |
| IV.05.T01 | Theorem | the counted force equals the mean force for the canonical preparation | `log_partition_rate`, `counting_force`, `counted_force_any_states`, `counted_force_gradient` | L3 | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.T02 | Theorem | the entropic part of the force; its size for slow bodies | `rate_slow_body`, `entropy_part_slow_body`, `mean_energy_response`, `counting_force`, `mean_energy_rate_in_background`, `entropic_part_whole_force_iff`, `mean_energy_rate_any_states`, `slow_body_partition`, `homogeneous_energy_partition`, `homogeneous_energy_mean`, `slow_body_mean_energy`, `entropic_part_from_rates`, `moment_integral_hasDerivAt`, `mean_energy_rate_measure`, `counted_force_any_states`, `entropic_part_gradient`, `entropic_part_gradient_finite_levels` | L3 | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.T03 | Theorem | a beam and the canonical preparation, matched in one background, differ in another | proof in the text; `mean_energy_response`, `force_variance`, `finite_levels_assembled`, `beam_differs_first_order`, `moment_integral_hasDerivAt`, `beam_differs_first_order_measure`, `force_variance_measure`, `beam_variance_zero`, `energy_variance_two_forms`, `canonical_energy_variance` | L3 | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.P01 | Proposition | the inputs of the geometric and of three statistical accounts | in the text | NA | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.X01 | Example | the inputs of the screen route yield the force and are not calibrated independently by it | proof in the text; `verlinde_force`, `entropy_count_common_factor`, `equipartition_temperature` | L3 | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.C01 | Conditional theorem | a rule of superposition calibrated on one source agrees with the first-order field equation on others | `additive_account_agrees_linear`, `mean_relative_displacement` | L2: the separation of the two probes to second order in the window, as an identity whose last term has mean zero (`mean_relative_displacement`), is formal; `additive_account_agrees_linear` takes the additivity of the field as its hypothesis and records only its use for two parts; by hand: that the kernel $1/r^2$ with additivity is the linear equation, that a kernel of another power fails, the mean over the initial rates, and the terms of fourth order (Appendix M.5); the comparison is by program | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.X02 | Counterexample | beyond first order the rule is not defined by the calibration | `exact_exterior`, `kernel_shortfall`, `kernel_ratio`, `gradient_not_additive`, `kernel_shortfall_asymptotic`, `equal_parts_four_values` | L3 | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.05.P02 | Proposition | the relation is an equality of selected readings under shared inputs | in the text | NA | [Gravitational force from clock rates and statistical weights](#5-gravitational-force-from-clock-rates-and-statistical-weights) |
| IV.06.T01 | Theorem | the electric and the scalar static sector: sources, couplings, conservation, signs of interaction | `interaction_from_stationarity`, `interaction_energy_scalar`, `interaction_energy_potential`, `potential_functional_unbounded_below`, `electric_interaction_positive_energy`, `scalar_functional_completed` | L2: with the fields as elements of a real inner product space, the expansions of the energies with stationarity, the cross term of the electric energy (`electric_interaction_positive_energy`) and the value of the scalar functional on its solution (`scalar_functional_completed`) are formal; the integrals by parts, the conservation of the source, the force on a particle, and the signs for like sources are by hand | [Static fields of charge and of mass](#6-static-fields-of-charge-and-of-mass) |
| IV.06.T02 | Theorem | the kinematic constant and the electromagnetic wave rate are derived separately | II.02.T05, II.02.T03, II.06.C02; `label_bound`, `free_transverse_solves`, `free_scalar`, `common_ratio`, `composite_diag`, `dispersion`, `nonzero_amplitude_dispersion`, `label_below_constant`, `transverse_wave_fields_nonzero`, `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `entry_d`, `common_ratio_two_rest_frequencies`, `closure_gives_K`, `stationary_pair_maxwell_form`, `plane_wave_equations_iff_amplitudes`, `plane_wave_exists_iff`, `phased_wave_equations_iff_amplitudes`, `phased_wave_exists_iff` | L2: the kinematic constant, with the entries of the map from the phase and reciprocity (`reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `entry_d`, `common_ratio_two_rest_frequencies`, `closure_gives_K`), and the relation of frequency and wave number for a wave of non-zero amplitude, are formal in the declarations of II.02.T05 and II.06.C02 (`common_ratio`, `composite_diag`, `dispersion`, `nonzero_amplitude_dispersion`), and the bound on the labels is formal (`label_below_constant`, `label_bound`); the existence of the wave when the relation holds is formal for a transverse amplitude (`free_transverse_solves`, `free_scalar`), and so is that for $\mathbf k\ne0$ and $H>0$ its two derived fields are not zero (`transverse_wave_fields_nonzero`); for general fields it is formal that a stationary pair without sources satisfies the four equations (`stationary_pair_maxwell_form`), and that plane waves of these equations with real amplitudes, not both zero, and one common phase exist exactly under the relation (`plane_wave_equations_iff_amplitudes`, `plane_wave_exists_iff`), and the same for waves whose components have different phases (`phased_wave_equations_iff_amplitudes`, `phased_wave_exists_iff`); that neither derivation uses the other is a statement on the derivations, by reading | [Static fields of charge and of mass](#6-static-fields-of-charge-and-of-mass) |
| IV.06.P01 | Proposition | the conditions under which the two constants may be compared | in the text; for condition 2 `wave_constant_in_background`, `constants_equal_iff_matching`, `body_constant_in_background`, `body_rate_in_background` | L2: of condition 2, that a relation $(\rho_s/N)\,\omega^2=NH\,k^2$ is that of the constant $N\sqrt{H/\rho_s}$ (`wave_constant_in_background`), that the rate $N\,c_*^2k/\sqrt{c_*^2k^2+\Omega^2}$ along one direction tends to $Nc_*$ at large wave numbers (`body_constant_in_background`), that the two constants are equal exactly under the matching condition (`constants_equal_iff_matching`), and that the rate of place of a body with the energy $N\varepsilon$ is $N\,c_*^2\mathbf k/\sqrt{c_*^2\lvert\mathbf k\rvert^2+\Omega^2}$ in any dimension (`body_rate_in_background`), are formal; by hand: the relation of the wave from the functional with these coefficients (a variation of fields); conditions 1 and 3 state what must be given | [Static fields of charge and of mass](#6-static-fields-of-charge-and-of-mass) |
| IV.06.T03 | Theorem | one static pair of factors reads both a ray and a slow body | `one_pair_reads_both`, `deflection_ratio`, `slow_body_acceleration_factor`, `length_factor_hamiltonian_gradients`, `acceleration_at_rest_with_length_factor`, `acceleration_at_rest_pair_of_factors` | L2: the algebra of the two factors and of the angles is formal; the second part of `one_pair_reads_both` is the derivative of $-c^2\ln N$ in $\sigma$, which is $\kappa$, and not the acceleration, with which it agrees to first order in $\sigma$; without a factor of lengths, that $-c^2N\,\partial_\sigma N=\kappa N^2$ and that this differs from $\kappa$ by at most $4\lvert\kappa\rvert\lvert\kappa\sigma\rvert/c^2$ for $2\lvert\kappa\sigma\rvert\le c^2$ is formal (`slow_body_acceleration_factor`); with the factor of lengths, the canonical equations of $N\varepsilon$ with $\varepsilon^2=E_0^2+c^2\lvert\mathbf p\rvert^2/A^2$, $E_0>0$, that for $\dot{\mathbf p}$ at $\mathbf p=0$ (`length_factor_hamiltonian_gradients`), the acceleration at rest $-c^2N\nabla N/A^2$ (`acceleration_at_rest_with_length_factor`), and for the pair of the statement its coefficient $\kappa N^2/A^2=\kappa e^{-2\lambda\sigma}$, which differs from $\kappa$ by at most $4\lvert\kappa\rvert\lvert\lambda\sigma\rvert$ for $2\lvert\lambda\sigma\rvert\le1$ (`acceleration_at_rest_pair_of_factors`), are formal; by hand: the law of the ray, the two angles of deflection, the equation for $\dot{\mathbf p}$ at $\mathbf p\ne0$ and the angle at the rate $v$ with the pair (line integrals along the path) | [Static fields of charge and of mass](#6-static-fields-of-charge-and-of-mass) |
| IV.06.T04 | Theorem | the exchange of energy and momentum between the field, the scalar and matter (restates II.07.C02) | II.07.C02; `energy_balance_with_sources`, `momentum_balance_background`, `joint_momentum_balance`, `joint_balance_light_scalar`, `stress_divergence`, `scalar_stress_divergence`, `momentum_density_rate`, `field_energy_density_rate`, `coefficient_rates_through_states`, `scalar_stress_product_rule`, `scalar_energy_rates`, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`, `scalar_mixed_derivatives`, `scalar_balances_of_function`, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions` | L2, as II.07.C02: formal for values at a point, with the product rule for the stress of the field (`stress_divergence`); for the stress of the scalar the product rule (`scalar_stress_product_rule`) and the algebra after it (`scalar_stress_divergence`); the rates of the densities of momentum and of energy (`momentum_density_rate`, `field_energy_density_rate`, `scalar_energy_rates`); and the chain rule that turns the coefficient terms into $R_\sigma$ (`coefficient_rates_through_states`); joined for functions of time and place, the balances of the field in $\mathbf X$, $\mathbf Y$ with its equations as hypotheses (`field_energy_balance_of_functions`, `field_momentum_balance_of_functions`), the equality $\partial_t\nabla\sigma=\nabla\partial_t\sigma$ (`scalar_mixed_derivatives`), the balances of the scalar (`scalar_balances_of_function`) and the addition of the balances (`joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`); by hand: the equations of the field with varying coefficients from the functional, and the rewriting of its balances in $\mathbf E$, $\mathbf B$, $\mathbf C$ | [Static fields of charge and of mass](#6-static-fields-of-charge-and-of-mass) |
| IV.07.T01 | Theorem | two successive aggregations equal the direct one, for sums and for functionals; transported readings | `tower_property`, `finite_rg_composition`, `coarse_reading_mean`, `transported_product_differs`, `transported_product_differs_positive` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.C01 | Conditional theorem | one Gaussian parameter: the change, its composition, its domain | `parameter_step_composes`, `parameter_step_zero_drift`, `k_step_composes`, `k_step_is_inverse_form`, `parameter_step_pos`, `k_step_composes_on_domain`, `parameter_step_leaves_domain`, `parameter_step_solves`, `parameter_step_zero_drift_solves`, `gaussian_aggregation`, `gaussian_aggregation_parameter`, `gaussian_aggregation_zero_drift` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.C02 | Conditional theorem | several parameters: composition without commutation | `matrix_parameter_composes`, `transport_inverse_composes` | L2: the composition of two changes of the stated form is formal; that the change of the model over an interval has this form is by hand | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.C03 | Conditional theorem | a chain: the change by integer factors composes; its continuation | `decimation_sum`, `decimation_parameter`, `decimation_tanh`, `chain_power`, `chain_power_parameter`, `decimation_composes`, `decimation_flow`, `chain_two_bonds`, `chain_parameter`, `chain_continuation_unique`, `chainBondSum`, `chain_bond_sum`, `chain_no_continuation_negative`, `chain_configuration_sum`, `chain_continuation_exists`, `chain_continuation_exists_unique` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.C04 | Conditional theorem | the truncated flow of a coupling composes | `one_loop_composition`, `truncated_flow_composes`, `truncated_flow_inverse_square` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.X01 | Counterexample | a change that does not compose; a rule that composes and is not the change of scale of the model | `truncated_step_defect`, `parameter_step_composes`, `chain_factor_four_values`, `truncated_step_first_order` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.T02 | Theorem | the average over couplings composes and has no effective coupling where the factor of the average has modulus below one | `two_stage_coupling_average`, `no_effective_coupling`, `average_over_two_couplings`, `no_effective_coupling_two_spreads`, `connected_value` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.T03 | Theorem | a scale action descends to an aggregation exactly when the projections leave the kernel invariant (restates I.16.T03) | `kernel_invariant_iff_projections`, `no_quotient_action`, `reduced_evolution_iff`, `laurent_module_coefficients_zero_on`, `kernel_invariant_iff_projections_linear`, `induced_action_on_readings_iff`, `induced_scale_action`, `aggregation_not_injective_iff_kernel` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.07.T04 | Theorem | the parameter of a relative scale action recovered in magnitude from one arithmetic reading | `relative_action_inversion_abs`, `relative_action_matrix_determinant`, `relative_action_matrix_sinh` | L3 | [Renormalization and closure under aggregation](#7-renormalization-and-closure-under-aggregation) |
| IV.08.T02 | Theorem | criteria of full equivalence (restates I.21.T01) | `fullEquivalence_iff_quotient_bijection`, `bijective_factor_iff_fibers`, `factor_unique`, `conjugacy_of_common_classes` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.X01 | Counterexample | finite checks do not give full equivalence (restates I.21.X01) | `equal_marginals_not_joint`, `finite_tests_do_not_separate` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.T03 | Theorem | binary records and the unit interval (restates I.21.T02, I.21.T03) | `prefix_action_intertwines`, `reading_bound`, `reading_close`, `boundary_pair_adjacent`, `boundary_pair_same_reading`, `reading_mem`, `neighbours_iff_boundary`, `prefix_action_relative_rank`, `prefix_action_on_reading`, `partial_reading_eq_relative_rank`, `partial_readings_tendsto`, `reading_eq_iff_equal_or_boundary`, `reading_surjective_on_unit_interval`, `reading_on_quotient_bijective_isometry` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.C01 | Conditional theorem | weights with projections against the response (restates I.21.C01) | `projections_of_composition_on`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`, `sum_projections_of_unit`, `occupied_weights_determined`, `projections_of_composition_linear`, `sum_projections_of_unit_linear`, `occupied_weights_determined_linear`, `projection_from_generator_linear` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.X02 | Counterexample | composition alone does not give integral weights (restates I.21.X02) | proof in the text; `sqrt_two_response`, `sqrt_two_not_laurent`, `sqrt_modulus_multiplicative_not_integral`, `holomorphic_multiplicative_integral_weight`, `holomorphic_multiplicative_of_positive`, `holomorphic_continuation_integral_weight`, `sqrt_two_family_continuous_multiplicative` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.T04 | Theorem | exponents against the logarithm on the positive rationals (restates I.21.T04) | `coordinate_map_additive`, `coordinate_map_injective`, `log_group_dense`, `valuation_not_continuous`, `log_rationals_dense`, `valuation_sequence_tends`, `no_exponent_extends_continuously`, `coordinate_map_value`, `coordinate_map_onto_log_rationals` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.T05 | Theorem | a wave sampled on a chain | `sample_second_difference`, `chain_symbol_bound`, `chain_symbol_strict`, `sampling_injective`, `sampling_alias`; for the bound in time of map 13 `sin_cubic_lower`, `chainFrequency_sq`, `chain_solution`, `standing_wave_chain_bound`; for the paragraph on the exact evolution `cos_samples_linearIndependent`, `sampling_injOn_firstBandSpan`, `exact_sample_evolution`, `exact_sample_evolution_composes`, `wave_equation_keeps_first_band` (that a solution from each pair stays in the span; that it is the only one is by hand), `finite_range_factor_not_square`; for the remark of IV.09.P01 `alias_samples_opposite` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.K01 | Known result | the cited comparison theorem and its corollary (restates I.21.K01) | Cited from a preprint; not verified; for the paragraph on the hypotheses after it `theorem_six` | NA | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.T01 | Theorem | the response from dense sample scales; composition, invariants and the propagation of an error (restates I.21.C02) | `pointwise_scale_change`, `mean_scale_change`, `theorem_six`, `extension_exists`, `extension_keeps_bound`, `agree_on_dense_scales`, `dilation_lipschitz`, `log_group_dense`, `lipschitz_of_mean_bound`, `sample_scales_dense`, `continuous_extension_unique`, `error_propagation`, `error_at_mesh`, `sample_restriction_intertwines_dilation`, `losses_lipschitz_in_integrable_functions`, `invariants_pass_to_extension`; from the hypotheses (H1) to (H3), which are those of the cited theorem | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.X03 | Counterexample | an additive reading on a dense group that satisfies no bound | proof in the text; `dense_reading_step`, `log_group_dense`, `coordinate_map_injective`, `dense_reading_no_bound`, `small_step_first_coordinate`, `arbitrarily_small_steps`, `dense_reading_exceeds_every_bound`, `dense_reading_step_size` | L3 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.T06 | Theorem | the geometric and the arithmetic reading joined through the variance of the weights | `joint_identification`, `joint_variance_pos`, `joint_variance_zero`, `weighted_variance_identity`, `weighted_variance_zero_iff`, `geometric_reading_limit`, `arithmetic_reading_rate`, `three_weights_example`, `loss_rate`, `level_moments_at_zero`, `geometric_reading_rate`, `step_norm_identity`, `scale_action_adapted_diagonal` | L2: that the squared norm $\lVert F(e^\delta)-F(1)\rVert^2$, the sum of the squared moduli of the entries, is $\sum_kd_k(e^{k\delta}-1)^2$ with $d_k$ the ranks of the orthogonal projections (`step_norm_identity`) is formal; with multiplicities, the identity of the finite sums (`weighted_variance_identity`), its sign and the case of equality (`weighted_variance_zero_iff`), the limit of $\delta^{-2}\sum_kd_k(e^{k\delta}-1)^2$ (`geometric_reading_limit`), the rate at zero of the displayed loss (`arithmetic_reading_rate`) and the example (`three_weights_example`) are formal; `joint_identification`, `joint_variance_pos`, `joint_variance_zero`, `loss_rate`, `level_moments_at_zero`, `geometric_reading_rate` are the same steps for one weight to each basis vector or for one term; that the matrix $p^NF(p)$ is diagonal with the entries $p^{N+k}$ in a basis in which every vector has one weight is formal (`scale_action_adapted_diagonal`); by hand: that its loss is the one displayed, the loss being defined in the preprint cited in IV.08.K01 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.08.T07 | Theorem | finite observation does not decide the type of a spectrum | III.01.X02, III.03.T04, III.01.C01; `phase_change_le`, `time_average_limit`, `time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, `two_levels_return_zero`, `band_return_amplitude_close`, `band_return_amplitude_tends_to_zero`, `bounded_levels_infinite_in_window`, `return_average_term_bound`, `two_bands_return_zero`, `band_return_amplitude_close_all_levels` | L2: of (2), the estimate of a phase over a finite time (`phase_change_le`), the average of the squared modulus over $[-T,T]$ as the integral of its kernel and its limit, in units with the action constant one (`time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, from `time_average_limit`), the bounds $T\delta/\lvert a\rvert$ and $2T\delta/\lvert a\rvert$ for finitely many levels, each replaced by a distribution of weight within $\delta$ of it (`band_return_amplitude_close`), and for any family of levels, finite or infinite (`band_return_amplitude_close_all_levels`), the size $a/(T\lvert E-E^\prime\rvert)$, for $a>0$, to which the other sign reduces because the kernel is even, of the terms by which the average differs from its limit (`return_average_term_bound`), that two levels of equal weight, and their bands of one shape, have return amplitude zero at $t=\pi a/\Delta$ (`two_levels_return_zero`, `two_bands_return_zero`), and that the amplitude of a spectral weight with a density tends to zero (`band_return_amplitude_tends_to_zero`) are formal; of (3), that for bounded levels infinitely many lie in one window (`bounded_levels_infinite_in_window`) is formal; by hand: statement 1, from III.01.X02 (unbounded operators); in (2), that every return amplitude is reproduced in the window by finitely many levels to any positive tolerance (Appendix M.5); that the amplitude of finitely many levels returns near one (almost periodicity) is cited; in (3), the first clause, from III.01.C01 | [Discrete and continuous dynamics at finite resolution](#8-discrete-and-continuous-dynamics-at-finite-resolution) |
| IV.09.P01 | Proposition | the relations of chapters 1 to 8 classified, each line resting on a statement cited | The statements named in the table; for the remarks on the occupation laws and on the samples `occupation_laws_within`, `alias_samples_opposite`; that the evolution without coupling is a product is by hand | NA | [Correspondences among the eight branches](#9-correspondences-among-the-eight-branches) |
| IV.09.T02 | Theorem | a state of a field mode is not equivalent to a classical field of its mean amplitude | IV.03.T04; `energy_equals_mean_field_iff`, `remainder_zero_iff`, `number_state_mean_amplitude_zero`, `number_state_energy`, `number_state_energy_not_classical`, `number_state_exists`, `no_amplitude_map_keeps_energy`, `ensemble_amplitude_identity`, `number_expectation_norm_sq`, `random_amplitude_identity`; for an ensemble with a given mean number, by an example with two amplitudes, `ensemble_matches_mean_number` | L3 | [Correspondences among the eight branches](#9-correspondences-among-the-eight-branches) |
| IV.09.T03 | Theorem | seven further statements of difference with their premises | `mixtures_marginals_equal`, `mixtures_two_point_differ`, `no_invariant_single_mode`, `no_effective_coupling`, `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `state_reading`, `noncommuting_expectation_example`, `dirMatrix_sq`, `invariant_mode_on_level_set`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`, `dispersion_level_sets_spheres`, `no_mode_kept_by_free_evolution`, `eigenvalue_weights_identity`, `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`, `mixtures_joint_occupation_differ`, `exists_common_eigenvector`, `no_finite_span_kept_by_free_evolution`, `state_square_reading`, `eigenvalue_weights_identity_hilbert`, `eigenvalue_weights_zero_iff_hilbert`, `spectral_weights_read_functions`, `diagonal_iff_commutes_hilbert`, `eigenvalue_weights_weighted_zero_iff_hilbert` | L2: formal: the cores of (1), (3), (4) and (6); in (1) also that the difference is zero exactly at the multiples of $2\pi$ (`mixtures_difference_zero_iff`) and that $\langle N_1N_2\rangle$ is $1/2$ and $0$ (`mixtures_joint_occupation_differ`); in (2), in the variable of the Fourier transform, that an amplitude kept up to a factor at all times is zero almost everywhere (`no_mode_kept_by_free_evolution`, with `dispersion_level_sets_spheres`) and that a subspace of finite dimension kept at all times is zero (`no_finite_span_kept_by_free_evolution`), with the common eigenvector of an invariant subspace of finite dimension (`exists_common_eigenvector`); in (6) the mean of the square and the case of equality (`state_square_reading`); in (7), in finite dimension, the identity, the case of equality and the relation with commutation (`eigenvalue_weights_identity`, `eigenvalue_weights_zero_iff`, `diagonal_iff_commutes`), and that the weights of the values of $Q$ give every function of $Q$ (`spectral_weights_read_functions`), and for a bounded $Q$ in any dimension the identity and the case of equality for each vector of the eigenbasis, without the weights $p_i$ (`eigenvalue_weights_identity_hilbert`, `eigenvalue_weights_zero_iff_hilbert`), the convergence of the sum with weights $p_i>0$ of finite total and its case of equality (`eigenvalue_weights_weighted_zero_iff_hilbert`), and the relation with commutation (`diagonal_iff_commutes_hilbert`). By hand: in (2) the Fourier transform and the step from the modes to the compression; statement 5; in (7), in infinite dimension, that the sum with the weights $p_i$ is the trace (trace-class operators), and an unbounded $Q$ with $\sum_ip_i\lVert Qe_i\rVert^2$ finite | [Correspondences among the eight branches](#9-correspondences-among-the-eight-branches) |
| IV.09.Q01 | Open question | what is open across the eight branches | Chapters 1 to 8 | NA | [Correspondences among the eight branches](#9-correspondences-among-the-eight-branches) |


## Map of formal statements

For every statement of the paper that names a formal declaration: the module and the full name of each declaration. Where a short name is declared more than once, every declaration is listed. The names of modules are those of the source files of the formal package; the first part of a name (`AbstractPhysics`, `ArithmeticTensor`, `SDGT`, `SDGTEM`, `SDGTQM`, `SDGTS`, `SDGTG`, `Entities`, `PhaseOne`) is the name of a library of that package and has no further meaning. A name that is broken at the end of a line continues on the next line without a space. 

| Statement | Declaration | Module |
|---|---|---|
| IV.01.D01 | `PhaseOne.CoverageCorrespondences.radial_rate_of_place_derivative` | `PhaseOne.CoverageCorrespondences` |
| IV.01.D01 | `PhaseOne.CoverageCorrespondences.rate_of_place_acceleration_at_rest` | `PhaseOne.CoverageCorrespondences` |
| IV.01.D01 | `PhaseOne.CoverageCorrespondences.radial_acceleration_at_rest` | `PhaseOne.CoverageCorrespondences` |
| IV.01.D01 | `PhaseOne.CoverageCorrespondencesFurther.radial_relation_gradient` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.D01 | `PhaseOne.CoverageCorrespondencesCompletion.radial_profile_rate_zero_at_rest` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.01.D01 | `PhaseOne.CoverageCorrespondencesCompletion.radial_relation_gradient_of_differentiable` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.01.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_energy_from_second_derivative` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_energy_with_reference` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap_space` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_of_place_space` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.C01 | `PhaseOne.sqrt_branch_along_unit` | `PhaseOne.FurtherParts` |
| IV.01.C01 | `PhaseOne.norm_sq_along_unit` | `PhaseOne.FurtherParts` |
| IV.01.C01 | `PhaseOne.CoverageCorrespondences.sqrt_branch_rate_derivative_at_rest` | `PhaseOne.CoverageCorrespondences` |
| IV.01.C01 | `PhaseOne.CoverageCorrespondences.rate_of_place_acceleration_at_rest` | `PhaseOne.CoverageCorrespondences` |
| IV.01.C01 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_branch_mass` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.C01 | `PhaseOne.CoverageCorrespondencesCompletion.sqrt_branch_rate_norm_below` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.01.T01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_preserved` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_from_readings` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_from_rest_energies` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassFromRestEnergy` |
| IV.01.T01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.deriv2_omegaC_zero` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_energy_with_reference` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.M4_iff_positive_difference` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassFromRestEnergy` |
| IV.01.T01 | `PhaseOne.sqrt_branch_along_unit` | `PhaseOne.FurtherParts` |
| IV.01.T01 | `PhaseOne.norm_sq_along_unit` | `PhaseOne.FurtherParts` |
| IV.01.T01 | `PhaseOne.CoverageCorrespondences.sqrt_branch_rate_derivative_at_rest` | `PhaseOne.CoverageCorrespondences` |
| IV.01.X01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_level_carries_no_mass` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.X01 | `PhaseOne.quadratic_branch_along_unit` | `PhaseOne.FurtherParts` |
| IV.01.X01 | `PhaseOne.norm_sq_along_unit` | `PhaseOne.FurtherParts` |
| IV.01.X01 | `PhaseOne.CoverageCorrespondences.radial_rate_of_place_derivative` | `PhaseOne.CoverageCorrespondences` |
| IV.01.X01 | `PhaseOne.CoverageCorrespondencesFurther.quadratic_branch_any_dimension` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.X01 | `PhaseOne.CoverageCorrespondencesCompletion.quadratic_branch_rest_energies` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.softRelation_sq_not_first_degree` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.softRelation_rate` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.softRelation_second` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.softRelation_rate_below` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.softRelation_gap_tends` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.softRelation_rest_relation` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `PhaseOne.CoverageCorrespondences.rest_energy_mass_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.01.T02 | `PhaseOne.CoverageCorrespondences.first_degree_sufficient` | `PhaseOne.CoverageCorrespondences` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap_space` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap_tends_to_zero` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| IV.01.T02 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_branch_rate_tends_to_bound` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.T02 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_branch_rate_norm_tends_to_bound` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.T02 | `PhaseOne.CoverageCorrespondencesCompletion.softRelation_rate_below_one_tends` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.01.T03 | `AbstractPhysics.QuantumPhysics.GaugeTheory.shift_leaves_gap` | `AbstractPhysics.QuantumPhysics.GaugeTheory.SpectralGap` |
| IV.01.T03 | `PhaseOne.CoverageCorrespondences.shift_is_phase_and_second_order_even` | `PhaseOne.CoverageCorrespondences` |
| IV.01.T03 | `PhaseOne.CoverageCorrespondencesFurther.shift_is_phase_of_group` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.T03 | `PhaseOne.CoverageCorrespondencesFurther.shift_moves_every_level` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.01.T03 | `PhaseOne.CoverageCorrespondencesCompletion.shift_leaves_rays` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.01.T04 | `PhaseOne.CoverageClassical.free_fall_universal_motion` | `PhaseOne.CoverageClassical` |
| IV.01.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.free_fall_universal` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| IV.01.T04 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.free_fall_criterion` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.InertiaAndResponses` |
| IV.01.T04 | `PhaseOne.CoverageClassicalFurther.free_fall_hamiltonian_gradients` | `PhaseOne.CoverageClassicalFurther` |
| IV.01.T04 | `PhaseOne.CoverageClassicalFurther.free_fall_acceleration_local` | `PhaseOne.CoverageClassicalFurther` |
| IV.01.T04 | `PhaseOne.CoverageClassicalFurther.free_fall_universal_motion_local` | `PhaseOne.CoverageClassicalFurther` |
| IV.01.T04 | `PhaseOne.CoverageCorrespondencesRemainder.free_fall_does_not_distinguish_pair` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.01.T05 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_bracket` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| IV.01.T05 | `AbstractPhysics.AbstractStructure.Action.direction_state` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| IV.01.T05 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_injective` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.vector_of_state_of_vector` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_of_vector_of_state` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_rate` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_reading` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T05 | `PhaseOne.projection_vector_unit` | `PhaseOne.FurtherParts` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_purity` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T05 | `PhaseOne.CoverageCorrespondences.state_posSemidef_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_hermitian` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_trace` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.01.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.reciprocal_scaling_hyperbolic` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| IV.01.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.reciprocal_scaling_product` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| IV.01.T06 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.scale_configuration_profile` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| IV.01.T06 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.scale_configuration_clock` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| IV.01.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_scalar_coefficients` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| IV.01.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.dual_reciprocal_form` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| IV.01.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.frame_clifford_square` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FirstOrderOperator` |
| IV.01.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.effective_dual_vector_on_graph` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ConservationLaw` |
| IV.01.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.phase_factor_derivative` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| IV.01.T06 | `PhaseOne.CoverageClosing.factorization_on_smooth_fields` | `PhaseOne.CoverageClosing` |
| IV.01.T06 | `PhaseOne.CoverageClosing.smooth_first_order_solution_second_order` | `PhaseOne.CoverageClosing` |
| IV.01.P01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.spectral_evolution_modulus` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| IV.01.P01 | `PhaseOne.CoverageCorrespondences.evolved_amplitude_norm` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T01 | `AbstractPhysics.AbstractStructure.Representation.readings_agree_of_compatible` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| IV.02.T01 | `AbstractPhysics.AbstractStructure.Representation.readings_agree_iterate` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| IV.02.X01 | `AbstractPhysics.AbstractStructure.Representation.compatible_not_of_readings_agree` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| IV.02.T02 | `AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| IV.02.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.quotient_dynamics_family` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| IV.02.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.no_reduced_evolution_of_distinguishing_pair` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionAndInference` |
| IV.02.T02 | `AbstractPhysics.AbstractStructure.Representation.factor_unique` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| IV.02.T02 | `PhaseOne.reduced_family_composes` | `PhaseOne.FurtherParts` |
| IV.02.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.compression_iff_commutes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| IV.02.T04 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_commutes_iff_affine` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.02.T05 | `PhaseOne.agree_zero_iff` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.equivalence_gives_exact_agreement` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.exact_agreement_without_equivalence` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.agree_says_nothing_outside` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.agree_comp` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.agree_mono` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.agree_lipschitz` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.agree_of_net` | `PhaseOne.FoundationGeneral` |
| IV.02.T05 | `PhaseOne.exact_agreement_no_bijection` | `PhaseOne.FurtherParts` |
| IV.02.T05 | `PhaseOne.CoverageCorrespondences.agree_of_net_on` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.model_inverse` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ModelGeometry` |
| IV.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.lift_recovers_metric` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.LiftFromDeformation` |
| IV.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.lift_not_unique` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.LiftFromDeformation` |
| IV.02.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.no_invariant_single_mode` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.vector_of_state_of_vector` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_of_vector_of_state` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_rate` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.pair_marginals_equal` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.pair_correlation_differs` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.Representation.push_point` | `AbstractPhysics.AbstractStructure.Representation.PointsAndWeights` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.Representation.point_reading` | `AbstractPhysics.AbstractStructure.Representation.PointsAndWeights` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.Representation.point_criterion` | `AbstractPhysics.AbstractStructure.Representation.PointsAndWeights` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.Representation.point_injective` | `AbstractPhysics.AbstractStructure.Representation.PointsAndWeights` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.Representation.mixture_not_point` | `AbstractPhysics.AbstractStructure.Representation.PointsAndWeights` |
| IV.02.T06 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sample_second_difference` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.02.T06 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.chain_symbol_bound` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.02.T06 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sampling_injective` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.02.T06 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sampling_alias` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| IV.02.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.compression_iff_commutes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondences.state_posSemidef_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_reading` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_sq` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_trace` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_det` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondences.chain_symbol_strict` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondences.chainFrequency_sq` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondences.chain_solution` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondences.standing_wave_chain_bound` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.offdiagonal_half_overlap` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| IV.02.T06 | `PhaseOne.CoverageFoundations.model_readings_inverted` | `PhaseOne.CoverageFoundations` |
| IV.02.T06 | `PhaseOne.CoverageFoundationsFurther.model_posSemidef_two_iff` | `PhaseOne.CoverageFoundationsFurther` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondences.no_mode_kept_by_free_evolution` | `PhaseOne.CoverageCorrespondences` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesFurther.state_square_reading` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesCompletion.first_degree_of_two_point_means` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.02.T06 | `PhaseOne.CoverageFoundationsCompletion.model_form_complex` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.02.T06 | `PhaseOne.CoverageFoundationsCompletion.model_readings_inverted_complex` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.02.T06 | `PhaseOne.CoverageFoundationsCompletion.model_domain_two_matrix` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.02.T06 | `PhaseOne.CoverageFoundationsFurther.traceless_selfAdjoint_two_form` | `PhaseOne.CoverageFoundationsFurther` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesRemainder.forgotten_scale_separates` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesRemainder.forgotten_scale_no_reduced_evolution` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesRemainder.bump_mean_force_tendsto` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesRemainder.two_point_means_of_bumps` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.02.T06 | `PhaseOne.CoverageCorrespondencesRemainder.first_degree_of_bump_means` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.02.T08 | `AbstractPhysics.Unification.FurtherStatements.intertwines_of_separating` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.02.T07 | `AbstractPhysics.AbstractStructure.Statistics.variance_pos` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.mean_energy_strictAnti` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.beta_of_mean_energy` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_reading_induces_evolution` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.thermal_reading_not_injective` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.thermal_reading_no_evolution` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_energy_rate` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates` |
| IV.02.T07 | `PhaseOne.CoverageClassical.existsUnique_beta_of_mean_energy` | `PhaseOne.CoverageClassical` |
| IV.02.T07 | `PhaseOne.CoverageCorrespondencesCompletion.gibbs_mean_energy_strictly_between` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.02.T07 | `PhaseOne.CoverageCorrespondencesCompletion.gibbs_thermal_relation` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.02.T07 | `PhaseOne.CoverageCorrespondencesCompletion.thermal_reading_no_inverse` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_entropy_rate` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates` |
| IV.02.T07 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.energy_differential_split` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EnergyDifferential` |
| IV.02.T07 | `PhaseOne.CoverageCorrespondencesRemainder.gibbs_thermal_relation_every_parameter` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.02.T07 | `PhaseOne.CoverageCorrespondencesRemainder.thermal_example_mean_energies` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.03.T01 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.shared_basis_expectation` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.SharedBasis` |
| IV.03.X01 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.noncommuting_expectation_example` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.SharedBasis` |
| IV.03.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ehrenfest_rates` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.EhrenfestCommutators` |
| IV.03.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_force_error` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_force_error_vec` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.cubic_force_mean` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.affine_force_exact` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T02 | `PhaseOne.CoverageCorrespondencesCompletion.second_order_remainder_bound` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T02 | `PhaseOne.CoverageCorrespondencesCompletion.mean_force_error_measure` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T02 | `PhaseOne.CoverageCorrespondencesCompletion.first_degree_force_exact_measure` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T02 | `PhaseOne.CoverageCorrespondencesCompletion.cubic_force_mean_measure` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T02 | `PhaseOne.CoverageCorrespondencesRemainder.mean_rate_from_commutator` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.03.T02 | `PhaseOne.CoverageCorrespondencesRemainder.mean_momentum_rate` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.03.T02 | `PhaseOne.CoverageClosing.waveMomentum` | `PhaseOne.CoverageClosing` |
| IV.03.T02 | `PhaseOne.CoverageClosing.waveEnergy` | `PhaseOne.CoverageClosing` |
| IV.03.T02 | `PhaseOne.CoverageClosing.wave_energy_momentum_commutator` | `PhaseOne.CoverageClosing` |
| IV.03.C01 | `AbstractPhysics.Unification.FurtherStatements.comparison_solution` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| IV.03.C01 | `PhaseOne.CoverageCorrespondencesCompletion.comparison_bound` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.C01 | `PhaseOne.CoverageCorrespondencesCompletion.mean_trajectory_distance` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T03 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mode_equation` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.FieldModesAndMeanAmplitudes` |
| IV.03.T03 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mode_energy` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.FieldModesAndMeanAmplitudes` |
| IV.03.T03 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.energy_of_modes` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.FieldModesAndMeanAmplitudes` |
| IV.03.C02 | `AbstractPhysics.Unification.FurtherStatements.lowering_commutator` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.03.C02 | `PhaseOne.CoverageCorrespondencesRemainder.mean_rate_from_commutator` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.03.C02 | `PhaseOne.CoverageCorrespondencesRemainder.mean_amplitude_equation` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.03.C02 | `PhaseOne.CoverageClosing.mean_amplitude_equation_several_modes` | `PhaseOne.CoverageClosing` |
| IV.03.T04 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.energy_split_of_state` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.FieldModesAndMeanAmplitudes` |
| IV.03.T04 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.remainder_zero_iff` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.FieldModesAndMeanAmplitudes` |
| IV.03.T04 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.energy_equals_mean_field_iff` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T04 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.poisson_normalized_mean_variance` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T04 | `PhaseOne.CoverageCorrespondencesFurther.lowering_eigenvector_number_weights` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.T04 | `PhaseOne.CoverageCorrespondencesFurther.lowering_eigenvector_poisson_weights` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.T04 | `PhaseOne.CoverageCorrespondencesCompletion.poisson_relative_fluctuation` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T04 | `PhaseOne.CoverageCorrespondencesRemainder.number_weights_add_to_one` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.03.X02 | `AbstractPhysics.Unification.FurtherStatements.number_state_mean_amplitude_zero` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.03.X02 | `AbstractPhysics.Unification.FurtherStatements.lowering_shifts_number` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.03.X02 | `AbstractPhysics.Unification.FurtherStatements.number_state_mean_zero` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondencesFurther.number_state_exists` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondences.number_state_energy` | `PhaseOne.CoverageCorrespondences` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondencesFurther.no_amplitude_map_keeps_energy` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondencesFurther.ensemble_amplitude_identity` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondencesCompletion.thermal_mixture_mean_amplitude_zero` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondencesCompletion.random_amplitude_identity` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.X02 | `PhaseOne.CoverageCorrespondencesCompletion.ensemble_matches_mean_number` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.occupation_order` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.bose_minus_classical` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.classical_minus_fermi` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.entropy_order` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondences.occupation_variance_first_law` | `PhaseOne.CoverageCorrespondences` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondences.occupation_variance_third_law` | `PhaseOne.CoverageCorrespondences` |
| IV.03.T05 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.poisson_normalized_mean_variance` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondences.entropy_differences_leading_order` | `PhaseOne.CoverageCorrespondences` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondences.occupation_laws_within` | `PhaseOne.CoverageCorrespondences` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondencesFurther.occupation_laws_second_order` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondencesFurther.entropy_first_law` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondencesFurther.entropy_middle_law` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.T05 | `PhaseOne.CoverageCorrespondencesFurther.entropy_third_law` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.03.T06 | `AbstractPhysics.Unification.FurtherStatements.oscillator_excess_bounds` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| IV.03.T06 | `PhaseOne.CoverageCorrespondencesCompletion.oscillator_expansions` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.03.T07 | `AbstractPhysics.Unification.FurtherStatements.frequency_ratio` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.03.T07 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.local_energy_ratio` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| IV.03.T07 | `PhaseOne.CoverageCorrespondences.local_time_frequency_product` | `PhaseOne.CoverageCorrespondences` |
| IV.04.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.two_routes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.04.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.connected_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ConnectedMoments` |
| IV.04.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.two_point_value` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.04.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.four_point_value` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.04.C01 | `PhaseOne.connected_value` | `PhaseOne.FurtherParts` |
| IV.04.C01 | `PhaseOne.two_point_value₂` | `PhaseOne.FurtherParts` |
| IV.04.C01 | `PhaseOne.heis_comp` | `PhaseOne.FurtherParts` |
| IV.04.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.one_point_vanish` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.04.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.cross_pairing_vanish` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.04.C01 | `PhaseOne.CoverageCorrespondencesRemainder.connected_four_point_partition_sum` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.04.T02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reservoir_ratio` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.FiniteReservoir` |
| IV.04.T02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reservoir_ratio_gap` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.FiniteReservoir` |
| IV.04.T02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reservoir_ratio_not_constant` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.FiniteReservoir` |
| IV.04.T02 | `AbstractPhysics.Unification.FurtherStatements.counted_ratio_below` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| IV.04.T02 | `PhaseOne.CoverageCorrespondences.reservoir_configurations_count` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T02 | `PhaseOne.CoverageCorrespondences.reservoir_gap_order` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T02 | `PhaseOne.CoverageCorrespondencesFurther.no_constant_ratio_fits` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.D01 | `PhaseOne.CoverageCorrespondences.entropy_le_statState` | `PhaseOne.CoverageCorrespondences` |
| IV.04.D01 | `PhaseOne.CoverageCorrespondencesCompletion.statState_unique_largest_entropy` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.D01 | `PhaseOne.CoverageCorrespondences.sectors_eq_basisSector` | `PhaseOne.CoverageCorrespondences` |
| IV.04.D01 | `PhaseOne.CoverageCorrespondences.entropy_le_statState_basis` | `PhaseOne.CoverageCorrespondences` |
| IV.04.D01 | `PhaseOne.CoverageCorrespondences.statState_posSemidef` | `PhaseOne.CoverageCorrespondences` |
| IV.04.D01 | `PhaseOne.statState_reads_functions` | `PhaseOne.TimeAverage` |
| IV.04.D01 | `PhaseOne.CoverageCorrespondencesFurther.statState_eq_gibbs_iff` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T01 | `PhaseOne.time_average_bound` | `PhaseOne.TimeAverage` |
| IV.04.T01 | `PhaseOne.CoverageFoundationsFurther.state_reads_functions` | `PhaseOne.CoverageFoundationsFurther` |
| IV.04.T01 | `PhaseOne.dephase_reads_functions` | `PhaseOne.TimeAverage` |
| IV.04.T01 | `PhaseOne.statState_reads_functions` | `PhaseOne.TimeAverage` |
| IV.04.T01 | `PhaseOne.agree_on_scalar_compressions` | `PhaseOne.TimeAverage` |
| IV.04.T01 | `PhaseOne.dephase_eq_statState_of_scalar_blocks` | `PhaseOne.TimeAverage` |
| IV.04.T01 | `PhaseOne.dephase_ne_statState_example` | `PhaseOne.TimeAverage` |
| IV.04.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.unital_entropy_matrix` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.OpenEvolution` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondences.dephase_posSemidef` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondences.dephase_weights` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondences.entropy_dephase_le_statState` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesFurther.agree_iff_scalar_compressions` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesFurther.dephase_eq_statState_iff` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesFurther.dephase_eq_statState_all_iff` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesCompletion.time_average_hilbert_schmidt_bound` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesCompletion.time_average_tends_to_dephase` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesCompletion.spectral_polynomial` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T01 | `PhaseOne.CoverageCorrespondencesCompletion.spectral_exponential` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.X01 | `AbstractPhysics.Unification.FurtherStatements.composition_example` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.04.X01 | `PhaseOne.CoverageCorrespondencesCompletion.largest_entropy_composition` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.X01 | `PhaseOne.CoverageCorrespondencesCompletion.statState_all_labels` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T03 | `PhaseOne.agree_on_scalar_compressions` | `PhaseOne.TimeAverage` |
| IV.04.T03 | `PhaseOne.time_average_bound` | `PhaseOne.TimeAverage` |
| IV.04.T03 | `PhaseOne.entropy_max_uniform` | `PhaseOne.TimeAverage` |
| IV.04.T03 | `PhaseOne.CoverageCorrespondences.entropy_chain_further_label` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T03 | `PhaseOne.CoverageCorrespondencesFurther.agree_iff_scalar_compressions` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T03 | `PhaseOne.CoverageCorrespondencesCompletion.ordered_product_average_bound` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T03 | `PhaseOne.CoverageCorrespondencesCompletion.statistical_state_depends_on_labels` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T04 | `PhaseOne.cycle_time_average` | `PhaseOne.TimeAverage` |
| IV.04.T04 | `PhaseOne.CoverageCorrespondences.periodic_sum_split` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T04 | `PhaseOne.CoverageCorrespondences.cycle_average_bound` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T04 | `PhaseOne.CoverageCorrespondences.periodic_window_sum` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T04 | `PhaseOne.CoverageCorrespondences.cycle_sum_any_start` | `PhaseOne.CoverageCorrespondences` |
| IV.04.T04 | `PhaseOne.CoverageCorrespondencesFurther.every_start_returns` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T04 | `PhaseOne.CoverageCorrespondencesFurther.cycle_mean_all_places_iff` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.04.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.time_average_limit` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| IV.04.T05 | `PhaseOne.CoverageQuantumFurther.time_average_return_probability` | `PhaseOne.CoverageQuantumFurther` |
| IV.04.T05 | `PhaseOne.CoverageQuantumFurther.return_probability_average_limit` | `PhaseOne.CoverageQuantumFurther` |
| IV.04.T05 | `PhaseOne.CoverageQuantumFurther.diagonal_mass_zero_iff` | `PhaseOne.CoverageQuantumFurther` |
| IV.04.T05 | `PhaseOne.CoverageCorrespondencesCompletion.diagonal_mass_sum_squares` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.04.T05 | `PhaseOne.CoverageQuantumCompletion.return_probability_average_tends_to_sum` | `PhaseOne.CoverageQuantumCompletion` |
| IV.05.T01 | `SDGTG.log_partition_rate` | `SDGTG.Static.DeformationAndStatistics` |
| IV.05.T01 | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.counting_force` | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.CountingForce` |
| IV.05.T01 | `PhaseOne.CoverageCorrespondencesFurther.counted_force_any_states` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.T01 | `PhaseOne.CoverageCorrespondencesCompletion.counted_force_gradient` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.05.T02 | `PhaseOne.rate_slow_body` | `PhaseOne.IndependentTest` |
| IV.05.T02 | `PhaseOne.entropy_part_slow_body` | `PhaseOne.IndependentTest` |
| IV.05.T02 | `AbstractPhysics.Unification.FurtherStatements.mean_energy_response` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| IV.05.T02 | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.counting_force` | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.CountingForce` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondences.mean_energy_rate_in_background` | `PhaseOne.CoverageCorrespondences` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondences.entropic_part_whole_force_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesFurther.mean_energy_rate_any_states` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesFurther.slow_body_partition` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesFurther.homogeneous_energy_partition` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesFurther.homogeneous_energy_mean` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesCompletion.slow_body_mean_energy` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesCompletion.entropic_part_from_rates` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesRemainder.moment_integral_hasDerivAt` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesRemainder.mean_energy_rate_measure` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesFurther.counted_force_any_states` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesRemainder.entropic_part_gradient` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T02 | `PhaseOne.CoverageCorrespondencesRemainder.entropic_part_gradient_finite_levels` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T03 | `AbstractPhysics.Unification.FurtherStatements.mean_energy_response` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| IV.05.T03 | `AbstractPhysics.Unification.FurtherStatements.force_variance` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| IV.05.T03 | `AbstractPhysics.AbstractStructure.Statistics.finite_levels_assembled` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| IV.05.T03 | `PhaseOne.CoverageCorrespondencesCompletion.beam_differs_first_order` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.05.T03 | `PhaseOne.CoverageCorrespondencesRemainder.moment_integral_hasDerivAt` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T03 | `PhaseOne.CoverageCorrespondencesRemainder.beam_differs_first_order_measure` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T03 | `PhaseOne.CoverageCorrespondencesRemainder.force_variance_measure` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T03 | `PhaseOne.CoverageCorrespondencesRemainder.beam_variance_zero` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.05.T03 | `PhaseOne.CoverageClosing.energy_variance_two_forms` | `PhaseOne.CoverageClosing` |
| IV.05.T03 | `PhaseOne.CoverageClosing.canonical_energy_variance` | `PhaseOne.CoverageClosing` |
| IV.05.X01 | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.verlinde_force` | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.HorizonAndEntropicForce` |
| IV.05.X01 | `PhaseOne.CoverageCorrespondences.entropy_count_common_factor` | `PhaseOne.CoverageCorrespondences` |
| IV.05.X01 | `PhaseOne.CoverageCorrespondencesFurther.equipartition_temperature` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.05.C01 | `PhaseOne.additive_account_agrees_linear` | `PhaseOne.IndependentTest` |
| IV.05.C01 | `PhaseOne.mean_relative_displacement` | `PhaseOne.IndependentTest` |
| IV.05.X02 | `PhaseOne.exact_exterior` | `PhaseOne.IndependentTest` |
| IV.05.X02 | `PhaseOne.kernel_shortfall` | `PhaseOne.IndependentTest` |
| IV.05.X02 | `PhaseOne.kernel_ratio` | `PhaseOne.IndependentTest` |
| IV.05.X02 | `PhaseOne.gradient_not_additive` | `PhaseOne.IndependentTest` |
| IV.05.X02 | `PhaseOne.CoverageCorrespondences.kernel_shortfall_asymptotic` | `PhaseOne.CoverageCorrespondences` |
| IV.05.X02 | `PhaseOne.CoverageCorrespondencesFurther.equal_parts_four_values` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.06.T01 | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.interaction_from_stationarity` | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.InteractionEnergy` |
| IV.06.T01 | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.interaction_energy_scalar` | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.InteractionEnergy` |
| IV.06.T01 | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.interaction_energy_potential` | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.InteractionEnergy` |
| IV.06.T01 | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.potential_functional_unbounded_below` | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.InteractionEnergy` |
| IV.06.T01 | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.electric_interaction_positive_energy` | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.InteractionEnergy` |
| IV.06.T01 | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.scalar_functional_completed` | `AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena.InteractionEnergy` |
| IV.06.T02 | `AbstractPhysics.Unification.FurtherStatements.label_bound` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.06.T02 | `SDGTEM.free_transverse_solves` | `SDGTEM.Field.Waves` |
| IV.06.T02 | `SDGTEM.free_scalar` | `SDGTEM.Field.Waves` |
| IV.06.T02 | `SDGTS.SpectralEntries.common_ratio` | `SDGTS.Kinematic.SpectralEntries` |
| IV.06.T02 | `SDGTS.SpectralEntries.composite_diag` | `SDGTS.Kinematic.SpectralEntries` |
| IV.06.T02 | `SDGTEM.dispersion` | `SDGTEM.Field.Waves` |
| IV.06.T02 | `SDGTEM.nonzero_amplitude_dispersion` | `SDGTEM.Field.Waves` |
| IV.06.T02 | `AbstractPhysics.Unification.FurtherStatements.label_below_constant` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.06.T02 | `PhaseOne.CoverageCorrespondencesCompletion.transverse_wave_fields_nonzero` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.06.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_unit_product` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| IV.06.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_equal_diagonal` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| IV.06.T02 | `PhaseOne.CoverageClassical.reciprocity_excludes_negative_determinant` | `PhaseOne.CoverageClassical` |
| IV.06.T02 | `PhaseOne.CoverageClassical.first_row_from_phase` | `PhaseOne.CoverageClassical` |
| IV.06.T02 | `SDGTS.SpectralEntries.entry_d` | `SDGTS.Kinematic.SpectralEntries` |
| IV.06.T02 | `PhaseOne.CoverageClassicalCompletion.common_ratio_two_rest_frequencies` | `PhaseOne.CoverageClassicalCompletion` |
| IV.06.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.closure_gives_K` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| IV.06.T02 | `PhaseOne.CoverageClassicalCompletion.stationary_pair_maxwell_form` | `PhaseOne.CoverageClassicalCompletion` |
| IV.06.T02 | `PhaseOne.CoverageClassicalCompletion.plane_wave_equations_iff_amplitudes` | `PhaseOne.CoverageClassicalCompletion` |
| IV.06.T02 | `PhaseOne.CoverageClassicalCompletion.plane_wave_exists_iff` | `PhaseOne.CoverageClassicalCompletion` |
| IV.06.T02 | `PhaseOne.CoverageClassicalRemainder.phased_wave_equations_iff_amplitudes` | `PhaseOne.CoverageClassicalRemainder` |
| IV.06.T02 | `PhaseOne.CoverageClassicalRemainder.phased_wave_exists_iff` | `PhaseOne.CoverageClassicalRemainder` |
| IV.06.P01 | `PhaseOne.CoverageCorrespondences.wave_constant_in_background` | `PhaseOne.CoverageCorrespondences` |
| IV.06.P01 | `PhaseOne.CoverageCorrespondences.constants_equal_iff_matching` | `PhaseOne.CoverageCorrespondences` |
| IV.06.P01 | `PhaseOne.CoverageCorrespondencesFurther.body_constant_in_background` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.06.P01 | `PhaseOne.CoverageCorrespondencesCompletion.body_rate_in_background` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.06.T03 | `AbstractPhysics.Unification.MatterSpacetimeCoupling.one_pair_reads_both` | `AbstractPhysics.Unification.MatterSpacetimeCoupling.RayAndBody` |
| IV.06.T03 | `AbstractPhysics.Unification.MatterSpacetimeCoupling.deflection_ratio` | `AbstractPhysics.Unification.MatterSpacetimeCoupling.RayAndBody` |
| IV.06.T03 | `PhaseOne.CoverageCorrespondencesCompletion.slow_body_acceleration_factor` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.06.T03 | `PhaseOne.CoverageClosing.length_factor_hamiltonian_gradients` | `PhaseOne.CoverageClosing` |
| IV.06.T03 | `PhaseOne.CoverageClosing.acceleration_at_rest_with_length_factor` | `PhaseOne.CoverageClosing` |
| IV.06.T03 | `PhaseOne.CoverageClosing.acceleration_at_rest_pair_of_factors` | `PhaseOne.CoverageClosing` |
| IV.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_balance_with_sources` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| IV.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.momentum_balance_background` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| IV.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.joint_momentum_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| IV.06.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.joint_balance_light_scalar` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ExactStaticStateAndBalances` |
| IV.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.stress_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| IV.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.scalar_stress_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| IV.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.momentum_density_rate` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| IV.06.T04 | `PhaseOne.CoverageClassicalRemainder.field_energy_density_rate` | `PhaseOne.CoverageClassicalRemainder` |
| IV.06.T04 | `PhaseOne.CoverageClassicalRemainder.coefficient_rates_through_states` | `PhaseOne.CoverageClassicalRemainder` |
| IV.06.T04 | `PhaseOne.CoverageClassicalRemainder.scalar_stress_product_rule` | `PhaseOne.CoverageClassicalRemainder` |
| IV.06.T04 | `PhaseOne.CoverageClassicalRemainder.scalar_energy_rates` | `PhaseOne.CoverageClassicalRemainder` |
| IV.06.T04 | `PhaseOne.CoverageClosing.field_energy_balance_of_functions` | `PhaseOne.CoverageClosing` |
| IV.06.T04 | `PhaseOne.CoverageClosing.field_momentum_balance_of_functions` | `PhaseOne.CoverageClosing` |
| IV.06.T04 | `PhaseOne.CoverageClosing.scalar_mixed_derivatives` | `PhaseOne.CoverageClosing` |
| IV.06.T04 | `PhaseOne.CoverageClosing.scalar_balances_of_function` | `PhaseOne.CoverageClosing` |
| IV.06.T04 | `PhaseOne.CoverageClosing.joint_energy_balance_of_functions` | `PhaseOne.CoverageClosing` |
| IV.06.T04 | `PhaseOne.CoverageClosing.joint_momentum_balance_of_functions` | `PhaseOne.CoverageClosing` |
| IV.07.T01 | `AbstractPhysics.Unification.ScaleAndRenormalization.tower_property` | `AbstractPhysics.Unification.ScaleAndRenormalization.AggregationFlow` |
| IV.07.T01 | `AbstractPhysics.Unification.ScaleAndRenormalization.finite_rg_composition` | `AbstractPhysics.Unification.ScaleAndRenormalization.AggregationFlow` |
| IV.07.T01 | `PhaseOne.CoverageCorrespondences.coarse_reading_mean` | `PhaseOne.CoverageCorrespondences` |
| IV.07.T01 | `PhaseOne.CoverageCorrespondences.transported_product_differs` | `PhaseOne.CoverageCorrespondences` |
| IV.07.T01 | `PhaseOne.CoverageCorrespondencesFurther.transported_product_differs_positive` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.parameter_step_composes` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.parameter_step_zero_drift` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.k_step_composes` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.k_step_is_inverse_form` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.parameter_step_pos` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.k_step_composes_on_domain` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `AbstractPhysics.Unification.ScaleAndRenormalization.parameter_step_leaves_domain` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C01 | `PhaseOne.CoverageCorrespondences.parameter_step_solves` | `PhaseOne.CoverageCorrespondences` |
| IV.07.C01 | `PhaseOne.CoverageCorrespondences.parameter_step_zero_drift_solves` | `PhaseOne.CoverageCorrespondences` |
| IV.07.C01 | `PhaseOne.CoverageCorrespondencesFurther.gaussian_aggregation` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.C01 | `PhaseOne.CoverageCorrespondencesFurther.gaussian_aggregation_parameter` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.C01 | `PhaseOne.CoverageCorrespondencesCompletion.gaussian_aggregation_zero_drift` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.07.C02 | `AbstractPhysics.Unification.ScaleAndRenormalization.matrix_parameter_composes` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C02 | `AbstractPhysics.Unification.ScaleAndRenormalization.transport_inverse_composes` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.decimation_sum` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.decimation_parameter` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.decimation_tanh` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.chain_power` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.chain_power_parameter` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.decimation_composes` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.ScaleAndRenormalization.decimation_flow` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.C03 | `AbstractPhysics.Unification.FurtherStatements.chain_two_bonds` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| IV.07.C03 | `AbstractPhysics.Unification.FurtherStatements.chain_parameter` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondences.chain_continuation_unique` | `PhaseOne.CoverageCorrespondences` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondencesFurther.chainBondSum` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondencesFurther.chain_bond_sum` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondencesFurther.chain_no_continuation_negative` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondencesCompletion.chain_configuration_sum` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondencesRemainder.chain_continuation_exists` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.07.C03 | `PhaseOne.CoverageCorrespondencesRemainder.chain_continuation_exists_unique` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.07.C04 | `AbstractPhysics.QuantumPhysics.GaugeTheory.one_loop_composition` | `AbstractPhysics.QuantumPhysics.GaugeTheory.RelativeCoupling` |
| IV.07.C04 | `PhaseOne.CoverageCorrespondences.truncated_flow_composes` | `PhaseOne.CoverageCorrespondences` |
| IV.07.C04 | `PhaseOne.CoverageCorrespondencesFurther.truncated_flow_inverse_square` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.X01 | `AbstractPhysics.Unification.ScaleAndRenormalization.truncated_step_defect` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.X01 | `AbstractPhysics.Unification.ScaleAndRenormalization.parameter_step_composes` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.X01 | `PhaseOne.CoverageCorrespondencesCompletion.chain_factor_four_values` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.07.X01 | `PhaseOne.CoverageCorrespondencesRemainder.truncated_step_first_order` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.07.T02 | `AbstractPhysics.Unification.ScaleAndRenormalization.two_stage_coupling_average` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.T02 | `AbstractPhysics.Unification.ScaleAndRenormalization.no_effective_coupling` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.average_over_two_couplings` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| IV.07.T02 | `PhaseOne.CoverageCorrespondences.no_effective_coupling_two_spreads` | `PhaseOne.CoverageCorrespondences` |
| IV.07.T02 | `PhaseOne.connected_value` | `PhaseOne.FurtherParts` |
| IV.07.T03 | `AbstractPhysics.AbstractStructure.Action.kernel_invariant_iff_projections` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| IV.07.T03 | `AbstractPhysics.AbstractStructure.Action.no_quotient_action` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| IV.07.T03 | `AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| IV.07.T03 | `PhaseOne.CoverageCorrespondences.laurent_module_coefficients_zero_on` | `PhaseOne.CoverageCorrespondences` |
| IV.07.T03 | `PhaseOne.CoverageCorrespondences.kernel_invariant_iff_projections_linear` | `PhaseOne.CoverageCorrespondences` |
| IV.07.T03 | `PhaseOne.CoverageCorrespondences.induced_action_on_readings_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.07.T03 | `PhaseOne.CoverageCorrespondencesFurther.induced_scale_action` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.07.T03 | `PhaseOne.CoverageCorrespondencesCompletion.aggregation_not_injective_iff_kernel` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.07.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.relative_action_inversion_abs` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.07.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.relative_action_matrix_determinant` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.07.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.relative_action_matrix_sinh` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T02 | `AbstractPhysics.AbstractStructure.Representation.fullEquivalence_iff_quotient_bijection` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| IV.08.T02 | `AbstractPhysics.AbstractStructure.Representation.bijective_factor_iff_fibers` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| IV.08.T02 | `AbstractPhysics.AbstractStructure.Representation.factor_unique` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| IV.08.T02 | `AbstractPhysics.AbstractStructure.Representation.conjugacy_of_common_classes` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| IV.08.X01 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.equal_marginals_not_joint` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.LimitsOfEquivalence` |
| IV.08.X01 | `PhaseOne.CoverageCorrespondences.finite_tests_do_not_separate` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.prefix_action_intertwines` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.reading_bound` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.reading_close` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.boundary_pair_adjacent` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.OrderedBinaryModel` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.boundary_pair_same_reading` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.reading_mem` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| IV.08.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.neighbours_iff_boundary` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.OrderedBinaryModel` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.prefix_action_relative_rank` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.prefix_action_on_reading` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.partial_reading_eq_relative_rank` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.partial_readings_tendsto` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.reading_eq_iff_equal_or_boundary` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.reading_surjective_on_unit_interval` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T03 | `PhaseOne.CoverageFoundationsCompletion.reading_on_quotient_bijective_isometry` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.C01 | `AbstractPhysics.AbstractStructure.Action.projections_of_composition_on` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| IV.08.C01 | `AbstractPhysics.AbstractStructure.Action.scaleFamily_coefficients_unique_on` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| IV.08.C01 | `AbstractPhysics.AbstractStructure.Action.projection_from_generator` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| IV.08.C01 | `AbstractPhysics.AbstractStructure.Action.sum_projections_of_unit` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| IV.08.C01 | `PhaseOne.CoverageCorrespondences.occupied_weights_determined` | `PhaseOne.CoverageCorrespondences` |
| IV.08.C01 | `PhaseOne.CoverageCorrespondencesFurther.projections_of_composition_linear` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.C01 | `PhaseOne.CoverageCorrespondencesFurther.sum_projections_of_unit_linear` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.C01 | `PhaseOne.CoverageCorrespondencesFurther.occupied_weights_determined_linear` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.C01 | `PhaseOne.CoverageCorrespondencesFurther.projection_from_generator_linear` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.X02 | `AbstractPhysics.Unification.FurtherStatements.sqrt_two_response` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.08.X02 | `AbstractPhysics.Unification.FurtherStatements.sqrt_two_not_laurent` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.08.X02 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_modulus_multiplicative_not_integral` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.X02 | `PhaseOne.CoverageCorrespondencesCompletion.holomorphic_multiplicative_integral_weight` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.08.X02 | `PhaseOne.CoverageCorrespondencesRemainder.holomorphic_multiplicative_of_positive` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.08.X02 | `PhaseOne.CoverageCorrespondencesRemainder.holomorphic_continuation_integral_weight` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.08.X02 | `PhaseOne.CoverageClosing.sqrt_two_family_continuous_multiplicative` | `PhaseOne.CoverageClosing` |
| IV.08.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.coordinate_map_additive` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| IV.08.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.coordinate_map_injective` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| IV.08.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| IV.08.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.valuation_not_continuous` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| IV.08.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_rationals_dense` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| IV.08.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.valuation_sequence_tends` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| IV.08.T04 | `PhaseOne.CoverageCorrespondencesFurther.no_exponent_extends_continuously` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T04 | `PhaseOne.CoverageFoundations.coordinate_map_value` | `PhaseOne.CoverageFoundations` |
| IV.08.T04 | `PhaseOne.CoverageFoundations.coordinate_map_onto_log_rationals` | `PhaseOne.CoverageFoundations` |
| IV.08.T05 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sample_second_difference` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.08.T05 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.chain_symbol_bound` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.chain_symbol_strict` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sampling_injective` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.08.T05 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sampling_alias` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.08.T05 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.sin_cubic_lower` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.SamplingOnAChain` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.chainFrequency_sq` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.chain_solution` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.standing_wave_chain_bound` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.cos_samples_linearIndependent` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.sampling_injOn_firstBandSpan` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.exact_sample_evolution` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondencesFurther.exact_sample_evolution_composes` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondencesFurther.wave_equation_keeps_first_band` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.finite_range_factor_not_square` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T05 | `PhaseOne.CoverageCorrespondences.alias_samples_opposite` | `PhaseOne.CoverageCorrespondences` |
| IV.08.K01 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.theorem_six` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.IntegralLattices` |
| IV.08.T01 | `PhaseOne.pointwise_scale_change` | `PhaseOne.DenseScales` |
| IV.08.T01 | `PhaseOne.mean_scale_change` | `PhaseOne.DenseScales` |
| IV.08.T01 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.theorem_six` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.IntegralLattices` |
| IV.08.T01 | `PhaseOne.extension_exists` | `PhaseOne.DenseScales` |
| IV.08.T01 | `PhaseOne.extension_keeps_bound` | `PhaseOne.DenseScales` |
| IV.08.T01 | `PhaseOne.agree_on_dense_scales` | `PhaseOne.DenseScales` |
| IV.08.T01 | `PhaseOne.dilation_lipschitz` | `PhaseOne.DenseScales` |
| IV.08.T01 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| IV.08.T01 | `PhaseOne.lipschitz_of_mean_bound` | `PhaseOne.DenseScales` |
| IV.08.T01 | `PhaseOne.CoverageCorrespondences.sample_scales_dense` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T01 | `PhaseOne.CoverageCorrespondences.continuous_extension_unique` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T01 | `PhaseOne.CoverageCorrespondences.error_propagation` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T01 | `PhaseOne.CoverageCorrespondences.error_at_mesh` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T01 | `PhaseOne.CoverageFoundationsCompletion.sample_restriction_intertwines_dilation` | `PhaseOne.CoverageFoundationsCompletion` |
| IV.08.T01 | `PhaseOne.CoverageCorrespondencesRemainder.losses_lipschitz_in_integrable_functions` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.08.T01 | `PhaseOne.CoverageCorrespondencesRemainder.invariants_pass_to_extension` | `PhaseOne.CoverageCorrespondencesRemainder` |
| IV.08.X03 | `AbstractPhysics.Unification.FurtherStatements.dense_reading_step` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.08.X03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| IV.08.X03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.coordinate_map_injective` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| IV.08.X03 | `PhaseOne.CoverageCorrespondences.dense_reading_no_bound` | `PhaseOne.CoverageCorrespondences` |
| IV.08.X03 | `PhaseOne.CoverageCorrespondencesFurther.small_step_first_coordinate` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.X03 | `PhaseOne.CoverageCorrespondencesFurther.arbitrarily_small_steps` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.X03 | `PhaseOne.CoverageCorrespondencesFurther.dense_reading_exceeds_every_bound` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.X03 | `PhaseOne.CoverageCorrespondencesCompletion.dense_reading_step_size` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.08.T06 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.joint_identification` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T06 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.joint_variance_pos` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T06 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.joint_variance_zero` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondences.weighted_variance_identity` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondences.weighted_variance_zero_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondences.geometric_reading_limit` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondences.arithmetic_reading_rate` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondences.three_weights_example` | `PhaseOne.CoverageCorrespondences` |
| IV.08.T06 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.loss_rate` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T06 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.level_moments_at_zero` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T06 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.geometric_reading_rate` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticLocalValues` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondencesFurther.step_norm_identity` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T06 | `PhaseOne.CoverageCorrespondencesCompletion.scale_action_adapted_diagonal` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.08.T07 | `AbstractPhysics.Unification.FurtherStatements.phase_change_le` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| IV.08.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.time_average_limit` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| IV.08.T07 | `PhaseOne.CoverageQuantumFurther.time_average_kernel` | `PhaseOne.CoverageQuantumFurther` |
| IV.08.T07 | `PhaseOne.CoverageQuantumFurther.time_average_return_probability` | `PhaseOne.CoverageQuantumFurther` |
| IV.08.T07 | `PhaseOne.CoverageQuantumFurther.return_probability_average_limit` | `PhaseOne.CoverageQuantumFurther` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesFurther.two_levels_return_zero` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesFurther.band_return_amplitude_close` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesFurther.band_return_amplitude_tends_to_zero` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesFurther.bounded_levels_infinite_in_window` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesCompletion.return_average_term_bound` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesCompletion.two_bands_return_zero` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.08.T07 | `PhaseOne.CoverageCorrespondencesCompletion.band_return_amplitude_close_all_levels` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.09.P01 | `PhaseOne.CoverageCorrespondences.occupation_laws_within` | `PhaseOne.CoverageCorrespondences` |
| IV.09.P01 | `PhaseOne.CoverageCorrespondences.alias_samples_opposite` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.energy_equals_mean_field_iff` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| IV.09.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.remainder_zero_iff` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.FieldModesAndMeanAmplitudes` |
| IV.09.T02 | `AbstractPhysics.Unification.FurtherStatements.number_state_mean_amplitude_zero` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondences.number_state_energy` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondences.number_state_energy_not_classical` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondencesFurther.number_state_exists` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondencesFurther.no_amplitude_map_keeps_energy` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondencesFurther.ensemble_amplitude_identity` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondencesCompletion.number_expectation_norm_sq` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondencesCompletion.random_amplitude_identity` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.09.T02 | `PhaseOne.CoverageCorrespondencesCompletion.ensemble_matches_mean_number` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.09.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixtures_marginals_equal` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.09.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixtures_two_point_differ` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| IV.09.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.no_invariant_single_mode` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| IV.09.T03 | `AbstractPhysics.Unification.ScaleAndRenormalization.no_effective_coupling` | `AbstractPhysics.Unification.ScaleAndRenormalization.EffectiveParameters` |
| IV.09.T03 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.thermal_reading_not_injective` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.09.T03 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.thermal_reading_no_evolution` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| IV.09.T03 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_reading` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| IV.09.T03 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.noncommuting_expectation_example` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.SharedBasis` |
| IV.09.T03 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_sq` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| IV.09.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.invariant_mode_on_level_set` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| IV.09.T03 | `PhaseOne.ph_eq_one_iff` | `PhaseOne.FurtherParts` |
| IV.09.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ph_ne_zero` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| IV.09.T03 | `PhaseOne.mixtures_difference_zero_iff` | `PhaseOne.FurtherParts` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondences.dispersion_level_sets_spheres` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondences.no_mode_kept_by_free_evolution` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondences.eigenvalue_weights_identity` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondences.eigenvalue_weights_zero_iff` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondences.diagonal_iff_commutes` | `PhaseOne.CoverageCorrespondences` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesFurther.mixtures_joint_occupation_differ` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesFurther.exists_common_eigenvector` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesFurther.no_finite_span_kept_by_free_evolution` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesFurther.state_square_reading` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesFurther.eigenvalue_weights_identity_hilbert` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesFurther.eigenvalue_weights_zero_iff_hilbert` | `PhaseOne.CoverageCorrespondencesFurther` |
| IV.09.T03 | `PhaseOne.CoverageFoundationsFurther.spectral_weights_read_functions` | `PhaseOne.CoverageFoundationsFurther` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesCompletion.diagonal_iff_commutes_hilbert` | `PhaseOne.CoverageCorrespondencesCompletion` |
| IV.09.T03 | `PhaseOne.CoverageCorrespondencesCompletion.eigenvalue_weights_weighted_zero_iff_hilbert` | `PhaseOne.CoverageCorrespondencesCompletion` |
