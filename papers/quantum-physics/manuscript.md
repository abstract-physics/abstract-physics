# Abstract Physics III: Quantum Physics

*Paper III of the series Abstract Physics.*

**Zhoumin Xie**

## Abstract

Abstract Physics is a physical theory that rests on two principles about actions on objects; this paper obtains from them, with named choices and inputs, quantum physics. A state on the algebra of observables determines an inner product, $\langle[x],[y]\rangle=\varphi(x^*y)$, from which amplitudes and operators are constructed. The wave equation of one scalar particle is the condition of stationarity of one functional; for a bounded, non-negative and time-independent potential the norm is conserved, and the uncertainty relation holds on the common domain of position and momentum. In finite dimension the weights of outcomes are non-negative and add to one; their reading as probabilities is an input, and the update $\rho\mapsto P\rho P$ is the only operation whose total weight is that of the outcome and which leaves unchanged every state for which the outcome is certain. For bosons with contact terms of up to $p$ particles and bounded non-negative weights, with a kinetic term of order $2s$ in $d$ dimensions and $2s>d(p-1)$, the energy form has exactly one self-adjoint operator, and the evolution that it generates is unitary. For two species with a constant contact weight and a collective coupling independent of distance, the initial slope of a connected correlation of Gaussian packets on the line, read at two distances, determines both couplings. For modes without interaction the two occupation laws, of Bose and of Fermi, follow from the equilibrium weights and the exchange symmetry. In finite dimension a trace-preserving operation lowers the entropy of no state exactly when it preserves the identity. The free equations are formulated on configurations of a geometry with a scale dimension, which gives their flat and static gravitational forms. Every theorem is verified in Lean 4, in full or in part. The theory was conceived by the author and developed with the assistance of an AI system.

## Principles of Abstract Physics

Abstract Physics is a physical theory whose primitive concept is the action: an operation $A$ that is applied to an object $G$ and gives an outcome $AG$. The word does not denote the action functional $S$. The theory rests on two principles, which are stated and explained in Paper I.

**Principle 1 (Abstract Equivalence Equation).** *Two distinct actions on one object have equivalent outcomes:*

$$AG\doteq BG,\qquad A\neq B .\tag{1}$$

Here $A$ and $B$ are actions, $G$ is an object, and $\doteq$ is the abstract equality action: the comparison of the two outcomes gives zero, where zero is itself an action and not a fixed number (Paper I, chapter 20).

**Principle 2 (Abstract Generative Equation).** *An action on an element together with an action on its self-composition equals a source:*

$$\mathcal L(X)+\mathcal R(X^2)=K .\tag{2}$$

Here $X$ is an element, $X^2$ its composition with itself, $\mathcal L$ and $\mathcal R$ are actions, and $K$ is a source, given independently of the solution. Equations (1) and (2) are called the first and the second principle.

## Introduction

This paper constructs states, evolution, measurement, composition, fields and statistics from abstract actions, and distinguishes which of their rules are theorems, which are choices and which are inputs.

The quantum equations contain instances of both principles. In the evolution, as shown for the model of two modes, $ia\,\partial_t$ and the energy $H$ are two different actions that agree on the solutions (III.07.T03, where $a$ is written $\hbar$). In a stationary wave in one space dimension the logarithmic derivative $B=u'/u$ of the amplitude $u$ satisfies, where $u\ne0$, the second principle, $B'+B^2=(V-E)/b$ (III.02.T10). The choices, such as the algebra, the functional and the tensor product, are named where they enter.

The equations are built in this order. A state on an algebra of observables gives the space of amplitudes and its operators. A stationary functional gives the wave equation. The weights of outcomes are non-negative and add to one, and two conditions single out the update; the reading of a weight as a probability is an input. Composition and exchange give several systems; an action quadratic in the field gives the equation of the scalar field, on a configuration of scale as on the flat reference, one quadratic in the field strength the gauge equation, and contact terms give the interacting bosons; the equilibrium state gives the occupation laws and, with the trace-preserving operations, the inequalities for entropy and heat; and the initial slope of a correlation, read at two distances, separates a contact from a collective coupling.

The proofs, the conditions in full, the examples and the formal declarations are in Appendix A, section by section.

## Basic equations of quantum physics

These equations are obtained in this paper from the two principles, together with the choices and inputs named in each chapter.

**States.**

$$\langle[x],[y]\rangle=\varphi(x^*y) .$$

Here $\varphi$ is a state on an algebra of observables and $[x]$ the class of an element $x$.

**Wave equation.**

$$ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi .$$

Here $\psi$ is the wave function, $a$ the action constant, also written $\hbar$, $b=a^2/2m$ with the mass $m$, and $V$ a potential.

**Measurement.**

$$p_j=\mathrm{Tr}(\rho E_j),\qquad\rho\mapsto P\rho P .$$

Here $\rho$ is a state, $E_j$ an effect and $p_j$ the weight of the outcome $j$; $P\rho P$, for a projection $P$, is the state after the outcome multiplied by the weight $\mathrm{Tr}(P\rho)$ of the outcome.

**Fields.**

$$(\Box+\mu^2)\,\phi=0,\qquad D_\mu F^{\mu\nu}=0 .$$

Here $\phi$ is a scalar field and $\mu$ its frequency at rest, $\Box=\partial_t^2-\nabla^2$ in units in which the characteristic constant is one, and $D_\mu F^{\mu\nu}=\partial_\mu F^{\mu\nu}+[A_\mu,F^{\mu\nu}]$ with $F$ the field strength of the connection $A_\mu$.

**Equilibrium.**

$$\rho_\beta=\frac{e^{-\beta H}}{Z} .$$

Here $H$ is the energy, $\beta$ the inverse temperature and $Z=\mathrm{Tr}\,e^{-\beta H}$.


## 0. Energy and momentum as readings of frequency and wave number

*Paper III, chapter 0.*

### 0.1 The action constant

$$E=a\,\omega,\qquad \mathbf p=a\,\mathbf k .$$

Frequency $\omega$ and wave number $\mathbf k$ are the dual pair defined by a phase (II.02.T05; I.12.T02); the action constant $a$, also written $\hbar$, converts them into the readings energy and momentum; at rest the energy is the rest energy of I.08.D03. In the hyperbolic branch of the kinematics, with the frequency at rest $\omega_0$ and the characteristic constant $c_*$, the pair obeys

$$\omega^2=\omega_0^2+c_*^2\,|\mathbf k|^2 ,\qquad\text{(II.02.T05)}$$

the relation of the free scalar field (III.06.C01). The wave equation of chapter 2 belongs to another branch: a mode in a constant potential $V$ obeys $a\omega=b|\mathbf k|^2+V$ (III.02.T02), and the mass is the reading $m=a^2/2b$ (III.02.C01), so that $E=|\mathbf p|^2/2m$ for $V=0$.

Appendix A.0 holds what else is taken from Papers I and II, the realizations selected, and the classical calibrations of mechanics, fields and statistics.


## 1. States, operators and quantum numbers

*Paper III, chapter 1.*

### 1.1 The inner product of a state

$$\langle[x],[y]\rangle=\varphi(x^*y),\qquad \varphi(a)=\langle\Omega,[a]\rangle,\quad \Omega=[1],\qquad \langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle . \qquad\text{(III.01.T01)}$$

Here $x$, $y$, $a$ are elements of a complex algebra with an involution $x\mapsto x^*$; $\varphi$ is a state, a linear functional with $\varphi(x^*x)\ge0$ and $\varphi(1)=1$; and $x\mapsto[x]$ is a linear map with dense image into a complex Hilbert space $\mathcal H_\varphi$. The algebra with its state is the selected realization; no norm on the algebra is assumed, and the statement restates I.14.T01.

The space is built from the state. The form $(x,y)\mapsto\varphi(x^*y)$ is Hermitian and positive semidefinite; by the Cauchy–Schwarz inequality its null vectors, those with $\varphi(x^*x)=0$, form a subspace; on the quotient the form is an inner product, and $\mathcal H_\varphi$ is the completion. The third relation is

$$\varphi(x^*ay)=\varphi\big((a^*x)^*y\big).$$

The inner product is therefore not postulated: it is determined by the state. An amplitude is an inner product $\langle u,v\rangle$ of two vectors of this space, and an operator is the action $[y]\mapsto[ay]$ of an element on the classes, which are dense in the space. It is well defined: for a null $y$, $\lVert[ay]\rVert^2=\langle[a^*ay],[y]\rangle=0$ by the Cauchy–Schwarz inequality.

### 1.2 Quantum numbers of commuting operators

A label distinguishes reproducibly readable sectors of a family of actions that commute, and such labels serve as quantum numbers (III.01.D01). In finite dimension, for commuting self-adjoint $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ where the values in each family are distinct and the projections in each family are mutually orthogonal and add to the identity, the products $P_iQ_j$ are projections that add to the identity, and for a state $\varphi(Q)=\mathrm{Tr}(\rho Q)$, with $\rho$ a positive semidefinite matrix of trace one, and every polynomial $p$ (III.01.T02)

$$w_{ij}=\mathrm{Tr}(\rho P_iQ_j),\qquad \langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij} .$$

The means of polynomials in $A$ and $B$ depend on the state only through these weights; an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ leaves every weight unchanged. If $A$ and $B$ do not commute, their common eigenvectors do not span the space (III.01.X01). The position operator on the line has no square-integrable eigenfunction; a reading refers to a measurable set $M$ of values, with the weight $\int_M|\psi|^2$ (III.01.T03).

### 1.3 Abstract spin

Three self-adjoint operators on a non-zero complex space of finite dimension, with $[J_1,J_2]=iJ_3$ and cyclically, acting irreducibly, satisfy, for some integer $n\ge0$ and with $s=n/2$ (III.01.C03)

$$J_3:\ s,\ s-1,\ \dots,\ -s\ \ \text{each once},\qquad J_1^2+J_2^2+J_3^2=s(s+1) .$$

The label $s$ is a label of the representation, on an internal space: the relations do not refer to space, and no axis, sense or direction in space is implied.

Appendix A.1 gives the conditions and proofs, continuous and mixed spectra (III.01.T04), the bound on the number of levels below a threshold (III.01.C01), the weights of a scale action (III.01.C04) and the additive label of a composite (III.01.T07).


## 2. Wave mechanics

*Paper III, chapter 2.*

### 2.1 The wave equation from one functional

$$ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi . \qquad\text{(III.02.C01)}$$

Here $\psi$, the wave function, is a complex function of position and time, $a>0$ is the action constant, in established notation $\hbar$, $b>0$ is a second real constant with $m=a^2/2b$, and $V$ is a real function. The equation holds exactly when the wave functional

$$S_\psi=\int\Big[\frac{ia}{2}\big(\psi^*\partial_t\psi-\psi\,\partial_t\psi^*\big)-b\,|\nabla\psi|^2-V|\psi|^2\Big]d^dx\,dt$$

is stationary under variations with vanishing boundary terms, for $\psi$ once continuously differentiable in time and twice in space and $V$ continuous. The functional is a constitutive choice; no relation between frequency and wave number is assumed in it, and no velocity is used. With $\psi^*$ and $\psi$ varied independently, the change of the integrand under $\psi^*\to\psi^*+e$ is

$$e\,\big(ia\,\partial_t\psi+b\,\nabla^2\psi-V\psi\big)-\partial_t\Big(\frac{ia}{2}\,e\,\psi\Big)-b\,\nabla\cdot(e\,\nabla\psi),$$

the product of $e$ with the difference of the two sides of the equation, a time derivative and a divergence. With $a=\hbar$ and $b=\hbar^2/2m$ this is the Schrödinger equation of one scalar particle. Its two sides are two different actions on histories, $ia\,\partial_t$ and $-b\,\nabla^2+V$, that agree exactly on the solutions: the first of the two principles, $AG\doteq BG$.

For a bounded, measurable, non-negative $V$ that does not depend on time the evolution is $U(t)=e^{-itH/a}$ with the self-adjoint $H=-b\,\nabla^2+V$, and $\lVert U(t)\psi\rVert=\lVert\psi\rVert$ for every square-integrable $\psi$ (III.02.C02, III.02.T01). For solutions with the derivatives named above the density is also conserved locally, $\partial_t|\psi|^2+\nabla\cdot\mathbf j=0$ with $\mathbf j=\frac{2b}a\,\mathrm{Im}(\psi^*\nabla\psi)$ (III.02.T04).

### 2.2 The uncertainty relation of position and momentum

With $\hat p_j=-ia\,\partial_j$, for which $[\hat x_i,\hat p_j]=ia\,\delta_{ij}$ on differentiable functions (III.02.T05), every square-integrable $\psi$ with $x_j\psi$ and $k_j\widehat\psi$ square-integrable satisfies, for all real $\alpha$, $\beta$ and with no smoothness or decay assumed beyond this (III.02.T07),

$$\lVert(x_j-\alpha)\psi\rVert\,\lVert(\hat p_j-\beta)\psi\rVert\ \ge\ \frac a2\,\lVert\psi\rVert^2 .$$

It follows from the identity $\langle x_j\psi,\hat p_j\psi\rangle-\langle\hat p_j\psi,x_j\psi\rangle=ia\,\lVert\psi\rVert^2$, which holds on this domain, and the Cauchy–Schwarz inequality. The relation $[Q,P]=ia$ cannot hold for matrices of finite size nor for bounded operators on any space, so in every realization of a canonical pair at least one of the two operators is unbounded, and here both are; the identity and the bound hold also for states on which the products $\hat x_j\hat p_j$ and $\hat p_j\hat x_j$ are not defined.

### 2.3 The second principle in the stationary amplitude

In one space dimension, with $V$ independent of time, a stationary wave $\psi=e^{-iEt/a}u(x)$ turns the wave equation into $-b\,u''+Vu=Eu$. Where $u\ne0$ the logarithmic derivative $B=u'/u$ satisfies (III.02.T10)

$$B'+B^2=\frac{u''}u=\frac{V-E}{b} .$$

This is the second principle with the source $K=(V-E)/b$, obtained from $u'=Bu$ by one differentiation (I.02.T02). For a given $E$ the source is independent of $u$; for a bound state $E$ is itself restricted, by requiring $u$ to be square-integrable, to the levels of the energy, and in that sense the source is not given before the object.

Appendix A.2 gives the conditions and proofs, the equations of the means (III.02.T05), the bound for the spreads of place and of the rate of place (III.02.T11), the known extension to the Coulomb potential, and the equations of amplitude and phase (III.02.T08).


## 3. Outcome weights and projection measurements

*Paper III, chapter 3.*

### 3.1 The weight of an outcome

$$p_j=\mathrm{Tr}(\rho E_j)\ \ge 0,\qquad \sum_jp_j=1 . \qquad\text{(III.03.T01)}$$

In finite dimension a preparation yields a state $\rho$, a positive semidefinite matrix of trace one; a readout with outcomes $j$ is a family of effects $E_j$, positive semidefinite matrices with $\sum_jE_j=1$, sharp when the effects are self-adjoint projections; and $p_j$ is the weight of the outcome $j$ (III.03.D01). The trace realization is selected, and the statement restates I.15.T01. With $E=B^\dagger B$,

$$\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)\ge0,\qquad \sum_j\mathrm{Tr}(\rho E_j)=\mathrm{Tr}\,\rho=1 ,$$

and for a vector state and a projection the weight is a squared norm, $\mathrm{Tr}(\psi\psi^\dagger P)=\lVert P\psi\rVert^2$. Positivity uses the positivity of the state and of the effect, normalization uses completeness and the trace of the state, and neither uses any interpretation of the weights.

### 3.2 The state after an outcome

Let the change of a state at an outcome with projection $P$ be an operation $\rho\mapsto\sum_aK_a\rho K_a^\dagger$; that it has this form is a premise, not a derived statement. If the trace of the result, the total weight of the operation, is $\mathrm{Tr}(P\rho)$ for every state $\rho$, and the operation leaves unchanged every state for which the outcome is certain, $P\rho P=\rho$, then it is (III.03.C01)

$$\rho\ \mapsto\ P\rho P .$$

Where the weight is not zero, the state after the outcome is $P\rho P/\mathrm{Tr}(P\rho)$ (III.03.T03). The first condition is $\sum_aK_a^\dagger K_a=P$, so that $K_a=K_aP$; by the second, for a unit vector $\psi$ in the range of $P$ the positive matrices $K_a\psi\psi^\dagger K_a^\dagger$ add to $\psi\psi^\dagger$, so that every vector of the range is an eigenvector of each $K_a$, and by linearity $K_a=c_aP$ with $\sum_a|c_a|^2=1$. For $P=0$ every $K_a$ vanishes. For a projection of rank at least two, the conditions that a repetition of the outcome changes nothing and that the other outcomes are excluded do not by themselves determine the update.

### 3.3 Weight and frequency

That the weight $p_j$ is the probability of the outcome $j$, its relative frequency in repeated trials on the same preparation, is an input (III.03.I01). What is proved without it is the concentration of the weight: for $N$ copies of one normalized vector $\psi$, with the vector $\psi^{\otimes N}$ in the tensor product of their spaces (chapter 4), an outcome with projection $P$, $p=\lVert P\psi\rVert^2$, and $F_N$ the mean of the $N$ projections, each acting on one copy (III.03.T02),

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N} .$$

The $N$ projections commute and are uncorrelated in the product vector, each with variance $p(1-p)$. What must still be assumed is a rule for small weights: the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than a fixed tolerance is not found in the limit of large $N$; the copies are prepared, and the frequencies are not obtained from the dynamics of one system.

Appendix A.3 gives the conditions and proofs, the update from a coupling to a second object (III.03.C02), unsharp readouts, and the time average of the return amplitude (III.03.T04).


## 4. Composite systems and entanglement

*Paper III, chapter 4.*

### 4.1 The state of a part

$$\mathrm{Tr}\big((A\otimes1)\,\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big) . \qquad\text{(III.04.T01)}$$

In finite dimension the space of a composite of two distinguishable systems is the tensor product of their spaces, and an observable $A$ of the first part acts as $A\otimes1$; this is the selected realization, and it encodes that observables of different parts commute. A state $\rho$ of the composite is a positive semidefinite matrix of trace one on the product space, and $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$ is the reduced state of the first part (III.04.D01). The relation, which restates I.15.T05, follows by writing out the sums, and

$$\mathrm{tr}_2\rho=\sum_kV_k\,\rho\,V_k^\dagger ,$$

with $V_k$ the map that pairs the second factor with the basis vector $e_k$, shows that the reduced matrix of a state is a state. It is the only matrix on the first part that satisfies the first relation for every $A$: the reduced state is determined by the expectations of the observables of the part, and its definition uses no outcome and no probability.

### 4.2 Product vectors and entangled vectors

A state is separable when it is a mixture of products of states, and entangled when it is not. A vector of two parts with coefficients $\psi_{ij}$ is a product $a_ib_j$ exactly when its matrix of coefficients has rank at most one, that is, when for all $i$, $j$, $k$, $l$ (III.04.T03)

$$\psi_{ij}\,\psi_{kl}=\psi_{il}\,\psi_{kj} ,$$

for any finite dimensions of the two parts; a pure state is separable exactly when its vector is a product.

### 4.3 Correlations of two parts

Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Expansion gives (III.04.T05)

$$C^2=4-[A_1,A_2]\,[B_1,B_2] ,$$

so that, with $\varphi(C)=\mathrm{Tr}(\rho C)$, $|\varphi(C)|\le2$ in every state when the $A_i$ commute, and $|\varphi(C)|\le2\sqrt2$ in every state without that condition, since each commutator has norm at most two. The larger bound is reached in the state of $\psi=(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$, whose parts are both mixed, with $A_1=\sigma_z$, $A_2=\sigma_x$ on the first part and $B_{1,2}=(\sigma_z\pm\sigma_x)/\sqrt2$ on the second.

When the $A_i$ act on the first part and the $B_j$ on the second, their means $a_i$, $b_j$ in a product state have modulus at most one, and $|a_1(b_1+b_2)+a_2(b_1-b_2)|\le|b_1+b_2|+|b_1-b_2|\le2$; mixtures keep the bound. A value above two is therefore a witness of entanglement, and of the failure of any description that assigns values jointly to the four readings.

Appendix A.4 gives the conditions and proofs, the partial transpose of a separable state (III.04.T04), the reduced dynamics of a part (III.04.T06) and the weights of total labels (III.04.C01).


## 5. Exchange symmetry and exclusion

*Paper III, chapter 5.*

### 5.1 The sign of exchange

$$\tau v=\varepsilon\,v,\qquad \varepsilon=\pm1\ \ \text{the same for every exchange }\tau . \qquad\text{(III.05.T01)}$$

Here $v$ is a non-zero vector in any representation of the permutations of $n$ objects, and $\tau$ is an exchange of two of them. The condition is that exchanging two systems of one kind multiplies the state by a number, so that exchange leaves the ray invariant; it is a premise proposed here, and representations in which exchange does not leave the ray invariant are excluded by it. Two steps give the sign. With $\tau v=c_\tau v$ for every exchange,

$$v=\tau^2v=c_\tau^2\,v\ \Rightarrow\ c_\tau=\pm1;\qquad \tau'=\pi\tau\pi^{-1}\ \Rightarrow\ \tau'v=\pi\tau\pi^{-1}v=c_\tau\,v ,$$

since a permutation $\pi$ is a product of exchanges and $\pi v=\pm v$. Any two exchanges are conjugate, so all have one sign. For a kind of system whose states form a linear space, both signs cannot occur. Systems with symmetric states are called bosons and those with antisymmetric states fermions; such systems are also called particles, and the units of occupation of a mode quanta. Which sector a kind of system occupies is an input.

### 5.2 The exclusion rule

A function of $n$ labels that changes sign under the exchange of two of its arguments vanishes whenever those two labels are equal (III.05.T02):

$$f(\dots,i,\dots,i,\dots)=-f(\dots,i,\dots,i,\dots)=0 .$$

In the antisymmetric sector no mode is occupied twice; in the symmetric sector there is no such restriction. The exclusion principle is thus a theorem once the sector is chosen. The numbers of systems in the modes label a basis of each sector (III.05.T03).

### 5.3 Adding and removing a particle

In the sector of sign $\varepsilon$ let $a_i$ fix the first label of a function $f$ of $n$ labels, $(a_if)(x')=\sqrt n\,f(i,x')$. The adjoint $a_j^\dagger$ of $a_j$ then inserts a label into a function $g$ of $n-1$ labels, $(a_j^\dagger g)(x)=\frac1{\sqrt n}\sum_m\varepsilon^m\,\delta(j,x_m)\,g(x\text{ without }x_m)$, with positions counted from zero, and (III.05.T06)

$$a_ia_j=\varepsilon\,a_ja_i,\qquad a_i^\dagger a_j^\dagger=\varepsilon\,a_j^\dagger a_i^\dagger,\qquad a_ia_j^\dagger-\varepsilon\,a_j^\dagger a_i=\delta_{ij} .$$

The commutators of the bosonic operators and the anticommutators of the fermionic operators follow in the same way from the exchange symmetry and the given maps; the symmetry alone does not fix the normalization of the maps. In III.05.T06 the maps are written without the factors $\sqrt n$ and $1/\sqrt n$, which cancel in the three relations.

Appendix A.5 gives the conditions and proofs, the operators of fermionic and bosonic modes (III.05.T04, III.05.T05), and the sums over occupations with their means and variances (III.05.T07).


## 6. Scalar and gauge fields

*Paper III, chapter 6.*

### 6.1 The free scalar field

$$S[\phi]=\tfrac12\int\big(\partial_\nu\phi\,\partial^\nu\phi-\mu^2\phi^2\big)\,d^4x,\qquad(\Box+\mu^2)\phi=0 . \qquad\text{(III.06.C01)}$$

$\Box=\partial_t^2-\nabla^2$ in units in which the characteristic constant is one, and $\mu$ is a frequency at rest. The action is the radial integral (I.04.T06, I.05.T06) of the selected linear response $\alpha_\phi(v)=\int v\,\big(-(\Box+\mu^2)\phi\big)\,d^4x$, which is symmetric on fields of compact support; the equation is the condition of stationarity under variations vanishing on the boundary. The radial integral of a linear symmetric response is half its value on the pair $(\phi,\phi)$,

$$S=\tfrac12\alpha_\phi(\phi)=-\tfrac12\int\phi\,(\Box+\mu^2)\phi\,d^4x ,$$

and one integration by parts gives the displayed action. A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ solves the equation exactly when $\omega^2=\mu^2+|\mathbf k|^2$, the relation of the hyperbolic kinematics (II.02.T05) with $\omega_0=\mu$ and unit constant.

### 6.2 The gauge field

$$S=\frac1{4g^2}\int\langle F_{\mu\nu},F^{\mu\nu}\rangle\,d^4x,\qquad D_\mu F^{\mu\nu}=0 . \qquad\text{(III.06.C03)}$$

The connection $A_\mu$ has values in an algebra with commuting derivations $\partial_\mu$; $D_\mu=\partial_\mu+A_\mu$ on fields and $D_\mu F=\partial_\mu F+[A_\mu,F]$ on field strengths and on the variation $\delta A_\nu$; and $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu+[A_\mu,A_\nu]$ is the commutator $[D_\mu,D_\nu]$ for every connection, with $F'_{\mu\nu}=UF_{\mu\nu}U^{-1}$ under a gauge transformation $D'_\mu=UD_\mu U^{-1}$ (III.06.T03). The action is the radial integral, in the space of field strengths, of the selected response $F/g^2$, linear in $F$: it is $\langle F,F\rangle/2g^2$ for each pair $\mu<\nu$, which gives the factor $1/4g^2$ in the sum over all $\mu$, $\nu$. The coupling $g\ne0$ is constant, and the pairing $\langle\cdot,\cdot\rangle$ is symmetric, non-degenerate, unchanged by conjugation and compatible with the derivations. For smooth connections and variations of compact support, $\delta F_{\mu\nu}=D_\mu\delta A_\nu-D_\nu\delta A_\mu$ and one integration by parts give

$$\delta S=\frac1{g^2}\int\langle D_\mu\delta A_\nu,F^{\mu\nu}\rangle=-\frac1{g^2}\int\langle\delta A_\nu,D_\mu F^{\mu\nu}\rangle ,$$

and the non-degeneracy of the pairing gives the equation. For commuting $A_\mu$ the field strength is that of chapter 6 of Paper II.

### 6.3 Free fields on a configuration of scale

On a stationary configuration $s=f(x)$ of the geometry with a scale dimension (the spacetime–scale model), with clock rate $N_f$ and spatial metric $q_f$ (I.11.T02), and with one constant $c_*>0$ for all directions (II.02.C04), the quadratic form is $G_f=c_*^2N_f^2\,dt^2-q_f$, with $w_f=\sqrt{|\det G_f|}$. The action of section 6.1 with this form, $S_f[\phi]=\tfrac12\int w_f\big(G_f^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi-\mu^2\phi^2\big)$, is stationary for variations of compact support exactly when (III.06.C04)

$$w_f^{-1}\partial_\alpha\big(w_fG_f^{\alpha\beta}\partial_\beta\phi\big)+\mu^2\phi=0 ,$$

for $\phi$ of class $C^2$ and coefficients of class $C^1$; here $\mu$ is the frequency at rest divided by $c_*$. On the flat reference $s=0$, in Cartesian coordinates and with $c_*=1$, this is the equation of section 6.1. On the static family $s=f_m$ of II.03.T06, with $A=1-2m/r$, a length $m>0$, $r>2m$ and $\Delta_{S^2}$ the Laplace operator of the unit sphere, it is

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0 .$$

The symbol of the equation of first order has the same quadratic form as its square. With supplied elements $\gamma^a$, $\gamma^a\gamma^b+\gamma^b\gamma^a=2\eta^{ab}$, and $\gamma_f^\alpha=e_a{}^\alpha\gamma^a$ in an orthonormal frame $e_a$ of $G_f$, $G_f^{\alpha\beta}=e_a{}^\alpha e_b{}^\beta\eta^{ab}$ with $\eta=\mathrm{diag}(1,-1,-1,-1)$, the symbol $\gamma_f^\alpha p_\alpha$ satisfies $(\gamma_f^\alpha p_\alpha)^2=Q_f(p)\,I$ with $Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta$ for every covector $p$ (III.06.C05). On the flat reference, with $\Gamma=\gamma^\nu\partial_\nu$ on smooth fields, $(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2)$, so that every solution of $(i\Gamma-\mu)\psi=0$ satisfies the scalar equation in each component (III.06.C02).

Appendix A.6 gives the conditions and proofs, the first-order equation on the static family, the commutator of a field operator (III.06.T01) and the phase of a scale mode (III.06.T04).


## 7. Bosons with contact interactions

*Paper III, chapter 7.*

### 7.1 The energy of bosons in contact

$$2s>d(p-1)\ \Longrightarrow\ q=\bigoplus_nq_n\ \text{is the form of exactly one self-adjoint }H\ge0 . \qquad\text{(III.07.C02)}$$

The evolution is $U(t)=e^{-itH/\hbar}$. Here $d\ge1$ is the dimension of space, $p$ the greatest number of particles joined by one contact term, and $2s$ the order of the one-particle energy $h_0=\epsilon+\kappa(-\Delta)^s$, with $\epsilon\ge0$, $\kappa>0$ and $s$ a positive integer. In the sector of $n$ bosons the form of the energy is

$$q_n=q_{0,n}+\sum_{r=2}^{\min(p,n)}q_{r,n},$$

the free form $q_{0,n}$, the sum of the forms of $h_0$ for the $n$ particles, and the contact forms $q_{r,n}[\psi]=\binom nr\int\langle T_{r,n}\psi,\,W_r\,T_{r,n}\psi\rangle$ of groups of $r$ particles at one point, where $T_{r,n}\psi$ is $\psi$ with its first $r$ points set equal and $W_r\ge0$ is a bounded weight. These data are selected. Under the inequality the sum over sectors is densely defined, closed and non-negative; a closed non-negative form has exactly one self-adjoint operator (Reed and Simon (1975, 1980)), and by the theorem of Stone (1932) $U(t)$ is a strongly continuous unitary group, which solves $i\hbar\,\dot\psi=H\psi$ for initial vectors in the domain of $H$. Since the form is a sum over sectors, $H$ maps each sector into itself.

In the model of two modes, $H=\epsilon_1N_1+\epsilon_2N_2+g\,N_1N_2$ (III.07.T02), the first of the two principles of the theory, $AG\doteq BG$, is realized explicitly: $i\hbar\,\partial_t$ and $H$ are two different actions on histories that agree on the solutions (III.07.T03).

### 7.2 The order of the kinetic term

Under the inequality the free form bounds the contact forms: for $2\le r\le\min(p,n)$ and $2s>d(r-1)$ (III.07.C01)

$$\lVert T_{r,n}\psi\rVert^2\le C_{n,r}\big(\lVert\psi\rVert^2+q_{0,n}[\psi]\big).$$

The set where $r$ points of $\mathbb R^d$ coincide has codimension $c=d(r-1)$; the restriction to it integrates the Fourier transform over the $c$ transverse frequencies $\xi$, and by the weighted Cauchy–Schwarz inequality the bound holds because

$$\int_{\mathbb R^c}(1+|\xi|^2)^{-s}\,d\xi<\infty\quad\text{exactly when}\quad 2s>c .$$

For $d=1$, $p=2$, $s=1$ the criterion is satisfied; for $d=3$, $p=2$ it requires $s\ge2$, a kinetic term of fourth order in the derivatives (III.07.X01).

### 7.3 Local and collective terms together

With a bounded non-negative self-adjoint collective term $B_n$ added in each sector, the norm of the form is replaced by an equivalent one, and the conclusions of section 7.1 hold for the sum (III.07.C03):

$$\widetilde q_n[\psi]=q_n[\psi]+\langle\psi,B_n\psi\rangle,\qquad\widetilde H_n=H_n+B_n ,$$

with the same domain as $H$ in each sector. The norms $\lVert B_n\rVert$ may grow with $n$, and the form domain on the whole space may then be smaller than that of $q$. No commutation relation between $H_n$ and $B_n$ is used.

Appendix A.7 gives the spaces and forms, the proofs, the evolution of the two modes (III.07.T01), and the condition for a product of two evolutions (III.07.T04).


## 8. Gibbs states and occupation numbers

*Paper III, chapter 8.*

### 8.1 The state of least free energy

$$\rho_\beta=\frac{e^{-\beta H}}{Z},\qquad\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ \ge\ -T\ln Z . \qquad\text{(III.08.T01)}$$

Here $Z=\mathrm{Tr}\,e^{-\beta H}$, $\rho$ is any state, $H$ is a self-adjoint energy in finite dimension and $T=1/\beta>0$; equality holds exactly for $\rho=\rho_\beta$. That equilibrium is described by $\rho_\beta$ is an input; the inequality says that $\rho_\beta$ is the state of least free energy, and hence of largest entropy among the states with its mean energy. With the convention $0\ln0=0$, and with $p_a$, $|a\rangle$ the eigenvalues and eigenvectors of $\rho$, $E_b$, $|b\rangle$ those of $H$, $w_{ab}=|\langle a|b\rangle|^2$ and $q_b=e^{-\beta E_b}/Z$, the mean energy is $\mathrm{Tr}(\rho H)=\sum_{ab}p_aw_{ab}E_b$, and the inequality of Klein,

$$\sum_ap_a\ln p_a-\sum_{ab}p_aw_{ab}\ln q_b\ \ge\ 0 ,$$

gives the claim with $\ln q_b=-\beta E_b-\ln Z$. The state need not commute with $H$: the $w_{ab}$ are the squared overlaps of the two eigenbases, and in the classical statement (II.08.C01) $w$ is the identity.

### 8.2 The occupation laws of Bose and of Fermi

A mode of energy $\epsilon$ that does not interact with other modes, in which $n$ quanta have the energy $n\epsilon$, exchanges energy and quanta with a reservoir at $\beta>0$ and chemical potential $\mu$; the weights are then $e^{-\beta(H-\mu N)}$, an input of the same standing as the equilibrium state. With $x=\beta(\epsilon-\mu)$ (III.08.C01)

$$\langle N\rangle=\frac1{e^x\mp1},\qquad\mathrm{Var}\,N=\langle N\rangle\big(1\pm\langle N\rangle\big),$$

the upper signs for bosons, with $\mu<\epsilon$, and the lower for fermions, for every $\mu$. Both follow from geometric sums over the occupations; the two laws differ only in the range of the occupation, $0,1,2,\dots$ for bosons and $0,1$ for fermions (III.05.T02).

### 8.3 Free energy with an interaction

For $H=H_0+V$ in finite dimension, with $V\ge0$, $\beta>0$ and the mean of $V$ taken in the equilibrium state of $H_0$, the free energy $F=-T\ln Z$ lies between two bounds, with $F_0$ the free energy of $H_0$ (III.08.T06):

$$F_0\ \le\ F\ \le\ F_0+\langle V\rangle_0 .$$

Both follow from section 8.1. Since $V\ge0$, adding it lowers $\mathrm{Tr}(\rho H_0)+T\,\mathrm{Tr}(\rho\ln\rho)$ for no state $\rho$, which gives the lower bound; the equilibrium state of $H_0$, inserted in the inequality for $H$, gives the upper one. The occupation laws of section 8.2 do not carry over: in the model of two modes with a coupling $g>0$ (III.07.T02) and $\epsilon_1\ne\epsilon_2$, the quantity $\ln(1+1/n_1)-\ln(1+1/n_2)$ of the mean occupations $n_1$, $n_2$, which is $\beta(\epsilon_1-\epsilon_2)$ for free bosonic modes, differs from that value for every $\mu$ below the levels and depends on $\mu$ (III.08.X01).

Appendix A.8 gives the conditions and proofs, the relation that characterizes equilibrium (III.08.T02), free particles on the whole of space (III.08.P01) and interacting bosons on a periodic box (III.08.C03).


## 9. Entropy under quantum operations

*Paper III, chapter 9.*

### 9.1 Operations that lower the entropy of no state

$$S(\Phi(\rho))\ \ge\ S(\rho)\ \text{ for every state }\rho\qquad\Longleftrightarrow\qquad\sum_iK_iK_i^\dagger=1 . \qquad\text{(III.09.T02)}$$

$\Phi(\rho)=\sum_iK_i\rho K_i^\dagger$ is an operation of one state space of finite dimension into itself, with $\sum_iK_i^\dagger K_i=1$, and $S(\rho)=-\mathrm{Tr}(\rho\ln\rho)$; the condition on the right says that the operation is unital, that is, preserves the identity, so that the uniform state (the maximally mixed state, a multiple of the identity) is unchanged. With $\lambda$ the eigenvalues of $\rho=V\,\mathrm{diag}(\lambda)\,V^\dagger$ and $\mu$ those of $\Phi(\rho)=W\,\mathrm{diag}(\mu)\,W^\dagger$, $\mu=D\lambda$ with $D_{jk}=\sum_i|(W^\dagger K_iV)_{jk}|^2$, a matrix with non-negative entries and, by the two conditions, unit row and column sums. Since $\eta(x)=-x\ln x$ is concave,

$$S(D\lambda)=\sum_j\eta\Big(\sum_kD_{jk}\lambda_k\Big)\ \ge\ \sum_{jk}D_{jk}\,\eta(\lambda_k)=S(\lambda).$$

Conversely, an operation that does not preserve the identity sends the uniform state to another state, whose entropy is below the largest value. No commutation of $\rho$ with the energy is assumed. The decay of the upper of two levels is not such an operation, and it lowers the entropy of the uniform state.

### 9.2 Closed evolution

For a unitary $U$ the state $U\rho U^\dagger$ has the same characteristic polynomial as $\rho$, so that every function of the spectrum is unchanged (III.09.T01):

$$S(U\rho U^\dagger)=S(\rho).$$

Closed evolution produces no entropy, whatever the energy is and however it depends on time; the change of the mean energy in it is work only.

### 9.3 One contact with a reservoir

Let a system in any state $\rho$ and a reservoir in its equilibrium state $\gamma=e^{-\beta H_R}/Z_R$ be initially uncorrelated and undergo any joint closed evolution. With $\Delta S_S$ the change of the entropy of the system and $\Delta E_R$ the change of the mean energy of the reservoir (III.09.C01),

$$\Delta S_S+\beta\,\Delta E_R\ \ge\ 0 .$$

The joint entropy is unchanged by section 9.2 and equals $S(\rho)+S(\gamma)$ at the beginning; at the end it is at most the sum of the entropies of the two parts; and the inequality of Klein for the reservoir gives $\Delta S_R\le\beta\,\Delta E_R$. With the heat $Q=-\Delta E_R$ and the work $W=\Delta U_S-Q$, where $U_S$ is the mean energy of the system, this reads $\Delta S_S\ge\beta Q$ and, for $T=1/\beta>0$, $W\ge\Delta(U_S-TS_S)$. It is a statement about the total change from an uncorrelated initial state; for repeated contacts, each with a fresh reservoir, the inequalities add.

Appendix A.9 gives the conditions and proofs, heat and work (III.09.D01), an example in which $\Delta S_S+\beta\,\Delta E_R$ later falls (III.09.X02), and jumps in detailed balance (III.09.C02).


## 10. Contact and collective couplings read from correlations

*Paper III, chapter 10.*

### 10.1 The initial slope of the connected signal

$$i\hbar\,D_c'(0)=\gamma+\int w\,|u|^2|v|^2\,dx . \qquad\text{(III.10.T03)}$$

Two species of bosons are prepared in $\Phi=a_1^\dagger(u)\,a_2^\dagger(v)\,\Omega$, with $u$ and $v$ unit vectors in the form domain of $h_0$ and $\Omega$ the vector without particles. The connected part of the correlation of the pair, called here the connected signal, is

$$D_c(t)=\langle\Phi,U(t)\Phi\rangle-\langle u,e^{-ith_0/\hbar}u\rangle\,\langle v,e^{-ith_0/\hbar}v\rangle ,$$

$w\ge0$ is the bounded weight of the contact term between the species, and $\gamma\ge0$ the strength of the only collective term, $\gamma N_1N_2$; the evolution $U$ is that of chapter 7 with $2s>d$. The slope, taken as $i\hbar\,D_c'(0)$, is a difference of values of forms of the energy: $\langle\Phi,U(t)\Phi\rangle=\int e^{-ite/\hbar}\,d\mu_\Phi(e)$, where $\mu_\Phi$ is the spectral measure of $\Phi$, with $\int e\,d\mu_\Phi=\widetilde q[\Phi]<\infty$, so that $i\hbar$ times the derivative at zero is $\widetilde q[\Phi]$; the same holds for the two factors without contact, and the difference of the forms is the right side. The statement is of first order in $t$ at $t=0$.

### 10.2 Two distances separate the couplings

For $d=1$, Gaussian packets $u(x)=(\pi\sigma^2)^{-1/4}e^{-x^2/2\sigma^2}$ and $v=u(\cdot-\ell)$, and a constant weight $w_0$, the slope $S(\ell)=i\hbar\,D_c'(0)$ is $\gamma+L\,e^{-\ell^2/2\sigma^2}$ with $L=w_0/(\sqrt{2\pi}\,\sigma)$. A positive reading at one distance is given by different pairs $(\gamma,L)$, while the reading zero is given only by $\gamma=L=0$; two distances with $r_j=e^{-\ell_j^2/2\sigma^2}$, $r_1\ne r_2$, determine both (III.10.T04):

$$L=\frac{S(\ell_1)-S(\ell_2)}{r_1-r_2},\qquad\gamma=\frac{r_1S(\ell_2)-r_2S(\ell_1)}{r_1-r_2} ,$$

and a third distance tests the model. With $L=\gamma>0$ the ratio $S(2\sigma)/S(0)$ is $(1+e^{-2})/2\approx0.568$; a contact term alone gives $e^{-2}\approx0.135$, a collective term alone $1$. These values are predictions of the model, which assumes a collective term exactly independent of the distance, a constant contact weight and packets of known shape.

### 10.3 Direct and spectral evaluation of correlations

A correlation of finite order, with smeared insertions $a(f_j)$, $a^\dagger(f_j)$ in a fixed order and a preparation with finitely many particles, is evaluated in two ways: with the evolution $U(t)$ itself, or with $U_\Lambda(t)=\sum_je^{-ite_j/\hbar}P_H(I_j)$, a sum over disjoint bins $I_j$ that cover $[0,\Lambda]$, with representatives $e_j\in I_j$, where $P_H$ are the spectral projections of $H$ and the mesh is the greatest width of a bin. For every vector $\xi$ (III.10.C02)

$$\lVert(U_\Lambda(t)-U(t))\xi\rVert\le\frac{|t|\cdot\mathrm{mesh}}{\hbar}\lVert\xi\rVert+\lVert P_H((\Lambda,\infty))\xi\rVert ,$$

so that $U_\Lambda(t)\xi\to U(t)\xi$ as the mesh tends to zero and $\Lambda$ to infinity. Both evolutions conserve the number of particles, so finitely many insertions reach only finitely many sectors, on which they are bounded (III.10.C01). With the factors replaced one at a time, the spectral value converges to the direct one, for the same preparation, generator and order of insertions.

Appendix A.10 gives the conditions and proofs, the correlations of the two modes (III.10.T01), the compression of the continuum to them (III.10.T02) and the convergence of finite-mode calculations (III.10.C03).


## From state functionals to correlations of interacting bosons

A state on the algebra of observables determines the inner product from which amplitudes and operators are constructed, not postulated (III.01.T01):

$$\langle[x],[y]\rangle=\varphi(x^*y) .$$

The algebra with its state is the selected realization. One added functional, a constitutive choice, gives the wave equation $ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi$ as its condition of stationarity (III.02.C01); position and momentum satisfy the uncertainty relation on their whole common domain (III.02.T07); and for the stationary amplitude $u$ the logarithmic derivative $B=u'/u$ satisfies the second principle, $B'+B^2=(V-E)/b$, by the one differentiation of Paper I (III.02.T10). In finite dimension the weights $p_j=\mathrm{Tr}(\rho E_j)$ are non-negative and normalized without interpretation (III.03.T01); their reading as probabilities is an input (III.03.I01), and the update $\rho\mapsto P\rho P$ is the only operation with the total weight $\mathrm{Tr}(P\rho)$ that leaves unchanged every state for which the outcome is certain (III.03.C01). In the tensor product, a selection, the reduced state is the only matrix that gives the expectations of a part (III.04.T01), and the combination of four correlations bounded by $2$ in separable states reaches $2\sqrt2$ (III.04.T05). Where exchange leaves the ray invariant there are two sectors, $\tau v=\pm v$ (III.05.T01), and exclusion is a theorem once the sector, an input, is chosen (III.05.T02).

A selected response linear in the field gives $(\Box+\mu^2)\phi=0$ (III.06.C01), and one linear in the field strength gives $D_\mu F^{\mu\nu}=0$ (III.06.C03). On a configuration of the geometry with a scale dimension the scalar equation is $w_f^{-1}\partial_\alpha(w_fG_f^{\alpha\beta}\partial_\beta\phi)+\mu^2\phi=0$, with the flat and the static gravitational equation as two cases (III.06.C04). For bosons with contact terms of up to $p$ particles and bounded non-negative weights, a kinetic term of order $2s$ in $d$ dimensions and $2s>d(p-1)$, the form of the energy belongs to exactly one self-adjoint $H\ge0$, with the unitary evolution $U(t)=e^{-itH/\hbar}$ (III.07.C02). In finite dimension the equilibrium state $\rho_\beta=e^{-\beta H}/Z$, an input, is the state of least free energy (III.08.T01); for modes without interaction the weights $e^{-\beta(H-\mu N)}$, an input of the same standing, give with the exchange symmetry the two occupation laws (III.08.C01); and a trace-preserving operation of the state space into itself lowers the entropy of no state exactly when it is unital (III.09.T02).

The couplings of an interaction can be read from a correlation. For two species on the line, with a constant contact weight $w_0\ge0$ between them and the collective term $\gamma N_1N_2$, $\gamma\ge0$, as the only interactions, two packets of the form $e^{-x^2/2\sigma^2}$ at the distance $\ell$ give the initial slope of the connected signal (III.10.T03)

$$i\hbar\,D_c'(0)=\gamma+\frac{w_0}{\sqrt{2\pi}\,\sigma}\,e^{-\ell^2/2\sigma^2} .$$

Two distances determine both couplings, and a third tests the model (III.10.T04).

The principal open points are a construction of the quantum theory from the two principles, which here describe objects already obtained; the derivation of the three inputs, that is, of probability and of equilibrium from dynamics and of the sector from another property of the system; interacting fermions; the case $2s\le d(p-1)$; and a quantized gauge field. Appendix B gives the full account of what is conditional and what is open. Paper IV builds on the free equations on a configuration of scale, the agreement of two routes under shared inputs, the equations of the means, the case of a state and a quantity diagonal in one basis, which is common to classical and quantum statistics, and the spectral types.


## Statements, verification and the role of AI

### The numbered statements and how to read them

Each chapter opens with its equation, displays at most three results and names the principal ones among the others. All statements in full with their conditions, the proofs and the formal declarations are in Appendix A, section by section. The identifier of a numbered statement gives the paper, the chapter, a letter for its class (F a basic form of the theory, D a definition, T a theorem, P a proposition, C a conditional theorem, I an input, H a choice, X an example or counterexample, N a numerical result, K a known result, Q an open question) and a number in the order of writing. A statement marked *formal* has been verified in Lean 4, in full or, where marked *formal in part*, for the part named. The Supplemental Material lists every statement with its evidence and the formal declarations. Where a statement restates one of Paper I, its identifier there is given.

**Principal and supporting statements.** The paper has three principal results: the construction of the space, the amplitudes and the operators from an algebra with a state; the separation of the concentration of weight, which is proved, from the reading of weight as probability, which is an input; and, for an interacting model, the self-adjoint energy, the correlations of every finite order, and the initial slope of a correlation, whose two parameters are determined at two distances. They rest on the following statements, which can be read first. For the construction from an algebra with a state: III.01.T01, III.01.T02, III.01.C03; for weight and probability: III.03.T01, III.03.T02, III.03.C01; for the interacting model: III.07.C01, III.07.C02, III.07.C03, III.10.C01, III.10.C02, III.10.T02, III.10.T03, III.10.T04. The other numbered statements are supporting material: definitions, examples and counterexamples, statements of detail, and comparisons. A statement of detail holds within the range and under the conditions that it names; a comparison with an established result holds within the domain stated and does not decide between the two.

### Evidence by kind of model

**Evidence is recorded separately by kind of model**: finite dimension, finitely many modes, and continuum. A check in a finite sector is never extrapolated to the full space; where a statement about the continuum is proved by hand, this is stated in its section of Appendix A.

### Known results and existing work

The results are, for the most part, those of established quantum theory, and are named where they appear: the construction of Gelfand, Naimark and Segal; the equations of Schrödinger, of Klein (1926) and Gordon (1926), and of Dirac (1928); the relations of Heisenberg and Ehrenfest; the inequalities of Robertson and Schrödinger and of Cramér (1946) and Rao (1945); the decomposition of Madelung; the rule of Lüders (for non-degenerate outcomes that of von Neumann); the inequality of Clauser, Horne, Shimony and Holt; the criterion of the partial transpose; the principle of Pauli (1925); the distributions of Bose and Einstein and of Fermi and Dirac; the condition of Kubo, Martin and Schwinger; the inequality of Klein; the theorem of Wiener; the action of Yang and Mills. Established theory is a comparison, not the standard by which a result is admitted.

What this paper offers is the account, within one foundation, of the standing of each rule. The statements made for that purpose are listed here; several are close to known results, and those are not claimed as new. They are the reading of the spectral type by weights, with bounds on the number of levels that need no knowledge of the levels themselves (III.01.T04, III.01.C01), the coexistence of local and collective terms (III.07.C03), and the separation of a contact from a collective contribution by the initial slopes of one connected signal at two distances (III.10.T04); and, further, the separation of the probability input, for a sharp outcome on identical pure preparations, in the form of a rule for small weights (III.03.T02), the update singled out by two stated conditions (III.03.C01), and the exact condition under which an operation lowers the entropy of no state (III.09.T02).

The original publications of the principal results are given in Appendix A under *Known results* and in the references. No priority is claimed for the results named as known; several of the other statements are elementary or standard, and what is offered is their place in one foundation, the conditions of each and their formal verification.

### Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in brief written form and gave them to an AI system (Claude, Anthropic).

From these texts the AI system developed the detailed derivations under the author's direction and wrote the formal text. The literature was collected by both.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program of the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.


## Symbols of Paper III

The table lists the principal symbols of the paper. Where a letter has more than one meaning, the chapters are given.

| Symbol | Meaning | Chapters |
|---|---|---|
| $\omega$, $\mathbf k$; $\omega_0$, $c_*$; $E$, $\mathbf p$ | frequency and wave number; the frequency at rest and the characteristic constant; energy and momentum, the readings $a\omega$ and $a\mathbf k$ | 0, 2, 6 |
| $\varphi$; $\rho$ | a state as a functional on quantities; its matrix in the trace realization, $\varphi(Q)=\mathrm{Tr}(\rho Q)$ | 1, 2, 3, 4, 8, 9 |
| $x$, $y$, $a$; $[x]$, $\Omega$ | elements of the algebra of observables, where $a$ is not the action constant; the class of $x$ and that of the unit | 1 |
| $Q$, $q$; $u$ | a quantity and one of its values; a vector with $Qu=qu$ | 1 |
| $P_i$, $Q_j$; $E(B)$; $P_a$, $E_j$ | projections on the values of two commuting operators; the spectral projection of a set $B$ of values; projections and effects of a readout | 1, 3 |
| $F(r)$, $P_k$ | a scale action and its projections | 1 |
| $w_{ij}$; $M$ | the joint weights of two commuting operators; a measurable set of values | 1 |
| $J_i$; $s$; $M(u)$ | the generators of the ladder; its label; the matrix of a direction $u$ for two components | 1 |
| $\psi$; $a$, $b$, $V$ | a wave; its action constant, its kinetic coefficient, and a potential (the equation is $ia\,\partial_t\psi=-b\nabla^2\psi+V\psi$; the action constant is written $\hbar$ in chapters 7, 9 and 10, and is one where stated) | 2 |
| $\rho$, $\sigma$, $s=a\sigma$, $r=\rho^2$; $\mathbf j$; $S_\psi$ | amplitude, phase, phase in units of action and density of a wave; its current; the wave functional | 2 |
| $m$; $B$; $c$ | the mass $a^2/2b$; the logarithmic derivative $u'/u$ of a stationary amplitude; a coefficient local to III.02.T05 ($c=1/2m$) and to III.02.T08 ($c=b/a$) | 2 |
| $\hat x_j$, $\hat p_j$; $H$; $U(t)$ | operators of position and momentum; the generator of the evolution; the unitary group | 2, 7 |
| $K_a$; $\Phi$ | the operators of an operation; the operation $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ | 3, 4, 9 |
| $F_N$ | the mean of $N$ projections, each acting on one copy | 3 |
| $\rho$, $\mathrm{tr}_2\rho$ | a state of a whole and its restriction to a part | 4 |
| $A_1$, $A_2$, $B_1$, $B_2$; $C$ | readings with values $\pm1$ on two parts; their combination in III.04.T05 | 4 |
| $a_i$, $a_i^\dagger$; $N_i$ | lowering and raising operators of a mode, adjoint to each other (in III.05.T06 they are written without the factors $\sqrt n$ and $1/\sqrt n$); its number operator; $b_i$, $b_i^\dagger$ for the antisymmetric sector (5) | 5 to 7 and 10 |
| $\varepsilon=\pm1$ | the sign of the sector, symmetric or antisymmetric | 5 |
| $\phi$; $A_\mu$, $F_{\mu\nu}$, $D_\mu$ | a field; a gauge potential, its strength, the covariant derivative; $\mu$ is here the frequency at rest (divided by $c_*$ on a configuration), $g$ the gauge coupling and $\Gamma=\gamma^\nu\partial_\nu$ (in chapters 0, 2 and 4 $\Gamma$ is the covariance) | 6 |
| $\epsilon_1$, $\epsilon_2$, $g$; $\theta=t/\hbar$ | the levels and the coupling of the two-mode model; its phase | 7, 10 |
| $d$, $p$, $s$; $\epsilon$, $\kappa$ | dimension of space, highest order of contact, half the order of the free operator $h_0=\epsilon+\kappa(-\Delta)^s$; its constants | 7, 8, 10 |
| $V$, $\varepsilon_0$ (in III.02.T11) | the rate of place; the rest reading of the square-root branch | 2 |
| $G_f$, $w_f$, $Q_f$, $\gamma_f^\alpha$; $\kappa$; $f_m$, $A$, $m$ | the form of a configuration, its density, its quadratic form on covectors and its Clifford symbol; the scale frequency; the configuration of the static family, its profile $1-2m/r$ and its length | 6 |
| $\mathcal F_n$; $T_{r,n}$; $W_r$; $q_{0,n}$, $q_{r,n}$, $q_n$ | the sector of $n$ particles; the map that sets $r$ points equal; the contact weights; the free, contact and total forms | 7 |
| $B_n$; $\widetilde q$, $\widetilde H$ | a bounded collective term; the form and operator with it | 7 |
| $a(f)$, $a^\dagger(f)$; $B_j(t)$ | smeared operators; an insertion at the time $t$ | 10 |
| $U_\Lambda(t)$, $\Lambda$, $I_j$, $e_j$; $V_M$, $H_M$ | the evolution by sums over bins of the spectrum; the cut-off of the spectrum; the bins and their representatives; a finite space of modes and its operator | 10 |
| $\gamma$, $L$; $\ell$ | the strengths of the collective and of the contact term in the initial slope; the distance of two packets (III.10.T03, III.10.T04) | 10 |
| $w$, $w_0$; $\sigma$; $D_c$; $S(\ell)$ | the contact weight between two species, and its constant value; the width of a packet; the connected signal; its slope $i\hbar D_c'(0)$ at the distance $\ell$ | 10 |
| $\beta$, $\mu$; $Z$, $Z_n$, $\Xi$; $F$ | inverse temperature and chemical potential; the partition functions; the free energy | 8 |
| $T$; $U$, $U_S$, $E_R$ | the temperature $1/\beta$; the mean energy of a state, of the system and of the reservoir | 8, 9 |
| $n_B$, $n_F$; $x$ | the two occupation laws; their argument $\beta(\epsilon-\mu)$ | 5, 8 |
| $S$; $Q$, $W$ | the entropy $-\mathrm{Tr}\,\rho\ln\rho$ (8, 9); heat and work of a state (9). In chapter 9 $U$ is also the energy of a state beside the unitary of an evolution, and $W_{ij}$ are rates. In chapter 2 $S_\psi$ is the wave functional and $\rho$ an amplitude, and in chapter 1 $Q$ is a quantity | 8, 9 |


## References

### Literature

- Aspect et al. (1982) — A. Aspect, P. Grangier and G. Roger, Experimental realization of Einstein–Podolsky–Rosen–Bohm Gedankenexperiment: a new violation of Bell's inequalities, *Physical Review Letters* 49 (1982) 91–94.
- Bell (1964) — J. S. Bell, On the Einstein Podolsky Rosen paradox, *Physics* 1 (1964) 195–200.
- Bloch (1946) — F. Bloch, Nuclear induction, *Physical Review* 70 (1946) 460–474.
- Born (1926) — M. Born, Zur Quantenmechanik der Stoßvorgänge, *Zeitschrift für Physik* 37 (1926) 863–867.
- Bose (1924) — S. N. Bose, Plancks Gesetz und Lichtquantenhypothese, *Zeitschrift für Physik* 26 (1924) 178–181.
- Bratteli and Robinson (1987, 1997) — O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics*, vols. 1 and 2, 2nd ed., Springer, Berlin, 1987 and 1997.
- Cirel'son (1980) — B. S. Cirel'son, Quantum generalizations of Bell's inequality, *Letters in Mathematical Physics* 4 (1980) 93–100.
- Clauser et al. (1969) — J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, Proposed experiment to test local hidden-variable theories, *Physical Review Letters* 23 (1969) 880–884.
- Compton (1923) — A. H. Compton, The spectrum of scattered X-rays, *Physical Review* 22 (1923) 409–413.
- Cramér (1946) — H. Cramér, *Mathematical Methods of Statistics*, Princeton University Press, Princeton, 1946.
- Darboux (1882) — G. Darboux, Sur une proposition relative aux équations linéaires, *Comptes Rendus de l'Académie des Sciences* 94 (1882) 1456–1459.
- Davisson and Germer (1927) — C. Davisson and L. H. Germer, Diffraction of electrons by a crystal of nickel, *Physical Review* 30 (1927) 705–740.
- Dirac (1926) — P. A. M. Dirac, On the theory of quantum mechanics, *Proceedings of the Royal Society of London A* 112 (1926) 661–677.
- Dirac (1928) — P. A. M. Dirac, The quantum theory of the electron, *Proceedings of the Royal Society of London A* 117 (1928) 610–624.
- Ehrenfest (1927) — P. Ehrenfest, Bemerkung über die angenäherte Gültigkeit der klassischen Mechanik innerhalb der Quantenmechanik, *Zeitschrift für Physik* 45 (1927) 455–457.
- Einstein (1924) — A. Einstein, Quantentheorie des einatomigen idealen Gases, *Sitzungsberichte der Preußischen Akademie der Wissenschaften* (Berlin, 1924) 261–267.
- Esposito, Lindenberg and Van den Broeck (2010) — M. Esposito, K. Lindenberg and C. Van den Broeck, Entropy production as correlation between system and reservoir, *New Journal of Physics* 12 (2010) 013013.
- Fermi (1926) — E. Fermi, Zur Quantelung des idealen einatomigen Gases, *Zeitschrift für Physik* 36 (1926) 902–912.
- Finkelstein (1963) — D. Finkelstein, The logic of quantum physics, *Transactions of the New York Academy of Sciences* 25 (1963) 621–637.
- Fock (1932) — V. Fock, Konfigurationsraum und zweite Quantelung, *Zeitschrift für Physik* 75 (1932) 622–647.
- Gelfand and Naimark (1943) — I. Gelfand and M. Neumark, On the imbedding of normed rings into the ring of operators in Hilbert space, *Matematicheskii Sbornik* 12 (54) (1943) 197–217.
- Gordon (1926) — W. Gordon, Der Comptoneffekt nach der Schrödingerschen Theorie, *Zeitschrift für Physik* 40 (1926) 117–133.
- Gorini, Kossakowski and Sudarshan (1976) — V. Gorini, A. Kossakowski and E. C. G. Sudarshan, Completely positive dynamical semigroups of N-level systems, *Journal of Mathematical Physics* 17 (1976) 821–825.
- Haag, Hugenholtz and Winnink (1967) — R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical mechanics, *Communications in Mathematical Physics* 5 (1967) 215–236.
- Hartle (1968) — J. B. Hartle, Quantum mechanics of individual systems, *American Journal of Physics* 36 (1968) 704–712.
- Heisenberg (1927) — W. Heisenberg, Über den anschaulichen Inhalt der quantentheoretischen Kinematik und Mechanik, *Zeitschrift für Physik* 43 (1927) 172–198.
- Horodecki et al. (1996) — M. Horodecki, P. Horodecki and R. Horodecki, Separability of mixed states: necessary and sufficient conditions, *Physics Letters A* 223 (1996) 1–8.
- Kato (1951) — T. Kato, Fundamental properties of Hamiltonian operators of Schrödinger type, *Transactions of the American Mathematical Society* 70 (1951) 195–211.
- Klein (1926) — O. Klein, Quantentheorie und fünfdimensionale Relativitätstheorie, *Zeitschrift für Physik* 37 (1926) 895–906.
- Klein (1931) — O. Klein, Zur quantenmechanischen Begründung des zweiten Hauptsatzes der Wärmelehre, *Zeitschrift für Physik* 72 (1931) 767–775.
- Kraus (1983) — K. Kraus, *States, Effects, and Operations*, Lecture Notes in Physics 190, Springer, Berlin, 1983.
- Kubo (1957) — R. Kubo, Statistical-mechanical theory of irreversible processes. I, *Journal of the Physical Society of Japan* 12 (1957) 570–586.
- Lang (2002) — S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002.
- Lindblad (1976) — G. Lindblad, On the generators of quantum dynamical semigroups, *Communications in Mathematical Physics* 48 (1976) 119–130.
- Lüders (1951) — G. Lüders, Über die Zustandsänderung durch den Meßprozeß, *Annalen der Physik* (6) 8 (1951) 322–328.
- Lundeen and Pipkin (1981) — S. R. Lundeen and F. M. Pipkin, Measurement of the Lamb shift in hydrogen, $n=2$, *Physical Review Letters* 46 (1981) 232–235.
- Madelung (1927) — E. Madelung, Quantentheorie in hydrodynamischer Form, *Zeitschrift für Physik* 40 (1927) 322–326.
- Martin and Schwinger (1959) — P. C. Martin and J. Schwinger, Theory of many-particle systems. I, *Physical Review* 115 (1959) 1342–1373.
- The mathlib Community (2020) — The mathlib Community, The Lean mathematical library, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381.
- Matveev et al. (2013) — A. Matveev et al., Precision measurement of the hydrogen 1S–2S frequency via a 920-km fiber link, *Physical Review Letters* 110 (2013) 230801.
- de Moura and Ullrich (2021) — L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, Springer, Cham, 2021, pp. 625–635.
- von Neumann (1932) — J. von Neumann, *Mathematische Grundlagen der Quantenmechanik*, Springer, Berlin, 1932.
- NIST (2022) — National Institute of Standards and Technology, CODATA recommended values of the fundamental physical constants, 2022 adjustment, https://physics.nist.gov/constants.
- Pauli (1925) — W. Pauli, Über den Zusammenhang des Abschlusses der Elektronengruppen im Atom mit der Komplexstruktur der Spektren, *Zeitschrift für Physik* 31 (1925) 765–783.
- Peierls (1938) — R. Peierls, On a minimum property of the free energy, *Physical Review* 54 (1938) 918–919.
- Peres (1996) — A. Peres, Separability criterion for density matrices, *Physical Review Letters* 77 (1996) 1413–1415.
- Quinn and Martin (1985) — T. J. Quinn and J. E. Martin, A radiometric determination of the Stefan–Boltzmann constant and thermodynamic temperatures between $-40$ °C and +100 °C, *Philosophical Transactions of the Royal Society of London A* 316 (1985) 85–189.
- Rao (1945) — C. R. Rao, Information and the accuracy attainable in the estimation of statistical parameters, *Bulletin of the Calcutta Mathematical Society* 37 (1945) 81–91.
- Reeb and Wolf (2014) — D. Reeb and M. M. Wolf, An improved Landauer principle with finite-size corrections, *New Journal of Physics* 16 (2014) 103011.
- Reed and Simon (1975, 1980) — M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, vols. I (Functional Analysis, revised ed.) and II (Fourier Analysis, Self-Adjointness), Academic Press, New York, 1980 and 1975.
- Robertson (1929) — H. P. Robertson, The uncertainty principle, *Physical Review* 34 (1929) 163–164.
- Ruelle (1969) — D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, New York, 1969.
- Schmidt (1907) — E. Schmidt, Zur Theorie der linearen und nichtlinearen Integralgleichungen. I, *Mathematische Annalen* 63 (1907) 433–476.
- Schrödinger (1926a) — E. Schrödinger, Quantisierung als Eigenwertproblem (Erste Mitteilung), *Annalen der Physik* (4) 79 (1926) 361–376.
- Schrödinger (1926b) — E. Schrödinger, Quantisierung als Eigenwertproblem (Vierte Mitteilung), *Annalen der Physik* (4) 81 (1926) 109–139.
- Schrödinger (1930) — E. Schrödinger, Zum Heisenbergschen Unschärfeprinzip, *Sitzungsberichte der Preußischen Akademie der Wissenschaften, Physikalisch-mathematische Klasse* (Berlin, 1930) 296–303.
- Segal (1947) — I. E. Segal, Irreducible representations of operator algebras, *Bulletin of the American Mathematical Society* 53 (1947) 73–88.
- Stone (1932) — M. H. Stone, On one-parameter unitary groups in Hilbert space, *Annals of Mathematics* 33 (1932) 643–648.
- Teschl (2009) — G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99, American Mathematical Society, Providence, 2009.
- Wielandt (1949) — H. Wielandt, Über die Unbeschränktheit der Operatoren der Quantenmechanik, *Mathematische Annalen* 121 (1949) 21.
- Wintner (1947) — A. Wintner, The unboundedness of quantum-mechanical matrices, *Physical Review* 71 (1947) 738–739.
- Yang and Mills (1954) — C. N. Yang and R. L. Mills, Conservation of isotopic spin and isotopic gauge invariance, *Physical Review* 96 (1954) 191–195.


## Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

### A.0 Energy and momentum as readings of frequency and wave number

#### The two principles and the bridge

- **A0.** Two distinct actions on one object have equivalent outcomes: $AG\doteq BG$, $A\ne B$.
- **A1.** $\mathcal L(X)+\mathcal R(X^2)=K$, with a source $K$ given independently.

**The bridge (I.02.T02).** If $D$ obeys the product rule and $DG=BG$, then $D^2G=(DB+B^2)G$, with no inverse of $G$. *Proof.* $D(BG)=D(B)G+B\,BG$. ∎

In this paper the bridge applies to the stationary amplitude, with source $(V-E)/b$, $b$ the kinetic coefficient of the equation, independent of the amplitude for a given $E$ (III.02.T10); the amplitude of the statistical route (III.02.T08); the generator of an evolution, $X=-iH/\hbar$, where the source is defined from $H$ and the relation organizes without predicting (III.07.T03); the factorized action of III.01.C02, with a constant source. The test of the theory is applied throughout: a source defined after the object supplies no prediction.

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

#### Observables, readings, states

- An *observable* is an element of an algebra with involution; a *state* is a positive normalized linear functional on it; the *covariance* is $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ with $X_c=X-\varphi(X)$ (I.13.D01).
- A *reading* is a map from states to values, with a unit and a reference (I.08.D02). A *label* names a sector (III.01.D01).
- $|\Gamma(X,Y)|^2\le\Gamma(X,X)\Gamma(Y,Y)$: the form $\Gamma$ is positive semidefinite and Hermitian. This is used in III.02.T07.
- The covariance of sums is the sum of covariances; the variance of the mean of $N$ uncorrelated terms of variance $\sigma^2$ is $\sigma^2/N$ (I.13.T01). This is used in III.03.T02.

#### Composition and aggregation

- Actions compose associatively wherever the composites are defined (I.01.T01). Actions on different members of a product commute (I.03.T02).
- If the evolution of a sum is the product of the evolutions of its terms at all times, the terms commute (I.03.T06); this is used in III.07.T04. *Proof.* $U(s+t)V(s+t)$ equals $U(s)V(s)U(t)V(t)$ and $U(s)U(t)V(s)V(t)$; cancel. ∎
- An evolution has a reduced evolution on a reading exactly when equal readings stay equal (I.16.T01). This is used in III.04.T06: a reduced dynamics need not compose.
- Marginals do not fix a joint reading (I.17.X01); the statement is restated as III.10.X01.

#### Action functionals

A closed response on a linear space of histories is the differential of the functional given by its radial integral, and stationarity under variations with vanishing ends is the original equation (I.04.T06, I.05.T06). This construction is used for the scalar field (III.06.C01) and the gauge field (III.06.C03), where its steps are carried out for the response named there; the wave functional is given, and its variation is computed directly (III.02.C01).

#### Spectra

The spectral theorem and the unitary group of a self-adjoint operator are cited (III.01.K01; Teschl (2009), Theorems 3.7 and 5.1). Everything proved in this paper about unbounded operators is either on an explicit domain (III.02.T07, III.07.T01) or reduces by a closed form to these two theorems (III.02.C02, III.07.C02); further cited theorems are used and are listed in Appendix L.1 (among them the polar decomposition, the min–max principle for the eigenvalues of forms, the passage from convergence of resolvents to convergence of groups, and the Fourier transform).

#### The realizations selected in this paper

<!-- caption: Selected realizations, where they enter and what they are selected for -->

| Realization | Where | What it is selected for |
|---|---|---|
| an algebra with involution and a state; the space of the state | chapter 1 | amplitudes, inner products, operators |
| matrices of finite size with the trace | chapters 1 (joint labels), 3, 4, 8, 9 | weights, updates, restriction, entropy |
| square-integrable functions with multiplication and differentiation | chapters 1, 2 | continuous labels; the wave equation |
| the tensor product for distinguishable systems | chapters 3 (III.03.T02, III.03.C02), 4, 9 | composition |
| the symmetric and the antisymmetric sector; occupations | chapter 5 | identical systems |
| the space of all numbers of particles (the Fock space) with mode operators | chapters 5, 6, 7, 10 | a variable number; fields |
| a closed form and its self-adjoint operator | chapters 2, 7 | generators |

Each of these is a selection. Other realizations are not excluded, and none is deduced from the two principles.

The premises of a chapter are labelled by a letter and a number (L1, W1, R1, T1, X1, F1, N1, E1, H1, O1); these letters are not the classes in the identifiers of the statements, and a label refers to its own chapter unless another is named.

#### Clocks, geometry, and the classical calibrations

- *Time.* There is one parameter of evolution; this is a selection under a condition (I.09.C01). For a process and a clock that are matched, the reading of time between two of its events and its reading of frequency in two descriptions related by the kinematic family satisfy $dt_2/\omega_2=dt_1/\omega_1$; here $\omega$ is the frequency of the pair $(\omega,\mathbf k)$ of the process in each description, not that of one oscillation seen by two clocks (II.02.C03).
- *Frequency and wave number* are the dual pair defined by a phase (II.02.T05; I.12.T02). In the hyperbolic branch of the kinematics $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (II.02.T05); this is the relation of the free field of III.06.C01.
- *The action constant* $a$ (also written $\hbar$) converts frequency and wave number into energy and momentum, $E=a\omega$, $\mathbf p=a\mathbf k$ (readings used in this paper; at rest they are those of I.08.D03). Mass is the reading $m=a^2/2b$ of the wave functional (III.02.C01). It is the inertia at rest $a/\omega''(0)$ of I.08.D03 for the branch $a\omega=b|\mathbf k|^2+V$, as $a\omega_0/c_*^2$ is for the branch $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (I.08.C01).
- *Classical mechanics as a calibration.* For $H=p^2/2m+V$ the classical equations are $\dot q=p/m$, $\dot p=-V'(q)$ (II.05.T01); the equations of the means in III.02.T05 are compared with them. The Hamilton–Jacobi equation $\partial_ts+(\partial_xs)^2/2m+V=0$ (II.04.T05) is what the phase equation of III.02.T08 becomes without its last term.
- *The classical field.* $\mathbf E=-\nabla\Phi-\partial_t\mathbf A_s$, $\mathbf B=\nabla\times\mathbf A_s$ (Paper II, chapter 6, premise E2; the two identities that follow are II.06.T02); the covariant derivative of III.06.T03 with one component has these as its field strength.
- *Classical statistics.* For weights on finitely many levels, the Gibbs weights are those of largest entropy at their mean energy (II.08.C01); a step with unit row and column sums does not lower the entropy (II.10.T02); the proof by concavity is given where it is used, in III.09.T02. Jumps with rates in detailed balance have non-negative entropy production (II.08.C02); the proof is given in III.09.C02.
- *Fields.* For commuting derivatives and a potential, the field strength satisfies the cyclic identity (I.07.T03); III.06.T03 gives the field strength as a commutator; the cyclic identity then follows from the Jacobi identity of the commutator.

No quantum–classical correspondence is claimed by these calibrations. The systematic comparison is the subject of Paper IV, chapter 3.

#### The equations of chapter 0, with their domains and conditions

The equations and their domains are those of the chapters cited. The relation $E=a\omega$, $\mathbf p=a\mathbf k$ is the definition of the two readings energy and momentum, with the action constant $a$ as the constant of conversion; it asserts nothing to be proved and has no identifier.

#### Conditions and open points of chapter 0

**What a reader needs from the other papers.** From Paper I the reader needs the longer proofs behind I.04.T06 and Paper I, chapter 9, and the proofs of I.15.T03, I.15.T05, I.15.T06 and I.21.C01, to which the chapters refer. From Paper II no proof is needed; the relations used are restated above, those of the two configurations (II.02.C04, II.03.T06, II.03.T07) where they are used, in Appendix A.6 (The free equations on a configuration of the spacetime–scale model), and the three arguments taken from it (the converse of stationarity, the entropy under a mixing step, entropy production under detailed balance) are given in the chapters where they are used.

**What is reserved.** The systematic relation of quantum and classical descriptions, the comparison with independent statistical laws, and maps between discrete and continuous descriptions are the subject of Paper IV.

### A.1 States, operators and quantum numbers

**This chapter is partial.** What is supplied is the classification for commuting symmetric operators in finite dimension, the general form for one self-adjoint operator through a cited theorem, and particular cases. A general classification that places every kind of label — occupations, channels, topological labels — is not given.

**Results of Paper I restated here.** The chapter restates, with their proofs where short, the theorems of Paper I, chapter 14, with I.14.X01, and I.21.C01; each is marked with the identifier it has there.

**Premises of this chapter.**

- *(L1) An algebra with involution and a state.* Observables are elements of a complex algebra with an involution $x\mapsto x^*$; a state $\varphi$ is a linear functional with $\varphi(x^*x)\ge0$ and $\varphi(1)=1$. This is a selected realization.
- *(L2) Finite dimension*, for the theorems on joint labels. The algebra is then that of all matrices of one size, on which every state has the form $\varphi(Q)=\mathrm{Tr}(\rho Q)$ with exactly one positive semidefinite matrix $\rho$ of trace one; $\rho$ is also called the state. In infinite dimension the statements rest on the cited spectral theorem.

**Definitions.** In this paper a quantum number is not restricted to an integer attached to an individual particle. It may be a discrete spectral label, a continuous spectral parameter, a label of a representation, or an invariant of a quantum structure. Quantum numbers need not be intrinsic attributes of particles alone: the theory distinguishes those of matter, of spacetime, and of the coupling of the two.

**Known results.** The construction of the inner product space from a state is that of Gelfand and Naimark (1943) and Segal (1947). The spectral theorem (III.01.K01) is cited from Teschl (2009); see also Reed and Simon (1975, 1980). The decomposition into blocks and Schur's lemma (III.01.K02) are in Lang (2002). The ladder of III.01.C03 is the standard classification of the representations of the rotation algebra, and the vector of III.01.T06 is the vector of Bloch (1946).

#### Where amplitudes, inner products and operators come from

**III.01.T01 (Theorem, the space of a state; restates I.14.T01; formal).** Under L1, with no norm assumed, there are a complete complex inner product space $\mathcal H_\varphi$ and a linear map $x\mapsto[x]$ of the algebra into it with dense image such that

$$\langle[x],[y]\rangle=\varphi(x^*y),\qquad\varphi(a)=\langle\Omega,[a]\rangle\ \text{with}\ \Omega=[1],\qquad\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle .$$

*Proof.* $(x,y)\mapsto\varphi(x^*y)$ is a positive semidefinite Hermitian form. By the Cauchy–Schwarz inequality its null vectors, those with $\varphi(x^*x)=0$, form a subspace; on the quotient the form is an inner product, and $\mathcal H_\varphi$ is the completion. The third relation is $\varphi(x^*ay)=\varphi((a^*x)^*y)$. ∎ *(Formal: `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left` and the statements of its module. This is the construction of Gelfand, Naimark and Segal.)*

Hence the inner product is not postulated: it is determined by the state. An *amplitude* is an inner product $\langle u,v\rangle$ of two vectors of this space; an *operator* is the action of an element $a$ on classes, $[y]\mapsto[ay]$. This is always well defined: for a null $y$, $\lVert[ay]\rVert^2=\langle[a^*ay],[y]\rangle\le\lVert[a^*ay]\rVert\,\lVert[y]\rVert=0$ *(formal: `action_well_defined`, `action_respects_classes`)*. Whether the operator is bounded depends on the algebra; for matrices it is. What is selected is L1; given L1, amplitudes, inner products and operators are constructed.

**III.01.D01 (Definition).** A *label* distinguishes reproducibly readable sectors of a specified compatible family of actions, that is, of actions that commute; such labels can serve as quantum numbers. A *scalar reading* returns a number on every state of its domain.

In finite dimension a label is a value attached to the range of a projection, and a mean $\mathrm{Tr}(\rho A)$ is a reading. The two differ in kind: a label names a sector; a reading has a value also on states that lie in no single sector.

#### Joint labels, degeneracy and observability

**III.01.T02 (Theorem, joint labels of commuting operators; restates I.14.T02, I.14.T03; formal).** Under L2 let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ be self-adjoint, with distinct values $a_i$, distinct values $b_j$, and each family of projections complementary. If $A$ and $B$ commute:

1. every $P_i$ commutes with every $Q_j$, and the products $P_iQ_j$ are projections that annihilate one another and add to the identity; on the range of $P_iQ_j$ the operators have the values $a_i$, $b_j$;
2. *what is observable:* for a state $\rho$ the weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij}$ for every polynomial $p$: readings in $A$ and $B$ read these weights and nothing else;
3. *selection rule:* an operator commuting with $A$ and $B$ has no non-zero matrix element between different joint labels;
4. *conservation:* an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ leaves every weight unchanged;
5. *degeneracy and completeness:* the rank of $P_iQ_j$ is the degeneracy of the joint label; the family is complete when every non-zero $P_iQ_j$ has rank one, and then the joint label names the state up to a phase.

*Proof.* (1) $P_i$ is a polynomial in $A$, the Lagrange polynomial at $a_i$, and $Q_j$ one in $B$; polynomials in commuting operators commute. The rest is $P_iQ_jP_{i'}Q_{j'}=P_iP_{i'}Q_jQ_{j'}$. (2) Insert $1=\sum_{ij}P_iQ_j$; $\mathrm{Tr}(\rho P)\ge0$ for a projection. (3) $T$ commutes with the polynomials $P_i$, $Q_j$, so $P_iQ_jTP_{i'}Q_{j'}=TP_iQ_jP_{i'}Q_{j'}$. (4) $\mathrm{Tr}(U\rho U^{-1}P_iQ_j)=\mathrm{Tr}(\rho\,U^{-1}P_iQ_jU)$. (5) Two unit vectors in a range of dimension one differ by a phase. ∎ *(Formal: `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `different_labels_orthogonal`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `outcome_weight_nonneg`; `commutes_with_spectral_projection`, `spectral_projections_commute`, the commutations of item 1; `joint_projection_selfadjoint`, `joint_weights_sum_one`; `spectral_pow`, `joint_monomial`, `joint_monomial_expectation`, the mean of a monomial $A^rB^s$; `joint_polynomial`, `joint_polynomial_expectation`, the mean of a general polynomial; `operator_commutes_with_joint_projection`, that an operator commuting with $P_i$ and $Q_j$ commutes with $P_iQ_j$; `joint_eigenspace_is_range`, that a vector has the values $a_i$, $b_j$ exactly when $P_iQ_j$ leaves it unchanged, so that `complete_label_names_state_up_to_phase` applies to $P_iQ_j$ with the value one.)*

**III.01.X01 (Counterexample; restates I.14.X01; formal).** If $A$ and $B$ do not commute, joint labels do not resolve the space. Common eigenvectors may still exist on a proper subspace (formal: two matrices of size three that do not commute and share an eigenvector). For the two readings of one two-component system along directions that are neither parallel nor opposite, there is none: a common eigenvector would be annihilated by the commutator $2i\,M(u\times v)$, which is invertible. *(Formal: `noncommuting_with_joint_label`; `dirMatrix_bracket`, `dirMatrix_sq`, `cross_eq_zero_unit`, `no_common_eigenvector`, for the two-component system; `commute_of_spanning_common_eigenvectors`, `joint_labels_do_not_resolve`, the first sentence: operators with a spanning set of common eigenvectors commute.)*

#### Continuous and mixed spectra

**III.01.T03 (Theorem, a label with continuous values; restates I.14.T04; formal).** For multiplication by the place on square-integrable functions of the line, no non-zero function is an eigenvector. What is read is a measurable set $M$ of values, with weight $\int_M|\psi|^2$. This weight is countably additive over disjoint sets, equals one for the whole line when $\lVert\psi\rVert=1$, and is zero for each single value.

*Proof.* If $x\,\psi(x)=c\,\psi(x)$ almost everywhere then $\psi=0$ almost everywhere off the point $c$, a null set, so $\psi=0$; the integral of $|\psi|^2$ over a set is countably additive and vanishes on null sets. ∎ *(Formal: `multiplication_no_eigenfunction`, `multiplication_ae`, `place_weight_properties`; `place_weight_whole_line`, that the weight of the whole line is one.)*

More generally, for multiplication by a real function $h$ on a $\sigma$-finite measure space, a number $a$ is an eigenvalue exactly when the level set $\{h=a\}$ has positive measure. *(Formal: `level_set_eigenfunction`, that a level set of positive measure gives an eigenfunction; `multiplication_no_eigenfunction_of_null_levels`, that there is none when every level set is null; `no_eigenfunction_of_null_level`, that $a$ is not an eigenvalue when the level set $\{h=a\}$ alone is null; `multiplication_eigenvalue_iff`, the criterion as stated, for a measurable $h$.)*

**III.01.K01 (Known result; cited).** A self-adjoint operator $H$ has a projection $E(B)$ for every measurable set $B$ of real values, additive over disjoint sets with $E(\mathbb R)=1$. The weight of $B$ in a unit vector $\psi$ is $\lVert E(B)\psi\rVert^2$. A value $\lambda$ has eigenvectors exactly when $E(\{\lambda\})\ne0$, and its multiplicity is the rank of that projection. *(The spectral theorem: Teschl, Theorem 3.7.)*

**III.01.T04 (Theorem, the three types and their exact criteria; restates I.14.T05 in items 2 and 3; formal in part).** Let $H$ be self-adjoint, $K$ the closed span of its eigenvectors and $P_K$ the projection on it.

1. For unit eigenvectors $e_i$ at pairwise different levels, $\sum_i|\langle e_i,\psi\rangle|^2\le\lVert\psi\rVert^2$: for a unit vector $\psi$ at most $n$ levels carry a weight of at least $1/n$, and only countably many carry any weight. (For a level of multiplicity greater than one, the weight is $\lVert P\psi\rVert^2$ with $P$ the projection on the level.)
2. The total weight of a unit vector on levels is $W(\psi)=\lVert P_K\psi\rVert^2$.
3. Define $H$ to be of *pure point* type when $K^\perp=0$ and of *pure continuous* type when $K=0$. Then, in terms of weights, the first holds exactly when every unit vector has $W=1$, the second exactly when every unit vector has $W=0$, and point and continuous parts coexist exactly when some unit vector has $0<W(\psi)<1$. These are the usual types, restated as conditions on a reading.

*(Formal: `atomic_weights_le`, `mixed_iff_partial_weight`, `all_weight_iff`, `no_weight_iff`, `heavy_levels_card`; `weighted_levels_countable`, that only countably many levels carry weight; the first and the last are formal for an operator defined on the whole space. For an unbounded $H$ item 1 is formal for an operator symmetric on its domain: `selfadjoint_symmetric_on_domain`, `eigenvectors_orthonormal_on_domain`, `atomic_weights_le_on_domain`, `heavy_levels_card_on_domain`, `weighted_levels_countable_on_domain`. `energy_type_criteria`, the three criteria of item 3 for $K$ the closed span of the eigenvectors of an operator with any domain. `point_weight_eq_sum`, that $\lVert P_K\psi\rVert^2$ is the sum of the weights, for an orthonormal family with closed span $K$. For a self-adjoint $H$ with its domain: `levelSpace`, `levelSpace_isClosed`, `levelSpace_hasOrthogonalProjection`, `levelSpaces_orthogonal`, that the eigenspaces are closed, have projections and are orthogonal for different levels; `selfadjoint_orthonormal_eigenvectors`, with `orthonormal_family_of_orthogonal_subspaces`, that the eigenvectors contain such a family, an orthonormal basis of each eigenspace being taken; `selfadjoint_level_weights_le` and `selfadjoint_level_weights_hasSum`, with `level_weights_hasSum`, that the weights $\lVert P\psi\rVert^2$ of levels of any multiplicity add to at most $\lVert\psi\rVert^2$ for finitely many levels and to $\lVert P_K\psi\rVert^2$ for all; `selfadjoint_heavy_levels_card`, `selfadjoint_weighted_levels_countable`, the two counts of item 1 for such levels. Cited, not formal: that the types of item 3 are the usual ones. That a vector of $K^\perp$ has a measure without atoms, and the further splitting of the continuous part, rest on III.01.K01.)*

**III.01.X02 (Example: the scale action leaves the type open; formal in part).** On square-integrable functions of $[0,1]$, with the scale action a multiple of the identity, three energies commute with it: $H_1e_n=n\,e_n$ on an orthonormal basis, purely discrete; $H_2\psi=x\psi$, purely continuous; $H_3$ equal to $-1$ on the first half and to $x$ on the second, mixed, with the level $-1$ of infinite multiplicity. For the unit vector $\sqrt3\,x$ the level $-1$ of $H_3$ carries the weight $\int_0^{1/2}3x^2dx=1/8$. *(Formal, for the unit vector and the weight $1/8$: `mixed_level_weight`.)*

Hence a scale action alone does not fix the spectral type of an energy; III.01.C02 shows the same for one instance of the second principle. A further datum decides the type; the next statements give two such data.

**III.01.C01 (Conditional theorem, finitely many levels below a threshold; formal for the count).** Let the space be an orthogonal sum of weight spaces with projections $P_k$, $\Pi_m=\sum_{|k|\le m}P_k$ of finite rank $d_m$. Let $H$ be the self-adjoint operator of a closed form $Q$ that is bounded below, and let $Q[\psi]\ge\sum_kw_k\lVert P_k\psi\rVert^2$ on the form domain, with $W_m=\inf\{w_k:|k|>m\}$. Then the number of levels of $H$ up to $E$, counted with multiplicity, is at most $d_m$ whenever $E<W_m$. If $W_m\to\infty$, the spectrum is purely discrete: the count, applied to the range of the spectral projection of $(-\infty,E]$, shows that this projection has finite rank for every $E$.

*Proof of the count.* Let $S$ be the span of the eigenvectors with levels up to $E$. They lie in the form domain, and those of different levels are orthogonal, so that $Q[\psi]=\langle\psi,H\psi\rangle\le E\lVert\psi\rVert^2$ on $S$. If $\psi\in S$ has $\Pi_m\psi=0$ then $Q[\psi]\ge W_m\lVert\psi\rVert^2>E\lVert\psi\rVert^2$ unless $\psi=0$. Hence $\Pi_m$ is injective on $S$, and $\dim S\le d_m$. ∎ *(Formal: `threshold_level_count`, `threshold_injective_on_low`. The step to spectral projections uses III.01.K01. This is a bound of the kind given by the min–max principle.)*

The cost $w_k$ is a constitutive input, for instance a stored energy quadratic in the weight, $w_k=\alpha k^2$. For the energy $\sum_kw_kP_k$ with a bounded cost $w_k$, such as $k^2/(1+k^2)$, and infinitely many non-zero weight spaces, infinitely many levels, counted with multiplicity, lie in one window: the conclusion depends on the cost and not on the scale action. *(Formal, as a statement on the numbers $w_k$: `bounded_cost_window_general`, for every bounded cost; `bounded_cost_window`, for $k^2/(1+k^2)$ on all integers $k$. `weighted_sum_level`: a vector of the weight space $j$ is an eigenvector of $\sum_kw_kP_k$ with the value $w_j$, for sums over finitely many weights; `weighted_infinite_sum_level`, the same for the infinite sum, which converges on such a vector.)*

**III.01.C02 (Conditional theorem, one identity, two spectra; the spectrum by a cited step; formal in part).** Let $A\psi=\psi'+\tanh x\,\psi$ and $A^*\phi=-\phi'+\tanh x\,\phi$. Then

$$A^*A=-\partial_x^2+1-2\,\mathrm{sech}^2x,\qquad AA^*=-\partial_x^2+1 .$$

Here $X=\tanh x$ satisfies $X'+X^2=1$: the second principle with a constant source. $A\psi=0$ has the square-integrable solution $\mathrm{sech}\,x$; $A^*\phi=0$ has none. Hence $AA^*$ has a purely continuous spectrum $[1,\infty)$ and no level, while $A^*A$ has one simple level at zero and the same continuous spectrum.

*Proof.* The two products follow from $\tanh'=\mathrm{sech}^2=1-\tanh^2$. $A\psi=0$ gives $\psi=C\,\mathrm{sech}\,x$; $A^*\phi=0$ gives $\phi=C\cosh x$. Since $\langle A^*A\psi,\psi\rangle=\lVert A\psi\rVert^2$, the kernel of $A^*A$ is that of $A$. $A(A^*A)=(AA^*)A$ carries the rest of the spectrum of one to the other. ∎ *(Formal: `factorization`, `partner_factorization`, for the general identity of the factorization; `hasDerivAt_tanh_real`, `tanh_sq_eq`, `factor_product_first`, `factor_product_second`, the two products at a point where the function is twice differentiable; `tanh_second_core_form`; `factor_kernel`, `sech_in_kernel`, the solutions of $A\psi=0$; `partner_kernel_trivial`, that $A^*\phi=0$ has no square-integrable solution other than zero. `sech_square_integrable`, that $\mathrm{sech}\,x$ is square-integrable; `kernel_of_product_is_kernel`, that the kernel of $A^*A$ is that of $A$, from $\langle A^*A\psi,\psi\rangle=\lVert A\psi\rVert^2$. That identity on the domain and the relation $A(A^*A)=(AA^*)A$ on the domains are by hand. The unitary equivalence on the complement of the bound state uses the polar decomposition of a closed operator, cited.)*

This is the known pair of partner operators obtained by exchanging two first-order factors (the transformation of Darboux (1882)). One generation identity gives a continuous spectrum in one order of the two factors and a mixed one in the other. The choice of the constant source and of which product is the energy are conditions of the model.

#### Labels from a symmetry

**III.01.K02 (Known result; cited).** A family of operators on a complex space of finite dimension, closed under adjoints, decomposes the space into blocks $V_\lambda\otimes M_\lambda$, one for each class $\lambda$ of irreducible action that occurs. The *label of a representation* is $\lambda$; $\dim M_\lambda$ is its multiplicity. *(The decomposition of a completely reducible action; Schur's lemma.)*

**III.01.T05 (Theorem; restates I.14.T06; formal).** If a projection $P$ commutes with every operator of a family and $CP=cP$, every operator of the family maps the range of $P$ into itself and $C$ keeps the value $c$ there.

*Proof.* $TP=PT$ gives $T(Pv)=P(Tv)$, which is in the range of $P$, and $C\,TP=CP\,T=c\,PT=c\,TP$. ∎ *(Formal: `label_of_block`.)*

**III.01.C03 (Conditional theorem, the ladder; three generators with the bracket of rotations; formal in its identities).** *(Proof: Appendix M.4.)* Let $J_1,J_2,J_3$ be self-adjoint on a non-zero complex space of finite dimension, with $[J_1,J_2]=iJ_3$ and cyclically, acting irreducibly. Then there is an integer $n\ge0$ such that the values of $J_3$ are $s,s-1,\dots,-s$ with $s=n/2$, each once; the space has dimension $n+1$; and $J_1^2+J_2^2+J_3^2=s(s+1)$. Every $n\ge0$ occurs, and two such actions with the same $n$ are unitarily equivalent.

*Proof (outline).* With $J_\pm=J_1\pm iJ_2$: $[J_3,J_\pm]=\pm J_\pm$, so $J_\pm$ shift the value of $J_3$ by one. Take $v_0$ with the largest value $s$, so $J_+v_0=0$, and $v_k=J_-^kv_0$. Then $J_3v_k=(s-k)v_k$, $J_+v_k=k(2s-k+1)v_{k-1}$ and $\lVert v_{k+1}\rVert^2=(k+1)(2s-k)\lVert v_k\rVert^2$. In finite dimension some $v_{n+1}=0$ with $v_n\ne0$, which forces $2s=n$. The span of the $v_k$ is invariant, hence it is the whole space. *Existence:* for each $n$ define the three operators on a space with basis $v_0,\dots,v_n$ by these formulas and verify the brackets; take the $v_k$ orthogonal with $\lVert v_0\rVert=1$ and $\lVert v_{k+1}\rVert^2=(k+1)(n-k)\lVert v_k\rVert^2$, so that $J_+=J_-^*$ and the three $J_i$ are self-adjoint; an invariant subspace other than zero contains an eigenvector of $J_3$, hence some $v_k$, hence all of them, so the action is irreducible. *Uniqueness:* the map sending the normalized $v_k$ of one action to those of another is unitary and intertwines them, the coefficients being fixed by $n$. ∎ *(Formal: `ladder_bracket`, `ladder_weight_raise`, `ladder_weight_lower`, `ladder_quadratic_invariant`, `ladder_terminates`, `sum_sq_weights`: the identities of the coefficients. The argument from irreducibility, the restriction to the finite space, the self-adjointness and the irreducibility of the constructed action, and the unitary equivalence are by hand.)*

The label $s$ is a label of the representation. In the theory this is *abstract spin*: a representation of the bracket of three generators on an internal space. The relations contain no space, and they do not say which internal axis belongs to which direction of space; no axis, sense or direction in space is implied.

**III.01.T06 (Theorem, a discrete label with its continuous object; two components; formal).** *Conditions.* For a real vector $u$ with components in an oriented orthonormal basis let $M(u)=u_x\sigma_x+u_y\sigma_y+u_z\sigma_z$, the traceless self-adjoint two-by-two matrix of $u$, with $\sigma_x$, $\sigma_y$, $\sigma_z$ the three matrices of Pauli. Then $M(u)M(v)=(u\cdot v)\,1+i\,M(u\times v)$, so $S(u)=M(u)/2$ satisfies $[S(u),S(v)]=i\,S(u\times v)$; for a unit $u$ the readings of $M(u)$ are $+1$ and $-1$; $(1+M(u))/2$ is a projection of trace one in which the mean of $M(v)$ is $u\cdot v$; and every self-adjoint projection of trace one is $(1+M(u))/2$ for exactly one unit $u$. The projection thus determines the direction; the two weights of a reading along one fixed axis do not. *(Formal: `dirMatrix_mul`, `dirMatrix_bracket`; `direction_state`, that $(1+M(u))/2$ is a projection of trace one on which $M(u)$ reads $+1$, and `direction_state_minus` for $-1$; `state_hermitian`, that it is self-adjoint; `state_reading`, the mean; `state_of_vector_of_state`, `projection_vector_unit`, `vector_of_state_of_vector`, `dirMatrix_injective`, that every such projection arises from exactly one unit vector; `state_purity`, the purity of a state from the length of its vector; `turning_generator_bracket`, the same bracket for the generators of turnings of space. `axis_weights_do_not_fix_direction`, two unit vectors with the same component along an axis.)*

Thus, for this label, the discrete readings (two values) and a continuous object (a unit vector, read back from the means) coexist; on pure states the direction and the means of $M(v)$ for three independent $v$ determine each other (the two weights of a reading along one axis do not determine the direction). For other labels no continuous object is given here.

**III.01.C04 (Conditional theorem, the weights of a scale action; restates I.21.C01; formal).** *(Proof: as for I.21.C01 of Paper I.)* Let $F(r)=\sum_{k\in s}r^kP_k$ be a family of matrices over a field of characteristic zero, $s$ a finite set of integers, with $F(rt)=F(r)F(t)$ on an infinite set of non-zero ratios and $F(1)=1$. Here $r$ and $t$ range independently over that set; a projection is an idempotent, orthogonal when the ratios are real and the $F(r)$ are self-adjoint. Then the $P_k$ are complementary projections and the generator is $\sum_kkP_k$. The integrality of the exponents is part of the assumed form; the conclusion concerns the projections and the generator. *(Formal: `projections_of_composition_on`, `sum_projections_of_unit`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`; `scaleGenerator_is_derivative`, the generator as $r\,dF/dr$ at $r=1$, for real matrices, and `scaleGenerator_is_formal_derivative`, the same as the formal derivative over any field, where the exponents are first shifted to natural numbers; `scale_projections_selfadjoint`, that the projections are orthogonal when the ratios are real and the $F(r)$ are self-adjoint.)*

The weights $k$ are the labels of the representations of the scale action: quantum numbers of scale, in the theory's classification among those of spacetime.

#### The additive label of a composite

**III.01.T07 (Theorem; formal).** If $Q_1u=q_1u$ and $Q_2v=q_2v$ then $(Q_1\otimes1+1\otimes Q_2)(u\otimes v)=(q_1+q_2)\,u\otimes v$. *(The proof is by substitution.)* *(Formal: `label_of_product`.)*

Charge-like labels of a composite add because the generator on a product is the sum of the generators.

#### The equations of chapter 1, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$ | any algebra with involution and state |
| joint labels; $\langle p(A,B)\rangle=\sum p(a_i,b_j)w_{ij}$ | commuting self-adjoint operators; finite dimension |
| weight of a set of values $\lVert E(B)\psi\rVert^2$ | one self-adjoint operator; the cited theorem |
| the number of levels up to $E$ is at most $d_m$ for $E<W_m$ | a cost bounded below by the weights; finite rank of the low weights |
| values $s,\dots,-s$; $s(s+1)$ | an irreducible action of the bracket in finite dimension |

**Domains of operators.** In finite dimension every operator is defined everywhere. For the unbounded operators of Appendix A.1 (Continuous and mixed spectra) the domains are the usual ones: twice weakly differentiable functions for the two products of III.01.C02.

#### Conditions and open points of chapter 1

**Conditional.** The following are conditional: finitely many levels below a threshold, on a cost (III.01.C01); a continuous and a mixed spectrum from one factorized action, in one model (III.01.C02); the ladder, on irreducibility in finite dimension (III.01.C03); and the projections and the generator of a scale action with integral exponents, on the composition law (III.01.C04).

**Representability alone.** The classes of quantum numbers — of matter, of spacetime, of coupling — are definitions; this chapter places the scale weights among them and derives nothing from the classification.

**Not shown.**
- A general classification of labels with each kind placed: occupations (chapter 5), channels, topological labels.
- Joint labels of commuting operators with continuous spectra, beyond the cited theorem.
- A continuous object for labels other than the two-valued one.
- Which representation, and of what size, a physical system carries: data, not deduced.

### A.2 Wave mechanics

**Results used.** The chapter uses the space of a state and the covariance (III.01.T01; Paper I, chapter 13), the spectral theorem and joint labels (III.01.K01, III.01.T02), the stationarity of an action functional (as in I.05.T06, with the variation carried out here), and the bridge to the second principle (I.02.T02).

**Premises of this chapter.**

- *(W1) The wave functional.* For a complex function $\psi$ of place and time,
$$S_\psi=\int\Big[\frac{ia}{2}\big(\psi^*\partial_t\psi-\psi\,\partial_t\psi^*\big)-b\,|\nabla\psi|^2-V|\psi|^2\Big]d^dx\,dt,$$
with two real constants $a>0$, $b>0$ and a real function $V$. It is one added functional, a constitutive choice. No relation between frequency and wave number is assumed, and no velocity is used.
- *(W2) The operator realization.* Position and momentum as elements $Q$, $P$ of an algebra with $[Q,P]=ia$, and an energy $H=P^2/2m+V(Q)$.
- *(W3) The potential*, for the statements on domains: measurable and independent of time, with $0\le V\le v$ almost everywhere.

**Constants.** $a$ is the *action constant*; in established notation it is $\hbar$. $m=a^2/2b$. Whether $a$ is one constant for all systems, and what its value is, depends on a correspondence of measurement and parameter that has not been derived.

**Known results.** The stationary wave equation is that of Schrödinger (1926a) and the equation with time that of Schrödinger (1926b). The unitary group of a self-adjoint generator is the theorem of Stone (1932); self-adjointness with a potential is treated in Kato (1951) and Reed and Simon (1975, 1980). The equations of the means (III.02.T05) are those of Ehrenfest (1927); the uncertainty relation (III.02.T07) is that of Heisenberg (1927) in the form of Robertson (1929) and, with the term of the real part, Schrödinger (1930); the pair of statistical equations of III.02.T08 is the form of Madelung (1927).

#### The wave equation

**III.02.C01 (Conditional theorem, the wave equation from the functional; under W1; formal in part).** *Conditions.* $\psi$ is once continuously differentiable in time and twice in space, and $V$ is continuous; for a measurable $V$ with $V$ and $V\lvert\psi\rvert^2$ locally integrable (then $V\psi$ is locally integrable too) and a wave with locally square-integrable first derivatives the equation holds in the weak sense, against smooth variations of compact support. $S_\psi$ is stationary under variations with vanishing boundary terms exactly when

$$ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi .$$

*Proof.* Treat $\psi^*$ and $\psi$ as independent. The change of the integrand under $\psi^*\to\psi^*+e$ is $e\,(ia\,\partial_t\psi+b\nabla^2\psi-V\psi)$ plus a time derivative and a divergence: for the first term, $\frac{ia}2(e\,\partial_t\psi-\psi\,\partial_te)=ia\,e\,\partial_t\psi-\partial_t(\frac{ia}2e\psi)$; for the second, $-b\nabla e\cdot\nabla\psi=b\,e\nabla^2\psi-b\nabla\cdot(e\nabla\psi)$. Conversely, if $\int e\,R=0$ for all smooth $e$ of compact support, with $R$ continuous, then $R=0$; independence of $\psi$ and $\psi^*$ means that both $e$ and $ie$ are used. ∎ *(Formal: `wave_action_variation`, `waveDensity_expansion`, `firstVariation_divergence_form`, `schrodinger_iff`, `mass_coefficient`, for values at a point; `wave_variations_determine_equation`, that $R=0$ when $\int e\,R=0$ for all $e$. The integral with its boundary terms, and the weak form for a measurable potential, are by hand.)*

With $a=\hbar$ and $b=\hbar^2/2m$ this is the Schrödinger equation of one scalar particle. It is an instance of the first principle: $ia\,\partial_t$ and $-b\,\nabla^2+V$ are two different actions on histories (on a history that does not depend on time the first gives zero, the second in general does not), and they agree exactly on the solutions.

**III.02.T02 (Theorem, the relation of frequency and wave number as a result; formal).** A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ with non-zero amplitude solves the equation with constant $V$ exactly when $a\omega=b|\mathbf k|^2+V$. With the readings $E=a\omega$, $\mathbf p=a\mathbf k$ and $V=0$: $E=|\mathbf p|^2/2m$. *(Formal: `mode_time_derivative`, `mode_space_derivative`, `mode_space_second_derivative`, `mode_solves_iff`, for the mode `planeMode` in any finite number of dimensions; `mode_dispersion`, `generators_on_mode`; `free_energy_momentum_general`, the last relation in any finite number of dimensions, and `free_energy_momentum`, in three; `free_mode_solves_iff`, that for $V=0$ a mode solves the equation exactly when $E=|\mathbf p|^2/2m$.)*

**III.02.T03 (Theorem, superposition; formal in part).** The equation is linear: sums and complex multiples of solutions are solutions. For $V=0$ every square-integrable initial function is a superposition $(2\pi)^{-d/2}\int\widehat\psi_0(\mathbf k)\,e^{i(\mathbf k\cdot\mathbf x-\omega(\mathbf k)t)}d\mathbf k$ of the modes of III.02.T02. *(Linearity is immediate; the second statement is the Fourier transform, cited. The integral converges in the mean, and for a general square-integrable $\psi_0$ the superposition is a solution in the weak sense, with all derivatives carried to the test function: the integrals over bounded sets of $\mathbf k$ are solutions and converge in the mean, uniformly in time.)* *(Formal, linearity: `wave_superposition_functions`, for functions with the derivatives of the equation, in any finite number of space dimensions; `schrodinger_superposition`, with the derivatives as values. The weak sense is by hand.)*

**III.02.T04 (Theorem, local conservation; formal).** Under W1, in which $a\ne0$ and $a$, $b$, $V$ are real, on solutions once continuously differentiable in time and twice in space,

$$\partial_t|\psi|^2+\nabla\cdot\mathbf j=0,\qquad\mathbf j=\frac{2b}{a}\,\mathrm{Im}\big(\psi^*\nabla\psi\big).$$

*Proof.* $ia\,\partial_t(\psi^*\psi)=\psi^*(-b\nabla^2\psi+V\psi)-\psi(-b\nabla^2\psi^*+V\psi^*)=-b\,\nabla\cdot(\psi^*\nabla\psi-\psi\nabla\psi^*)$. ∎ *(Formal: `local_conservation_functions`, the statement for functions in any finite number of space dimensions, with the derivatives of $|\psi|^2$ and of the components of $\mathbf j$; `schrodinger_continuity`, for derivations in one dimension; `flux_divergence`, `amplitude_conservation`, for values at a point.)*

#### The operator and the conservation of the norm

**III.02.C02 (Conditional theorem, the operator and its domain; under W3; formal in its abstract steps, with the spectral theorem cited).** On square-integrable functions of $\mathbb R^d$ let $H_0=-b\nabla^2$. The form $q[\psi]=b\int|\mathbf k|^2|\widehat\psi|^2d\mathbf k+\int V|\psi|^2d\mathbf x$ is closed, non-negative and densely defined; the form domain is the Sobolev space of order one; its operator is $H=H_0+V$ on the domain of $H_0$ (Appendix M.2 with $B=V$), self-adjoint, non-negative, and the only self-adjoint operator that represents $q$. *(Formal, for a form given by a continuous map with dense range: `form_identity`, `ham_mem`, `ham_val`, `ham_domain_iff`, `H_selfadjoint`; `R_positive`, `H_nonneg`, `ham_inner_real`, `ham_nonneg`, the non-negativity; `operator_unique`; `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg`, the bounded non-negative term: the equivalence of the two form norms, the completeness of the new form space and the sum of the operators; `operator_of_sum`, `ham_of_sum`, the sum with that completeness as a hypothesis. That the free form is closed with the Sobolev space as its domain, that its operator is $H_0$, and that multiplication by $V$ is a bounded non-negative operator are by hand.)*

*Remark (by hand).* The lower bound $0\le V$ is not needed: for a real measurable $V$ with $-v_0\le V\le v$ apply the statement to $V+v_0$; the generator is self-adjoint on the same domain, bounded below by $-v_0$, and the evolution changes by the phase $e^{itv_0/a}$.

*Beyond bounded potentials (known; not derived here).* The statement is proved here for a bounded non-negative potential (W3). For potentials that are unbounded but small relative to $H_0$ — bounded relative to it with relative bound below one, which includes the Coulomb potential in three dimensions — the sum $H_0+V$ is self-adjoint on the domain of $H_0$ by the theorem of Kato and Rellich, the Coulomb case being due to Kato (1951); see Reed and Simon (1975, 1980), vol. II. The theorems of this chapter that use only self-adjointness of $H$ then hold unchanged; no statement of this paper depends on that extension.

**III.02.T01 (Theorem, norm preservation under unitary evolution; formal in part).**

1. If $H$ is a symmetric linear map on an inner product space and $ia\,\dot\psi=H\psi$, $ia\,\dot\phi=H\phi$, then $\frac{d}{dt}\langle\phi,\psi\rangle=0$.
2. Under W3, $U(t)=e^{-itH/a}$ is a strongly continuous unitary group; for $\psi_0$ in the domain of $H$ the history $U(t)\psi_0$ stays in the domain, is differentiable and solves the wave equation; and $\lVert U(t)\psi_0\rVert=\lVert\psi_0\rVert$ for every square-integrable $\psi_0$.

*Proof.* (1) $\frac{d}{dt}\langle\phi,\psi\rangle=\langle\dot\phi,\psi\rangle+\langle\phi,\dot\psi\rangle=\frac{1}{ia}\big(-\langle H\phi,\psi\rangle+\langle\phi,H\psi\rangle\big)=0$, where the first sign comes from the conjugate linearity in the first argument. (2) is the theorem on the unitary group of a self-adjoint operator, applied to III.02.C02. ∎ *(Formal: `inner_product_conserved`, `inner_product_conserved_symmetric`, `inner_product_constant` for (1), with `inner_rate_zero`, the algebraic step; `norm_conserved_with_potential`. The unitary group: Teschl, Theorem 5.1, cited.)*

The statement separates three things: the inner product (from the state, III.01.T01); the symmetry of the generator, which gives (1); and self-adjointness, which is more than symmetry and is what gives the unitary group, and with it a solution for every initial vector in the domain of $H$. Integrating III.02.T04 over space gives the same conservation when the flux of the current through large spheres tends to zero.

#### Commutators, equations of motion and conservation

**III.02.T05 (Theorem, the commutation relations; formal).** *Conditions.* The means are those of a time-dependent state with $\dot\varphi_t(A)=\varphi_t(D_HA)$ on the algebra named; in the wave realization the means are assumed to exist and to be differentiable. In the wave realization, with $\hat p_j=-ia\,\partial_j$: $[\hat x_i,\hat p_j]=ia\,\delta_{ij}$, and coordinates commute among themselves, as do momenta. In an algebra with $[Q,P]=h$, $h$ commuting with $Q$ and $P$ (as a scalar does), and $H=cP^2+V(Q)$, $V$ a polynomial:

$$[Q,H]=2ch\,P,\qquad[P,H]=-h\,V'(Q).$$

With $D_HA=[A,H]/(ia)$, $h=ia$, $c=1/2m$: $D_HQ=P/m$ and $D_HP=-V'(Q)$; in any state the means obey $\frac{d}{dt}\langle Q\rangle=\langle P\rangle/m$, $\frac{d}{dt}\langle P\rangle=-\langle V'(Q)\rangle$.

*Proof.* $[Q,P^2]=[Q,P]P+P[Q,P]=2hP$; $[P,Q^{n+1}]=-(n+1)hQ^n$ by induction with the product rule of the commutator. ∎ *(Formal: `heisenberg_position`, `heisenberg_momentum_polynomial`, `ehrenfest_position`, `ehrenfest_momentum`, `canonical_sq`, `canonical_pow`, `canonical_polynomial` in an algebra with a scalar $h$; `canonical_pow_central`, `heisenberg_position_central`, `canonical_polynomial_central`, `heisenberg_momentum_central` for an element $h$ commuting with $Q$ and $P$; `canonical_commutator`, `commuting_pairs`, `commutator_H_x`, `commutator_H_p`, `ehrenfest_rates` for values at a point. In the wave realization, as statements on functions of any finite number of coordinates: `position_momentum_commutator_on_functions`, `coordinates_commute_on_functions`, `momenta_commute_on_functions`, the last for functions twice continuously differentiable at the point. `rate_of_position`, `rate_of_momentum`, the substitution $h=ia$, $c=1/2m$ in $D_H$; `equations_of_the_means`, the equations of the means, for a state at each time, where the rate of a mean enters by the condition above.)*

*The two sets of hypotheses.* The relations above are algebraic, for polynomial $V$; the evolution theorem III.02.C02 is for bounded $V$. A potential that satisfies both hypotheses is constant. For unbounded polynomial potentials — the oscillator, $V$ of degree two, is the main case — the algebraic relations hold but the evolution theorem proved here does not apply; the self-adjoint operator exists by the same form method for locally integrable $V\ge0$, a standard result that is cited and not proved here, and the equations of the means then hold on a suitable domain; neither is carried out in this paper.

These are the relations of Heisenberg and of Ehrenfest. The means obey the equations of chapter 5 of Paper II exactly when $\langle V'(Q)\rangle=V'(\langle Q\rangle)$, which holds for $V$ of degree at most two and not in general.

**III.02.T06 (Theorem, conservation; formal in part).** In a realization whose states separate the elements of the algebra (as for matrices), an observable $A$ without explicit dependence on time has a constant mean in every state exactly when $[A,H]=0$; for a self-adjoint unbounded $A$ the statement is: $U(t)$ keeps the domain of $A$ and every mean on it exactly when it keeps that domain and commutes with $A$ there (by polarization, the domain being dense). In particular the mean energy is constant. If $A$ commutes with $H$, the weights of its labels are constant (III.01.T02 (4)); for unbounded $A$ or $H$ this is read as: $U(t)$ keeps the domain of $A$ and commutes with $A$ there for every $t$, and then it commutes with the spectral projections of $A$. *(This follows from III.02.T05 with $D_H$ and is elementary.)* *(Formal: `pure_states_separate`, for the means in all vectors; `trace_pairing_separates`, for the pairing with all matrices; `mean_rate_pairing`, `constant_mean_iff_commute`, for matrices, the rate as a pairing and its vanishing for every matrix $\rho$; `matrix_states_separate`, `constant_mean_iff_commute_states`, `conserved_iff_commute_matrices`, for matrices, that the states separate and that the rate is zero in every state exactly when $[A,H]=0$; `mean_rate_derivative`, for matrices, the rate as the derivative of the mean; `conserved_iff_commute_of_separating`, the equivalence in every algebra whose states separate. `mean_constant_in_time_iff_commute`, for matrices, that the mean is constant in time in every state exactly when $[A,H]=0$; `mean_constant_of_commute`, for matrices, the constancy of the weights of the labels; `evolution_commutes_iff_generator_commutes`, in every complex Banach algebra, that an element commutes with the evolution at all times exactly when it commutes with the generator. `mean_constant_in_time_iff_commute_of_separating`, `mean_constant_in_time_iff_commute_states_separate`, that the mean is constant in time exactly when $[A,H]=0$, in every complex Banach algebra with a separating family of functionals, the states among them; `mean_constant_in_time_iff_commute_bounded`, the same for bounded operators on a Hilbert space of any dimension, $H$ self-adjoint, with the means in all vectors. By hand: the passage from the rate to a mean constant in time in an algebra without a complete norm, and unbounded $H$ or $A$, which need the unitary group of an unbounded operator.)*

#### The uncertainty relation and its domain

**III.02.T07 (Theorem, the uncertainty relation; formal in part).**

1. *In a state.* For self-adjoint $X$, $Y$ of an algebra and a state $\varphi$, with $\Gamma$ the covariance: $\Gamma(X,X)\,\Gamma(Y,Y)\ge(\mathrm{Re}\,\Gamma(X,Y))^2+\tfrac14|\varphi([X,Y])|^2$. If $[X,Y]=i\kappa$ then $\Gamma(X,X)\Gamma(Y,Y)\ge\kappa^2/4$.
2. *On the common domain.* Let $D_j$ be the square-integrable $\psi$ with $x_j\psi$ and $k_j\widehat\psi$ square-integrable. For every $\psi\in D_j$, with no smoothness or decay assumed beyond this,
$$\langle x_j\psi,\hat p_j\psi\rangle-\langle\hat p_j\psi,x_j\psi\rangle=ia\,\lVert\psi\rVert^2,\qquad\lVert(x_j-\alpha)\psi\rVert\,\lVert(\hat p_j-\beta)\psi\rVert\ge\frac a2\lVert\psi\rVert^2$$
for all real $\alpha$, $\beta$.

*Proof.* (1) $\Gamma$ is a positive semidefinite Hermitian form, so $|\Gamma(X,Y)|^2\le\Gamma(X,X)\Gamma(Y,Y)$; its imaginary part is $\varphi([X,Y])/2i$. (2) Given the identity, $a\lVert\psi\rVert^2=|2\,\mathrm{Im}\langle(x_j-\alpha)\psi,(\hat p_j-\beta)\psi\rangle|\le2\lVert(x_j-\alpha)\psi\rVert\lVert(\hat p_j-\beta)\psi\rVert$. The identity holds for smooth functions of compact support by one integration by parts, and extends to $D_j$ because such functions are dense in $D_j$ for the norm $\lVert\psi\rVert+\lVert x_j\psi\rVert+\lVert\hat p_j\psi\rVert$ (cut off with $\chi(x/R)$: $\hat p_j(\chi\psi)=\chi\,\hat p_j\psi-iaR^{-1}(\partial_j\chi)\psi$, so the cut-off functions converge in this norm; then convolve with a smooth kernel, which converges for functions of compact support). ∎ *(Formal: `robertson_schrodinger`, `canonical_uncertainty`, `canonical_bound`, `centred_bound` for (1); `position_momentum_identity_domain`, `commutator_form`, `vector_uncertainty`, `uncertainty_with_means` for (2).)*

Statement 1 is the inequality of Robertson and Schrödinger. The domain matters: the algebraic relation $[Q,P]=ia$ cannot hold for matrices of finite size (take the trace), nor for bounded operators on any space (from $[Q,P^n]=n\,ia\,P^{n-1}$ one gets $n\,a\lVert P^{n-1}\rVert\le2\lVert Q\rVert\lVert P\rVert\lVert P^{n-1}\rVert$ for all $n$, where $P^{n-1}\ne0$; and if $P^{n-1}=0$ for some $n\ge2$ the same identity gives $P^{n-2}=0$, and so on down to $1=0$; this is the theorem of Wintner (1947) and Wielandt (1949); formal in every normed algebra: `canonical_pow`, `no_bounded_canonical_pair`). Hence (1) with a canonical pair has content only in realizations with unbounded operators, such as that of (2), where the commutation relation holds as an identity of forms on the domain $D_j$ and the bound is proved on all of that domain.

**III.02.T11 (Theorem, a rate of place determined exactly excludes a finite spread of place; formal in part).** In this statement $V$ denotes the rate of place, not the potential of W1 to W3. Let $Q$ and $P$ be symmetric, and let $\psi$ be a normalized vector of their common domain with $\langle Q\psi,P\psi\rangle-\langle P\psi,Q\psi\rangle=ia$, the relation $[Q,P]=ia$ as an identity of forms; then $\Delta Q\,\Delta P\ge a/2$, by the argument of III.02.T07 (2).

1. For a branch with inertia $m>0$ and the rate $V=P/m$: $\Delta Q\,\Delta V\ge a/(2m)$.
2. For the square-root branch $E(P)=\sqrt{\varepsilon_0^2+c_*^2P^2}$ with a constant $c_*>0$, a rest reading $\varepsilon_0>0$ and the group rate $V(P)=dE/dP=c_*^2P/E(P)$, in the representation of square-integrable amplitudes of the momentum, with $Q=ia\,\partial_P$ on those whose weak derivative is square-integrable (a domain that multiplication by $V$ keeps, $V$ and $V'$ being bounded):
$$V'(P)=\frac{c_*^2}{E}-\frac{c_*^4P^2}{E^3}=\frac{c_*^2\varepsilon_0^2}{E(P)^3},\qquad[Q,V(P)]=ia\,V'(P),\qquad\Delta Q\,\Delta V\ge\frac a2\Big\langle\frac{c_*^2\varepsilon_0^2}{E^3}\Big\rangle .$$
3. $V'(P)>0$ for every $P$, so the right side of (2) is positive for every state of the domain. If the momenta of a family of states lie in a bounded set $|P|\le P_{\max}$, then $\Delta Q\,\Delta V\ge(a/2)\,c_*^2\varepsilon_0^2/E(P_{\max})^3$, and along such states $\Delta V\to0$ forces $\Delta Q\to\infty$; this includes the states near the momentum zero. $V$ is strictly increasing in $P$, so a rate determined exactly is a momentum determined exactly: no normalized state has the rate of place exactly determined, in particular exactly zero, together with a finite spread of place.
4. If $U$ is a linear isometric correspondence of two state spaces that carries the observable, $A'U\psi=UA\psi$ for $\psi$ in the domain of $A$, then $\lVert A'U\psi-\alpha\,U\psi\rVert=\lVert A\psi-\alpha\,\psi\rVert$ for every such $\psi$ and every scalar $\alpha$: the spread of a carried observable in the carried state is that of the original, and the bounds above are kept when both observables are carried.

*Proof.* (1) $\Delta V=\Delta P/m$. (2) In the momentum representation $Q=ia\,\partial_P$, and $Q(V\varphi)-V(Q\varphi)=ia\,V'\varphi$ by the product rule, which holds for the weak derivative because $V$ is smooth and $V$, $V'$ are bounded; since $Q$ is symmetric on the domain, $\langle Q\psi,V\psi\rangle-\langle V\psi,Q\psi\rangle=ia\langle V'\rangle$, and the bound follows from this identity as in III.02.T07 (2). (3) $E(P)\le E(P_{\max})$ on the set. (4) $U$ is linear and keeps the norm. ∎ *(Formal: `rate_uncertainty`, `no_exact_rate`, `group_rate_derivative`, `rate_commutator`, `rate_derivative_lower_bound`, `carried_spread`, with `vector_uncertainty`; `group_rate_strictMono`, that $V$ is strictly increasing in $P$; by hand are, in (2), that multiplication by $V$ keeps the domain, the commutator on amplitudes with only a weak derivative, and the form of the commutator in the state, $\langle V'\rangle$, by an integration by parts, and in (3) the mean of the lower bound over the state and the conclusion on a normalized state from the strict monotonicity of $V$. Program R01.)*

Without the bound on the momenta the second statement of (3), that $\Delta V\to0$ forces $\Delta Q\to\infty$, fails: packets of one width at growing momenta keep $\Delta Q$ while $\Delta V$ falls, because $V'$ tends to zero. The statement is for a branch with a rest reading; its meaning for the definition of a frame is discussed in Paper IV, chapter 1.

#### The statistical route

**III.02.T08 (Theorem, the two routes are equivalent; formal).** *Conditions.* Amplitude and phase are once continuously differentiable in time and twice in space where the amplitude is positive. Let $c$ be a real constant and $V$ a real function. Write $\psi=\rho\,e^{i\sigma}$ with real $\rho$, $\sigma$, and put

$$\mathcal C=\partial_t\rho+2c\,\partial_x\rho\,\partial_x\sigma+c\,\rho\,\partial_x^2\sigma,\qquad\mathcal H=\rho\,\partial_t\sigma+c\,\rho\,(\partial_x\sigma)^2+V\rho-c\,\partial_x^2\rho .$$

Then identically $i\,\partial_t\psi+c\,\partial_x^2\psi-V\psi=e^{i\sigma}(i\,\mathcal C-\mathcal H)$. Hence the wave equation holds exactly when $\mathcal C=0$ and $\mathcal H=0$. With $r=\rho^2$, $\sigma=s/a$, $c=b/a=a/2m$ and $V$ replaced by $V/a$ (the wave equation divided by $a$) these are

$$\partial_tr+\partial_x\Big(\frac{r\,\partial_xs}{m}\Big)=0,\qquad\partial_ts+\frac{(\partial_xs)^2}{2m}+V-\frac{a^2}{2m}\frac{\partial_x^2\rho}{\rho}=0 :$$

a continuity equation for a density and the Hamilton–Jacobi equation of II.04.T05 with one further term. The statement is in one space dimension, where $\psi\ne0$ and $\sigma$ is twice differentiable in $x$. *(Formal: `madelung`, `madelung_identity`, `continuity_density`, for derivations of a commutative ring; `madelung_identity_functions`, the identity for functions with derivatives in $x$ on the whole line; `amplitude_phase_parts`, `madelung_converse_pointwise`, `madelung_statistical_form`, in values at a point; `madelung_identity_on_region`, the identity and the equivalence for functions with derivatives in $x$ on an open set only, such as the region where the amplitude is positive; `madelung_statistical_functions`, the two displayed equations for functions, with the derivatives of $\rho^2$ and $\rho^2\partial_xs/m$ by the product rule.)*

This is the decomposition of Madelung. The further term is $-\frac{a^2}{2m}(\partial_xB+B^2)$ with $B=\partial_x\rho/\rho$; it is an instance of the second principle, $\mathcal L(X)+\mathcal R(X^2)=K$ with $X=B$, whose source $K=\frac{2m}{a^2}\big(\partial_ts+\frac{(\partial_xs)^2}{2m}+V\big)$ is given by the phase equation and depends on the phase, and so on the solution. The first equation is a statement about an ensemble; the second couples the phase to the shape of the density. Starting from the pair is the route from collective rules; starting from W1 is the route from one system. They give the same equation. The second equation of the pair already contains the term with $a^2$; the pair is the wave equation rewritten, not an independent derivation of it.

**III.02.T09 (Theorem, the kinetic term as two variances; formal in part).** At every point where $r>0$ and $r$ and $s$ are differentiable (almost every point of $\{r>0\}$ when $r$ and $s$ are locally absolutely continuous there), $a^2|\partial_x\psi|^2=r\,(\partial_xs)^2+\frac{a^2}4\frac{(\partial_xr)^2}{r}$. For an absolutely continuous density $r$ on the line with finite variance and finite $I_F$, where $I_F=\int(r')^2/r$ over the set $r>0$ ($r'=0$ almost everywhere where $r=0$), one has $\mathrm{Var}(Q)\cdot I_F\ge1$. This inequality follows from $1=-\int(x-\langle x\rangle)\,\partial_xr\,dx$ and the Cauchy–Schwarz inequality, which also gives $\int|x-\langle x\rangle|\,|r'|\,dx\le\sqrt{\mathrm{Var}(Q)\,I_F}$: the function $(x-\langle x\rangle)r$ is integrable with an integrable derivative, so it tends to zero at both ends and the integration by parts has no boundary term. It is the inequality of Cramér and Rao for a parameter of place. Suppose moreover that $s$ is locally absolutely continuous where $r>0$, with $\partial_xs$ square-integrable against $r$, so that $\psi$ is in the domain of $P$ and $\mathrm{Var}(P)=\mathrm{Var}_r(s')+a^2I_F/4$ (from $\langle P\rangle=\int r\,s'$ and $\langle P^2\rangle=\lVert P\psi\rVert^2=\int r\,s'^2+a^2I_F/4$, the second moment in the sense of the form; $\psi$ is continuous, vanishes where $r=0$, and is locally absolutely continuous on each interval of the set $r>0$, with a derivative that is square-integrable over all of them together, so it is locally absolutely continuous on the line, and its derivative vanishes almost everywhere where $r=0$). Then the bound $\mathrm{Var}(Q)\mathrm{Var}(P)\ge a^2/4$ follows. *(Formal: `kinetic_two_variances`, the pointwise identity, with `kinetic_decomposition`, `fisher_pointwise` for derivations; `cramer_rao`, the inequality in a state; `density_score_identity`, the identity $1=-\int(x-\langle x\rangle)\,\partial_xr\,dx$ for a density differentiable at every point, with $(x-\langle x\rangle)r$ and $(x-\langle x\rangle)\partial_xr$ integrable. That identity under the conditions stated here, the instance of the inequality for the density, the statement at almost every point, and the decomposition of $\mathrm{Var}(P)$ are by hand.)*

Thus, on the line and under the conditions of III.02.T09, the uncertainty relation follows in the statistical route from the inequality of Cramér and Rao for the density, with the same constant.

**III.02.T10 (Theorem, the stationary amplitude and the second principle; formal).** If $-b\,u''+Vu=Eu$ with $b\ne0$ and $u$ invertible, then $B=u'/u$ satisfies $B'+B^2=(V-E)/b$. *(Formal: `stationary_riccati`, for a derivation of a commutative ring; `stationary_riccati_pointwise`, at a point where $u$ is twice differentiable and not zero, with no condition on $V$ beyond its value there.)*

Here the source $K=(V-E)/b$ is given by the potential and a number $E$. For a given $E$ it is independent of $u$; for a bound state $E$ is itself restricted, by requiring $u$ to be square-integrable, to the levels of the energy, and in that sense the source is not given before the object.

#### The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $ia\,\partial_t\psi=-b\nabla^2\psi+V\psi$ | W1; variations with vanishing boundary terms |
| $H=H_0+V$ self-adjoint on the domain of $H_0$ | $V$ measurable, $0\le V\le v$ |
| $\lVert\psi(t)\rVert=\lVert\psi_0\rVert$ | every square-integrable $\psi_0$, under W3 |
| $[\hat x_i,\hat p_j]=ia\,\delta_{ij}$ | on functions with the needed derivatives; for $i=j$ as a form on $D_j$ |
| $\Delta x_j\,\Delta p_j\ge a/2$ | every $\psi\in D_j$ with $\lVert\psi\rVert=1$ |
| $\Delta Q\,\Delta V\ge a/(2m)$; $\Delta Q\,\Delta V\ge\tfrac a2\langle c_*^2\varepsilon_0^2/E^3\rangle$ | $Q$, $P$ symmetric, $[Q,P]=ia$ as a form in a normalized state of the common domain; $m>0$; $c_*>0$, $\varepsilon_0>0$; for the second, the representation $Q=ia\,\partial_P$ on square-integrable amplitudes with a square-integrable weak derivative |
| amplitude and phase equations | one space dimension; where $\rho\ne0$ and $\sigma$ is twice differentiable in $x$ |

**Data and uniqueness.** An initial function in the domain of $H$ fixes the solution for all times; for initial functions in the form domain the solution in the weak form is the only one with values in the form domain that is continuous into the square-integrable functions (by the argument of Appendix M.10 for III.07.C02). The pair $(\rho,\sigma)$ is defined only where $\psi\ne0$, and $\sigma$ up to multiples of $2\pi$: the phase factor is single-valued around a loop exactly when the circulation of $s$ is $2\pi a\,n$ with $n$ an integer.

#### Conditions and open points of chapter 2

**Conditional.** The wave equation is conditional on the functional W1 (III.02.C01); the operator and its unitary group are conditional on a bounded potential (III.02.C02).

**Representability alone.** This holds of the identification of $a$ with a universal constant.

**Not shown.**
- Unbounded potentials: the domain and self-adjointness are proved for bounded ones.
- The instantiation of the abstract formal statements to the operators of position and momentum in several dimensions is by hand, apart from their commutators on differentiable functions (III.02.T05).
- The functional W1 from the two principles: it is added.
- Several particles and spin: chapters 4, 5 and III.01.C03.

### A.3 Outcome weights and projection measurements

**Results used.** The chapter uses states and density matrices in finite dimension (III.01.T01; Paper I, chapter 15, whose statements are restated here, each marked with its identifier in Paper I; the covariance, I.13.T01) and the spectral theorem (III.01.K01).

**Premises of this chapter.**

- *(R1) Finite dimension; the trace realization.* A state is a positive semidefinite matrix $\rho$ of trace one, and the mean of $Q$ is $\mathrm{Tr}(\rho Q)$. Where several copies or a second object occur (III.03.T02, III.03.C02), the space of the whole is the tensor product, premise T2 of chapter 4, and the reduction to a part is that of III.04.D01.
- *(R2) The correspondence of weight and probability* (input; the Born correspondence): the weight of an outcome is its probability, the limit of its relative frequency in many trials. The realization R1 already contains the rule that $\mathrm{Tr}(\rho Q)$ is the mean of $Q$, which is the same correspondence in the form of expectations; what R2 adds is the reading of a single weight as a probability. It is used only where a statement speaks of frequencies of outcomes, and each such use is named.
- *(R3) The change of a state at an outcome is an operation* of the form $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. It is a proposal, not a derived statement.

**Known results.** The correspondence between weights and frequencies (III.03.I01) is that of Born (1926). The projection update is that of Lüders (1951), which for non-degenerate outcomes agrees with that of von Neumann (1932); operations given by families of operators are treated in Kraus (1983).

#### Preparation and readout

**III.03.D01 (Definition).** A *preparation* is a procedure that yields a state $\rho$. A *readout* with outcomes $j$ is a family of *effects* $E_j$, positive semidefinite matrices with $\sum_jE_j=1$; a *sharp* readout is one whose effects are self-adjoint projections. The *weight* of the outcome $j$ in the state $\rho$ is $p_j=\mathrm{Tr}(\rho E_j)$. The *expectation* of a self-adjoint $Q=\sum_jq_jP_j$ is $\mathrm{Tr}(\rho Q)=\sum_jq_j\,\mathrm{Tr}(\rho P_j)$.

#### The theorems on weights

**III.03.T01 (Theorem, the weights of a finite complete readout; restates I.15.T01, to which item 3 is added; formal).**

1. *Positivity.* $\mathrm{Tr}(\rho E)\ge0$ for $\rho\ge0$, $E\ge0$.
2. *Normalization.* For a complete family, $\sum_j\mathrm{Tr}(\rho E_j)=\mathrm{Tr}\,\rho=1$.
3. For a vector state $\psi$ and a projection $P$, the weight is a squared norm: $\mathrm{Tr}(\psi\psi^\dagger P)=\lVert P\psi\rVert^2$; for an orthonormal basis $e_j$, $p_j=|\langle e_j,\psi\rangle|^2$. Among the functions $f$ of the squared norm the identity is the only one that is non-negative, additive and has $f(1)=1$.
4. Self-adjoint projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\ne a$.

*Proof.* (1) With $E=B^\dagger B$, $\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)$, the trace of a positive semidefinite matrix. (2) Linearity of the trace. (3) $\psi^\dagger P\psi=\psi^\dagger P^\dagger P\psi$. A non-negative additive $f$ is non-decreasing, and with $f(1)=1$ additivity gives $f(x)=x$ for rational $x$, hence for every $x$. (4) $P_b=P_b\big(\sum_aP_a\big)P_b=P_b+\sum_{a\ne b}P_bP_aP_b$; each term of the sum is positive semidefinite and they add to zero, so each vanishes, and $P_bP_aP_b=(P_aP_b)^\dagger(P_aP_b)$. ∎ *(Formal: `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `effect_weight_cyclic`; `trace_vecMulVec_mul`, `projection_weight_squared_norm`, `basis_weight_squared_overlap`, `weight_is_squared_norm`, for item 3; `complete_projections_orthogonal`.)*

Positivity uses the positivity of the state and of the effect. Normalization uses completeness and the trace of the state. The inner product enters in (3). None of the four items uses any interpretation of the weights.

#### The correspondence with probability

**III.03.I01 (Input, the Born correspondence; restates I.15.I01).** The weight $p_j$ is the probability of the outcome $j$: its relative frequency in repeated trials on the same preparation.

**III.03.T02 (Theorem, repeated preparation; restates I.15.T02; formal).** Take $N$ copies of one normalized vector $\psi$ and an outcome with projection $P$, and put $p=\lVert P\psi\rVert^2$. Let $F_N$ be the mean of the $N$ projections, each acting on one copy. Then

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N},$$

and the squared norm of the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than $\delta>0$ is at most $p(1-p)/(N\delta^2)$.

*Proof.* The $N$ projections commute, each has mean $p$ and variance $p(1-p)$ in the product vector, and they are uncorrelated there; this is the variance of a mean of uncorrelated terms. The second statement is the inequality of Chebyshev for the joint labels of the $N$ projections. ∎ *(Formal: `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, for the sums; `frequency_deviation_norm` and `wrong_frequency_part_norm`, the two statements as norms in the product vector, a function of $N$ labels (`productVector`), with each projection acting on one copy (`actOnCopy`); `projection_parts`, that $\lVert P\psi\rVert^2=\langle\psi,P\psi\rangle$; `productVector_eq_sum_sectors` and `actOnCopy_sectorVector`, the parts of the product vector in which the outcome occurs on a given set of copies (`sectorVector`) and the frequency on each.)*

No probability is used. For $0<p<1$ the part with a wrong frequency has, at fixed tolerance, a squared norm that tends to zero with $N$ and is in general not zero at finite $N$. What must still be granted is a rule for small weights: for every fixed tolerance the frequency found lies within the tolerance of $p$ for all sufficiently large $N$; that is, the part with a wrong frequency, whose squared norm tends to zero, is not found in the limit. The rule is granted for this part and not for every part of small weight: each single sequence of outcomes also has a weight that tends to zero (for $0<p<1$), and one of them is found. The rule does not name the value of a probability, and it is more than a rule for the weight zero alone. For these preparations the rule is the correspondence of weight and frequency in another form: the input is separated from what is proved, the concentration of the weight, and is not removed; and the choice of the squared norm as the measure of what is negligible is itself where the correspondence enters. Statements of this kind are known (the frequency operator of Finkelstein (1963) and of Hartle (1968)). Moreover, the $N$ copies are prepared: the theorem does not obtain frequencies from the dynamics of one system. A derivation of the weight rule from wave dynamics alone is not claimed.

#### The update after an outcome

**III.03.T03 (Theorem, the projection update; restates I.15.T03; formal).** *(Proof: as for I.15.T03 of Paper I.)* For a sharp complete readout $P_a$:

1. $P_a\rho P_a$ is positive semidefinite with trace $\mathrm{Tr}(P_a\rho)$; where that weight is not zero, $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ is a state;
2. a repetition of the same outcome changes nothing, $P_a\rho_aP_a=\rho_a$;
3. another outcome is excluded, $P_b\rho_aP_b=0$ for $b\ne a$;
4. $\sum_aP_a\rho P_a$ is a state: the update when the outcome is not selected.

*(Formal: `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes`.)*

**III.03.C01 (Conditional theorem, the update singled out; under R3 and two conditions; restates I.15.C01; formal).** *(Proof: Appendix M.5.)* Let an outcome with projection $P$ be described by an operation $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. If (i) its total weight is $\mathrm{Tr}(P\rho)$ for every state and (ii) it leaves unchanged every state for which the outcome is certain (that is, $P\rho P=\rho$; formal with the two conditions required of states only, `update_unique_of_states`), then it is $\rho\mapsto P\rho P$.

*Proof.* (i) is $\sum_aK_a^\dagger K_a=P$; for $P=0$ every $K_a=0$ and the claim holds. Otherwise $K_a^\dagger K_a\le P$ and $K_a=K_aP$. By (ii), for a unit vector $\psi$ in the range of $P$, $\sum_aK_a\psi\psi^\dagger K_a^\dagger=\psi\psi^\dagger$, so each $K_a\psi$ is a multiple of $\psi$. A linear map for which every vector of a subspace is an eigenvector is a multiple of the identity there: $K_aP=c_aP$, with $\sum_a|c_a|^2=1$ by (i). ∎ *(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`.)*

This is the rule of Lüders, which for a projection of rank one agrees with that of von Neumann. For a projection of rank at least two, repeatability and exclusion alone do not single it out: $\rho\mapsto\mathrm{Tr}(P\rho)\,\tau$, with $\tau$ a fixed state on the range of $P$, is an operation with the same weights that excludes the other outcomes and is unchanged when it is applied again *(formal: `constant_update_is_operation`, `constant_update_properties`; `constant_update_differs`, that it is not $\rho\mapsto P\rho P$ when two different states lie on the range of $P$, which is so, by hand, for rank at least two)*. For rank one they do, since the only state for which the outcome is certain is $P$, so that with the weights given the result is $\mathrm{Tr}(P\rho)\,P=P\rho P$; condition (ii) then says only that the state $P$ is unchanged. Condition (ii) is close to the rule itself — it asks that a certain outcome change nothing — and is stated as a condition for that reason.

**III.03.C02 (Conditional theorem, the update from a coupling and a reduction; formal).** Let each level $i$ of the system be accompanied by the level $c(i)$ of a second object, so that the joint matrix has the entries $\rho_{ij}$ at the labels $(i,c(i))$, $(j,c(j))$. The part of the joint matrix with second label $a$, reduced to the system, is $P_a\rho P_a$, with $P_a$ the projection on the levels with $c(i)=a$. *(Formal: `coupled_selective_update`.)*

Thus the update is what remains of the system when the second object is found with the label $a$. Here condition (ii) is not needed; the coupling is the input instead, and the finding of the second object with a label is again an outcome. The regress is not removed by this statement, and it is not claimed that it is. The update without selection needs no such step: the reduction of the whole coupled matrix to the system is $\sum_aP_a\rho P_a$ *(formal: `nonselective_reduction`)*.

**What is assumed in this chapter.** The chapter assumes one input: that the weight $\mathrm{Tr}(P\rho)$ of an outcome is a probability (R2). It enters only where weights are read as frequencies. For the update it assumes that the change at an outcome is an operation (R3), that the trace of the result is the weight (condition (i)), and that a certain outcome changes nothing (condition (ii)); or, in place of these, the coupling of III.03.C02. Given these, the form of the update is a theorem, in which R2 is not used.

#### Two readings in time

**III.03.T04 (Theorem, the time average of the return amplitude; formal in part).** This statement is outside R1: it holds for a self-adjoint energy in any dimension, and in finite dimension the limit is never zero. For a self-adjoint energy and a unit vector $\psi$ with spectral measure $\mu_\psi$, a finite measure, the average over times $-T\le t\le T$ of $|\langle\psi,e^{-itH}\psi\rangle|^2$ (time in units with the action constant one) tends, as $T\to\infty$, to $\sum_\lambda\mu_\psi(\{\lambda\})^2$: the sum of the squared weights of the levels. It is zero exactly when $\psi$ has no weight on any level. *(Formal: `time_average_limit`, for the limit of the averaged kernel; for a finite measure on the line, `return_amplitude_double_integral`, `time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, the average of the squared amplitude and its limit as the mass of the diagonal; `diagonal_mass_zero_iff`, that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$ and is zero exactly when no single value has a weight. `diagonal_mass_eq_sum_sq`, that this integral is $\sum_\lambda\mu(\{\lambda\})^2$; `return_probability_average_tends_to_sum`, the limit as this sum; `sum_sq_atoms_pos_of_finite_support`, that the sum is positive for a non-zero measure carried by finitely many values. In finite dimension, for a self-adjoint matrix with the spectral measure `matrixSpectralMeasure`: `matrix_return_amplitude`, that the return amplitude is the amplitude of this measure; `matrixSpectralMeasure_carried`, that the measure is carried by the eigenvalues; `matrix_return_average_limit_pos`, the limit and that it is positive for $\psi\ne0$. In infinite dimension the spectral theorem is cited. The steps are these: $\lvert\langle\psi,e^{-itH}\psi\rangle\rvert^2=\iint e^{-it(\lambda-\lambda')}d\mu_\psi(\lambda)\,d\mu_\psi(\lambda')$ by the spectral theorem; its average over $[-T,T]$ has the kernel $\sin(T(\lambda-\lambda'))/(T(\lambda-\lambda'))$, bounded by one and tending to the indicator of the diagonal, so dominated convergence gives $\sum_\lambda\mu_\psi(\{\lambda\})^2$. This is the theorem of Wiener (Teschl (2009), Theorem 5.4).)*

A positive limit shows that the state has weight on levels; a zero limit shows that it has none. The limit does not distinguish the pure point type from the mixed type, and at a finite time the resolution in energy is expected to be of the order of the action constant over $T$ (an estimate, not proved here), so close levels or broadened lines alone cannot establish a continuous type.

**III.03.T05 (Theorem, the distance of a state from its evolved image; formal).** In finite dimension, for a self-adjoint $S$ and a unitary $U$: $\mathrm{Tr}\big[(S-USU^\dagger)^2\big]=2\,\mathrm{Tr}\,S^2-2\,\mathrm{Tr}(S\,USU^\dagger)$. For the projection of a unit vector $\psi$ this is $2-2|\langle\psi,U\psi\rangle|^2$; it does not depend on a phase of $U$. *(Formal: `projector_distance`; `projector_distance_rank_one`, the value for the projection of a unit vector; `conjugation_phase_independent`, `projector_distance_phase_independent`, the independence of a phase of $U$.)*

With $U=e^{-itH}$ the squared return amplitude of III.03.T04 is thus one minus half the squared distance between the prepared projection and its image at time $t$.

#### The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $p_j=\mathrm{Tr}(\rho E_j)\ge0$, $\sum_jp_j=1$ | finite dimension; a complete family of effects |
| $p_j$ is a frequency | the input R2 |
| $\lVert(F_N-p)\psi^{\otimes N}\rVert^2=p(1-p)/N$ | $N$ prepared copies; no probability used |
| $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | a sharp readout; non-zero weight |
| the update is $P\rho P$ | R3 with conditions (i), (ii); or a coupling as in III.03.C02 |

**Readouts that are not sharp.** For effects that are not projections the weights are those of III.03.T01, but the update is not fixed by the effect: different families $K_a$ with $K_a^\dagger K_a=E_a$ can give different updates. Nothing is claimed for them.

#### Conditions and open points of chapter 3

**Conditional.** Two statements are conditional: the update as the only operation with the given weight that leaves unchanged every state for which the outcome is certain (III.03.C01), and the update from a coupling (III.03.C02).

**Input.** The input is the Born correspondence (III.03.I01).

**Not shown.**
- The weight rule from wave dynamics alone; frequencies without prepared copies.
- Why the change at an outcome is an operation.
- Readouts in infinite dimension, beyond the projections of the cited spectral theorem.
- The update for readouts that are not sharp.

### A.4 Composite systems and entanglement

**Results used.** The chapter uses the trace realization and operations (chapter 3), the ladder of two-valued labels (III.01.C03), the criterion of reduction (I.16.T01), and the statements of Paper I, chapter 15, which are restated here, each marked with its identifier in Paper I.

**Premises of this chapter.**

- *(T1) Finite dimension.*
- *(T2) Composition by the tensor product.* The space of a composite of two distinguishable systems is the tensor product of their spaces; an observable $A$ of the first part acts as $A\otimes1$. This is a selected realization; it encodes the condition that observables of different parts commute.

**Known results.** The decomposition behind III.04.T03 is that of Schmidt (1907). The criterion of the partial transpose (III.04.T04) is due to Peres (1996) and Horodecki et al. (1996). The bound of III.04.T05 is that of Clauser et al. (1969), after Bell (1964); the largest value for operators is that of Cirel'son (1980). Operations and the reduced dynamics are treated in Kraus (1983).

#### Composition, pure and mixed states

**III.04.D01 (Definition).** A state of the composite is a positive semidefinite matrix $\rho$ of trace one on the product space. It is *pure* when $\rho=\psi\psi^\dagger$ for a unit vector, *mixed* otherwise; a *product* when $\rho=\rho_1\otimes\rho_2$; *separable* when it is a mixture $\sum_kw_k\,\sigma_k\otimes\tau_k$ of products of states with $w_k\ge0$, $\sum_kw_k=1$; *entangled* when it is not separable. The *reduced state* of the first part is $\mathrm{tr}_2\rho$, with $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$.

**III.04.T01 (Theorem, the restriction to a part; restates I.15.T05; formal).**

1. *Local expectations are kept:* $\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big)$ for every $A$ of the first part.
2. *Normalization and positivity:* $\mathrm{Tr}(\mathrm{tr}_2\rho)=\mathrm{Tr}\,\rho$, and $\mathrm{tr}_2\rho\ge0$ when $\rho\ge0$. The reduced matrix of a state is a state.
3. $\mathrm{tr}_2(A\otimes B)=\mathrm{Tr}(B)\,A$; the product of two states is a state.

*Proof.* Items (1) and (3) follow by writing out the sums. (2) $\mathrm{tr}_2\rho=\sum_kV_k\rho V_k^\dagger$ with $V_k$ the map that pairs the second factor with the basis vector $e_k$; each term is positive semidefinite. ∎ *(Formal: `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`.)*

The reduced state is the only matrix on the first part with property (1) for every $A$: two matrices with the same trace against every $A$ are equal *(formal, for their difference: `trace_pairing_separates`)*. Thus the restriction is forced by the requirement that it give the expectation of every observable of the part. It uses no outcome and no probability.

**III.04.X01 (Example: a pure whole with mixed parts; formal).** For $\psi=(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$ the reduced state of each part is $\tfrac12\cdot1$: the whole is pure and each part is mixed. *(Formal: `reduced_state_of_diagonal_pair`, `reduced_state_of_diagonal_pair_second`, the entries of the two reduced states; `diagonal_pair_unit_vector`, that $\psi$ is a unit vector; `half_identity_not_pure`, that $\tfrac12\cdot1$ is the projection of no vector.)*

#### Entanglement

**III.04.T02 (Theorem, product states are uncorrelated; restates part of I.15.T06; formal).** *(Proof: as for I.15.T06 of Paper I.)* If a state satisfies $\varphi(X^*Y)=\overline{\varphi(X)}\varphi(Y)$ then $\Gamma(X,Y)=0$; in a product vector state, observables of the two parts have zero covariance. *(Formal: `prodState_cov`, `cov_eq`.)*

**III.04.T03 (Theorem, the criterion for pure states; restates I.15.T07; formal).** A vector of two parts with coefficients $\psi_{ij}$ is a product $a_ib_j$ exactly when all its two-by-two minors vanish, $\psi_{ij}\psi_{kl}=\psi_{il}\psi_{kj}$; that is, when the matrix of coefficients has rank at most one. This holds for any finite dimensions of the two parts.

*Proof.* For a product these minors vanish. Conversely, if $\psi\ne0$ choose $\psi_{kl}\ne0$ and put $a_i=\psi_{il}$, $b_j=\psi_{kj}/\psi_{kl}$. ∎ *(Formal: `QuantumTheory.product_iff_minors`, the minors; `product_iff_rank_le_one`, the rank.)*

For a pure state the criterion decides entanglement in the sense of III.04.D01, because a pure state is separable exactly when its vector is a product (by hand). Let $\psi\psi^\dagger=\sum_kw_k\,\sigma_k\otimes\tau_k$ with a unit vector $\psi$, and let $w_k>0$. For $v$ orthogonal to $\psi$ all terms of $\sum_kw_k\langle v,(\sigma_k\otimes\tau_k)v\rangle=0$ are non-negative, so $(\sigma_k\otimes\tau_k)v=0$; a state that vanishes on the complement of $\psi$ is $\psi\psi^\dagger$. Hence $\sigma_k\otimes\tau_k=\psi\psi^\dagger$ has rank one, both factors have rank one, and $\psi$ is a product. The converse is immediate.

**III.04.T04 (Theorem, a necessary condition for mixed states; formal).** If $\rho$ is separable, its transpose in the second factor is positive semidefinite. *Proof.* $\big(\sum_kw_k\sigma_k\otimes\tau_k\big)^{T_2}=\sum_kw_k\sigma_k\otimes\tau_k^{\mathsf T}$, and the transpose of a positive semidefinite matrix is positive semidefinite. ∎ *(Restates the second half of I.15.T07. Formal: `separable_partialTranspose`. This is the criterion of the partial transpose.)*

The condition is necessary. It is sufficient only in the smallest dimensions, a known result that is not used or proved here. Hence the criterion of this chapter is complete for pure states only.

**III.04.T05 (Theorem, the bounds $2$ and $2\sqrt2$ on a combination of four correlations; restates part of I.15.T06; formal).** Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Then $C^2=4-[A_1,A_2][B_1,B_2]$. If the $A_i$ commute, every state satisfies $|\varphi(C)|\le2$. In the state of III.04.X01 with $A_1=\sigma_z$, $A_2=\sigma_x$, $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$: $\varphi(C)=14/5$. From the same identity, since $\lVert[A_1,A_2]\rVert\le2$ and $\lVert[B_1,B_2]\rVert\le2$, $C^2\le8$, so $|\varphi(C)|\le2\sqrt2$ for every state (the identity $(\sqrt2A_1-(B_1+B_2))^2+(\sqrt2A_2-(B_1-B_2))^2=8-2\sqrt2\,C$ is formal: `two_pairs_sharp_identity`); the value is reached with $B_{1,2}=(\sigma_z\pm\sigma_x)/\sqrt2$, and $14/5$ lies below it.

*Proof.* Expand $C^2$ using $A_i^2=B_j^2=1$ and the commutation of the two parts. If $[A_1,A_2]=0$ then $C^2=4$ and $\varphi(C)^2\le\varphi(C^2)$. For the vector, $\varphi(\sigma_z\otimes\sigma_z)=\varphi(\sigma_x\otimes\sigma_x)=1$ and $\varphi(\sigma_z\otimes\sigma_x)=0$, so $\varphi(A_1B_j)=4/5$ and $\varphi(A_2B_{1,2})=\pm3/5$. ∎ *(Formal: `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`; `chsh_selfadjoint`, that $C$ is self-adjoint; `chsh_matrix_upper`, `chsh_matrix_bound`, the bound $2\sqrt2$ for $\mathrm{Re}\,\mathrm{Tr}(\rho C)$, from `two_pairs_sharp_identity`; `chsh_value_fourteen_fifths`, `chsh_value_attained`, the two values; `mean_of_selfadjoint_real`, `state_mean_selfadjoint_real`, that the mean of $C$ is real; `commutator_norm_le_two`, `chsh_square_norm_le`, `chsh_square_le_eight`, the norms of the commutators, $C^2\le8$ and $|\varphi(C)|^2\le8$ for every state. `fourteen_fifths_lt_two_sqrt_two`, that $14/5<2\sqrt2$.)*

This is the inequality of Clauser, Horne, Shimony and Holt. In a product vector state the mean of $C$ is $a_1(b_1+b_2)+a_2(b_1-b_2)$ with the means $a_i$, $b_j$ of modulus at most one (III.04.T02), which is at most two in modulus; by convexity the same holds for separable states *(formal: `product_state_mean`, `unit_observable_mean`, `product_state_chsh`, for every product of two states; `separable_state_chsh`, for the mixtures; `product_state_correlation_bound`, `separable_correlation_bound`, the bounds on the expressions)*. A value above two is therefore a witness of entanglement, and of the failure of any description in which the four readings have values together.

#### A part in contact with another: open systems

**III.04.T06 (Theorem, operations and reduced dynamics; restates I.15.T05 (4) and, in its first part, I.15.C01; formal).** *(Proof: as for I.15.T05 of Paper I.)*

1. For any matrices $K_a$, $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ preserves positive semidefiniteness; it preserves the trace when $\sum_aK_a^\dagger K_a=1$.
2. For a unitary $U$ on the product space and states $\rho$, $\sigma$ of the two parts, $\mathrm{tr}_2\big(U(\rho\otimes\sigma)U^\dagger\big)$ is a state of the first part.

*(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `reduced_dynamics_state`.)*

The reduced evolution of (2) is of the form (1) when $\sigma$ is fixed: with $\sigma=\sum_ks_k|k\rangle\langle k|$, the operators are $K_{lk}=\sqrt{s_k}\,\langle l|U|k\rangle$, the partial matrix elements of $U$ in the second factor *(formal, in a basis in which $\sigma$ is diagonal: `reduced_dynamics_kraus`)*. It is in general not unitary and does not compose: the reduced state at a later time is not a function of the reduced state at an earlier one unless the fibres of the reduction are respected (I.16.T01). An *open system* in this paper is a part described in this way; its further laws need further conditions, which are those of chapter 9.

**III.04.T07 (Theorem, restriction compared with compression; formal).** The time is in units in which the action constant is one. For a self-adjoint $H$ and a self-adjoint projection $P$: if $P$ commutes with $H$, the part of the evolution on the range of $P$ is the evolution generated by $PHP$ there. If it does not, $e^{-itPHP}$ and $Pe^{-itH}P$ differ on the range of $P$ at some time: equality for all $t$ would give, at second order in $t$, $PH^2P=(PHP)^2$, that is $\lVert(1-P)HP\psi\rVert=0$ for all $\psi$, and $P$ would commute with $H$. The argument is for bounded $H$. *(Formal, for the powers and the second order: `compression_powers`, `compression_second_order`; for matrices, `compression_commutes_of_second_order`, that the equality at second order makes $P$ commute with $H$, and `compression_commutes_bounded`, the same for bounded operators; `compression_evolution_of_commute`, the first sentence for the exponentials; `compression_second_order_of_evolutions`, the second order from the equality at all $t$; `compression_differs_at_some_time`, that the two differ at some time when $P$ does not commute with $H$.)*

A subsystem in the sense of a reducing subspace keeps its own closed evolution; a subspace that is not reducing does not.

#### Weights of total labels

**III.04.C01 (Conditional theorem; for systems carrying the labels of III.01.C03; formal).** For $N$ systems with generators $J^{(i)}$, those of different systems commuting (they act on different factors, T2), and $J=\sum_iJ^{(i)}$, the projection on a total label is a polynomial in the invariant $C=J^2$: for two candidate values $c_0\ne c_1$ with $(C-c_0)(C-c_1)=0$, $P_0=(C-c_1)/(c_0-c_1)$ is a projection on which $C$ has the value $c_0$. The weight of a total label in a state is constant under a common rotation of all the systems. For two two-component systems, $C$ has the values $0$ and $2$, and the weight of the total label one is $\tfrac34+\tfrac14\langle\boldsymbol\sigma^{(1)}\cdot\boldsymbol\sigma^{(2)}\rangle$. *(Formal: `interpolation_projector`, `common_rotation_keeps_weight`, `weight_rate`; `block_second_moment`, the expansion of $C$; `weight_two_spins`, the relation of the two weights to one averaged reading; `two_spin_invariant`, for two two-component systems, $C(C-2)=0$ and the projection on the label one; `total_label_projectors`, any finite number of candidate values; `invariant_commutes_generators`, `common_rotation_commutes_invariant`, that $C$ and every polynomial in it commute with the generators and with $e^{-i\theta\,u\cdot J}$. `total_generators_brackets`, that the total generators have the brackets of III.01.C03; `common_rotation_is_product`, that the product of the rotations of the single systems is $e^{-i\theta\,u\cdot J}$; `mean_constant_of_commute`, that the mean of a matrix commuting with $u\cdot J$ is unchanged by this rotation; `two_spin_values_occur`, that both values $0$ and $2$ occur; `two_spin_weight_in_state`, the mean of the projection in a state.)*

#### The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$ | finite dimension; any state |
| product exactly when the two-by-two minors of the coefficients $\psi_{ij}$ vanish | pure states; any finite dimensions |
| the partial transpose of a separable state is positive | necessary only |
| $\lvert\varphi(C)\rvert\le2$ | commuting $A_1$, $A_2$; each $A_i$ commuting with each $B_j$; self-adjoint, squares one |
| the reduced dynamics is a state | a joint unitary evolution of a product state |

#### Conditions and open points of chapter 4

**Conditional.** All statements are conditional on finite dimension and on composition by the tensor product. The statement on the weights of total labels is conditional, in addition, on the labels of III.01.C03 (III.04.C01).

**Not shown.**
- Infinite dimension.
- A necessary and sufficient criterion of entanglement for mixed states in arbitrary finite dimension (a negative eigenvalue of the partial transpose is sufficient, by III.04.T04).
- Laws for the reduced dynamics beyond its being a state: chapter 9.
- Identical systems: chapter 5.

### A.5 Exchange symmetry and exclusion

**Results used.** The chapter uses composition by the tensor product (chapter 4, T2) and joint labels (III.01.T02).

**Premises of this chapter.**

- *(X1) A state of $n$ identical systems* with one-particle labels in a set of $k$ modes is a function of $n$ labels (a vector of the $n$-fold tensor product).
- *(X2) Exchange keeps the ray.* Exchanging two systems of one kind multiplies the state by a number. This is a condition proposed here.
- *(X3) The sector of a kind of system* (input): which of the two sectors of III.05.T01 a kind of system occupies. It is not derived.

The systems with symmetric states are called bosons and those with antisymmetric states fermions; the two are treated separately throughout.

**Known results.** The two sectors and their occupation statistics are those of Bose (1924), Einstein (1924), Fermi (1926) and Dirac (1926); the operators on the sum of the sectors are those of Fock (1932). That two fermions do not occupy one mode is the rule of Pauli (1925).

#### The two sectors

**III.05.T01 (Theorem, only two sectors under X2; formal).** In any representation of the permutations of $n$ objects, a non-zero vector that every exchange of two objects multiplies by a number is multiplied by $+1$ by all exchanges or by $-1$ by all.

*Proof.* An exchange squares to the identity, so its number is $\pm1$. Any two exchanges are conjugate by a permutation, and conjugation does not change the number by which a common eigenvector of all exchanges is multiplied: if $\tau'=\pi\tau\pi^{-1}$ and $\pi$ is a product of exchanges, $\pi v=\pm v$, so, by $\tau'v=\pi\tau\pi^{-1}v$, the vector is multiplied by the number of $\tau$. For a kind of system whose states form a linear space, both signs cannot occur: the sum of a symmetric and an antisymmetric vector is not multiplied by a number. ∎ *(Formal: `exchange_sector`.)*

Representations in which exchange does not keep the ray are excluded by X2. They are not shown to be impossible.

**III.05.T02 (Theorem, the occupancy rule of the antisymmetric sector; formal).** A function of $n$ labels that changes sign under the exchange of two of its arguments vanishes whenever those two labels are equal. In the antisymmetric sector no mode is occupied twice; in the symmetric sector there is no such restriction.

*Proof.* $f(\dots,i,\dots,i,\dots)=-f(\dots,i,\dots,i,\dots)$. ∎ *(Formal: `antisymmetric_vanishes_on_repeated`; for the symmetric sector, `symmetric_function_on_repeated`.)*

This is the exclusion principle of Pauli, here a theorem once the sector is chosen. The choice of sector for a kind of system is X3; the connection of that choice with the label of III.01.C03 is not derived.

**III.05.T03 (Theorem, the sizes of the two sectors; formal in part).** For $n$ systems in $k$ modes the symmetric sector has dimension $\binom{n+k-1}{n}$ and the antisymmetric sector $\binom kn$: the numbers of occupation patterns $(n_1,\dots,n_k)$ with total $n$, with occupations unrestricted or restricted to $0$ and $1$. *(Formal: `symmetric_sector_count`, `antisymmetric_sector_count`, the numbers of multisets and of sets; that these are the dimensions of the sectors is proved by hand.)*

Thus the *occupation numbers* $(n_1,\dots,n_k)$ together, where $n_j$ is the number of systems in the mode $j$, are a complete label of a basis of each sector: the symmetrized, or antisymmetrized, product vectors, one for each admitted pattern, are non-zero, have disjoint supports and span the sector. Identical systems are described by the number in each mode, not by an assignment of individual systems to modes.

#### A variable number of particles: fermions

**III.05.T04 (Theorem, the operators of the antisymmetric sector; formal in part).** The antisymmetric sectors for all $n$ together are the exterior algebra of the space of modes. Let $b_i^\dagger$ be multiplication by the $i$-th basis vector and $b_i$ contraction with the $i$-th coordinate. Then, for any number of modes,

$$\{b_i,b_j^\dagger\}=\delta_{ij},\qquad\{b_i,b_j\}=0,\qquad\{b_i^\dagger,b_j^\dagger\}=0,\qquad(b_i^\dagger)^2=0 .$$

The number operators $N_j=b_j^\dagger b_j$ are commuting projections with the occupation $n_j\in\{0,1\}$ as their value.

*Proof.* Multiplication by a vector squares to zero in the exterior algebra, which gives the third and fourth relations; contraction is an antiderivation, $b_i(e_j\wedge x)=\delta_{ij}x-e_j\wedge b_ix$, which is the first; contractions anticommute. $N_j^2=b_j^\dagger(1-b_j^\dagger b_j)b_j=N_j$. ∎ *(Formal: `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`, `fock_create_twice`, `number_elements`; for two modes also `car_two_modes`; `number_values`, that a projection has no value other than $0$ and $1$; `number_selfadjoint`, that $b^\dagger b$ is self-adjoint where $b^\dagger$ is the adjoint of $b$; `number_value_is_occupation`, `fock_number_value`, that the value of $N_j$ on a product of basis vectors is the occupation. That multiplication is the adjoint of contraction, and the identification of the exterior algebra with antisymmetric functions are by hand.)*

#### A variable number of particles: bosons

**III.05.T05 (Theorem, the operators of one symmetric mode and of several; formal).** On the space with basis $|n\rangle$, $n=0,1,2,\dots$, let $a|n\rangle=\sqrt n\,|n-1\rangle$ and $a^\dagger|n\rangle=\sqrt{n+1}\,|n+1\rangle$. Then $[a,a^\dagger]=1$ and $a^\dagger a|n\rangle=n|n\rangle$. For any finite number of modes there is a family $a_i$ with $[a_i,a_j^\dagger]=\delta_{ij}$ and $[a_i,a_j]=0$. *(Formal: `ccr_same`, `number_apply`, for the modes; `canonical_pair`, `exists_canonical_family`, `ccr_distinct`, `lower_commute`, for pairs with $[X_i,Y_j]=2i\,\delta_{ij}$; `lowerMode`, `raiseMode`, the operators for any number of modes, as maps on all functions of the occupations, those with finitely many non-zero components included, with `mode_number_apply`, `mode_commutator_same`, `mode_commutator_distinct`, and `exists_bosonic_family`, all the relations together.)*

These operators are unbounded: they are defined on vectors with finitely many non-zero components, and the relation $[a,a^\dagger]=1$ holds there. No such relation holds for bounded operators on any space (III.02.T07, the remark).

**III.05.T06 (Theorem, both sectors by one construction; formal in part).** On functions of $n$ labels put $(a_if)(x')=f(i,x')$ and $(a_j^\dagger g)(x)=\sum_m\varepsilon^m\,\delta(j,x_m)\,g(x\text{ without }x_m)$, positions counted from zero ($a_i$ is zero on functions of no labels), with $\varepsilon=+1$ in the symmetric and $-1$ in the antisymmetric sector. Then $a_j^\dagger$ maps the sector of $n-1$ labels into that of $n$, and

$$a_ia_j=\varepsilon\,a_ja_i,\qquad a_i^\dagger a_j^\dagger=\varepsilon\,a_j^\dagger a_i^\dagger,\qquad a_ia_j^\dagger-\varepsilon\,a_j^\dagger a_i=\delta_{ij}.$$

Here $a_j^\dagger$ is a notation: for the plain inner product of functions it is $n$ times the adjoint of $a_j$ on the sector of $n$ labels. *(Formal, the third relation on functions of at least one label and the first on a sector: `lower_raise`, `lower_lower`; for $\varepsilon=-1$ on the exterior algebra: `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`.)*

*Proof.* That $a_j^\dagger g$ lies in the sector: exchanging the positions $p$, $p+1$ exchanges the terms $m=p$ and $m=p+1$, with a factor $\varepsilon$, and the other terms acquire the factor $\varepsilon$ from $g$. The first relation is the symmetry of $f$ in its first two arguments; the second follows in the same way: removing two entries in the opposite order shifts one position by one, which gives the factor $\varepsilon$. For the third, $(a_ia_j^\dagger g)(x')=\sum_m\varepsilon^m\delta(j,x_m)g(\dots)$ over the positions of $(i,x')$: the term $m=0$ is $\delta_{ij}\,g(x')$, and the terms $m\ge1$ are $\varepsilon$ times those of $(a_j^\dagger a_ig)(x')$, the positions in $x'$ being shifted by one. ∎ *(Verified for both signs up to three modes and three particles by a program in exact arithmetic (Appendix R).)*

Thus the commutators of the bosonic operators and the anticommutators of the fermionic operators follow in the same way from the exchange symmetry and the given maps; the symmetry alone does not fix the normalization of the maps. With $a_i$ on functions of $n$ labels multiplied by $\sqrt n$, and $a_j^\dagger$ into functions of $n$ labels divided by $\sqrt n$, the two are adjoint to each other, the relations are kept, and for $\varepsilon=1$ they are the operators of III.05.T05.

#### Occupation statistics

**III.05.T07 (Theorem, sums over occupations; formal).** For finitely many modes $a$ with ratios $0\le r_a<1$:

$$\sum_{(n_a)}\prod_ar_a^{n_a}=\prod_a\frac1{1-r_a};\qquad\text{with occupations restricted to }0,1:\ \prod_a(1+r_a),$$

the second with no condition on the $r_a$. For one mode with unrestricted occupation and weights $(1-r)r^n$: $\langle N\rangle=r/(1-r)$ and $\mathrm{Var}\,N=\langle N\rangle(1+\langle N\rangle)$. With occupation $0$ or $1$ and weights in the ratio $1:r$, $r\ge0$: $\langle N\rangle=r/(1+r)$ and $\mathrm{Var}\,N=\langle N\rangle(1-\langle N\rangle)$. With $r=e^{-x}$ the two means are $1/(e^x-1)$ and $1/(e^x+1)$. *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `mean_occupation`, `grand_fermi_occupation`, `occupation_exp`; `two_mode_free_closed`, the first sum for two modes; `restricted_occupation_sum`, the second sum; `bose_second_moment`, `bose_occupation_variance`, `fermi_occupation_variance`, the variances; `occupation_sum_product`, the first sum for any finite number of modes; `fermi_occupation_ratio`, the formulas for occupation $0$ or $1$ written in $r$.)*

The weights $r^n$ are those of chapter 8; here they are a given family. The two cases differ only in the range of the occupation.

#### The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| occupations $0$ or $1$ | the antisymmetric sector |
| $\{b_i,b_j^\dagger\}=\delta_{ij}$ | the exterior algebra; any number of modes; bounded operators |
| $[a_i,a_j^\dagger]=\delta_{ij}$ | vectors with finitely many components; finitely many modes |
| $\sum\prod r_a^{n_a}=\prod(1-r_a)^{-1}$ | $0\le r_a<1$; finitely many modes |

**Infinitely many modes.** The sums and products then need convergence: the product is finite when $\sum_ar_a$ is. The operators are then those of the realizations of chapters 6, 7 and 10.

#### Conditions and open points of chapter 5

**Input.** The input is the sector that a kind of system occupies (X3).

**Not shown.**
- The sector from another property of the system (a connection of the label of III.01.C03 with statistics).
- Sectors in which exchange does not keep the ray.
- The second relation of III.05.T06 for general $\varepsilon$, and that $a_j^\dagger$ keeps the sector, as formal statements; a formal proof of the identification of the exterior algebra with antisymmetric functions ($e_{i_1}\wedge\dots\wedge e_{i_n}\mapsto(n!)^{-1/2}\sum_\pi\mathrm{sgn}(\pi)\,e_{i_{\pi(1)}}\otimes\dots\otimes e_{i_{\pi(n)}}$).
- Interacting fermions: the interacting results of chapters 7 and 10 are for bosons only.

### A.6 Scalar and gauge fields

**Results used.** The chapter uses, for Appendix A.6 (The free equations on a configuration of the spacetime–scale model), the reduction to a configuration of the spacetime–scale model with its phase (I.11.T02, I.10.T01), the two configurations with their reciprocal law (II.03.T06, II.03.T07) and one constant for all directions (II.02.C04). It uses the operators of modes (III.05.T04, III.05.T05), the reconstruction of an action functional from a closed response (I.04.T06, I.05.T06), whose steps are carried out here for the responses F2 and F5, the identities of a field strength (I.07.T03), and, for comparison, the relation of the hyperbolic kinematics (II.02.T05) and the charged wave (II.07.C01).

**Premises of this chapter.** The premises are selected realizations.

- *(F1) Modes.* A field is expanded in mode functions $u_j$, with one pair of operators for each mode.
- *(F2) The scalar response.* $\alpha_\phi(v)=\int v\,\big(-(\Box+\mu^2)\phi\big)\,d^4x$, with $\Box=\partial_t^2-\nabla^2$ in units in which the characteristic constant is one.
- *(F3) The first-order relations.* Elements $\gamma^\mu$ of an algebra with $\gamma^\mu\gamma^\nu+\gamma^\nu\gamma^\mu=2\eta^{\mu\nu}$ with $\eta=\mathrm{diag}(1,-1,-1,-1)$, supplied, not derived.
- *(F4) A connection.* Elements $A_\mu$ of an algebra with commuting derivations $\partial_\mu$, and $D_\mu=\partial_\mu+A_\mu$ on fields; on a field strength, and on every quantity that transforms by conjugation, the variation of the connection included, $D_\mu F=\partial_\mu F+[A_\mu,F]$.
- *(F5) The linear constitutive response of the gauge field,* $F/g^2$, with a constant coupling $g\ne0$, and a symmetric, bilinear, non-degenerate pairing $\langle\cdot,\cdot\rangle$ of field strengths that is unchanged by conjugation, compatible with the derivations, $\partial_\mu\langle X,Y\rangle=\langle\partial_\mu X,Y\rangle+\langle X,\partial_\mu Y\rangle$, and whose sign is fixed by convention.

**Known results.** The field strength as a commutator of covariant derivatives and the quadratic gauge action (III.06.T03, III.06.C03) are those of Yang and Mills (1954); the equation of the free scalar field is that of Klein (1926) and Gordon (1926), and its first-order factorization that of Dirac (1928).

#### Modes and field operators

**III.06.T01 (Theorem, the commutator of a field operator; formal in part).** *Conditions.* For finitely many modes the identity holds pointwise. For a complete orthonormal family the kernel is $\delta_{xy}$ on a space of sequences; on $L^2(\mathbb R^d)$ it is not a function and the statement is meant after smearing with test functions. For bosonic mode operators and $\Psi(x)=\sum_ju_j(x)\,a_j$:

$$[\Psi(x),\Psi^\dagger(y)]=\sum_ju_j(x)\,\overline{u_j(y)}=:K(x,y).$$

For orthonormal modes $K$ is Hermitian and reproduces itself under integration: it is the kernel of the projection on the span of the modes. *(Formal: `ccr_same`, `ccr_distinct`, `lower_commute`, `field_commutator_kernel`, `kernel_is_projection`, `kernel_hermitian`, `kernel_integral`, the commutator for two modes; the kernel for finitely many modes, for finite sums and for an integral; `field_commutator_finite`, the commutator for any finite number of modes; `kernel_projects_on_span`, `kernel_annihilates_orthogonal`, the projection on the span, on a finite set of points; `kernel_integral_apply`, `kernel_projects_on_span_integral`, `kernel_annihilates_orthogonal_integral`, the same for an integral. The statements for a complete family, on a space of sequences and after smearing, are by hand.)*

For a complete orthonormal family of modes on $L^2(\mathbb R^d)$ the kernel is that of the identity, which is not a function: the field at a point is then not an operator, and fields are smeared with test functions. Products of field operators are taken on the vectors with finitely many particles.

**III.06.T02 (Theorem, a cut-off of the occupations loses the commutator; formal).** With finitely many modes and occupations cut off at a finite value the operators are finite matrices, the commutator of any two has trace zero, and no commutator equals the identity. *(Formal: `cutoff_commutator_trace`, `commutator_trace_zero_ne_one`.)*

Hence unbounded occupations are needed for the bosonic relations. This is a condition on the representation; in this paper the occupations are unbounded.

#### The free equation of second order

**III.06.C01 (Conditional theorem, the scalar action and its equation; under F2; formal in one step).** The response of F2 is symmetric on fields of compact support. Its radial integral is

$$S[\phi]=\tfrac12\int\big(\partial_\nu\phi\,\partial^\nu\phi-\mu^2\phi^2\big)\,d^4x,$$

and variations vanishing on the boundary give $(\Box+\mu^2)\phi=0$. A mode $e^{i(\mathbf k\cdot\mathbf x-\omega t)}$ solves it exactly when $\omega^2=\mu^2+|\mathbf k|^2$.

*Proof.* Symmetry: $\int v\,\Box\phi=\int\phi\,\Box v$ by two integrations by parts. The radial integral of a linear symmetric response is half its value on the pair $(\phi,\phi)$: $S=\tfrac12\alpha_\phi(\phi)=-\tfrac12\int\phi(\Box+\mu^2)\phi$, and one integration by parts gives the displayed form. ∎ *(Formal: `wave_operator_symmetric`, one integration by parts in one direction; the symmetry, by integrating twice in each direction, and the remaining steps are proved by hand.)*

This is the Klein–Gordon equation. Its relation of frequency and wave number is that of II.02.T05 with $\omega_0=\mu$ and unit constant; this is the hyperbolic branch of the kinematics, which appears here as the equation of a free field.

#### The free equation of first order

**III.06.C02 (Conditional theorem, the factorization; under F3; formal).** *Conditions.* The matrices are constant and commute with the derivatives, the mass is a constant scalar, and the fields are smooth, so that the partial derivatives commute. With $\Gamma=\gamma^\nu\partial_\nu$: $\Gamma^2=\Box$, and

$$(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2).$$

A solution of $(i\Gamma-\mu)\psi=0$ satisfies $(\Box+\mu^2)\psi=0$ in each component.

*Proof.* $\Gamma^2=\tfrac12(\gamma^\mu\gamma^\nu+\gamma^\nu\gamma^\mu)\partial_\mu\partial_\nu=\eta^{\mu\nu}\partial_\mu\partial_\nu$, since the derivatives commute. Expanding the product gives the second relation. ∎ *(Formal: `clifford_square`, `clifford_commuting`, `first_order_factorization`, `dirac_implies_second_order`; `first_order_solution_second_order`, the consequence for a solution, for linear operators with $\Gamma^2=\Box$ on a space of fields. `gamma_derivative_squared`, that $\Gamma$ formed with the partial derivatives of functions with several components (`gammaDerivative`) satisfies $\Gamma^2=\eta^{\mu\nu}\partial_\mu\partial_\nu$ on functions twice continuously differentiable at the point. For $\Gamma$ and $\Box$ as linear maps of the space of smooth functions with several components (`smoothFields`, `gammaOperator`, `boxOperator`), on which the partial derivatives commute: $\Gamma^2=\Box$, `gamma_operator_squared`; the factorization, `factorization_on_smooth_fields`; the consequence for a smooth solution, at every point, `smooth_first_order_solution_second_order`.)*

This is the factorization of Dirac. The converse fails: the second-order equation by itself selects neither the elements $\gamma^\mu$, nor the number of components, nor a first-order equation, nor a statistics. The relations F3 are supplied.

#### Gauge structures

**III.06.T03 (Theorem, the field strength as a commutator; an identity; formal).** Under F4, for every $\psi$:

$$[D_\mu,D_\nu]\psi=F_{\mu\nu}\psi,\qquad F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu+[A_\mu,A_\nu].$$

Under a gauge transformation $D'_\mu=UD_\mu U^{-1}$: $F'_{\mu\nu}=UF_{\mu\nu}U^{-1}$.

*Proof.* Antisymmetrize

$$D_\mu D_\nu\psi=\partial_\mu\partial_\nu\psi+(\partial_\mu A_\nu)\psi+A_\nu\partial_\mu\psi+A_\mu\partial_\nu\psi+A_\mu A_\nu\psi .$$

$UD_\mu U^{-1}UD_\nu U^{-1}=UD_\mu D_\nu U^{-1}$. By the product rule $D'_\mu=\partial_\mu+A'_\mu$ with $A'_\mu=UA_\mu U^{-1}-(\partial_\mu U)U^{-1}$, so that $F'_{\mu\nu}$ is formed from $A'$ as $F_{\mu\nu}$ is from $A$; here $\partial_\mu\partial_\nu U=\partial_\nu\partial_\mu U$ is used, the derivations of F4 commuting. ∎ *(Formal: `curvature_from_commutator`, for $\psi$ in the algebra of the potentials; `curvature_from_commutator_module`, for fields with values in another space; `curvature_conjugation`, and `field_strength_gauge_transform`, that $[D'_\mu,D'_\nu]\psi=(UF_{\mu\nu}U^{-1})\psi$. `transformed_covariant_derivative`, that $D'_\mu=\partial_\mu+A'_\mu$; `field_strength_of_transformed_potential`, that the field strength formed from $A'$ is $UF_{\mu\nu}U^{-1}$, for derivations that commute on $U$.)*

These are identities: they hold for every connection, with no equation assumed. For commuting $A_\mu$ the last term vanishes and $F$ is the field strength of chapter 6 of Paper II, with its two identities. The covariant derivative of II.07.C01 is the case of one component.

**III.06.C03 (Conditional theorem, the quadratic gauge action and its equation; under F4, F5 and the conditions stated; formal in two steps).** *Conditions, for the variation and the equation.* The connection and its variations are smooth functions on a region of spacetime with values in the algebra, the indices are raised with the constant $\eta$ of F3, and the pairing is taken at each point. The integral $\int\partial_\mu h\,d^4x$ vanishes for every smooth scalar function $h$ of compact support, as it does for the coordinate derivatives; this does not follow from F4 and F5 for derivations in general. The invariance of the pairing is used in its infinitesimal form, $\langle[A,X],Y\rangle+\langle X,[A,Y]\rangle=0$. For the linear response $F/g^2$ the radial integral in the space of field strengths is $\langle F,F\rangle/2g^2$ for each independent component; the independent components are the pairs $\mu<\nu$, each counted twice in the sum over all $\mu$, $\nu$; hence

$$S=\frac1{4g^2}\int\langle F_{\mu\nu},F^{\mu\nu}\rangle\,d^4x .$$

With $\delta F_{\mu\nu}=D_\mu\delta A_\nu-D_\nu\delta A_\mu$ and one integration by parts, variations of compact support give $D_\mu F^{\mu\nu}=0$.

*Proof.* $\delta S=\tfrac1{g^2}\int\langle D_\mu\delta A_\nu,F^{\mu\nu}\rangle=-\tfrac1{g^2}\int\langle\delta A_\nu,D_\mu F^{\mu\nu}\rangle$, since $\partial_\mu\langle X,Y\rangle=\langle D_\mu X,Y\rangle+\langle X,D_\mu Y\rangle$ by the compatibility of the pairing with the derivations and its invariance, and the integral of the left side vanishes for $X$ of compact support; non-degeneracy gives the equation. ∎ *(Formal: `radial_density`, `density_pairs`. The variation and the equation are derived by hand.)*

This is the action of Yang and Mills with its equation. The equation is dynamical: it holds for stationary connections. The constitutive choice F5 has to be justified separately; the coupling $g$ is not identified with any coupling of the models of chapter 7.

#### The free equations on a configuration of the spacetime–scale model

The free equations of Appendix A.6 (The free equation of second order) and Appendix A.6 (The free equation of first order) use the quadratic form $p_t^2-|\mathbf p|^2$ on phase covectors and a representation of its Clifford relations. Here the form is that of a configuration of the geometry with a scale dimension, the scale-dependent form of the deformation theory (Paper I, the part before chapter 10, and chapter 11), called here the spacetime–scale model. On a stationary configuration $s=f(x)$ with clock rate $N_f$ and spatial metric $q_f$ (I.11.T02), and with one constant $c_*>0$ for all directions (II.02.C04), put

$$G_f=c_*^2N_f^2\,dt^2-q_f,\qquad w_f=\sqrt{|\det G_f|},\qquad Q_f(p)=G_f^{\alpha\beta}p_\alpha p_\beta .$$

The two configurations of II.03.T06 are used: the flat reference $s=0$ and the static family $s=f_m$, $f_m(r)=2\sqrt{2m(r-2m)}$, with $A=1-2m/r$, on which the square of the clock rate is $A$ and the spatial metric is $A^{-1}dr^2+r^2d\Omega^2$.

**III.06.C04 (Conditional theorem, the scalar equation on a configuration; under F2 with the form of the configuration; formal in part).** The functional $S_f[\phi]=\tfrac12\int w_f\big(G_f^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi-\mu^2\phi^2\big)$ is stationary at a field $\phi$ of class $C^2$, with $w_f$ and $G_f^{\alpha\beta}$ of class $C^1$, for variations of compact support exactly when

$$w_f^{-1}\partial_\alpha\big(w_fG_f^{\alpha\beta}\partial_\beta\phi\big)+\mu^2\phi=0 .$$

On $s=0$, in Cartesian coordinates, $w_f=c_*$ and the equation is $(c_*^{-2}\partial_t^2-\Delta+\mu^2)\phi=0$, which with $c_*=1$ is III.06.C01. On $s=f_m$ the form has the diagonal entries $c_*^2A$, $-A^{-1}$, $-r^2$, $-r^2\sin^2\vartheta$, $w_f=c_*r^2\sin\vartheta$ (in the chart $r>2m$, $0<\vartheta<\pi$), and

$$\Big[\frac{1}{c_*^2A}\partial_t^2-\frac1{r^2}\partial_r\big(r^2A\,\partial_r\big)-\frac1{r^2}\Delta_{S^2}+\mu^2\Big]\phi=0 .$$

*Proof.* $\delta S_f[v]=\int w_f\big(G_f^{\alpha\beta}\partial_\alpha v\,\partial_\beta\phi-\mu^2v\phi\big)=-\int v\,\big[\partial_\alpha(w_fG_f^{\alpha\beta}\partial_\beta\phi)+w_f\mu^2\phi\big]$, by integration by parts with the variation vanishing at the boundary. The two forms follow by substitution. ∎ *(Formal: `weighted_parts`, the step of variation in one variable; `static_density`, `static_form_reciprocal`, `static_scalar_coefficients`, the coefficients of the static form. The assembly in four variables is by hand. Program R01.)*

**III.06.C05 (Conditional theorem, the symbol of the first-order equation on a configuration; under F3; formal in part).** If $\gamma^a$ satisfy $\gamma^a\gamma^b+\gamma^b\gamma^a=2\eta^{ab}$ and $\gamma_f^\alpha=e_a{}^\alpha\gamma^a$ in a frame of $G_f$ (a diagonal frame suffices for the two configurations), then for every covector $p$

$$\big(\gamma_f^\alpha p_\alpha\big)^2=Q_f(p)\,I .$$

On the static form, with the coframe $(c_*\sqrt A\,dt,\ dr/\sqrt A,\ r\,d\vartheta,\ r\sin\vartheta\,d\varphi)$, $Q_f(p)=p_t^2/(c_*^2A)-A\,p_r^2-p_\vartheta^2/r^2-p_\varphi^2/(r^2\sin^2\vartheta)$, the quadratic form of the scalar operator of III.06.C04, and the first-order equation with the connection of this coframe is

$$\Big[\frac{i\gamma^0}{c_*\sqrt A}\partial_t+i\gamma^1\sqrt A\Big(\partial_r+\frac1r+\frac{A'}{4A}\Big)+\frac{i\gamma^2}{r}\Big(\partial_\vartheta+\tfrac12\cot\vartheta\Big)+\frac{i\gamma^3}{r\sin\vartheta}\partial_\varphi-\mu\Big]\psi=0 .$$

The terms $1/r+A'/(4A)$ and $\tfrac12\cot\vartheta$, multiplied by the factors $\sqrt A$ and $1/r$ that stand before their brackets, are half the divergences of the radial and of the polar frame vector, $\tfrac12w_f^{-1}\partial_\mu(w_fe_a{}^\mu)$. The connection is the torsion-free metric connection, $de^a+\omega^a{}_b\wedge e^b=0$, with $\nabla_\mu=\partial_\mu+\tfrac14\omega_{bc\mu}\gamma^b\gamma^c$ on the components; its contraction $\tfrac14\gamma^a\omega_{bca}\gamma^b\gamma^c$ is half the divergence of each frame vector times its $\gamma^a$, together with a part totally antisymmetric in the three indices, and that part vanishes for a diagonal coframe, for which $e^a\wedge de^a=0$. On $s=0$, in the Cartesian frame and with $c_*=1$, the equation is III.06.C02. On each configuration the temporal and radial part of $Q_f$ is the form preserved by the dual of the reciprocal action of scale (II.03.T07): the form of the kinematic branch in the temporal and radial part, the principal symbol of the scalar equation up to its sign and the square of the Clifford symbol are one form.

*Proof.* $(\gamma_f^\alpha p_\alpha)^2=\tfrac12\{\gamma_f^\alpha,\gamma_f^\beta\}p_\alpha p_\beta=e_a{}^\alpha e_b{}^\beta\eta^{ab}p_\alpha p_\beta=G_f^{\alpha\beta}p_\alpha p_\beta$. ∎ *(Formal: `clifford_square`, `frame_clifford_square`, the symbol in a diagonal frame; `static_connection_coefficient`, the coefficient $A'/(4A)$. The equation with its connection terms is by hand. Program R01.)*

**III.06.T04 (Theorem, the phase factor of a scale mode on a configuration; formal).** For the phase $d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x-\kappa\,ds$ of the model (I.10.T01), a mode $e^{i\kappa s}$ restricted to a configuration carries the factor $e^{i\kappa f}$, and

$$\partial_\alpha\big(e^{i\kappa f}\phi\big)=e^{i\kappa f}\big(\partial_\alpha\phi+i\kappa\,\partial_\alpha f\,\phi\big).$$

*(Formal: `phase_factor_derivative`. Program R01.)* For one mode this is a change of phase; two modes compared coherently carry the relative factor $e^{i(\kappa_1-\kappa_2)f}$, which has no counterpart on the flat form.

The quadratic form and its Clifford representation, which the free equations use, are thus those of a configuration of the model, and the same construction gives the equations on the flat reference and on the static gravitational family. The discussion is in Paper IV, chapter 1.

#### The equations of chapter 6, with their domains and conditions

| Relation | Kind | Domain and condition |
|---|---|---|
| $[\Psi(x),\Psi^\dagger(y)]=K(x,y)$ | identity of the representation | bosonic modes; finite-particle vectors |
| $(\Box+\mu^2)\phi=0$ | dynamics | F2; variations vanishing on the boundary |
| $(i\Gamma+\mu)(i\Gamma-\mu)=-(\Box+\mu^2)$ | identity | F3 |
| $[D_\mu,D_\nu]=F_{\mu\nu}$; $F'=UFU^{-1}$ | identity | every connection |
| $D_\mu F^{\mu\nu}=0$ | dynamics | F4, F5 with the conditions of III.06.C03; no sources |
| the scalar and the first-order equation on a configuration (III.06.C04, III.06.C05) | dynamics | F2, F3 with the form of the configuration; for the first-order equation the torsion-free metric connection; on the static family $r>2m>0$ |

**Units.** The characteristic constant and the action constant are one in Appendix A.6 (Modes and field operators) to Appendix A.6 (Gauge structures), where $\mu$ is a frequency at rest; in Appendix A.6 (The free equations on a configuration of the spacetime–scale model) $c_*$ is written and $\mu$ is the frequency at rest divided by $c_*$.

#### Conditions and open points of chapter 6

**Conditional.** The equations on a configuration of the spacetime–scale model are conditional on F2 and F3 with the form of the configuration, the first-order equation also on the choice of the torsion-free metric connection of the frame (III.06.C04, III.06.C05). The scalar action and its equation are conditional on the response F2 (III.06.C01), the factorization on the relations F3 (III.06.C02), and the quadratic gauge action with its equation on the response F5 and the conditions stated with it (III.06.C03).

**Representability alone.** Each of F1 to F5 is a selection; none is derived from the two principles.

**Not shown.**
- The quantized free field as operators on a space with infinitely many modes, with its domains: only the mode algebra and the kernel are given.
- The scalar action beyond one integration by parts, and the gauge equation, as formal statements.
- Sources for the gauge field; the coupling of the first-order field to a gauge connection.
- The relations F3 and the statistics of the first-order field from anything more basic.

### A.7 Bosons with contact interactions

**Results used.** The chapter uses the bosonic operators (III.05.T05), the closed form and its operator (III.02.C02, in its abstract steps), and the spectral theorem and the unitary group (III.01.K01; cited).

**Premises of this chapter.** The premises are the selected realizations stated below.

- *(N1) Two modes with addition energies.* The energy needed to add a particle to the mode $j$ depends on the occupations: $r_1(n,m)$, $r_2(n,m)$.
- *(N2) The cross response* $r_1=\epsilon_1+g_{12}m$, $r_2=\epsilon_2+g_{21}n$: a selection.
- *(N3) The phase rule* with the action constant $\hbar>0$: a selection.
- *(N4) The continuum data.* Dimension $d\ge1$; finitely many bosonic species; the one-particle energy $h_0=\epsilon+\kappa(-\Delta)^s$ with $\epsilon\ge0$, $\kappa>0$ and $s$ a positive integer; bounded non-negative contact terms in which up to $p$ particles meet at a point; and in each sector of $n$ particles a bounded non-negative self-adjoint collective term $B_n$.

**The spaces and the forms, written out.** The sector of $n$ particles is the space $\mathcal F_n$ of square-integrable functions of $n$ points of $\mathbb R^d$, with values in the internal indices of the species, symmetric under exchange of the particles; the full space is the sum of the sectors, with the sum of their inner products, and its vectors with finitely many non-zero components are the vectors with finitely many particles. For smooth $\psi\in\mathcal F_n$ (and by continuity on the form domain, III.07.C01) let $T_{r,n}\psi(x,Y)$ be $\psi$ with its first $r$ points set equal to $x$, $Y$ standing for the other $n-r$ points. The forms are

$$\begin{aligned}q_{0,n}[\psi]&=n\epsilon\lVert\psi\rVert^2+\kappa\sum_{j=1}^n\int|k_j|^{2s}|\widehat\psi(k)|^2dk,\\q_{r,n}[\psi]&=\binom nr\int dx\,dY\,\big\langle T_{r,n}\psi(x,Y),\,(W_r(x)\otimes I)\,T_{r,n}\psi(x,Y)\big\rangle,\end{aligned}$$

$$q_n=q_{0,n}+\sum_{r=2}^{\min(p,n)}q_{r,n},$$

with each $W_r$ a measurable, essentially bounded function whose values are positive semidefinite matrices on the internal indices of $r$ particles, and the form of the sector without particles equal to zero. The factor $\binom nr$ is the number of groups of $r$ particles: $r$ annihilations at a point $x$ applied to $\psi$ give $\sqrt{n!/(n-r)!}\,T_{r,n}\psi(x,Y)$. The smeared operators of chapter 10 are $(a(f)\psi)_{n-1}(Y)=\sqrt n\int\bar f(x)\,\psi_n(x,Y)\,dx$ and its adjoint on vectors with finitely many particles.

The results are for bosons. Nothing here is claimed for fermions.

**Known results.** The closed form and its unique self-adjoint generator (III.07.C02) are obtained by the representation theorem for closed non-negative forms (Reed and Simon (1975, 1980), vol. I, Theorem VIII.15); the unitary evolution is then given by the theorem of Stone (1932).

#### Two modes

**III.07.T02 (Theorem, the energy from addition energies; formal).**

1. If the energy $E_{nm}$ depends on the occupations only, then $r_1(n,m)+r_2(n+1,m)=r_2(n,m)+r_1(n,m+1)$.
2. Conversely this closure is sufficient on non-negative occupations: the sum of the increments along any monotone path depends on its end point only.
3. Under N2 closure holds exactly when $g_{12}=g_{21}=:g$, and then, with $E_{00}=0$,
$$E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm,\qquad H=\epsilon_1N_1+\epsilon_2N_2+g\,N_1N_2 .$$
4. For $\epsilon_1,\epsilon_2,g\ge0$ the energy is non-negative; for $g<0$ it is unbounded below along $n=m$.

*Proof.* (1) Both sides are $E_{n+1,m+1}-E_{nm}$. (2) Two monotone paths with the same ends differ by a sequence of exchanges of two adjacent steps, each of which the closure leaves unchanged. (3) $\epsilon_1+g_{12}m+\epsilon_2+g_{21}(n+1)=\epsilon_2+g_{21}n+\epsilon_1+g_{12}(m+1)$ exactly when $g_{21}=g_{12}$; sum the increments along the path first in $n$, then in $m$. ∎ *(Formal: `endpoint_energy_gives_closure`, `closure_gives_endpoint_energy`, `closure_gives_reciprocity`, `energy_from_increments`, `energy_unbounded_below`, `path_independent`, `closure_iff_reciprocity`, `energy_unique_from_increments`, `energy_bounded_below`, `energy_formula`.)*

Closure is the condition of Paper I, chapter 4, that a response be the difference of a function, here in a discrete form. It holds also for $g=0$ and does not force a coupling.

**III.07.T01 (Theorem, the two-mode generator and its evolution; formal).** On the domain $\{c:\sum_{n,m}E_{nm}^2|c_{nm}|^2<\infty\}$ the diagonal operator $H$ is self-adjoint. $U(t)|n,m\rangle=e^{-iE_{nm}t/\hbar}|n,m\rangle$ satisfies $U(t+s)=U(t)U(s)$, preserves $\sum|c_{nm}|^2$, is strongly continuous, and on the domain $i\hbar\,\dot c=Hc$ at every time.

*Proof.* A multiplication operator by a real sequence on its maximal domain is self-adjoint: it is symmetric, and if $\sum_{n,m}\bar d_{nm}E_{nm}c_{nm}$ is bounded by a multiple of $\lVert c\rVert$ for all $c$ of finite support then $E\,d$ is square-summable. The rest is read from the phases. ∎ *(Formal: `diagonal_selfadjoint`, `phase_group_law`, `phase_norm`, `phase_strongly_continuous`, `phase_equation_every_time`, on components; as statements on $U(t)$ (`diagonalEvolution`) on square-summable sequences, with the constant $\hbar$: `diagonalEvolution_add`, `diagonalEvolution_zero`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`, the group law, the norm and the continuity at every time; `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt`, that $U(t)$ keeps the domain, commutes with $H$ there, and gives the equation at every time.)*

**III.07.T03 (Theorem, the two principles in the model; formal).** The first principle is realized by two different actions on histories, $i\hbar\,\partial_t$ and $H$, agreeing on the solutions. With $X=-iH/\hbar$, which does not depend on the time ($X'=0$), on the domain of $H^2$: $X'+X^2=-H^2/\hbar^2$. *(Formal: `distinct_actions`, for the fact that the two actions are different; `quadratic_relation_on_domain`, the relation $X^2=-H^2/\hbar^2$ on the domain of $H^2$, for the constant $X$.)*

The source $-H^2/\hbar^2$ is here defined from the generator; by the test stated in Appendix A.0 this is a remark on form, which by itself predicts nothing.

#### The continuum: contact terms

The figure below gives the least order admitted by the criterion. It illustrates the statement that follows.

<!-- figure: contact_criterion -->

**III.07.C01 (Conditional theorem, the criterion $2s>d(p-1)$; under N4 without collective terms; formal in its inequalities).** *Conditions.* $T_{r,n}$ is defined on smooth rapidly decreasing symmetric functions and extended by continuity (Appendix M.3 and M.10); it is not defined on arbitrary square-integrable functions. For $2\le r\le\min(p,n)$ and $2s>d(r-1)$ there is a constant $C_{n,r}$ with

$$\lVert T_{r,n}\psi\rVert^2\le C_{n,r}\big(\lVert\psi\rVert^2+q_{0,n}[\psi]\big),$$

where $q_{0,n}$ is the form of the free energy. Hence for $2s>d(p-1)$ the form $q_n$ with contact terms is closed and non-negative on the form domain of $q_{0,n}$, its norm is equivalent to that of the symmetric Sobolev space of order $s$, and smooth symmetric functions of compact support are dense.

*Proof (the steps).* The set where $r$ points of $\mathbb R^d$ coincide is a subspace of codimension $c=d(r-1)$. The Fourier transform of the restriction to it is the integral of $\widehat\psi$ over the $c$ transverse frequencies $\xi$. By the weighted Cauchy–Schwarz inequality, $|\int f\,d\xi|^2\le\int w^{-1}d\xi\cdot\int w|f|^2d\xi$ with $w=(1+|\xi|^2)^s$, and $\int_{\mathbb R^c}(1+|\xi|^2)^{-s}d\xi<\infty$ exactly when $2s>c$. For integer $s\ge1$ the comparison $(1+\sum_ja_j)^s\le(n+1)^{s-1}(1+\sum_ja_j^s)$ relates the weight to the free form. ∎ *(Formal: `weighted_cauchy_schwarz`, `weight_integrable_iff`, `weight_comparison`, `weight_comparison_lower`. The Fourier transform of the restriction, the extension by continuity, the density of smooth functions and the assembly on the sectors are carried out by hand in Appendix M.3 and M.10, since Mathlib has no space of symmetric functions of several points.)*

*Remark.* The comparison $(1+\sum_ja_j)^s\le(n+1)^{s-1}(1+\sum_ja_j^s)$ is the convexity of $t\mapsto t^s$ and holds for every real $s\ge1$ *(formal: `weight_comparison_real`)*; the other steps do not use that $s$ is an integer, so the estimate holds with N4 read for real $s\ge1$ (by hand).

**III.07.X01 (Example: where the criterion places the cases; formal in part).** For $d=1$, $p=2$, $s=1$ one has $c=1<2$, and the case satisfies the criterion. For $d=3$, $p=2$ the criterion $2s>3$ requires, for integer $s$, that $s\ge2$: a kinetic term of fourth order in the derivatives. For $d=2$, $p=2$, $s=1$ one has $c=2s$, and the integral diverges logarithmically. The contact of two particles in three dimensions with a second-order kinetic term is outside what is proved. *(Formal, for the three cases: `weight_integrable_iff`, `cases_of_the_criterion`, `criterion_cases`, `border_integral_log`.)*

#### The generator and the evolution on the full space

**III.07.C02 (Conditional theorem, the contact branch; under N4; the abstract steps formal, the spectral theorem cited).** For $2s>d(p-1)$:

1. the sum over sectors $q=\bigoplus_nq_n$ is a densely defined, closed, non-negative form;
2. there is exactly one self-adjoint non-negative $H$ with this form, and it maps each sector into itself (the form is a sum over sectors, so the conservation of the number of particles is built into the model, not derived);
3. $U(t)=e^{-itH/\hbar}$ is a strongly continuous unitary group; it solves $i\hbar\dot\psi=H\psi$ on the domain and in the weak form on the form domain; solutions are unique among functions with values in the form domain that are continuous in the norm of the space (Appendix M.10; for $v$ in the domain of $H$ the difference quotient of $U(t)v$ converges in norm and $q(U(t)v,\phi)=\langle HU(t)v,\phi\rangle$).

*(Formal: `form_identity`, `ham_mem`, `ham_val`, `operator_unique`, `H_selfadjoint`, `R_positive`, `H_nonneg`, `ham_inner_real`, `ham_nonneg`, for the passage from a closed form to its operator; `strong_unique`, for differentiable solutions with values in the domain. The sum over sectors, the invariance of each sector and the weak form are by hand. The unitary group is given by the cited theorem. Proof: Appendix M.2 and M.10.)*

#### Local and collective terms together

**III.07.C03 (Conditional theorem, coexistence; under the hypotheses of III.07.C02, with the collective terms of N4; formal in its abstract steps).** With $\widetilde q_n=q_n+\langle\psi,B_n\psi\rangle$:

1. $\lVert\psi\rVert^2+q_n[\psi]\le\lVert\psi\rVert^2+\widetilde q_n[\psi]\le(1+\lVert B_n\rVert)\big(\lVert\psi\rVert^2+q_n[\psi]\big)$: the form norms are equivalent in each sector;
2. $\widetilde q$ has a unique self-adjoint operator $\widetilde H$, with the same domain as $H$ in each sector and $\widetilde H_n=H_n+B_n$;
3. statements 1 to 3 of III.07.C02 hold for $\widetilde q$, $\widetilde H$, $\widetilde U$.

No commutation relation between $H_n$ and $B_n$ is used. *(Proof: Appendix M.2 and M.10. Formal: `form_norms_comparable`, `form_norms_equivalent`, the equivalence of the form norms; `new_form_space_complete`, `ham_of_sum_nonneg`, the completeness of the new form space and the sum of the operators; `operator_of_sum`, `ham_of_sum`, the sum with that completeness as a hypothesis; `form_identity`, `operator_unique`. The use on the sectors, the sum over sectors and item 3 are by hand.)*

The bounds $\lVert B_n\rVert$ may grow with $n$; nothing uniform in $n$ is used, and the full domain of $\widetilde q$ may be smaller than that of $q$.

**III.07.T04 (Theorem, the two terms need not commute; formal).** For bounded $A$, $B$: if $e^{t(A+B)}=e^{tA}e^{tB}$ for all $t$, then $AB=BA$. *(Formal: `factorization_forces_commuting` for bounded $A$, $B$; `product_group_forces_commuting` for the groups.)* For the unbounded local term the statement is used in its form for unitary groups: if $\widetilde U(t)=U(t)W(t)$ for all $t$ with $U$, $W$ the groups of the two terms, then $U(t)$ and $W(s)$ commute for all $s$, $t$.

Hence, when the evolutions of the local and the collective term do not commute, the evolution of their sum is not at all times the product of their evolutions: applying one evolution after the other does not give the evolution of the sum. Neither term is required in every system; some $B_n$ may vanish.

#### The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$ self-adjoint | two modes; the maximal domain |
| $\lVert T_{r,n}\psi\rVert^2\le C(\lVert\psi\rVert^2+q_{0,n}[\psi])$ | $2s>d(r-1)$ |
| unique self-adjoint $H$; unitary $U(t)$ | $2s>d(p-1)$; bounded non-negative contact terms; bosons |
| $\widetilde H_n=H_n+B_n$ | $B_n$ bounded, non-negative, self-adjoint, in each sector |

**Evidence by kind of model.** *Finite dimension:* none of this chapter. *Finite modes:* Appendix A.7 (Two modes), formal. *Continuum:* Appendix A.7 (The continuum: contact terms) to Appendix A.7 (Local and collective terms together), by hand on the sectors, with the inequalities and the abstract steps formal and the spectral theorem cited.

#### Conditions and open points of chapter 7

**Conditional.** Three results are conditional: the control of the contact terms for $2s>d(p-1)$ (III.07.C01); the generator and the evolution of the contact branch (III.07.C02); and the coexistence with collective terms (III.07.C03).

**Not shown.**
- The case $2s\le d(p-1)$, which includes two-particle contact in three dimensions with a second-order kinetic term.
- Fermions with interaction.
- Collective terms that are unbounded in a sector or not bounded below.
- A formal statement of the continuum on spaces of symmetric functions.
- Whether the contact and the collective terms of N4 follow from the two principles: they are data.

### A.8 Gibbs states and occupation numbers

**Results used.** The chapter uses density matrices and the trace (chapters 3, 4), the two sectors and their occupations (III.05.T02, III.05.T07), and the generators of chapter 7.

**Premises of this chapter.**

- *(E1) The equilibrium state* of an energy $H$ at $\beta$ is $\rho_\beta=e^{-\beta H}/Z$, $Z=\mathrm{Tr}\,e^{-\beta H}$, where the trace is finite. That equilibrium is described by this state is an input: in finite dimension and for $T>0$ it is the state of least free energy (III.08.T01), and hence of largest entropy among the states with its mean energy.
- *(E2) The sector* of identical systems (input X3 of chapter 5).
- *(E3) Exchange of quanta* with a reservoir at a chemical potential $\mu$, for the statements that contain $\mu$: the equilibrium weights are then $e^{-\beta(H-\mu N)}$, an input of the same standing as E1.

**Known results.** The equilibrium state and its least free energy are standard (von Neumann (1932), Ruelle (1969)); the inequality behind them is that of Klein (1931), and the bounds of III.08.T06 are those of Peierls (1938) and of Bogoliubov, for which see Ruelle (1969). The relation of III.08.T02 is the condition of Kubo (1957) and Martin and Schwinger (1959), in the form studied by Haag, Hugenholtz and Winnink (1967); see Bratteli and Robinson (1987, 1997). The occupation distributions of III.08.C01 are those of Bose (1924), Einstein (1924), Fermi (1926) and Dirac (1926).

#### The equilibrium state in finite dimension

**III.08.T01 (Theorem, the equilibrium state: normalization and the free energy; formal).** In finite dimension, for a self-adjoint $H$ and real $\beta$ with $T=1/\beta>0$:

1. $\rho_\beta$ is positive semidefinite with trace one;
2. for every state $\rho$, $\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ge-T\ln Z$, with equality exactly for $\rho=\rho_\beta$; here $\mathrm{Tr}(\rho\ln\rho)=\sum_ap_a\ln p_a$ over the eigenvalues of $\rho$, with $0\ln0=0$.

*Proof.* (1) $e^{-\beta H}$ is positive definite. (2) Let $p_a$, $|a\rangle$ be the eigenvalues and eigenvectors of $\rho$ and $E_b$, $|b\rangle$ those of $H$, and $w_{ab}=|\langle a|b\rangle|^2$: non-negative, with unit row and column sums. Then $\mathrm{Tr}(\rho H)=\sum_{ab}p_aw_{ab}E_b$. With $q_b=e^{-\beta E_b}/Z$, the inequality of Klein in spectral form, $\sum_ap_a\ln p_a-\sum_{ab}p_aw_{ab}\ln q_b\ge\sum_ap_a-\sum_bq_b=0$, gives the claim after inserting $\ln q_b=-\beta E_b-\ln Z$. Equality in the inequality of Klein forces $p_a=q_b$ wherever $w_{ab}\ne0$, which is $\rho=\rho_\beta$. ∎ *(Formal: `gibbs_state`, item 1; `free_energy_minimum_matrix`, the inequality for matrices, and `gibbs_free_energy_value`, the equality for $\rho_\beta$; their steps `klein_spectral`, `gibbs_minimizes_general`, `trace_spectral`, `unitary_row_sum`, `unitary_col_sum`, `gibbs_spectral`, `diag_weights`, `entropy_diagonal`, `klein_matrix`, `eigenvalues_sum_of_trace_one`, `partition_trace_spectral`; `free_energy_minimum_iff`, item 2 as stated, with `klein_term` and `free_energy_equality_only_gibbs`, that equality holds only for $\rho_\beta$.)*

The state $\rho$ need not commute with $H$. Where it does not, the squared overlaps $w_{ab}$ of the two eigenbases enter; that is the content of the quantum statement beyond the classical one (II.08.C01), in which $w$ is the identity.

**III.08.T02 (Theorem, a relation that characterizes the equilibrium state; formal).** For an additive $\tau$ with $\tau(XY)=\tau(YX)$ and an invertible $E$: $\tau\big(E\,A\,(EBE^{-1})\big)=\tau(E\,B\,A)$. With $E=e^{-\beta H}$ and $\alpha_t(B)=e^{itH}Be^{-itH}$ (time in units with the action constant one) this is $\varphi_\beta\big(A\,\alpha_{t+i\beta}(B)\big)=\varphi_\beta\big(\alpha_t(B)\,A\big)$. Conversely, in finite dimension, a state $\rho$ with $\mathrm{Tr}(\rho\,A\,EBE^{-1})=\mathrm{Tr}(\rho\,BA)$ for all $A$, $B$ satisfies $EBE^{-1}\rho=\rho B$ for all $B$, so $E^{-1}\rho$ commutes with every matrix and $\rho\propto E$. *(Formal: `kms_relation`; `kms_converse`, the converse; `shifted_evolution`, that $\alpha_{t+i\beta}(B)=E\,\alpha_t(B)E^{-1}$ for $E=e^{-\beta H}$; `kms_gibbs_instance`, `kms_gibbs_matrix`, the relation for this $E$, the second in the state $\varphi_\beta$ of matrices. This is the condition of Kubo, Martin and Schwinger.)*

**III.08.T03 (Theorem, two covariances of one state; formal).** For a density matrix with positive eigenvalues $p_a$ and a self-adjoint $A$ with centred part $A_c$, $0\le\int_0^1\mathrm{Tr}(\rho^{1-u}A_c\rho^uA_c)\,du\le\mathrm{Tr}(\rho A_c^2)$. *Proof.* In the eigenbasis of $\rho$ the left side is $\sum_{ab}|(A_c)_{ab}|^2\,(p_a-p_b)/(\ln p_a-\ln p_b)$ (the quotient read as $p_a$ where $p_a=p_b$) and the right side is $\sum_{ab}|(A_c)_{ab}|^2\,(p_a+p_b)/2$; the logarithmic mean of two positive numbers is at most their arithmetic mean. ∎ *(Formal: `logMean_le_arith`, `integral_interpolation`, for $p_a\ne p_b$; `interpolation_equal_levels`, for $p_a=p_b$; `bkm_le`. For a state that is diagonal in the chosen basis: `covariance_expansion`, the expansion of both traces; `interpolation_integral_bounds`, the bounds of each term; `two_covariances_inequality`, both inequalities. `two_covariances_inequality_general`, both inequalities as stated, for a self-adjoint $\rho$ with positive eigenvalues in any basis and every self-adjoint $A$, with $\rho^u$ formed from the eigenvalues in an orthonormal basis of eigenvectors (`statePower`).)*

For $\rho=e^{-\beta H}/Z$ with $\beta>0$, the left side times $\beta$ is known to be the response of the mean of $A$, its derivative at $\lambda=0$ in the equilibrium state of the energy $H-\lambda A$ (not proved here); the right side is the fluctuation of $A$. The two sides agree when $A$ commutes with $\rho$. With this reading, therefore, the response divided by $\beta$ is at most the fluctuation, with equality when $A$ commutes with $\rho$.

#### The trace and its conditions

**III.08.T04 (Theorem, free modes; formal).** *(Proof: Appendix M.7.)* For $\beta>0$ and one bosonic mode with spacing $\epsilon>0$: $Z=(1-e^{-\beta\epsilon})^{-1}$; with spacing zero or negative the sum over occupations diverges. For finitely many modes $Z$ is the product of the one-mode functions. For infinitely many modes with $\epsilon_j>0$ the product $\prod_j(1-e^{-\beta\epsilon_j})^{-1}$ is finite when the one-particle sum $\sum_je^{-\beta\epsilon_j}$ is finite. *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `occupation_sum_product`, the product for finitely many modes; `infinite_modes_multipliable`, the convergence for infinitely many modes when the $e^{-\beta\epsilon_j}$ are bounded by one number below one; `modes_product_finite_only_if`, the converse, that the product is finite only when the one-particle sum is. `summable_weights_bounded_below_one`, that a finite one-particle sum gives such a bound; `free_modes_product_of_one_particle_sum`, the convergence as stated.)*

**III.08.T05 (Theorem, two modes with coupling: convergence and differentiability; formal in part).** *(Proof: Appendix M.6 and M.7.)* For $E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$ with $\epsilon_1,\epsilon_2>0$, $g\ge0$ and $\beta>0$: $Z(\beta)=\sum_{n,m}e^{-\beta E_{nm}}$ converges, $Z\le\big((1-e^{-\beta\epsilon_1})(1-e^{-\beta\epsilon_2})\big)^{-1}$ with equality for $g=0$, and $Z$ is differentiable, with $U=-\partial_\beta\ln Z$ for the mean energy $U=\sum_{n,m}E_{nm}e^{-\beta E_{nm}}/Z$. All moments converge locally uniformly in $\beta>0$, so $-\partial_\beta U$ is the variance of the energy. *(Formal: `two_mode_partition_summable`, `two_mode_partition_le_closed`, `two_mode_partition_hasDerivAt`, `two_mode_free_closed`; `two_mode_energy_from_log`, $U=-\partial_\beta\ln Z$. The moments, the higher derivatives and the variance are treated by hand.)*

**III.08.P01 (Proposition, no trace for a free particle on the whole of space; a density instead; formal in part).** *Conditions.* $\beta>0$, $d\ge1$, $\kappa>0$ and $s>0$. The formulas are for one internal component and chemical potential zero; for $\nu$ components multiply by $\nu$, and with a chemical potential $\mu<\epsilon$ replace $\epsilon$ by $\epsilon-\mu$ in the grand partition function. For $h_0=\epsilon+\kappa(-\Delta)^s$ on the whole of $\mathbb R^d$, $e^{-\beta h_0}$ has no trace. On a periodic box of side $L$ the one-particle trace $Z_1(L)$ is finite and $Z_1(L)/L^d\to(2\pi)^{-d}\int e^{-\beta(\epsilon+\kappa|k|^{2s})}dk$. For free bosons with $\epsilon>0$ the quantity that has a density is the logarithm of the grand partition function: $\ln\Xi/L^d\to-(2\pi)^{-d}\int\ln\big(1-e^{-\beta(\epsilon+\kappa|k|^{2s})}\big)dk$. *(Formal: `multiplication_no_eigenfunction_of_null_levels`, that a multiplication with null level sets has no eigenfunction; `dispersion_level_set_null`, that the level sets of $\epsilon+\kappa|k|^{2s}$ are null. `boltzmann_dispersion_level_set_null`, `boltzmann_dispersion_no_eigenfunction`, the same for $e^{-\beta(\epsilon+\kappa|k|^{2s})}$, that its level sets are null and that multiplication by it has no eigenfunction. The Fourier transform and the densities are by hand; the facts on compact operators are cited.)* *(Proof: Appendix M.10.)*

Hence, for the free particle on the whole of space, the trace does not exist; a periodic box and the limit of densities are used here. The limit of a large box for the interacting model is not treated.

#### The two occupation distributions

The figure below shows the two distributions with the dilute form. It illustrates the statement that follows.

<!-- figure: occupation_laws -->

**III.08.C01 (Conditional theorem, the distributions of Bose and of Fermi; under E1 to E3; formal).** *Conditions.* The energy of $n$ quanta in the mode is $n\epsilon$, and the mode does not interact with other modes. Let a mode of energy $\epsilon$ exchange energy and quanta with a reservoir at $\beta>0$ and chemical potential $\mu$, and put $x=\beta(\epsilon-\mu)$.

1. *Bosons* (occupations $0,1,2,\dots$): the sum over occupations converges exactly when $\mu<\epsilon$; then it is $(1-e^{-x})^{-1}$, the mean occupation is $1/(e^x-1)$ and its variance $\langle N\rangle(1+\langle N\rangle)$. For finitely many modes all sums converge exactly when $\mu$ lies below the lowest level.
2. *Fermions* (occupations $0,1$): the sum is $1+e^{-x}$ and the mean occupation $1/(e^x+1)$, with variance $\langle N\rangle(1-\langle N\rangle)$, for every $\mu$.
3. For a finite system with states of energy $E_i$ and number $N_i$ and $\Xi(\mu)=\sum_ie^{-\beta(E_i-\mu N_i)}$: $\partial_\mu\ln\Xi=\beta\langle N\rangle$ and $\partial_\mu^2\ln\Xi=\beta^2\mathrm{Var}(N)$.

*Proof.* Items (1) and (2) follow from geometric sums and their derivatives in $x$. (3) Differentiate the finite sum. ∎ *(Formal: `mean_occupation`, `occupation_exp`, `grand_mode_summable_iff`, `grand_bose_all_modes`, `grand_log_deriv`, `grand_bose_mode`, `grand_bose_occupation`, `grand_fermi_occupation`; `fermi_occupation_variance`; `bose_second_moment`, `bose_occupation_variance`, for the weights $(1-r)r^n$; `bose_occupation_variance_exp`, the bosonic mean and variance for the weights $(1-e^{-x})e^{-xn}$; `fermi_occupation_sum`, the sum for fermions; `grand_log_second_deriv`.)*

The two laws differ only in the range of the occupation, which is the theorem III.05.T02 for fermions and the absence of a restriction for bosons. Hence, for modes without interaction and given E1 and E3, the distributions follow from the exchange symmetry of the sector; the sector itself is the input E2.

**III.08.C02 (Conditional theorem, detailed balance for the exchange of quanta with a reservoir; formal).** Let system and reservoir take a joint step with a symmetric kernel that keeps the total energy and the total number, where the reservoir has the weights $e^{-\beta(\varepsilon-\mu n)}$ and is uncorrelated with the system before the step. Then the kernel of the system is in detailed balance for the weights $e^{-\beta(E-\mu N)}$. If the step keeps the energy but not the number, the balance can fail for $\mu\ne0$ (one mode with states of energy $0$ and $\epsilon$ and numbers $0$ and $1$; a reservoir with two states of energies $0$ and $\epsilon$ and number $0$, with weights $1$ and $e^{-\beta\epsilon}$; the symmetric exchange of $(1,r_0)$ with $(0,r_1)$: for a non-zero rate of this exchange the reduced rates are in the ratio $e^{-\beta\epsilon}$, and for $\beta\ne0$ balance for $e^{-\beta(E-\mu N)}$ would need $\mu=0$). *Proof.* On the allowed steps, which keep $E-\mu N$ of the whole, the product of the weights of the system and of the reservoir before equals that after; use the symmetry of the kernel and sum over the states of the reservoir. ∎ *(Formal: `reduced_kernel_grand_balance`; for the example, `balance_fails_without_number_conservation`, that its kernel is symmetric and keeps the energy and that the balance holds exactly when $\mu=0$, and `balance_without_number_iff`, the same for the two reduced rates.)*

Two finite systems at one $\beta>0$ joined by such a step keep the product of their weights when $\mu_A=\mu_B$; otherwise the mean number moves toward the system of lower potential, strictly when a step that changes the numbers has positive weight; single steps occur in both directions. (Pair a step $x\to y$ with its reverse: with $d$ the change of the number of $A$, $p_y/p_x=e^{\beta(\mu_A-\mu_B)d}$ and the pair contributes $K_{yx}(p_x-p_y)d$ to the mean change, which has the sign of $-(\mu_A-\mu_B)$.) *(Proved by hand and checked by a program in exact arithmetic, Appendix R.)*

#### With an interaction

**III.08.T06 (Theorem, bounds for the partition function with interaction; finite dimension; formal).** Let $H$ and $H_0$ be self-adjoint in finite dimension. For every real $\beta$, $\sum_be^{-\beta\langle b|H|b\rangle}\le\mathrm{Tr}\,e^{-\beta H}$ in any orthonormal basis. If $H\ge H_0$ and $\beta\ge0$ then $Z\le Z_0$. If $H=H_0+V$ then $Z\ge Z_0\,e^{-\beta\langle V\rangle_0}$, where the mean is taken in the equilibrium state of $H_0$. Hence, for $V\ge0$ and $\beta>0$: $F_0\le F\le F_0+\langle V\rangle_0$. *Proof.* For the first inequality, $e^{-\beta x}$ is convex, and $\langle b|e^{-\beta H}|b\rangle$ is its mean in the spectral weights of $b$ (the inequality of Jensen). In the eigenbasis of $H$: $Z=\sum_be^{-\beta\langle b|H|b\rangle}\le\sum_be^{-\beta\langle b|H_0|b\rangle}\le Z_0$. In the eigenbasis of $H_0$: $Z\ge\sum_be^{-\beta E^0_b-\beta V_{bb}}\ge Z_0e^{-\beta\langle V\rangle_0}$, by Jensen again. ∎ *(Formal: `partition_le_of_energy_ge`, `partition_lower`, `diagonal_sum_le`, with eigenvalues and overlap weights; `free_energy_bounds`, the bounds on $F$ from those on $Z$; for matrices, `diagonal_partition_le_trace`, `partition_le_of_matrix_ge`, `partition_lower_matrix`, `free_energy_bounds_matrix`, the four statements in order. These are the inequalities of Peierls and of Bogoliubov.)*

**III.08.C03 (Conditional theorem, the interacting model on a periodic box; under the conditions of III.07.C02 or III.07.C03; formal in part).** On a periodic box the estimate of III.07.C01 holds with the sum $\sum_\xi(1+|\xi|^2)^{-s}$ over the frequencies of the box in place of the integral; the sum is finite under the same condition. For $2s>d(p-1)$, with non-negative contact terms and a bounded non-negative collective term in each sector:

1. in each sector of $n$ particles the eigenvalues of $H_n$ are at least the free ones of the same rank; for $\beta>0$, $e^{-\beta H_n}$ has a trace with $Z_n\le Z_n^0\le(Z_1^0)^n$, and all moments are finite, locally uniformly in $\beta$;
2. $\Xi(\beta,\mu)=\sum_ne^{\beta\mu n}Z_n\le\Xi_0(\beta,\mu)$, finite for every $\mu$ below $\epsilon$, the lowest level of the free one-particle operator (a collective term in the one-particle sector does not raise this threshold; the range is the one guaranteed, and collective terms in the higher sectors can make the sum finite for larger $\mu$); the mean number is $\beta^{-1}\partial_\mu\ln\Xi$.

*(Proof: Appendix M.10. The min–max principle for the eigenvalues of forms is cited. Formal, for the two comparisons of sums of weights: `partition_le_of_levels_ge`, `symmetric_sector_le_power`.)*

**III.08.X01 (Example: the occupation laws do not carry over; formal in part).** The two laws of III.08.C01 are for free modes. For free bosonic modes with mean occupations $n_1$, $n_2$: $\ln(1+1/n_1)-\ln(1+1/n_2)=\beta(\epsilon_1-\epsilon_2)$, whatever $\mu$. In the two-mode model with coupling $g$, with $z_j=e^{-\beta(\epsilon_j-\mu)}$ and $q=e^{-\beta g}$, to first order in the $z_j$
$$\ln\Big(1+\frac1{n_1}\Big)-\ln\Big(1+\frac1{n_2}\Big)=\beta(\epsilon_1-\epsilon_2)+(1-q)(z_2-z_1),$$
where the added term vanishes for $g=0$ or $\epsilon_1=\epsilon_2$. For $\beta,g>0$, $\epsilon_1\ne\epsilon_2$ and every $\mu$ below the levels, where the sums converge, the left side is not $\beta(\epsilon_1-\epsilon_2)$, and it depends on $\mu$. *Proof.* Put $R_j=n_j/(z_j(1+n_j))$; the left side is exactly $\beta(\epsilon_1-\epsilon_2)+\ln(R_2/R_1)$. Summing first over the occupation of the first mode gives $R_1=\sum_mq^mw_m/\sum_mw_m$ with $w_m=z_2^m(1-z_1q^m)^{-2}$, and $R_2$ is the same mean of $q^m$ with the weights $w'_m=z_1^m(1-z_2q^m)^{-2}$. For $z_1>z_2$ the quotient $w_m/w'_m$ is strictly decreasing in $m$, as $q^m$ is, so $R_1>R_2$; for $z_1<z_2$ the inequality is reversed. Hence $\ln(R_2/R_1)\ne0$. It tends to zero as $\mu\to-\infty$, since then $R_1,R_2\to1$, so it is not constant in $\mu$. ∎

For $\beta=1$, $\epsilon_1=1$, $\epsilon_2=1.5$, $g=0.5$: direct summation gives the rounded values $-0.5029$, $-0.5082$, $-0.5251$ at $\mu=-3,-2,-1$, against $-0.5$ for free modes. *(The expansion is derived by hand, and the values are obtained by direct summation. Formal, for the relation of a free mode: `free_occupation_log`.)*

No closed formula for the occupations with interaction is given.

#### Occupations in a window of energy

**III.08.T07 (Theorem, counting for independent modes; formal).** For modes with positive costs $\epsilon_j$, integer occupations $n_j\ge0$ and total cost $\sum_j\epsilon_jn_j$: with $J_E=\{j:\epsilon_j\le E\}$ finite, the number of occupation patterns of cost at most $E$ is at most $\prod_{j\in J_E}\big(1+\lfloor E/\epsilon_j\rfloor\big)$. Conversely an infinite $J_E$ gives infinitely many single excitations in the window. *(Formal: `occupation_count_bound`, `occupation_count_finite`, for finitely many modes; `occupation_count_bound_finite_window`, `occupation_finite_of_finite_window`, the bound and the finiteness for any set of modes with $J_E$ finite; `single_excitations_infinite`.)*

Hence, for independent modes, a partition function can exist only if every window holds finitely many modes. The condition is necessary and not sufficient: levels $\epsilon_j=\ln j$, $j\ge2$, have finitely many in every window, and $\sum_je^{-\beta\epsilon_j}$ diverges for $\beta\le1$ *(formal: `log_levels_partition_diverges`)*. No occupation law follows from the count.

#### The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\rho_\beta=e^{-\beta H}/Z$; least free energy | finite dimension; $T>0$ |
| $Z=\prod_j(1-e^{-\beta\epsilon_j})^{-1}$ | free bosonic modes; $\epsilon_j>0$; $\sum_je^{-\beta\epsilon_j}<\infty$ |
| $U=-\partial_\beta\ln Z$, $\mathrm{Var}(E)=-\partial_\beta U$ | where all moments converge locally uniformly: finite dimension; the two-mode model; a sector on a box |
| $\langle N\rangle=1/(e^x\mp1)$ | free modes; exchange of quanta; $\mu<\epsilon$ for bosons |
| $Z_n\le Z_n^0$; $\Xi\le\Xi_0$ | repulsive terms; a periodic box; $2s>d(p-1)$; $\mu<\epsilon$ |

**Evidence by kind of model.** *Finite dimension:* III.08.T01, T02, T03, T06, C02, formal. *Independent or coupled modes:* III.08.T04, C01, T07, formal; T05, X01, formal in part. *Continuum:* III.08.P01, III.08.C03, by hand with parts formal.

#### Conditions and open points of chapter 8

**Conditional.** The following are conditional: the two occupation distributions, on the equilibrium weights and the exchange of quanta (III.08.C01); detailed balance from a joint step (III.08.C02); and the results for the interacting model on a box (III.08.C03).

**Not shown.**
- The limit of a large box with interaction.
- An attractive interaction.
- A formula for the occupations with interaction.
- Why equilibrium is the state of least free energy: E1 is an input.
- Condensation, and phases.

### A.9 Entropy under quantum operations

**Results used.** The chapter uses density matrices, operations and reduced dynamics (III.04.T06), and the equilibrium state (III.08.T01). The classical statements of Paper II, chapter 10, are restated where they are used: a step with unit row and column sums does not lower the entropy (II.10.T02).

**Premises of this chapter.**

- *(H1) Finite dimension.*
- *(H2) The entropy* of a state is $S(\rho)=-\mathrm{Tr}(\rho\ln\rho)=-\sum_i\lambda_i\ln\lambda_i$ over its eigenvalues, with $0\ln0=0$.
- *(H3) Closed evolution* is $\rho\mapsto U\rho U^\dagger$ with a unitary $U$ (chapter 2); *open evolution* is an operation $\rho\mapsto\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=1$.
- *(H4) A reservoir:* a second system in its equilibrium state at $\beta$, uncorrelated with the system at the beginning.

**Known results.** Operations that preserve the identity (unital operations) and the monotonicity of the entropy under them are standard (see Kraus (1983) for operations); evolutions with rates in detailed balance belong to the theory of dynamical semigroups (Lindblad (1976); Gorini, Kossakowski and Sudarshan (1976)). The converse in III.09.T02 is elementary and is included for completeness. The identity and the inequality of III.09.C01 for a system and an initially uncorrelated reservoir in equilibrium are known (Esposito, Lindenberg and Van den Broeck (2010); Reeb and Wolf (2014)).

#### Closed evolution

**III.09.T01 (Theorem, the spectrum is invariant under unitary conjugation; consequences for the entropy; formal).** For a unitary $U$:

1. $U\rho U^\dagger$ has the same characteristic polynomial as $\rho$, hence the same eigenvalues with multiplicities, and $\mathrm{Tr}\big((U\rho U^\dagger)^k\big)=\mathrm{Tr}(\rho^k)$ for every $k$;
2. every function of the spectrum is unchanged, in particular the entropy: $S(U\rho U^\dagger)=S(\rho)$;
3. if $U$ commutes with $H$, the mean energy $\mathrm{Tr}(H\rho)$ is unchanged.

*Proof.* $\det(z-U\rho U^\dagger)=\det\big(U(z-\rho)U^\dagger\big)=\det(z-\rho)$. The entropy is a symmetric function of the eigenvalues; zero eigenvalues contribute nothing. $\mathrm{Tr}(HU\rho U^\dagger)=\mathrm{Tr}(U^\dagger HU\rho)$. ∎ *(Formal: `unitary_conj_charpoly`, `unitary_conj_trace_pow`, `entropy_unitary`, `energy_kept`, `entropy_eigenvalues`.)*

Thus closed evolution produces no entropy, whatever the energy is and however it depends on time. In an evolution generated by an energy that changes in time the mean energy can change, and this change is work only (remark after III.09.D01).

**III.09.D01 (Definition, heat and work of a quantum state).** For a path of states and energies, with the mean energy $U=\mathrm{Tr}(\rho H)$, $\dot U=\mathrm{Tr}(\dot\rho H)+\mathrm{Tr}(\rho\dot H)$; the first term is the rate of *heat* and the second the rate of *work on the system*. In a joint step with a reservoir, $Q=-\Delta E_R$ is the energy lost by the reservoir, and $W=\Delta U_S-Q$, with $U_S=\mathrm{Tr}(\rho_SH_S)$ the mean energy of the system, $\rho_S$ its state and $H_S$ its energy. The two settings are different and are not mixed: III.09.C02 uses the first, III.09.C01 the second.

In a closed evolution generated by $H(t)$ itself, $\mathrm{Tr}(\dot\rho H)=\mathrm{Tr}([H,\rho]H)/(i\hbar)=0$: the change of energy is work only. *(Formal: `energy_rate_product_rule`, the product rule for $\dot U$; `closed_evolution_no_heat`, `closed_evolution_heat_rate_zero`.)* The definitions are those of Paper II, chapter 9, with the trace in place of the sum; they are definitions, not results.

**III.09.X01 (Example: with moving levels the weights of the levels can change in a closed evolution; formal).** For a classical family of levels without jumps the weights are constant (Paper II). For a closed quantum evolution the entropy is constant by III.09.T01, while the diagonal of the state in the eigenbasis of the *changed* energy in general differs from that of the initial state: for a sudden change of the energy the weights are $\sum_ap_a|\langle a|b'\rangle|^2$, with $a$ the eigenvectors of $\rho$ and $b'$ the vectors of an eigenbasis of the changed energy. The entropy of these weights of the basis vectors is at least $S(\rho)$, because the matrix $|\langle a|b'\rangle|^2$ is doubly stochastic, and can be larger; the weights of degenerate levels taken together can have a smaller entropy. *(Formal: `sudden_change_weights`, the new weights; `entropy_of_spectral_weights`, $S(\rho)$ from the $p_a$; `unitary_weights_doubly_stochastic`, `sudden_change_entropy`, the inequality; `sudden_change_entropy_larger`, an instance where the entropy is larger. For the last remark, `grouped_levels_entropy`, that the entropy of the weights of the levels is at most that of the weights of the states, and smaller when two states of one level have positive weights; `degenerate_level_entropy_smaller`, an instance supplied in the formal part: two states of weight $\tfrac12$ in one level, with entropy zero for the level against $\ln2$ for the state.)*

#### Open evolution: which operations do not lower the entropy

**III.09.T02 (Theorem, operations that preserve the identity; an exact condition; formal).** Let $\Phi(\rho)=\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=1$, the $K_i$ being square matrices of one finite dimension.

1. If also $\sum_iK_iK_i^\dagger=1$ (the uniform state is unchanged), then $S(\Phi(\rho))\ge S(\rho)$ for every state $\rho$. No commutation of $\rho$ with the energy, or of the operation with anything, is assumed.
2. Conversely, in finite dimension, an operation that preserves the trace and lowers the entropy of no state preserves the identity.

*Proof.* (1) Let $\rho=V\,\mathrm{diag}(\lambda)\,V^\dagger$ and $\Phi(\rho)=W\,\mathrm{diag}(\mu)\,W^\dagger$. Then $\mu=D\lambda$ with $D_{jk}=\sum_i|(W^\dagger K_iV)_{jk}|^2$, which has non-negative entries and, by the two conditions, unit row and column sums. With $\eta(x)=-x\ln x$, concave: $S(D\lambda)=\sum_j\eta\big(\sum_kD_{jk}\lambda_k\big)\ge\sum_{jk}D_{jk}\,\eta(\lambda_k)=S(\lambda)$. (2) If the identity is not preserved, the uniform state goes to another state, whose entropy is below the largest value. ∎ *(Formal: `unital_entropy_matrix`, with `doubly_stochastic_entropy`, for (1); `entropy_nondecreasing_keeps_identity` for (2).)*

Mixtures of closed evolutions, and the removal of the off-diagonal entries in any basis, are such operations. The decay of the upper of two levels is not such an operation, and it lowers the entropy of the uniform state *(formal: `decay_lowers_entropy`)*.

**III.09.T03 (Theorem, energy under such operations; formal).** If every $K_i$ commutes with the energy, the mean energy is kept. Commuting with the evolution generated by the energy is not enough: raising and lowering with equal weights commutes with it and changes the mean energy. *(Formal: `energy_kept_of_commute`; `energy_not_kept_counterexample`, the counterexample on two levels, for every unitary diagonal in the energy.)*

#### Exchange with a reservoir at a temperature

**III.09.C01 (Conditional theorem, one contact with an uncorrelated reservoir; under H4; formal).** Let the system be in any state $\rho$, and a reservoir in its equilibrium state $\gamma=e^{-\beta H_R}/Z_R$; let the two be uncorrelated, and let them undergo any joint closed evolution. With $\Delta S_S$ the change of the entropy of the system and $\Delta E_R$ the change of the mean energy of the reservoir,

$$\Delta S_S+\beta\,\Delta E_R\ \ge0,$$

for every $\rho$, commuting with the energy or not. With $Q=-\Delta E_R$: $\Delta S_S\ge\beta Q$, and with $W=\Delta U_S-Q$, where $U_S=\mathrm{Tr}(\rho_SH_S)$ is the mean energy of the system in its state $\rho_S$ for its energy $H_S$: $W\ge\Delta(U_S-TS_S)$ for $T=1/\beta>0$.

*Proof.* The joint entropy is unchanged (III.09.T01) and at the beginning equals $S(\rho)+S(\gamma)$. At the end, with $\tau'$ the joint state and $\rho'_S$, $\rho'_R$ its restrictions, $S(\tau')\le S(\rho'_S)+S(\rho'_R)$, since the entropy is subadditive. Hence $\Delta S_S+\Delta S_R\ge0$. By the inequality of Klein applied to the reservoir (Appendix M.8, for any real $\beta$), $S(\rho'_R)-S(\gamma)\le\beta\big(\mathrm{Tr}(H_R\rho'_R)-\mathrm{Tr}(H_R\gamma)\big)=\beta\Delta E_R$. ∎ *(Formal: `reservoir_inequality`; `reservoir_work_bound`, with `work_bound_of_heat_bound`, the bound on work; `entropy_product_state`, the entropy of the state at the beginning.)*

Exactly, $\Delta S_S+\beta\Delta E_R$ is the mutual information created between the two plus the relative entropy of the final state of the reservoir with respect to its equilibrium state. It is zero exactly when the final state is a product with the reservoir in equilibrium. *(The identity is that of Appendix M.8. Formal, with the relative entropy written as $\beta\Delta E_R-\Delta S_R$: `reservoir_quantity_decomposition`. By hand: that this is $\mathrm{Tr}\,\rho'_R(\ln\rho'_R-\ln\gamma)$, and the second sentence, which is the case of equality in the inequality of Klein.)*

**III.09.X02 (Counterexample: the inequality is not a law of monotone increase in time; formal in part).** Consider two two-level systems, a pure state of the first, and the exchange of the two parts as the joint evolution. After one application the quantity $\Delta S_S+\beta\Delta E_R$ is $-\langle\psi|\ln\gamma|\psi\rangle=-\sum_i\lvert c_i\rvert^2\ln p_i>0$, with $\psi$ the pure state, $c_i$ its components in the eigenbasis of the energy of the reservoir and $p_i$ the Gibbs weights of the reservoir state $\gamma$; after two applications the state has returned and the quantity is zero. Between two later moments the quantity can fall, because the premises no longer hold: in this example the state after one exchange is a product, and what fails is that the reservoir is no longer in equilibrium; in general the state is also correlated. *(Formal: `exchange_returns`, `exchange_quantity_positive`, `exchange_quantity_positive_mean`, that the exchange of a pair applied twice is the identity and that the mean of $-\ln p_i$ is positive. For two equal systems of any finite dimension, with the exchange as a unitary matrix (`exchangeMatrix`, `exchange_unitary_involution`): `exchange_conj_apply`, `exchange_product`, its action on joint states; `gibbs_entropy_value`, the entropy of $\gamma$; `exchange_quantity_after_one`, `exchange_quantity_after_one_pos`, the quantity after one application and its sign, for a reservoir with at least two states; `exchange_quantity_after_two`, the value zero after two. `reservoir_after_exchange_not_equilibrium`, `pure_state_ne_gibbs`, that the state after one exchange is a product and that the pure state of the reservoir is then not an equilibrium state for any $\beta$ and any self-adjoint energy, for at least two states. By hand: the remark on correlations.)*

Thus III.09.C01 is a statement about a total change from an uncorrelated initial state. For repeated steps, each with a fresh uncorrelated reservoir, the inequalities add. What the proof uses at the beginning of each step is a reservoir that is both uncorrelated with the system and in equilibrium.

**III.09.C02 (Conditional theorem, populations with rates in detailed balance; formal).** Let the density matrix be diagonal in a basis of eigenvectors of the energy, with positive weights $p_j$ (the energies $E_j$ may repeat) that change by jumps with rates $W_{ij}$ from level $j$ to level $i$. Let the rates be positive between every two levels and in detailed balance at $\beta$, $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$, and put $\dot Q=\sum_i\dot p_iE_i$. Then $\dot S-\beta\dot Q\ge0$, with equality exactly at the equilibrium weights. *Proof.* With $J_{ij}=W_{ij}p_j-W_{ji}p_i$: $\dot S-\beta\dot Q=\tfrac12\sum_{ij}J_{ij}\ln\frac{W_{ij}p_j}{W_{ji}p_i}$, a sum of terms $(x-y)\ln(x/y)\ge0$, zero only when every $J_{ij}=0$. ∎ *(Formal: `entropy_production_is_rate`, that $\dot S-\beta\dot Q=\sum_{ij}J_{ij}(-\ln p_i-\beta E_i)$, and `entropy_production_displayed_form`, that this is the sum displayed; `entropy_production_nonneg`, `currents_vanish`, `entropy_production_eq_zero_iff`; `vanishing_currents_equilibrium`, that vanishing currents give the equilibrium weights, with the balance in logarithmic form; `population_balance_log_form`, that form from the balance as displayed; `currents_vanish_at_equilibrium`; `population_entropy_production`, the inequality with its case of equality, and `population_rate_inequality`, $\dot S-\beta\dot Q\ge0$ as a derivative, both from the balance as displayed. The numbers $W_{ii}$, which do not enter the currents, are taken positive in the formal statements.)*

*Remark (by hand).* The inequality holds for non-negative rates in detailed balance; that the rates are positive between every two levels is used only for the case of equality, for which it is enough that the levels are connected by positive rates.

This is a law for a state that stays diagonal in the energy. A rate inequality in continuous time for a general density matrix is not proved here.

#### Which open processes imply an inequality

<!-- caption: Processes, their inequalities and the condition of each -->

| Process | Inequality | Condition | Statement |
|---|---|---|---|
| closed evolution | $\Delta S=0$ | unitary | III.09.T01 |
| an operation that preserves trace and identity | $\Delta S\ge0$ | exactly that condition | III.09.T02 |
| one contact with a reservoir in equilibrium | $\Delta S_S\ge\beta Q$ | uncorrelated at the beginning | III.09.C01 |
| repeated contacts, each with a fresh reservoir | the sum of the above | each beginning uncorrelated, with the reservoir in equilibrium | III.09.C01 |
| jumps between levels in detailed balance | $\dot S\ge\beta\dot Q$ | state diagonal in the energy; positive rates | III.09.C02 |
| a general operation that preserves the trace | none | — | the decay of a level lowers the entropy |
| continued contact with one reservoir | none proved | — | III.09.X02 |

#### The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $S(U\rho U^\dagger)=S(\rho)$ | finite dimension; any unitary |
| $S(\Phi(\rho))\ge S(\rho)$ | $\Phi$ preserves trace and identity |
| $\Delta S_S+\beta\Delta E_R\ge0$ | one joint closed evolution from an uncorrelated beginning; reservoir in equilibrium; any real $\beta$ |
| $W\ge\Delta(U_S-TS_S)$ | the same, $T>0$; $W=\Delta U_S-Q$ as defined (it is the change of the total energy when the interaction energy is the same at the two ends) |

**Infinite dimension.** The entropy then needs the convergence of $-\sum_i\lambda_i\ln\lambda_i$, and a normalized state must be of trace class; neither is treated. Zero eigenvalues contribute nothing to the entropy, by the convention $0\ln0=0$.

#### Conditions and open points of chapter 9

**Conditional.** The following are conditional: the inequality for one contact with a reservoir, with the bound on work (III.09.C01), and the rate inequality for populations (III.09.C02).

**Representability alone.** This holds of the names heat and work for the two terms of the change of energy (III.09.D01).

**Not shown.**
- A rate inequality in continuous time for density matrices.
- Repeated contact with one and the same reservoir.
- Operations that preserve an equilibrium state other than the uniform one, in general.
- Infinite dimension.
- Why the beginning of a contact is uncorrelated.

### A.10 Contact and collective couplings read from correlations

**Results used.** The chapter uses the generators and evolutions of chapter 7 (III.07.T01, III.07.C02, III.07.C03) and the mode operators (chapter 5).

**Premises of this chapter.** Each premise is fixed before a correlation is defined.

- *(O1) The preparation:* a vector with finitely many particles, or a mixture $\rho$ with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$, where $\mathcal N$ is the number of particles.
- *(O2) The evolution:* one generator $H$ of chapter 7, the same for both routes.
- *(O3) The insertions and their order:* smeared operators $B_j\in\{a(f_j),a^\dagger(f_j)\}$ at times $t_1\ge\dots\ge t_m$, in that order.

The agreement proved below is agreement *inside one shared model*: both routes use O1 to O3. A comparison with a statistical law that is given independently is the subject of Paper IV, chapter 4.

#### Two modes

**III.10.T01 (Theorem, two-mode correlations by both routes; formal).** For $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$, with $\theta=t/\hbar$ and, as preparation, the state without quanta $|0,0\rangle$ (the number readings are zero in it, and so is the reading of $H$ as written, in which the constants $\tfrac12\epsilon_j$ are omitted; the mean square of a mode coordinate is not zero, IV.03.T04 and the remark after IV.03.X02):

1. $[H,a_1]=-(\epsilon_1+gN_2)\,a_1$, so $a_1(t)=e^{-i\theta(\epsilon_1+gN_2)}a_1$; likewise for the other mode.
2. *Direct route:* $C_j(t)=\langle a_j(t)a_j^\dagger\rangle=e^{-i\theta\epsilon_j}$ and $D(t)=\langle(a_1a_2)(t)\,a_2^\dagger a_1^\dagger\rangle=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, the product $a_1a_2$ evolved as a whole.
3. *Spectral route:* for $B=a_j$ or $a_1a_2$, $\langle B(t)B^\dagger\rangle=\sum_{n,m}|\langle n,m|B^\dagger|0,0\rangle|^2e^{-i\theta(E_{nm}-E_{00})}$, with the same values.
4. The connected four-point function, defined here as $D_c=D-C_1C_2$, is $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}\big(e^{-ig\theta}-1\big)$.

*Proof.* (1) $N_1a_1=a_1(N_1-1)$ and $N_2$ commutes with $a_1$. (2) Apply (1) to the state without quanta, where $N_2=0$ for $C_1$ and where $a_2^\dagger a_1^\dagger|0,0\rangle=|1,1\rangle$ has the energy $\epsilon_1+\epsilon_2+g$. (3) Insert the eigenvectors of $H$. ∎ *(Formal: `comm_energy_lower`, `two_point_value`, `four_point_value`, `two_routes`, `connected_unique`, `lower_evolved`, `phase_ratio`, `connected_value`, `lower₂_evolved`, `two_point_value₂`, `heis_comp`.)*

For this preparation the single-mode functions do not contain $g$; the interaction is seen in the function of the pair, and its connected part $D_c$ vanishes when $g\theta$ is a multiple of $2\pi$. *Numerical check:* the values $\hbar=1$, $\epsilon_1=2$, $\epsilon_2=3$, $g=1$, $t=\pi$ give $C_1=1$, $C_2=-1$, $D=1$, $D_c=2$.

**III.10.X01 (Counterexample: marginals do not fix the joint reading; restates I.17.X01; formal).** The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ have the same single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ by $e^{-i\theta\epsilon_1}(e^{-ig\theta}-1)/2$, which is not zero unless $g\theta$ is a multiple of $2\pi$. *(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`.)*

#### Every finite order in the continuum

**III.10.C01 (Conditional theorem, smeared correlations exist; under O1 to O3 and the conditions of III.07.C02 or III.07.C03; formal in part).** For a square-integrable $f$ and a vector $\psi_n$ with $n$ particles, $\lVert a(f)\psi_n\rVert\le\sqrt n\,\lVert f\rVert\lVert\psi_n\rVert$ and $\lVert a^\dagger(f)\psi_n\rVert\le\sqrt{n+1}\,\lVert f\rVert\lVert\psi_n\rVert$. Hence for a vector with at most $N$ particles and $B_j(t_j)=U(-t_j)B_jU(t_j)$:

$$\lVert B_1(t_1)\cdots B_m(t_m)\psi\rVert\le\sqrt{\frac{(N+m)!}{N!}}\ \prod_j\lVert f_j\rVert\ \lVert\psi\rVert,$$

and every correlation of finite order at a fixed order of the insertions exists. *(Proof: Appendix M.10.)*

*Proof.* The evolution conserves the number of particles (III.07.C02 (2)) and is unitary, and each insertion raises the bound on the number by at most one. The insertions act from the right, so $B_j(t_j)$ acts on a vector with at most $N+m-j$ particles and multiplies the norm by at most $\sqrt{N+m-j+1}\,\lVert f_j\rVert$; the product over $j$ is the bound. ∎

Here $a(f)=\int\bar f(x)\,a(x)\,dx$ removes a particle with the function $f$ and $a^\dagger(f)$ is its adjoint on vectors with finitely many particles, the space of all numbers of particles carrying the sum of the inner products of the sectors. The statement is for vector preparations; for a mixture with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$ it follows by summing. *(Formal: `lower_bound_sector`, `raise_bound_sector`, for the operators of one of two modes on a sector; `insertions_product_bound`, the product bound from the bounds of the single insertions; `insertion_at_time_bound`, that the evolution keeps such a bound; `smeared_lowering_bound`, the inequality behind the bound of $a(f)$ in the continuum, without the factor $\sqrt n$; `mixture_correlation_bound`, for mixtures of finitely many vectors with one common bound. The operators $a(f)$, $a^\dagger(f)$ on symmetric functions, the bound of $a^\dagger(f)$ and general mixtures are by hand.)*

**III.10.C02 (Conditional theorem, the two routes agree at every finite order; the same conditions; formal in part).** Let the *direct route* be $C=\langle\psi,U(-t_1)B_1U(t_1-t_2)B_2\cdots B_mU(t_m)\psi\rangle$. Let the *spectral route* replace each $U(t)$ by $U_\Lambda(t)=\sum_je^{-ite_j/\hbar}P_H(I_j)$, a sum over finitely many disjoint bins $I_j$ that cover $[0,\Lambda]$, with representatives $e_j\in I_j$; the mesh is the greatest width of a bin. Then

$$\lVert(U_\Lambda(t)-U(t))\xi\rVert\le\frac{|t|\cdot\mathrm{mesh}}{\hbar}\lVert\xi\rVert+\lVert P_H((\Lambda,\infty))\xi\rVert,$$

and as the mesh tends to zero and $\Lambda$ to infinity the value of the spectral route converges to that of the direct route. The connected moments of every order, defined from the moments by the usual recursion with the blocks kept in the original order, agree as well. *(Proof: Appendix M.10.)*

*Proof.* On a bin, $|e^{-ite/\hbar}-e^{-ite_j/\hbar}|\le|t|\,\mathrm{mesh}/\hbar$; above $\Lambda$ the spectral route has no contribution. Replace the factors $U$ one at a time; each replacement acts on a vector bounded by III.10.C01, and a product of strongly convergent, uniformly bounded factors converges strongly. The connected moments are polynomials in the moments. ∎ *(Formal: `strong_mul`, `cfc_strong`, `evolution_strong`, `connected_unique`, `binned_phase_error`, for the abstract chain; the sectors are treated by hand.)*

No absolute convergence of a multiple series is used, and the joint weights of the spectral route may be complex. What is proved is agreement of each correlation of fixed finite order under the shared premises. That all joint weights of two descriptions are equivalent is a separate and stronger claim, which is not made here.

**III.10.C03 (Conditional theorem, finite-mode calculations converge; under the conditions of III.10.C01; formal in part).** Let $V_M$ be an increasing sequence of finite-dimensional one-particle spaces with dense union in the form domain, $H_M$ the operator of the form restricted to the corresponding subspace of a sector, and $U_M$ its evolution. Then $(1+H_M)^{-1}P_M\to(1+H)^{-1}$ strongly, $U_M(t)P_M\to U(t)$ strongly for each $t$, and every correlation of fixed finite order computed with $U_M$ and with the test functions projected onto $V_M$ converges to that of the continuum, for a preparation that lies in $V_M$ for large $M$ or is replaced by its projections. *(Formal: `resolvent_is_form_projection`, `powers_converge_strongly`, `isometries_converge_from_dense`, `cfc_strong`, `evolution_strong`; the sectors are treated by hand. Proof: Appendix M.10.)*

No lattice is used. A calculation with finitely many modes is thus an approximation of the continuum at each fixed order; it is a separate statement from the arguments in infinite dimension, and neither is extrapolated to the other.

#### From the continuum to two modes, and what could be observed

**III.10.T02 (Theorem, compression to two modes; the limit of the two-mode phase; formal in part).** *Conditions.* $u$ and $v$ are unit vectors in the form domain of $h_0$, and the contact term between the two species is the only contact term; for the last statement, that no mode is multiplied by a number under the free evolution at all times, the space is the whole of $\mathbb R^d$, $d\ge1$, and $h_0=\epsilon+\kappa(-\Delta)^s$ with $\kappa\ne0$, $s>0$. On the span of the normalized vectors $(a_1^\dagger(u))^n(a_2^\dagger(v))^m\Omega/\sqrt{n!\,m!}$, with $\Omega$ the vector without particles, the form of III.07.C02 with a contact weight $w$ between the two species is diagonal with the values $\epsilon_un+\epsilon_vm+g_{\rm eff}nm$, where

$$\epsilon_u=q_{0,1}[u]\ \ (\text{the free form; }\langle u,h_0u\rangle\text{ when }u\text{ is in the domain of }h_0),\qquad g_{\rm eff}=\int w\,|u|^2|v|^2\,dx .$$

(On the normalized vector $\chi_{nm}$ of the span, $a_1(x)a_2(x)\chi_{nm}=\sqrt{nm}\,u(x)v(x)\,\chi_{n-1,m-1}$, so the contact form $\int w\,\lVert a_1(x)a_2(x)\psi\rVert^2dx$ gives $nm\int w|u|^2|v|^2$; the free form gives $n\epsilon_u+m\epsilon_v$; between different $(n,m)$ both forms vanish, because they keep the number of each species.) But no non-zero square-integrable mode is kept up to a factor by the free evolution at all times; so this span is not invariant under the evolution, and the full evolution read on the span does not have the phase of III.10.T01 at all times; that phase is the one of the evolution generated by the compressed form. (If $\langle\chi,U(t)\chi\rangle=e^{-it\epsilon_u/\hbar}$ held for the unit vector $\chi=a_1^\dagger(u)\Omega$ at all times, the modulus would be one, and by the case of equality in the Cauchy–Schwarz inequality $U(t)\chi$ would be a multiple of $\chi$ at all times; in the sector of one particle $U(t)$ is the free evolution, which keeps no mode in this way.) *(Formal: `compression_iff_commutes`, `invariant_mode_on_level_set`, `no_invariant_single_mode`; the passage from the level sets of $\epsilon+\kappa|k|^{2s}$ to spheres, `dispersion_level_sets_spheres`; that these level sets are null, `dispersion_level_set_null`; and, in the variable of the Fourier transform, that no non-zero amplitude is kept, `no_mode_kept_by_free_evolution`. The restricted form, the Fourier transform, and the conclusion on the full evolution read on the span are by hand.)*

**III.10.T03 (Theorem, the initial slope of the connected signal; formal in its numbers).** *Conditions.* $2s>d$; the contact term is that of a bounded weight $w\ge0$ between the two species; the only collective term is $\gamma N_1N_2$ with $\gamma\ge0$; $u$ and $v$ are unit vectors in the form domain of $h_0$. For $\Phi=a_1^\dagger(u)a_2^\dagger(v)\Omega$ and the full dynamics, $D_c(t)=\langle\Phi,U(t)\Phi\rangle-\langle u,e^{-ith_0/\hbar}u\rangle\langle v,e^{-ith_0/\hbar}v\rangle$ is differentiable at $t=0$ with

$$i\hbar\,D_c'(0)=\gamma+\int w\,|u|^2|v|^2\,dx,$$

where $\gamma$ is the strength of the collective term $\gamma N_1N_2$. For $d=1$ and Gaussian packets $u(x)=(\pi\sigma^2)^{-1/4}e^{-x^2/2\sigma^2}$ and $v=u(\cdot-\ell)$, whose densities have variance $\sigma^2/2$, and a constant weight $w_0$: $S(\ell):=i\hbar D_c'(0)=\gamma+L\,e^{-\ell^2/2\sigma^2}$ with $L=w_0/(\sqrt{2\pi}\sigma)$.

*Proof.* $\langle\Phi,U(t)\Phi\rangle=\int e^{-ite/\hbar}d\mu_\Phi(e)$ with $\int e\,d\mu_\Phi=\widetilde q[\Phi]<\infty$, so $i\hbar$ times the derivative at zero is $\widetilde q[\Phi]$; the same holds for the two factors without contact, and the difference of the forms is the stated sum. ∎ *(Formal: `gaussian_overlap`, `slope_every_distance`, `slope_at_nought`. That the slope is the stated sum is proved by hand; the spectral measure is a hypothesis in the formal part.)*

Only the first order in $t$ is established. Finite second moments of the energy in the states concerned are sufficient for a remainder of second order; cancellations in the difference can give it under weaker conditions.

**III.10.T04 (Theorem, separating the two contributions; formal).** With $r_j=e^{-\ell_j^2/2\sigma^2}$ at two distances, $r_1\ne r_2$:

$$L=\frac{S(\ell_1)-S(\ell_2)}{r_1-r_2},\qquad\gamma=\frac{r_1S(\ell_2)-r_2S(\ell_1)}{r_1-r_2}.$$

One reading $S=\gamma+Lr>0$ is given by different pairs $(\gamma,L)$; two distances determine both, and a third tests the model. With $L=\gamma>0$ at $\ell=2\sigma$ the ratio $S(\ell)/S(0)$ is $(1+e^{-2})/2\approx0.568$; a contact term alone gives $e^{-2}\approx0.135$; a collective term alone gives $1$. *(Formal: `two_distances`, `one_distance_undetermined`, `three_ratios`; `ratio_decimal_values`, that $e^{-2}$ lies between $0.135$ and $0.136$ and $(1+e^{-2})/2$ between $0.567$ and $0.568$. `one_reading_many_pairs`, that every reading $S>0$ is given by different pairs of non-negative numbers; `ratio_rounded_values`, the two values to three decimals. `three_ratios` is for terms of strength one; `three_ratios_any_strength`, the three ratios for every positive strength; `overlap_ratio_at_two_sigma`, that $r=e^{-2}$ at $\ell=2\sigma$; `three_ratios_at_two_sigma`, the three values there.)*

These are predictions of the model, not observations. They assume a collective term exactly independent of the distance, a constant contact weight, and packets of known shape; a further term $K(\ell)$ changes the value read for $\gamma$ by $(r_1K(\ell_2)-r_2K(\ell_1))/(r_1-r_2)$ *(formal: `further_term_bias`)*, so that a local term of finite range can be read in part as collective. How $D_c$ could be read in an experiment that does not read phases between sectors of different particle number is not treated here.

#### The equations of chapter 10, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}(e^{-ig\theta}-1)$ | two modes; prepared in the state without quanta; the stated order |
| the bound $\sqrt{(N+m)!/N!}\prod\lVert f_j\rVert$ | at most $N$ particles; smeared insertions |
| spectral route $\to$ direct route as the mesh $\to0$ and $\Lambda\to\infty$ | each fixed finite order; shared O1 to O3 under the conditions of III.07.C02 or III.07.C03, for which $H\ge0$ |
| $i\hbar D_c'(0)=\gamma+\int w\lvert u\rvert^2\lvert v\rvert^2$ | the conditions of III.10.T03: $2s>d$, unit modes in the form domain of $h_0$, no interaction but the contact weight $w\ge0$ between the species and $\gamma N_1N_2$, $\gamma\ge0$; first order in $t$ at $t=0$ |

**Evidence by kind of model.** *Finite modes:* Appendix A.10 (Two modes), formal; Appendix A.10 (From the continuum to two modes, and what could be observed), formal in part, with the full dynamics of III.10.T03 in the continuum. *Continuum:* Appendix A.10 (Every finite order in the continuum), by hand on the sectors with the abstract chain formal. *Parameters of the worked case:* $d=1$, $s=1$, constant $w_0$, Gaussian packets; with $w_0=\sigma=\hbar=\kappa=1$ and $\epsilon=0$ the overlaps at $\ell=0,1,2$ are $0.3989$, $0.2420$, $0.0540$.

#### Conditions and open points of chapter 10

**Conditional.** The existence of smeared correlations of every finite order (III.10.C01), the agreement of the two routes (III.10.C02) and the convergence of finite-mode calculations (III.10.C03) are all proved under the conditions of chapter 7 and the shared premises O1 to O3.

**Not shown.**
- Agreement with a statistical law given independently: Paper IV, chapter 4.
- Equivalence of all joint weights.
- Correlations of infinite order, generating functions, or bounds uniform in the order.
- Statements on signalling: none of locality of support, commutation at equal times and collective coupling decides it alone, and no claim is made.
- The remainder of the initial slope.


## Appendix B: what is established, what is conditional and what is open

This appendix records, for the whole paper, what has been established, on what each result rests, what is not shown, and what the other papers take from this one.

### What has been established

**Representation.** Given an algebra of observables with a state, the inner product space, the amplitudes and the action of observables as operators are constructed. Labels of commuting operators, their degeneracy, selection, conservation and completeness are theorems in finite dimension. For one energy the spectral type is decided by exact criteria; a scale action leaves it open; a cost that grows without bound on weight spaces of finite rank, or a factorized model, decides it.

**Evolution.** The scalar wave equation follows from one functional; in one space dimension, where the wave does not vanish, it is equivalent to two statistical equations. The generator is self-adjoint on a stated domain for bounded non-negative potentials; the norm is conserved; the uncertainty relation holds on the whole common domain.

**Measurement.** Weights are non-negative and normalized without interpretation. The reading of a weight as a probability is an input; for a sharp outcome on identical pure preparations it can be expressed as a rule for the vanishing weight of the wrong frequencies; that this weight vanishes is proved without the rule. The projection update is the only operation with the given weight that leaves unchanged every state for which the outcome is certain.

**Composition.** Restriction to a part keeps local expectations, the trace and positivity, and is the only map that keeps the expectation of every observable of the part (remark after III.04.T01). A pure state is a product, and so separable, exactly when all two-by-two minors of the matrix of its coefficients $\psi_{ij}$ vanish. The reduced dynamics of a product state under a joint unitary evolution is a state and need not compose.

**Many bodies.** Under the condition that exchange keeps the ray there are two sectors. The occupancy rule of fermions follows from the symmetry of exchange, and so do both operator algebras, for the maps that remove and insert one particle as normalized in III.05.T04 to III.05.T06.

**Fields.** The free equations of second and first order and the quadratic gauge action are obtained from their selections; the expression of the field strength as a commutator is an identity. For interacting bosons with bounded non-negative contact terms, collective terms bounded and non-negative in each sector, and $2s>d(p-1)$, there exist a unique self-adjoint generator, a unitary evolution, and correlations of every finite order, for preparations with the moment of that order, on which two routes agree, and finite-mode calculations converge for increasing spaces of modes with dense union in the form domain. On a configuration of the geometry with a scale dimension the scalar equation and the first-order equation have one quadratic form, with the flat and the static gravitational equations as cases (III.06.C04, III.06.C05), and a scale mode restricted to it carries a phase factor (III.06.T04).

**Correlations.** For two species with a contact weight between them and a collective term independent of distance, the initial slope of the connected signal is the sum of the two contributions (III.10.T03); for Gaussian packets on the line and a constant contact weight, two distances determine both strengths (III.10.T04).

**Statistics and thermodynamics.** The equilibrium state has, in finite dimension and at positive temperature, the least free energy among all states, commuting or not. For modes without interaction, with energy linear in the occupation, the two occupation distributions follow from it, with a chemical potential, and the exchange symmetry of the sector; in an explicit interacting model of two bosonic modes the Bose law fails. In finite dimension, closed evolution keeps the spectrum and the entropy; an operation of one state space into itself that preserves the trace lowers the entropy of no state exactly when it preserves the identity; one contact with an uncorrelated reservoir in equilibrium satisfies $\Delta S_S\ge\beta Q$.

### Each branch at a glance

<!-- caption: Representation, domain and rules of each branch -->

| Branch (chapter) | Representation | Domain | Generator or transformation | Measurement rule | Statistical rule |
|---|---|---|---|---|---|
| labels (1) | an algebra with a state; its inner product space; commuting matrices; multiplication operators | finite dimension for joint labels; the domain of a multiplication operator | commuting families; the bracket of three generators; a scale action | weights of joint projections; weights of sets of values | — |
| one scalar system (2) | square-integrable functions | the domain of $-\nabla^2$, for bounded non-negative potentials; the common domain of position and momentum | $H=H_0+V$; the unitary group | means and variances in a state | — |
| measurement (3) | matrices with the trace | finite dimension | operations | weights $\mathrm{Tr}(\rho E)$; the projection update | the correspondence with probability (input); frequencies in repeated preparation |
| composites (4) | the tensor product | finite dimension | joint unitaries; operations on a part | local readings through the partial trace | — |
| identical systems (5) | the symmetric and the antisymmetric sector; occupations | vectors with finitely many particles | mode operators with their relations | number operators | sums over occupations with given weights |
| free and gauge fields (6) | modes; fields as indexed families | smeared fields; finite-particle vectors | the wave operator; the first-order operator; covariant derivatives | not treated in this chapter: the readings are those of chapters 3 and 10 | — |
| interacting fields (7, 10) | all numbers of bosons with a closed form | the form domain in each sector, for $2s>d(p-1)$ | the self-adjoint operator of the form; its unitary group | smeared correlations of finite order for prepared states | — |
| statistics (8) | density operators; traces over modes | where the trace converges | — | means in the equilibrium state | equilibrium weights (input); the exchange symmetry; a chemical potential |
| thermodynamics (9) | density matrices | finite dimension | unitaries; operations; a contact with a reservoir | energy and entropy as readings | inequalities for operations that preserve the identity and for one contact |

### Theorems, selections, inputs

<!-- caption: Standing of the principal statements -->

| Kind | Items |
|---|---|
| inputs | the correspondence of weight and probability, of which the trace rule for means is the form for expectations (III.03.I01); the sector of exchange (premise X3 of chapter 5); the equilibrium weights, with or without a chemical potential (premises E1 and E3 of chapter 8) |
| selections of a realization | the algebra and the state; finite dimension; the tensor product; the wave functional; the expansion of a field in modes; the response of the scalar field; the first-order relations; the connection and the response of the gauge field; the configuration of scale with its clock rate and spatial metric, and the torsion-free metric connection on it; the cross response and the phase rule of the two-mode model; the continuum data of the interacting model |
| conditions proposed here | exchange keeps the ray; the change at an outcome is an operation with the total weight $\mathrm{Tr}(P\rho)$; an outcome that is certain changes nothing; a reservoir that is uncorrelated and in equilibrium at the beginning of a contact |
| theorems, given the above | everything listed in the first section of this appendix, except the input named there |

### What is not shown

- **A construction from the two principles.** The theory is built here from an algebra with a state and selections; where the two principles reappear they describe an object already obtained.
- **A general classification of quantum numbers** with every kind of label placed.
- **Unbounded polynomial potentials**, the oscillator among them: the algebraic relations behind the equations of the means are for polynomial $V$, the evolution theorem is for bounded $V$, and only a constant $V$ satisfies both hypotheses (remark after III.02.T05). For a polynomial $V$ that is not constant the evolution and the equations of the means are not proved together here.
- **The inputs:** probability from dynamics; the sector from another property; equilibrium from dynamics.
- **Several dimensions** in the formal statements on position and momentum, beyond the commutators on differentiable functions.
- **Infinite dimension** for measurement, composition, entropy.
- **A necessary and sufficient criterion of entanglement** for mixed states in arbitrary finite dimension.
- **Interacting fermions.**
- **The case $2s\le d(p-1)$,** including two-particle contact in three dimensions with a second-order kinetic term.
- **A quantized gauge field;** sources for the gauge field.
- **Equivalence of all joint weights** of two descriptions; agreement with an independent statistical law (Paper IV, chapter 4).
- **The limit of a large box with interaction;** an attractive interaction; a general law of occupations with interaction (the two-mode example III.08.X01 shows only that the law without interaction fails).
- **A rate inequality for density matrices;** repeated contact with one reservoir.
- **A decision by observation between this theory and an established one.** The comparisons of Appendix O test equations whose form both share.

For each unformalized step that involves an unbounded operator, infinite dimension or a continuum field, the chapter or Appendix L gives the place of the written proof or states the gap.

### What Paper IV takes from this paper

Paper IV takes from this paper, as its main items, the free equations on a configuration of scale (III.06.C01, III.06.C02, III.06.C04, III.06.C05, III.06.T04) and the bound for the rate of place (III.02.T11), for the common origin of the kinematic, the static gravitational and the free quantum equations; the agreement of two routes under shared inputs (chapter 10) and the time average (III.03.T04), to be set against independent statistical laws; the equations of the means (chapter 2), for the comparison with classical mechanics; the case of a state and a quantity diagonal in one basis, common to classical and quantum statistics (chapters 3, 8); and the spectral types and the counting bound (chapter 1), for the comparison of discrete and continuous descriptions.


## Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I. This appendix states what differs for Paper III. Evidence is recorded separately for finite dimension, finitely many modes and continuum models. The proof assistant is Lean 4, de Moura and Ullrich (2021), with the library Mathlib, The mathlib Community (2020).

### L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 57 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 36 |
| L0 | not formalized | 0 |
| NA | outside formal proof | 7 |

The counts refer to 100 statements. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less, the entry is L2 and the gap is named. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built with the network unavailable.

**Excluded.** The inputs (probability; the sector of exchange; equilibrium) are excluded, and so are the cited theorems: the spectral theorem and the unitary group; the isotypic decomposition with Schur's lemma; the polar decomposition of a closed operator; the min–max principle for the eigenvalues of forms; the passage from convergence of resolvents to convergence of groups; the Fourier transform; that an operator with a trace is compact and that a non-zero compact self-adjoint operator has an eigenvector (used in III.08.P01).

### L.2 Representation, by kind of model

**Finite dimension.** States, effects, projections, operations and partial traces are complex matrices over a finite index type; the entropy is a function of the spectrum. Formal for the whole statement, among others: III.01.T07 (for vector spaces over any field), III.03.T01, III.03.T02, III.03.T03, III.03.C01, III.03.C02, III.04.T01, III.04.X01, III.04.T02, III.04.T03, III.04.T04, III.04.T05, III.04.T06, III.04.T07 (for bounded operators), III.04.C01, III.08.T01, III.08.T02, III.08.T03, III.08.C02, III.08.T06, III.09.T01, III.09.X01, III.09.T02, III.09.T03, III.09.C01, III.09.C02; formal in part, as the table of statements says, among them: III.02.T06, III.09.X02.

**Finitely many modes.** Mode operators are maps on sequences of components; identities hold on components, and for bosons on every sequence with no condition of summability. Formal, among others: III.05.T05, III.05.T07, III.06.T02, III.07.T02, III.07.T01 (on square-summable sequences), III.10.T01, III.08.T04, III.08.C01, III.08.T07; formal in part: III.05.T04, III.06.T01. A cut-off of the occupations changes the algebra (III.06.T02): statements for a cut-off model are not statements for the modes.

**Continuum.** Mathlib contains no space of symmetric functions of several points. The following are formal: the inequalities and the criterion behind the contact estimate (III.07.C01), the abstract passage from a closed form to its operator and the addition of a bounded term (III.07.C02, III.07.C03, III.02.C02), the abstract chain of strong convergence (III.10.C02), and, on the line, the identity of position and momentum on the whole common domain (III.02.T07). Every statement on the sectors of the continuum is proved by hand. **No check in a finite sector is extrapolated to the full space.**

**The target statements.**

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| III.02.T01 | norm preservation under unitary evolution | `inner_product_conserved`, `inner_product_constant`; `norm_conserved_with_potential` | two differentiable solutions with values in a subspace on which the generator is symmetric, the whole space included; an abstract symmetric operator on a domain plus a bounded symmetric term. The inner product is that of the space; positivity is not used; the unitary group itself is cited |
| III.03.T01 | normalization of the weights of a finite complete readout | `outcome_weights_sum`, `outcome_weight_nonneg`, `effect_weight_nonneg_general` | finite dimension. Positivity and completeness enter separately; the identity of a weight with a squared norm is `projection_weight_squared_norm` and `basis_weight_squared_overlap` (`weight_is_squared_norm` is the uniqueness of the additive function, not that identity); the Born correspondence is not part of any of them |
| III.07.T01 | two-mode dynamics | `diagonal_selfadjoint`, `phase_group_law`, `phase_norm`, `phase_strongly_continuous`, `phase_equation_every_time`, on components; `diagonalEvolution_add`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`, `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt`, for the operator $U(t)$ | all number sectors of two modes, on square-summable sequences. The continuum trace estimates, self-adjointness on the sectors and the extension to the full space are separate (III.07.C01, III.07.C02) and are by hand |
| III.10.T01 | two-mode correlations, direct against spectral sums | `two_routes`, `connected_unique` | the preparation in the state without quanta; the stated order |
| III.08.T01 | the equilibrium state and the free energy | `gibbs_state`, `free_energy_minimum_iff`, `free_energy_minimum_matrix`, `gibbs_free_energy_value`; in spectral form `klein_spectral`, `gibbs_minimizes_general` | finite dimension, for matrices. Zero eigenvalues of the state are allowed; convergence does not arise |
| III.09.T01 | spectral invariance under unitary conjugation and the entropy | `unitary_conj_charpoly`, `entropy_unitary`, `energy_kept` | finite dimension. Open dynamics is treated independently: `unital_entropy_matrix`, `reservoir_inequality` |

### L.3 Theorem map

The map of formal statements is in the Supplemental Material. The declarations are contained in the modules `AbstractPhysics.AbstractStructure.QuantumTheory` and `AbstractPhysics.QuantumPhysics.{QuantumMechanics, QuantumFieldTheory, QuantumStatisticalMechanics, ManyBody}`, in the modules `PhaseOne.CoverageQuantum` and those whose names continue it, and, for some statements, in others that the map names.

### L.4 Assumptions and trust

The assumptions and the basis of trust are as in Paper I.

### L.5 Reproduction

The procedure is that of Paper I, section L.5.

### L.6 Results and limits

<!-- caption: Unformalized steps that involve an unbounded operator, infinite dimension or a continuum field, each with the place of its written proof or its gap -->

| Step | Statement | Written proof | State |
|---|---|---|---|
| the spectral theorem; projections of sets | III.01.K01 | cited (Teschl 3.7) | not formal |
| a vector of the continuous subspace has a measure without atoms | III.01.T04 | cited | not formal |
| discreteness from a threshold | III.01.C01 | with the cited spectral theorem (III.01.K01) | the count formal; the application to spectral projections by hand |
| the spectrum of the factorized pair | III.01.C02 | uses the polar decomposition | gap: cited step |
| the wave equation from the functional for general fields | III.02.C01 | chapter 2 | the variation at a point, and that an integral vanishing for all variations gives the equation, formal; the integral and its boundary terms by hand |
| self-adjointness of $H_0+V$ | III.02.C02 | Appendix M.2 | abstract steps formal |
| the unitary group | III.02.T01 | cited (Teschl 5.1) | not formal |
| the commutator on the common domain in several dimensions | III.02.T07 | chapter 2 | formal on the line |
| the bound for the group rate on amplitudes with a weak derivative | III.02.T11 | chapter 2 | the commutator on differentiable amplitudes and the abstract bound formal |
| the time average | III.03.T04 | chapter 3 | the average and its limit as the sum over levels formal for a finite measure on the line, and in finite dimension for the spectral measure of a self-adjoint matrix; in infinite dimension the spectral measure cited |
| the adjoint of a mode operator on the space of square-summable sequences (not a part of the statement) | III.05.T05 | not written out | formal on basis vectors |
| both sectors by one construction | III.05.T06 | chapter 5; a program in exact arithmetic | the third relation and the first on a sector formal; the rest by hand |
| the scalar and the gauge action; the gauge equation | III.06.C01, III.06.C03 | chapter 6 | one integration by parts formal, the symmetry of the response by hand (C01); the radial integral and the count of pairs (C03) |
| the scalar equation on a configuration, in four variables | III.06.C04 | chapter 6 | the step of variation in one variable and the static coefficients formal |
| the first-order equation on the static family with its connection terms | III.06.C05 | chapter 6; the terms checked by program R01 | the symbol in a diagonal frame and the radial coefficient formal |
| the contact estimate on the sectors | III.07.C01 | Appendix M.3 and M.10 | inequalities formal |
| the generator and evolution on the full space | III.07.C02, III.07.C03 | Appendix M.2 and M.10 | abstract steps formal |
| correlations of every finite order in the continuum | III.10.C01, III.10.C02 | Appendix M.10 | the product bound from the bounds of the single insertions, and the chain of strong convergence, formal |
| convergence of finite-mode calculations | III.10.C03 | Appendix M.10 | abstract chain formal |
| no trace for a free particle; densities | III.08.P01 | Appendix M.10 | that a multiplication with null level sets has no eigenfunction, and that this is so for $e^{-\beta(\epsilon+\kappa\lvert k\rvert^{2s})}$, formal; the Fourier transform and the densities by hand |
| the interacting model on a box | III.08.C03 | Appendix M.10 | two comparisons of sums of weights formal; the rest by hand |

**Not formal (L0):** none. Every statement with something to prove has a formal part; what is proved only by hand is named in the row of each statement marked L2.

**Further unformalized steps of the same kind,** each by hand in its chapter: the types and multiplicities of the three spectra of III.01.X02; the superposition of modes for a general square-integrable initial function (III.02.T03, with the Fourier transform cited); the statement of III.02.T06 for unbounded operators; the integral of III.02.T04 over space (a remark after III.02.T01); the integrated form of III.02.T09; the restricted form in III.10.T02; the slope of III.10.T03, with the spectral measure as a hypothesis of the formal part; higher derivatives (III.08.T05); the kernel for a complete orthonormal family of modes (III.06.T01).


## Appendix M: mathematics

This appendix collects material on operator domains, convergence, closed forms, correlations and model parameters, to which the chapters refer.

### M.1 Operator domains used in the paper

| Operator | Domain | Property | Where |
|---|---|---|---|
| multiplication by a real function $h$ | $\{\psi:\ h\psi\ \text{square-integrable}\}$ | self-adjoint; eigenvalue $a$ exactly when $\{h=a\}$ has positive measure ($\sigma$-finite measure) | III.01.T03 |
| $H_0=-b\nabla^2$ | $\{\psi:\ \lvert\mathbf k\rvert^2\widehat\psi\ \text{square-integrable}\}$ | self-adjoint, non-negative | III.02.C02 |
| $H_0+V$, $0\le V\le v$ | the domain of $H_0$ | self-adjoint, non-negative; the only operator of its form | III.02.C02 |
| position and momentum of one coordinate | $D_j=\{\psi:\ x_j\psi,\ k_j\widehat\psi$ square-integrable$\}$ | the commutator as a form on $D_j$ | III.02.T07 |
| $A=\partial_x+\tanh x$ and its adjoint | once weakly differentiable functions; the products on twice differentiable | closed; $A^*A$, $AA^*$ self-adjoint | III.01.C02 |
| mode operators $a_j$, $a_j^\dagger$ | vectors with finitely many particles | $[a_i,a_j^\dagger]=\delta_{ij}$ there | III.05.T05 |
| the two-mode $H$ | $\{c:\ \sum E_{nm}^2\lvert c_{nm}\rvert^2<\infty\}$ | self-adjoint | III.07.T01 |
| $H_n$ of the contact form in the sector $n$ | determined by the closed form on the symmetric Sobolev space of order $s$ | self-adjoint, non-negative | III.07.C02 |
| $\widetilde H_n=H_n+B_n$ | the domain of $H_n$ | self-adjoint | III.07.C03 |

### M.2 From a closed form to its operator

Let $q$ be a densely defined, closed, non-negative form on a Hilbert space $\mathcal H$, and $V$ its domain with the inner product $\langle u,v\rangle_V=\langle u,v\rangle+q(u,v)$, complete by closedness. Let $j:V\to\mathcal H$ be the inclusion, bounded with dense range. Put $R=j\,j^*$: for $f\in\mathcal H$, $Rf$ is the element $u$ of $V$ with $\langle v,u\rangle_V=\langle jv,f\rangle$ for all $v\in V$. Then $R$ is bounded, self-adjoint, injective, with $0\le R\le1$, and $H=R^{-1}-1$ on the range of $R$ is self-adjoint and non-negative, with $q(v,u)=\langle v,Hu\rangle$ for $u$ in its domain. Every self-adjoint operator with this property coincides with this $H$.

*The form domain.* The domain of $H$ is dense in $V$ for the inner product of $V$: if $v$ is orthogonal in $V$ to every $j^*f$ then $\langle jv,f\rangle=0$ for all $f$, and $v=0$. On the domain of $H$, $\lVert u\rVert_V^2=\langle u,(1+H)u\rangle=\lVert(1+H)^{1/2}u\rVert^2$, and that domain is a core of $(1+H)^{1/2}$ by the spectral theorem. Hence $V$ is the domain of $(1+H)^{1/2}$, $q(u,v)=\langle H^{1/2}u,H^{1/2}v\rangle$ on it, the unitary group maps $V$ into itself, and $\int e\,d\mu_\psi(e)=q[\psi]$ for $\psi$ in $V$. (By hand.)

*Adding a bounded term.* If $\widetilde q=q+\langle\cdot,B\cdot\rangle$ with $B$ bounded, self-adjoint and non-negative, the two inner products on $V$ are equivalent, and $x=\widetilde Rf$ exactly when $x=Rg$ with $g+Bx=f$: the domain is unchanged and $\widetilde H=H+B$.

These are the abstract steps that are formal (`form_identity`, `ham_domain_iff`, `H_selfadjoint`, `ham_nonneg`, `operator_unique`; for the bounded term `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg`, and, with the completeness of the new form space as a hypothesis, `operator_of_sum`, `ham_of_sum`). The unitary group $e^{-itH/\hbar}$ of a self-adjoint $H$ is the cited theorem.

### M.3 The contact estimate (III.07.C01)

Let $\psi$ be smooth and rapidly decreasing on $\mathbb R^{dn}$, and consider the subspace where the first $r$ points coincide, of codimension $c=d(r-1)$. In orthogonal coordinates $(t,\eta)$ adapted to it, with frequencies $(k,\xi)$, the Fourier transform in $t$ of the restriction to $\eta=0$ is $(2\pi)^{-c/2}\int\widehat\psi(k,\xi)\,d\xi$. By the weighted Cauchy–Schwarz inequality with $w(\xi)=(1+|\xi|^2)^s$,

$$\Big|\int\widehat\psi(k,\xi)\,d\xi\Big|^2\le\int_{\mathbb R^c}\frac{d\xi}{(1+|\xi|^2)^s}\cdot\int(1+|\xi|^2)^s\,|\widehat\psi(k,\xi)|^2\,d\xi .$$

The first integral is finite exactly when $2s>c$: in polar coordinates it is a multiple of $\int_0^\infty\rho^{c-1}(1+\rho^2)^{-s}d\rho$. Integrating over $k$ bounds the squared norm of the restriction by a constant times $\int(1+|\xi|^2)^s|\widehat\psi|^2$, and $(1+|\xi|^2)^s\le(1+\sum_j|k_j|^2)^s\le(n+1)^{s-1}\big(1+\sum_j|k_j|^{2s}\big)$ for $s\ge1$ bounds this by the free form plus the norm. The constants depend on $n$ and $r$; nothing uniform in $n$ is used.

### M.4 The ladder (III.01.C03)

With $J_\pm=J_1\pm iJ_2$: $[J_3,J_\pm]=\pm J_\pm$, $[J_+,J_-]=2J_3$ and $J^2=J_-J_++J_3(J_3+1)$. Let $J_3v_0=s\,v_0$ with $s$ the largest value, so $J_+v_0=0$, and $v_k=J_-^kv_0$. By induction $J_3v_k=(s-k)v_k$ and $J_+v_k=k(2s-k+1)\,v_{k-1}$: indeed $J_+v_{k+1}=J_+J_-v_k=(J_-J_++2J_3)v_k=\big(k(2s-k+1)+2(s-k)\big)v_k=(k+1)(2s-k)\,v_k$. Hence $\lVert v_{k+1}\rVert^2=\langle v_k,J_+J_-v_k\rangle=(k+1)(2s-k)\lVert v_k\rVert^2$. If $v_n\ne0$ and $v_{n+1}=0$ then $(n+1)(2s-n)=0$, so $2s=n$. On $v_0$: $J^2v_0=s(s+1)v_0$, and $J^2$ commutes with all three, so it has this value on the span.

### M.5 The update rule (III.03.C01), the steps in full

Condition (i) is $\mathrm{Tr}\big(\rho\sum_aK_a^\dagger K_a\big)=\mathrm{Tr}(\rho P)$ for all $\rho$, hence $\sum_aK_a^\dagger K_a=P$. For $\psi$ with $P\psi=0$: $\sum_a\lVert K_a\psi\rVert^2=0$, so $K_a(1-P)=0$. For a unit $\psi$ in the range of $P$, the state $\psi\psi^\dagger$ has the outcome certain, and (ii) gives $\sum_a(K_a\psi)(K_a\psi)^\dagger=\psi\psi^\dagger$; a sum of positive semidefinite matrices of rank at most one equal to a matrix of rank one forces each summand to be a multiple of it, so $K_a\psi=c_a(\psi)\psi$. For two independent vectors $\psi$, $\phi$ of the range, linearity on $\psi+\phi$ gives $c_a(\psi)=c_a(\phi)$. So $K_a=c_aP$ on the range, and $\sum_a|c_a|^2=1$ (for $P=0$ every $K_a$ is zero by the first step).

### M.6 Closed forms of the two-mode model

$E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$. Partition function: $Z=\sum_n e^{-\beta\epsilon_1n}\big(1-e^{-\beta(\epsilon_2+gn)}\big)^{-1}\le\big((1-e^{-\beta\epsilon_1})(1-e^{-\beta\epsilon_2})\big)^{-1}$ for $g\ge0$, since each factor is at most $(1-e^{-\beta\epsilon_2})^{-1}$. Correlations, with $\theta=t/\hbar$: $C_j=e^{-i\theta\epsilon_j}$, $D=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}(e^{-ig\theta}-1)$; $|D_c|=2|\sin(g\theta/2)|$.

### M.7 Convergence used in chapter 8

*One mode.* $\sum_ne^{-xn}$ converges exactly for $x>0$. *Infinitely many modes.* $\prod_j(1-r_j)^{-1}$ with $0\le r_j<1$ converges exactly when $\sum_jr_j$ does: $-\ln(1-r)\ge r$, and $-\ln(1-r)\le r/(1-r)$ with $r_j\to0$. *Differentiation.* If $\sum_iE_i^ke^{-\beta E_i}$ converges locally uniformly in $\beta$ for $k=0,1,2$, the sum may be differentiated twice term by term. For the two-mode model: $E_{nm}^ke^{-\beta E_{nm}}\le E_{nm}^ke^{-\beta_0(\epsilon_1n+\epsilon_2m)}$ for $\beta\ge\beta_0>0$ and $g\ge0$, and $E_{nm}$ grows polynomially.

### M.8 Subadditivity and the reservoir inequality (III.09.C01)

For a state $\tau$ of two parts with reductions $\tau_S$, $\tau_R$: $S(\tau_S)+S(\tau_R)-S(\tau)=\mathrm{Tr}\,\tau\big(\ln\tau-\ln(\tau_S\otimes\tau_R)\big)\ge0$ by the inequality of Klein; the kernel of $\tau_S\otimes\tau_R$ is contained in that of $\tau$ (if $\tau_Su=0$ then $\mathrm{Tr}\,\tau(uu^\dagger\otimes1)=0$), so the traces are taken on the support of $\tau_S\otimes\tau_R$, where the inequality applies. For the reservoir, with $\gamma=e^{-\beta H_R}/Z_R$: $\mathrm{Tr}\,\tau_R(\ln\tau_R-\ln\gamma)\ge0$ is $-S(\tau_R)+\beta\,\mathrm{Tr}(H_R\tau_R)+\ln Z_R\ge0$, and $S(\gamma)=\beta\,\mathrm{Tr}(H_R\gamma)+\ln Z_R$; subtracting, $S(\tau_R)-S(\gamma)\le\beta\,\Delta E_R$. With $S(\tau')=S(\rho)+S(\gamma)$ for the joint closed evolution:

$$\Delta S_S+\beta\,\Delta E_R=\big[S(\tau'_S)+S(\tau'_R)-S(\tau')\big]+\mathrm{Tr}\,\tau'_R\big(\ln\tau'_R-\ln\gamma\big)\ \ge0 .$$

### M.9 Parameters of the worked cases

| Case | Parameters | Values |
|---|---|---|
| two-mode correlations (III.10.T01) | $\hbar=1$, $\epsilon_1=2$, $\epsilon_2=3$, $g=1$, $t=\pi$ | $C_1=1$, $C_2=-1$, $D=1$, $D_c=2$ |
| Gaussian packets (III.10.T03) | $d=1$, $s=1$, $w_0=\sigma=\hbar=\kappa=1$, $\epsilon=0$ | overlaps at $\ell=0,1,2$: $0.3989$, $0.2420$, $0.0540$ |
| slope ratios at $\ell=2\sigma$ (III.10.T04) | $L=\gamma$ | contact $e^{-2}=0.1353$; collective $1$; both $0.5677$ |
| the correlation bound (III.04.T05) | $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$ | $14/5$ |
| a mixed spectrum (III.01.X02) | $\psi=\sqrt3\,x$ on $[0,1]$ | weight $1/8$ on the level $-1$ |

### M.10 Proofs of the conditional theorems of chapters 7, 10 and 8

Throughout, $V_n$ is the form domain of the free form in the sector of $n$ particles, with the norm $\lVert\psi\rVert_{V_n}^2=\lVert\psi\rVert^2+q_{0,n}[\psi]$.

**The assembly of III.07.C01.** Since $\sum_j|k_j|^{2s}\le(\sum_j|k_j|^2)^s\le(1+|k|^2)^s\le(n+1)^{s-1}(1+\sum_j|k_j|^{2s})$ for integer $s\ge1$, the norm of $V_n$ is equivalent to that of the Sobolev space of order $s$ on $\mathbb R^{dn}$, restricted to symmetric functions; $V_n$ is a closed subspace of that space and so complete. Smooth functions of compact support are dense in the Sobolev space, and the symmetrization, a bounded projection of that space under which smooth functions of compact support remain such, carries a dense set to a dense set of $V_n$. By M.3 the map $T_{r,n}$, defined on smooth functions, satisfies $\lVert T_{r,n}\psi\rVert^2\le C_{n,r}\lVert\psi\rVert_{V_n}^2$ when $2s>d(r-1)$, and extends by continuity to $V_n$; the contact form is defined by this extension, and $0\le q_{r,n}[\psi]\le\binom nr\lVert W_r\rVert_\infty C_{n,r}\lVert\psi\rVert_{V_n}^2$. Hence, for $2s>d(p-1)$,

$$\lVert\psi\rVert_{V_n}^2\le\lVert\psi\rVert^2+q_n[\psi]\le\Big(1+\sum_r\tbinom nr\lVert W_r\rVert_\infty C_{n,r}\Big)\lVert\psi\rVert_{V_n}^2 :$$

the norm of $q_n$ is equivalent to that of $V_n$, the form is non-negative, and it is closed because $V_n$ is complete in an equivalent norm. ∎

**III.07.C02.** (1) The domain of $q$ is the set of $\psi=(\psi_n)$ with $\psi_n\in V_n$ and $\sum_n(\lVert\psi_n\rVert^2+q_n[\psi_n])<\infty$. It contains the vectors with finitely many non-zero components, each in its $V_n$, and these are dense. If $\psi^{(k)}$ is a Cauchy sequence in the norm of the form, each component is a Cauchy sequence in its sector and converges there, by the closedness of $q_n$, to some $\psi_n$; for every $N$, $\sum_{n\le N}(\lVert\psi_n-\psi^{(k)}_n\rVert^2+q_n[\psi_n-\psi^{(k)}_n])\le\limsup_l\lVert\psi^{(l)}-\psi^{(k)}\rVert_q^2$, and letting $N\to\infty$ shows that $\psi$ is in the domain and is the limit. (2) The existence and uniqueness of $H$ follow from M.2. The form and the inner product are orthogonal sums over the sectors, so for $f$ in one sector the element $Rf$ of M.2 lies in the same sector: $R$, and with it $H=R^{-1}-1$, is the sum of its parts in the sectors. (3) The unitary group is the theorem of Stone (1932). For $\psi_0$ in the domain of $H$, $\psi(t)=U(t)\psi_0$ is differentiable with $i\hbar\dot\psi=H\psi$; if $\phi$ is a solution with $\phi(0)=0$ then $\tfrac d{dt}\lVert\phi\rVert^2=\tfrac2\hbar\,\mathrm{Im}\langle\phi,H\phi\rangle=0$. For $\psi_0$ and $v$ in the form domain put $\chi=(1+H)^{1/2}\psi_0$ and $w=(1+H)^{1/2}v$; then $\langle v,U(t)\psi_0\rangle=\langle w,U(t)(1+H)^{-1}\chi\rangle$ with $(1+H)^{-1}\chi$ in the domain of $H$, so $i\hbar\,\tfrac d{dt}\langle v,\psi(t)\rangle=q(v,\psi(t))$: the weak form. If $\phi$ has values in the form domain, is continuous in the norm of the space, satisfies the weak form and $\phi(0)=0$, then for $v$ in the domain of $H$ (the difference quotient of $U(t)v$ converges in norm, and $\phi(t+h)\to\phi(t)$ in norm) the function $\langle U(t)v,\phi(t)\rangle$ has derivative $\tfrac i\hbar q(U(t)v,\phi)-\tfrac i\hbar q(U(t)v,\phi)=0$, so it vanishes, and such $U(t)v$ are dense: $\phi=0$. ∎

**III.07.C03.** The statement follows from M.2, *Adding a bounded term*, applied in each sector; the sum over sectors is then treated as in III.07.C02, the $B_n$ being non-negative. ∎

**III.10.C01.** By the Cauchy–Schwarz inequality in the variable $x$, $|(a(f)\psi)_{n-1}(Y)|^2\le n\lVert f\rVert^2\int|\psi_n(x,Y)|^2dx$; integrate over $Y$. The vector $a^\dagger(f)\psi_n$ is $\sqrt{n+1}$ times the symmetrization of $f\otimes\psi_n$, and the symmetrization is a projection. The evolution keeps every sector and the norm. Vectors in different sectors are orthogonal, and each factor raises the number of particles by at most one, so on a vector with at most $N$ particles the $m$ factors contribute at most $\sqrt{N+1}\cdots\sqrt{N+m}\ \prod_j\lVert f_j\rVert$. ∎

**III.10.C02.** $U(t)-U_\Lambda(t)=\int\big(e^{-ite/\hbar}-\sum_je^{-ite_j/\hbar}1_{I_j}(e)\big)dP_H(e)$. On a bin the integrand is at most $|t|\,|e-e_j|/\hbar\le|t|\cdot\mathrm{mesh}/\hbar$ in modulus; above $\Lambda$ it has modulus one. This gives the bound. For the correlation, replace the factors $U$ by $U_\Lambda$ one at a time, from the left: the difference of the two routes is a sum of $m+1$ terms, in each of which $U-U_\Lambda$ acts on a fixed vector $\xi_k$, built with the exact evolution from $\psi$ and not depending on the bins, while the factors to its left are operators $B_j$ and contractions $U_\Lambda$ that keep the sectors, bounded together by III.10.C01 on vectors with at most $N+m$ particles. Each term tends to zero because $\lVert P_H((\Lambda,\infty))\xi_k\rVert\to0$. The connected moments are polynomials in the moments. For a mixture admitted by O1 the same holds: on the sector of $n$ particles each product is bounded by $\sqrt{(n+m)!/n!}\prod_j\lVert f_j\rVert$, the same bound holds for the approximants, and this is summable against the mixture by O1 (a product $X$ of $m$ insertions shifts the number of particles by a fixed amount, so $\lVert X\psi\rVert^2=\sum_n\lVert X\psi_n\rVert^2\le\prod_j\lVert f_j\rVert^2\sum_n\frac{(n+m)!}{n!}\lVert\psi_n\rVert^2$ with $(n+m)!/n!\le m!\,(1+n)^m$, also for a preparation with elements between sectors), so the convergence passes to the mixture by dominated convergence; the same argument serves III.10.C03. ∎

**III.10.C03.** Here $P_M$ is the orthogonal projection of the sector onto the symmetric tensors over $V_M$. Let $V$ be the form domain of the sector (written $V_n$ above) with its inner product $\langle u,v\rangle_V=\langle u,v\rangle+q(u,v)$, and $\Pi_M$ the orthogonal projection of $V$ onto the subspace built from $V_M$. For $f$ in the sector, $u=(1+H)^{-1}f$ is the element of $V$ with $\langle v,u\rangle_V=\langle v,f\rangle$ for all $v$ in $V$, and $u_M=(1+H_M)^{-1}P_Mf$ is the element of the subspace with the same property for all $v$ in the subspace: so $u_M=\Pi_Mu$. The union of the subspaces is dense in $V$: since $1+\sum_j|k_j|^{2s}\le\prod_j(1+|k_j|^{2s})$, the Hilbert tensor product of $n$ copies of the one-particle form domain is contained continuously and densely in the Sobolev space of order $s$ on $\mathbb R^{dn}$; algebraic products of elements of $\bigcup_MV_M$ are dense in that product; the symmetrization is bounded; and the norm of $q_n$ is equivalent to the Sobolev norm by III.07.C01. Hence $\Pi_Mu\to u$ in $V$ and so in the sector. Strong convergence of the resolvents gives strong convergence of the unitary groups for each $t$ (Reed and Simon (1975, 1980), vol. I, Theorems VIII.20 and VIII.21, applied to the operators $\widehat H_M=H_M\oplus M(1-P_M)$ on the whole sector: $(1+\widehat H_M)^{-1}=(1+H_M)^{-1}P_M+(1+M)^{-1}(1-P_M)\to(1+H)^{-1}$ strongly, all the operators are non-negative, so convergence at $-1$ gives convergence of the resolvents in the strong sense, and $e^{-it\widehat H_M/\hbar}P_M=U_M(t)P_M$). A correlation of fixed order is a finite product of such operators and of smeared operators, bounded together on vectors with a bounded number of particles by III.10.C01, applied to convergent vectors. ∎

**III.08.C03.** *The contact estimate on the box.* For a fixed total frequency of the $r$ points and fixed frequencies of the others, the tuples of frequencies of the $r$ points form a coset of one lattice of rank $c=d(r-1)$; the sum of $(1+|\xi|^2)^{-s}$ over a coset is bounded uniformly in the shift, by comparison with the integral over $\mathbb R^c$, exactly when $2s>c$. With this the argument of M.3 holds with sums in place of integrals. *The traces.* On a box the one-particle operator has the eigenvalues $e(k)=\epsilon+\kappa|k|^{2s}$, $k\in(2\pi/L)\mathbb Z^d$, each with the multiplicity of the internal indices, and $Z_1^0=\sum e^{-\beta e(k)}<\infty$. (1) The forms have one domain and $q_n\ge q_{0,n}$, so by the min–max principle for forms the min–max value of rank $j$ of $H_n$ is at least that of the free operator. The free values tend to infinity, hence so do those of $H_n$: its spectrum consists of eigenvalues of finite multiplicity, and the eigenvalue of rank $j$ is at least the free one; the free operator of the sector is the restriction to symmetric functions of the operator on all functions of $n$ points, whose trace is $(Z_1^0)^n$. Hence $Z_n\le Z_n^0\le(Z_1^0)^n$. For the moments, $x^me^{-\beta x}\le c_{m,\beta}\,e^{-\beta x/2}$ with $c_{m,\beta}$ bounded for $\beta$ in a compact set of positive numbers. (2) $\Xi\le\Xi_0=\prod_k(1-e^{\beta(\mu-e(k))})^{-1}$, taken with multiplicities, which converges for $\mu<\epsilon$ because $\sum_ke^{\beta(\mu-e(k))}<\infty$. $\Xi$ is a power series in $e^{\beta\mu}$ with non-negative coefficients, convergent for $\mu<\epsilon$, so it may be differentiated term by term: $\partial_\mu\ln\Xi=\beta\sum_nn\,e^{\beta\mu n}Z_n/\Xi$. ∎

**III.08.P01.** On the whole of space $e^{-\beta h_0}$ is, after the Fourier transform, multiplication by the continuous function $g(k)=e^{-\beta(\epsilon+\kappa|k|^{2s})}$: this operator is not zero and has no eigenvector, while a non-zero compact self-adjoint operator has one; an operator with a trace is compact. On a box, $Z_1(L)/L^d=(2\pi)^{-d}\,(2\pi/L)^d\sum_kg(k)$ per internal index, a Riemann sum for the continuous, integrable function $g$, which decreases along rays. For $\epsilon>0$, $\ln\Xi=-\sum_k\ln(1-g(k))$ with $0<-\ln(1-g)\le g/(1-e^{-\beta\epsilon})$, and the same argument applies. ∎


## Appendix O: comparison with observations

This appendix compares equations of the paper with classical measurements on electrons, atoms, radiation and pairs of photons. The comparisons are secondary to the theory: no statement of the chapters rests on them, and no equation was changed to fit a value. The computed value follows from the statement named and from constants that are measured; which constants are calibrated is said in section O.1. The error is one standard error as the source gives it, except in the row on scattering, where it is a probable error. Where the equation used has the form of one of established physics, that theory gives the same number, and the agreement does not decide between the two.

### O.1 Constants that are calibrated

The action constant is $a=\hbar$, with $b=\hbar^2/2m$ (III.02.C01), and $c_*$ is the measured rate of light. The mass of the electron, the Rydberg constant, the constant of fine structure and the ratio of the masses of proton and electron are the recommended values of NIST (2022). No constant is adjusted to the measurements of the table, except that the Rydberg constant is itself determined from spectra of hydrogen: the two rows on hydrogen are therefore a comparison of the form of the levels, not of their common scale.

### O.2 The comparisons

<!-- caption: Equations of the paper and classical observations -->
| Observation | Statement | Computed | Measured | Result |
|---|---|---|---|---|
| electrons of $54$ eV reflected by a crystal of nickel, maximum at $50^\circ$ | III.02.T02: $\mathbf p=a\mathbf k$ | wavelength $1.669\cdot10^{-10}$ m | $1.647\cdot10^{-10}$ m, that is $2.15\cdot10^{-10}$ m times $\sin50^\circ$ (Davisson and Germer (1927)) | agrees to $1.3\,\%$ |
| frequency 1S–2S of hydrogen, wave equation | III.02.C01 with the potential of a point charge | $2.466038\cdot10^{15}$ Hz | $2.466061413187018(11)\cdot10^{15}$ Hz (Matveev et al. (2013)) | agrees to $9\cdot10^{-6}$ |
| the same, first-order equation | III.06.C02 with the covariant derivative of F4 for that potential (the equation of Dirac (1928); not derived in the paper) | $2.4660685\cdot10^{15}$ Hz | the same | agrees to $3\cdot10^{-6}$; the rest is discussed below |
| X-rays scattered by electrons at $45^\circ$, $90^\circ$, $135^\circ$ | balance of $(\omega,\mathbf k)$ on the square-root branch, III.06.C01, for an electron at rest before | shift of the wavelength $0.0071$, $0.0243$, $0.0414$ in $10^{-10}$ m | the law $(h/mc)(1-\cos\vartheta)$ confirmed at the three angles, with a probable error of about $0.001$ (Compton (1923)) | agrees |
| total radiation of a black body, constant of the fourth power of the temperature | III.08.C01 for free modes with two polarizations and $\omega=c_*\lvert\mathbf k\rvert$ | $5.67037\cdot10^{-8}$ W m$^{-2}$ K$^{-4}$ | $(5.66967\pm0.00076)\cdot10^{-8}$ W m$^{-2}$ K$^{-4}$ (Quinn and Martin (1985)) | agrees |
| correlations of the polarizations of two photons | III.04.T05 | $2\sqrt2$ for perfect analysers; $2.70\pm0.05$ for those used, as computed in the source | $2.697\pm0.015$ (Aspect et al. (1982)) | agrees; see below |

*The potential of a point charge* is unbounded and lies outside condition W3. For the wave equation the self-adjointness that the levels need is that of the known extension named in chapter 2 after III.02.C02; for the first-order equation with this potential it is a separate known result, which is not used elsewhere in the paper. The levels of both equations are the known ones and are not derived again here. The finite mass of the nucleus is taken into account by the reduced mass.

*Further inputs.* In the row on scattering, III.06.C01 gives the relation of $\omega$ and $\mathbf k$ on the branch, in units with $c_*=1$; with $c_*$ written it is $\omega^2=c_*^2(\mu^2+\lvert\mathbf k\rvert^2)$, where $\mu=mc_*/a$ is the frequency at rest divided by $c_*$ (I.08.C01); that the sums of $\omega$ and of $\mathbf k$ of the mode of light and of the mode of the electron are the same before and after, that the mode of light has $\mu=0$, and that the electron is free, with $\mathbf k=0$ before the scattering and the same $\mu$ after it, are premises of the comparison. They give the shift $(2\pi a/mc_*)(1-\cos\vartheta)$, with $2\pi a=h$. In the row on radiation the density of the modes and the factor $c_*/4$ of the flux are computed in program O02 and are not part of III.08.C01.

*Correlations of two photons.* The measured value agrees with the computed one; the bound $2$ of a commuting description is exceeded by $46$ standard errors, for the detected pairs and on the assumption of the source that they represent all pairs.

*Two polarizations.* That the free modes of light have two polarizations is the property of the plane waves of II.06.C02 in Paper II; that they are bosonic modes without interaction and with chemical potential zero is an input.

### O.3 A difference, and its reason

The first-order equation gives for 1S–2S a value that is too high by $7.1\cdot10^9$ Hz, and it gives one level where the states 2S and 2P with total label one half are measured to lie apart by $1.0578\cdot10^9$ Hz (Lundeen and Pipkin (1981)). Both differences are far larger than the errors. The reason lies in what the equation contains: the charge of the nucleus enters as a given potential, and the electromagnetic field has no modes of its own that interact with the electron. In the literature the differences are accounted for by the interaction of the electron with the modes of that field, together with small terms of the motion and the size of the nucleus. The quantum states of the modes of the free electromagnetic field, with a prescribed source, are treated in Paper IV, chapter 3; the interaction of these modes with a charged wave that responds is not constructed in the series. The differences thus belong to a part that is not constructed; they do not contradict a statement of the paper.

### O.4 What is not compared

The magnetic moment of the electron beyond its first-order value and the shift of the levels just named need the interaction with a quantized electromagnetic field. The program is O02 (Appendix R).


## Appendix R: computations

The appendix contains no simulation of a physical system. Apart from the comparison with observations (O02, Appendix O), the computations are checks of mathematical statements: they are exact where the statement is exact, and are carried out in floating-point arithmetic with a stated tolerance otherwise. The programs use the Python standard library only and store their expected output. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (P22: `p22_…`) or with a range of codes that contains it (K15: `k13_k17_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

### R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| P22 (joint labels) | 1 | joint projections of commuting matrices; selection rules; blocks of a completely reducible action |
| P20 (frequencies, labels, exchange) | 1, 3, 5 | a label with continuous values; frequencies in repeated preparation; the sectors for three objects |
| U16, U17 (directions; the ladder) | 1 | the bracket on two and on three components; the ladder coefficients; the recovery of sectors from finitely many angles |
| U28, U29, U30 (energy spectra) | 1 | weights on levels; the count below a threshold and its control; the factorized pair, its kernels and the density of the free channel |
| P06 (the scalar Hamiltonian) | 2 | the identity of position and momentum and the bound on functions without smoothness |
| the programs of the quantum-mechanics branch (`qm1…`, `qm2…`) | 2 | a packet in three dimensions; local conservation; the amplitude and phase equations; solutions with non-zero field strengths |
| P01 (states, evolution, composition, update) | 3, 4, 9 | partial traces; operations; updates; the criterion of entanglement |
| U21 (aggregation and sector weights) | 4 | projections on total labels; weights under a common rotation |
| P02 (occupancy from exchange symmetry) | 5 | the dimensions of the sectors; the anticommutation relations; both sectors by one construction, up to three modes and three particles, exactly, with a control |
| K03, K04, K06 (two modes) | 5, 6, 7, 10 | the mode algebra; addition energies; the correlations by both routes with worked numbers |
| K08, K13, K14, K15 (the continuum) | 7, 10 | the criterion of the contact estimate; bounds on products; overlaps of Gaussian packets; the slopes of the compressed evolution; two strengths recovered from two distances and compared at a third |
| P03, P13, P19 (the trace; the chemical potential; interaction) | 8 | convergence of the two-mode sum; densities per volume on a box; the two occupation laws; the failure of the laws in an interacting model; the balance of a joint step that keeps energy and number, and two systems at different potentials |
| P15, P17 (open evolution; work) | 9 | the doubly stochastic matrix of an operation; the reservoir inequality on random cases and its failure to be monotone |
| R01 (one geometry on time, space and scale) | 2, 6 | the bound of the spreads of place and of the group rate for twelve Gaussian packets, and the case of unbounded momenta; the scalar operator of the static form against its divergence form (60 points); the Clifford symbol in the frame of the static form (200 covectors); the connection terms of the first-order equation (100 points); the phase factor of a scale mode |
| O02 (observations) | App. O | diffraction of electrons, levels of hydrogen in two equations, scattering of X-rays from the balance of phase covectors, the constant of radiation, pairs of photons |

### R.2 Parameters and model data

The parameters and the model data are listed in Appendix M.9.

### R.3 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.


## Table of statements

This table lists every numbered statement of the paper, with its class, its evidence and its state of formal verification: L3, the whole claim is formal; L2, a part is formal, and the rest is named in the row; L0, not formalized; NA, outside formal proof (an original form, a definition, an input, a cited result, an open question).

Formal state of the 100 statements: L2: 36, L3: 57, NA: 7.
An entry is marked L3 only when the declarations cited state the claim with its hypotheses (Appendix L of the paper, section L.1).

| Identifier | Class | Claim | Evidence | Formal state | Chapter |
|---|---|---|---|---|---|
| III.01.T01 | Theorem | the inner product space of a state (restates I.14.T01) | `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left`; for the remark: `action_well_defined`, `action_respects_classes` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.D01 | Definition | label; reading | a definition | NA | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.T02 | Theorem | joint labels of commuting operators: weights, selection, conservation, degeneracy, completeness (restates I.14.T02, I.14.T03) | `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `different_labels_orthogonal`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `outcome_weight_nonneg`, `commutes_with_spectral_projection`, `spectral_projections_commute`, `spectral_pow`, `joint_monomial`, `joint_monomial_expectation`, `joint_weights_sum_one`, `joint_projection_selfadjoint`, `operator_commutes_with_joint_projection`, `joint_polynomial`, `joint_polynomial_expectation`, `joint_eigenspace_is_range` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.X01 | Counterexample | operators that do not commute (restates I.14.X01) | `noncommuting_with_joint_label`, `dirMatrix_bracket`, `dirMatrix_sq`, `cross_eq_zero_unit`, `no_common_eigenvector`, `commute_of_spanning_common_eigenvectors`, `joint_labels_do_not_resolve` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.T03 | Theorem | a label with continuous values (restates I.14.T04) | `multiplication_no_eigenfunction`, `multiplication_ae`, `multiplication_no_eigenfunction_of_null_levels`, `place_weight_properties`, `level_set_eigenfunction`, `place_weight_whole_line`, `no_eigenfunction_of_null_level`, `multiplication_eigenvalue_iff` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.K01 | Known result | the spectral theorem | Teschl, Theorem 3.7 | NA | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.T04 | Theorem | weights on levels; the criteria of the three types (restates I.14.T05 in items 2 and 3) | `atomic_weights_le`, `mixed_iff_partial_weight`, `all_weight_iff`, `no_weight_iff`, `heavy_levels_card`, `weighted_levels_countable`, `selfadjoint_symmetric_on_domain`, `eigenvectors_orthonormal_on_domain`, `atomic_weights_le_on_domain`, `heavy_levels_card_on_domain`, `weighted_levels_countable_on_domain`, `point_weight_eq_sum`, `energy_type_criteria`, `orthonormal_family_of_orthogonal_subspaces`, `levelSpace`, `levelSpace_isClosed`, `levelSpace_hasOrthogonalProjection`, `levelSpaces_orthogonal`, `selfadjoint_orthonormal_eigenvectors`, `level_weights_hasSum`, `selfadjoint_level_weights_hasSum`, `selfadjoint_level_weights_le`, `selfadjoint_heavy_levels_card`, `selfadjoint_weighted_levels_countable` | L2: item 1 for unit eigenvectors at pairwise different levels is formal for an operator symmetric on its domain, which a self-adjoint operator with its domain is (`selfadjoint_symmetric_on_domain`): the eigenvectors are orthonormal (`eigenvectors_orthonormal_on_domain`), the weights add to at most $\lVert\psi\rVert^2$ (`atomic_weights_le_on_domain`), with the count of heavy levels (`heavy_levels_card_on_domain`) and that at most countably many levels carry weight (`weighted_levels_countable_on_domain`); for an operator defined on the whole space these are `atomic_weights_le`, `heavy_levels_card`, `weighted_levels_countable`; that $\lVert P_K\psi\rVert^2$ is the sum of the weights is formal for an orthonormal family with closed span $K$ (`point_weight_eq_sum`); the three criteria of item 3 are formal for any closed subspace with its projection (`all_weight_iff`, `no_weight_iff`, `mixed_iff_partial_weight`) and for $K$ the closed span of the eigenvectors of an operator with any domain (`energy_type_criteria`); for a self-adjoint operator with its domain, that the levels are closed (`levelSpace_isClosed`), have projections (`levelSpace_hasOrthogonalProjection`) and are orthogonal to one another (`levelSpaces_orthogonal`), that the eigenvectors contain an orthonormal family with closed span $K$ (`selfadjoint_orthonormal_eigenvectors`, from `orthonormal_family_of_orthogonal_subspaces`), and, for levels of any multiplicity with the weight $\lVert P\psi\rVert^2$, that the weights of finitely many levels add to at most $\lVert\psi\rVert^2$ (`selfadjoint_level_weights_le`) and those of all levels to $\lVert P_K\psi\rVert^2$ (`selfadjoint_level_weights_hasSum`, from `level_weights_hasSum`), and so that for a unit vector at most $n$ of these levels carry a weight of at least $1/n$ (`selfadjoint_heavy_levels_card`) and that only countably many carry any (`selfadjoint_weighted_levels_countable`), are formal; not formal is only what is cited: that the types of item 3 are the usual ones, which needs the spectral measures of an unbounded operator | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.X02 | Example | three energies of three types commuting with one scale action | proof in the text; `mixed_level_weight` | L2: that $\sqrt3\,x$ is a unit vector and the weight $1/8$ are formal (`mixed_level_weight`); that the weight of the level $-1$ is the integral over the first half, that the energies commute with the scale action, and the types and multiplicities of the three spectra are by hand | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.C01 | Conditional theorem | finitely many levels below a threshold; discreteness | `threshold_level_count`, `threshold_injective_on_low`; for the remark: `bounded_cost_window`, `bounded_cost_window_general`, `weighted_sum_level`, `weighted_infinite_sum_level` | L2: that the cut-off is one-to-one on the subspace, and the count, are formal; that the two hypotheses hold for the span of the eigenvectors and for the form bounded below by the weights is by hand; the application to spectral projections uses the cited theorem; in the remark on a bounded cost, that infinitely many of the numbers $w_k$ lie in one window is formal for every bounded cost on infinitely many weight spaces (`bounded_cost_window_general`) and for $k^2/(1+k^2)$ on all integers $k$ (`bounded_cost_window`); that a vector of the weight space $j$ is an eigenvector of $\sum_kw_kP_k$ with the value $w_j$ is formal for sums over finitely many weights (`weighted_sum_level`) and for the infinite sum, which converges on such a vector (`weighted_infinite_sum_level`) | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.C02 | Conditional theorem | one factorized action with a continuous and a mixed spectrum | `factorization`, `partner_factorization`, `hasDerivAt_tanh_real`, `tanh_sq_eq`, `factor_product_first`, `factor_product_second`, `tanh_second_core_form`, `factor_kernel`, `sech_in_kernel`, `partner_kernel_trivial`, `sech_square_integrable`, `kernel_of_product_is_kernel` | L2: the general factorization identity is formal; the two products are formal at every point where the function is twice differentiable (`factor_product_first`, `factor_product_second`), as are $X'+X^2=1$ for $X=\tanh x$ (`tanh_second_core_form`), that the solutions of $A\psi=0$ are the multiples of $\mathrm{sech}\,x$ (`factor_kernel`, `sech_in_kernel`), that $\mathrm{sech}\,x$ is square-integrable (`sech_square_integrable`), that the kernel of $A^*A$ is that of $A$, from $\langle A^*A\psi,\psi\rangle=\lVert A\psi\rVert^2$ (`kernel_of_product_is_kernel`), and that $A^*\phi=0$ has no square-integrable solution other than zero (`partner_kernel_trivial`); by hand: the identity $\langle A^*A\psi,\psi\rangle=\lVert A\psi\rVert^2$ on the domain (an integration by parts) and the relation $A(A^*A)=(AA^*)A$ between the operators on their domains; the spectra by a cited step | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.K02 | Known result | isotypic decomposition; Schur's lemma | Cited | NA | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.T05 | Theorem | an invariant value labels a block (restates I.14.T06) | `label_of_block` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.C03 | Conditional theorem | the ladder: values, dimension, the quadratic invariant | `ladder_bracket`, `ladder_weight_raise`, `ladder_weight_lower`, `ladder_quadratic_invariant`, `ladder_terminates`, `sum_sq_weights` | L2: the identities of the coefficients are formal (they verify the brackets of the operators of the existence part; `sum_sq_weights`, the sum of the squared weights, is an additional identity; the formal operators act on sequences over the rational numbers); by hand: the argument from irreducibility, the restriction to the finite space of the existence part, that the constructed operators are self-adjoint, that the constructed action is irreducible, and the unitary equivalence | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.T06 | Theorem | two components: the bracket, the two readings, the projection of a direction | `dirMatrix_bracket`, `direction_state`, `dirMatrix_injective`, `turning_generator_bracket`, `vector_of_state_of_vector`, `state_of_vector_of_state`, `state_reading`, `dirMatrix_mul`, `state_purity`, `direction_state_minus`, `projection_vector_unit`, `axis_weights_do_not_fix_direction`, `state_hermitian` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.C04 | Conditional theorem | the projections and the generator of a scale action with integral exponents (restates I.21.C01) | `projections_of_composition_on`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`, `sum_projections_of_unit`, `scaleGenerator_is_derivative`, `scale_projections_selfadjoint`, `scaleGenerator_is_formal_derivative` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.01.T07 | Theorem | the label of a product is the sum | `label_of_product` | L3 | [States, operators and quantum numbers](#1-states-operators-and-quantum-numbers) |
| III.02.C01 | Conditional theorem | the wave equation from the functional | `wave_action_variation`, `waveDensity_expansion`, `firstVariation_divergence_form`, `schrodinger_iff`, `mass_coefficient`, `wave_variations_determine_equation` | L2: the variation is formal for values at a point; that a continuous $R$ with $\int e\,R=0$ for every smooth complex $e$ of compact support is zero is formal on a real space of any finite dimension (`wave_variations_determine_equation`); by hand: the integral with its boundary terms, which gives the variation of $S_\psi$ as $\int e\,R$, and the weak form for a measurable potential | [Wave mechanics](#2-wave-mechanics) |
| III.02.T02 | Theorem | the relation of frequency and wave number of a mode | `mode_dispersion`, `generators_on_mode`, `free_energy_momentum`, `planeMode`, `mode_time_derivative`, `mode_space_derivative`, `mode_space_second_derivative`, `mode_solves_iff`, `free_energy_momentum_general`, `free_mode_solves_iff` | L3 | [Wave mechanics](#2-wave-mechanics) |
| III.02.T03 | Theorem | superposition | the text; the Fourier transform cited; `schrodinger_superposition`, `wave_superposition_functions` | L2: linearity is formal at a point with the derivatives as values (`schrodinger_superposition`) and for functions with the derivatives of the equation, in any finite number of space dimensions (`wave_superposition_functions`); the superposition of modes is the cited Fourier transform, with the weak sense by hand | [Wave mechanics](#2-wave-mechanics) |
| III.02.T04 | Theorem | local conservation with its current | `schrodinger_continuity`, `flux_divergence`, `amplitude_conservation`, `local_conservation_functions` | L3 | [Wave mechanics](#2-wave-mechanics) |
| III.02.C02 | Conditional theorem | the self-adjoint operator of a bounded potential | `operator_unique`, `operator_of_sum`, `H_selfadjoint`, `H_nonneg`, `form_identity`, `ham_mem`, `ham_val`, `R_positive`, `ham_domain_iff`, `ham_nonneg`, `ham_inner_real`, `ham_of_sum`, `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg` | L2: for a form given by a continuous map of norm at most one with dense range, that its operator represents the form, that its domain is the range of $R$ of Appendix M.2, that it is self-adjoint and non-negative (`ham_nonneg`), and that it is the only self-adjoint operator representing the form, are formal; for a bounded non-negative added term, that the two form norms are equivalent (`form_norms_comparable`), that the new form space is complete (`new_form_space_complete`), and that the operator of the new form is the sum on the same domain (`ham_of_sum_nonneg`; with the completeness as a hypothesis `ham_of_sum`, and in resolvent form `operator_of_sum`) are formal; by hand: that the free form $b\int\lvert\mathbf k\rvert^2\lvert\widehat\psi\rvert^2d\mathbf k$ is closed and densely defined with the Sobolev space of order one as its domain, that its operator is $H_0$ on the domain of $H_0$, and that multiplication by $V$ is a bounded non-negative operator under W3 | [Wave mechanics](#2-wave-mechanics) |
| III.02.T01 | Theorem | conservation of the inner product; the unitary group | `inner_rate_zero`, `norm_conserved_with_potential`, `inner_product_conserved`, `inner_product_conserved_symmetric`, `inner_product_constant` | L2: (1) is formal: for two differentiable solutions with values in a subspace on which $H$ is symmetric the derivative of the inner product is zero (`inner_product_conserved`), in particular for $H$ symmetric on the whole space (`inner_product_conserved_symmetric`), and the inner product is constant (`inner_product_constant`); for an operator symmetric on a domain with a bounded symmetric term, that a differentiable solution with values in the domain keeps its norm is formal (with $a=1$); (2), the unitary group with the existence of such solutions, is cited | [Wave mechanics](#2-wave-mechanics) |
| III.02.T05 | Theorem | the commutation relations; the equations of the means | `heisenberg_position`, `heisenberg_momentum_polynomial`, `ehrenfest_position`, `ehrenfest_momentum`, `canonical_commutator`, `commuting_pairs`, `commutator_H_x`, `commutator_H_p`, `ehrenfest_rates`, `canonical_pow`, `canonical_sq`, `canonical_polynomial`, `canonical_pow_central`, `heisenberg_position_central`, `canonical_polynomial_central`, `heisenberg_momentum_central`, `position_momentum_commutator_on_functions`, `coordinates_commute_on_functions`, `momenta_commute_on_functions`, `rate_of_position`, `rate_of_momentum`, `equations_of_the_means` | L3 | [Wave mechanics](#2-wave-mechanics) |
| III.02.T06 | Theorem | a constant mean exactly when the observable commutes with the energy | the text (elementary); `trace_pairing_separates`, `pure_states_separate`, `mean_rate_pairing`, `constant_mean_iff_commute`, `matrix_states_separate`, `constant_mean_iff_commute_states`, `mean_rate_derivative`, `conserved_iff_commute_matrices`, `conserved_iff_commute_of_separating`, `evolution_commutes_iff_generator_commutes`, `mean_constant_of_commute`, `mean_constant_in_time_iff_commute`, `mean_constant_in_time_iff_commute_of_separating`, `mean_constant_in_time_iff_commute_states_separate`, `mean_constant_in_time_iff_commute_bounded` | L2: in every algebra whose states separate its elements, that the rate $\varphi([A,H]/(ia))$ of the mean is zero in every state exactly when $[A,H]=0$ is formal (`conserved_iff_commute_of_separating`); for matrices, that the states separate (`matrix_states_separate`), the same equivalence with the density matrices as states (`constant_mean_iff_commute_states`, `conserved_iff_commute_matrices`), and that this rate is the derivative of the mean along a path with $ia\,\dot\rho=[H,\rho]$ (`mean_rate_derivative`) are formal, as are the pairing with all matrices (`mean_rate_pairing`, `constant_mean_iff_commute`, `trace_pairing_separates`) and, on a complex inner product space, that a linear map with mean zero in every vector is zero (`pure_states_separate`); for matrices, that the mean $\mathrm{Tr}(\rho(t)A)$ with $\rho(t)=e^{-itH/a}\rho\,e^{itH/a}$ is constant in time in every state exactly when $[A,H]=0$ (`mean_constant_in_time_iff_commute`), and that the mean of every matrix that commutes with $H$, a projection on a label included, is constant (`mean_constant_of_commute`), are formal, and so is, in every complex Banach algebra, that an element commutes with $e^{tX}$ for all real $t$ exactly when it commutes with $X$ (`evolution_commutes_iff_generator_commutes`); that the mean of $A$ under $U(t)=e^{-itH/a}$ is constant in time exactly when $[A,H]=0$ is formal also in every complex Banach algebra with a separating family of linear functionals (`mean_constant_in_time_iff_commute_of_separating`), in particular with the states when they separate (`mean_constant_in_time_iff_commute_states_separate`), and for bounded $A$ and bounded self-adjoint $H$ on a Hilbert space of any dimension with the means in all vectors (`mean_constant_in_time_iff_commute_bounded`); by hand: the passage from the rate to a mean constant in time in an algebra without a complete norm, where the evolution is not an exponential series, and unbounded $H$ or $A$ with the statement on the domain of $A$, which needs the unitary group of an unbounded operator | [Wave mechanics](#2-wave-mechanics) |
| III.02.T07 | Theorem | the uncertainty relation in a state and on the common domain | `robertson_schrodinger`, `canonical_uncertainty`, `canonical_bound`, `centred_bound`, `position_momentum_identity_domain`, `commutator_form`, `vector_uncertainty`, `uncertainty_with_means`; for the remark: `canonical_pow`, `no_bounded_canonical_pair` | L2: (1) is formal; (2) is formal on the line for $\psi$ with a square-integrable weak derivative, the identity and the bound as separate statements; that this is the domain $D_j$ defined with the Fourier transform, the composition of the formal statements, and one coordinate in several dimensions are by hand | [Wave mechanics](#2-wave-mechanics) |
| III.02.T08 | Theorem | the wave equation exactly when the two statistical equations hold | `madelung`, `madelung_identity`, `amplitude_phase_parts`, `madelung_converse_pointwise`, `continuity_density`, `madelung_identity_functions`, `madelung_statistical_form`, `madelung_identity_on_region`, `madelung_statistical_functions` | L3 | [Wave mechanics](#2-wave-mechanics) |
| III.02.T09 | Theorem | the kinetic term as two variances; the bound from the density | `cramer_rao`, `kinetic_decomposition`, `fisher_pointwise`, `kinetic_two_variances`, `density_score_identity` | L2: the inequality in a state is formal, and the pointwise identity where $r>0$ and $r$, $s$ are differentiable (`kinetic_two_variances`; for derivations, `kinetic_decomposition`, `fisher_pointwise`); the identity $1=-\int(x-c)\,\partial_xr$ is formal for every real $c$ and a density differentiable at every point, with $(x-c)r$ and $(x-c)\partial_xr$ integrable (`density_score_identity`); by hand: that these points are almost all of $\{r>0\}$ for locally absolutely continuous $r$, $s$, the identity for an absolutely continuous $r$ with finite variance and finite $I_F$, with that integrability derived, the instance of the inequality for the density, and the decomposition of $\mathrm{Var}(P)$ | [Wave mechanics](#2-wave-mechanics) |
| III.02.T10 | Theorem | the stationary amplitude satisfies the second principle | `stationary_riccati`, `stationary_riccati_pointwise` | L3 | [Wave mechanics](#2-wave-mechanics) |
| III.02.T11 | Theorem | the bound of the spreads of place and of the rate, for a rate that is the momentum divided by the inertia and for the group rate of the square-root branch; a rate determined exactly excludes a finite spread of place; spreads are kept by linear isometric correspondences that carry the observable | `rate_uncertainty`, `no_exact_rate`, `group_rate_derivative`, `rate_commutator`, `rate_derivative_lower_bound`, `carried_spread`, `vector_uncertainty`, `group_rate_strictMono`; program R01 | L2: the bound for the first rate, the derivative of the group rate, its lower bound on bounded momenta, that the group rate is strictly increasing in the momentum and so determines it (`group_rate_strictMono`), the commutator on a differentiable amplitude and the invariance of a spread are formal; by hand: that multiplication by the rate keeps the domain of $Q$, the commutator on amplitudes with only a weak derivative, the identity $\langle Q\psi,V\psi\rangle-\langle V\psi,Q\psi\rangle=ia\langle V'\rangle$ by an integration by parts, to which `vector_uncertainty` is applied, and in (3) the mean of the lower bound over the state and the conclusion on a normalized state from the strict monotonicity of the rate | [Wave mechanics](#2-wave-mechanics) |
| III.03.D01 | Definition | preparation, readout, effect, weight, expectation | a definition | NA | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.T01 | Theorem | weights of a complete readout: positive, adding to one, a squared norm; orthogonality (restates I.15.T01) | `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `weight_is_squared_norm`, `complete_projections_orthogonal`, `effect_weight_cyclic`, `trace_vecMulVec_mul`, `projection_weight_squared_norm`, `basis_weight_squared_overlap` | L3 | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.I01 | Input | the Born correspondence (restates I.15.I01) | an input | NA | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.T02 | Theorem | frequencies in repeated preparation (restates I.15.T02) | `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, `productVector`, `actOnCopy`, `sectorVector`, `projection_parts`, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`, `frequency_deviation_norm`, `wrong_frequency_part_norm` | L3 | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.T03 | Theorem | the projection update is a state, repeats, excludes; the non-selective update (restates I.15.T03) | `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes` | L3 | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.C01 | Conditional theorem | the update singled out by two conditions (restates I.15.C01) | `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`, `update_unique_of_states`; for the remark: `constant_update_is_operation`, `constant_update_properties`, `constant_update_differs` | L3 | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.C02 | Conditional theorem | the update from a coupling and a reduction | `coupled_selective_update`; for the remark: `nonselective_reduction` | L3 | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.T04 | Theorem | the time average of the squared return amplitude | `time_average_limit`, `return_amplitude_double_integral`, `time_average_kernel`, `time_average_return_probability`, `return_probability_average_limit`, `diagonal_mass_zero_iff`, `diagonal_mass_eq_sum_sq`, `return_probability_average_tends_to_sum`, `sum_sq_atoms_pos_of_finite_support`, `matrixSpectralMeasure`, `matrix_return_amplitude`, `matrixSpectralMeasure_carried`, `matrix_return_average_limit_pos` | L2: for a finite measure $\mu$ on the line and the amplitude $\int e^{-it\lambda}d\mu(\lambda)$, the squared amplitude as a double integral, the kernel of its time average, the average as the integral of that kernel, its limit as the mass of the diagonal for $\mu\times\mu$, that this mass is $\int\mu(\{\lambda\})\,d\mu(\lambda)$, that this integral is the sum $\sum_\lambda\mu(\{\lambda\})^2$ (`diagonal_mass_eq_sum_sq`), so that the average tends to that sum (`return_probability_average_tends_to_sum`), and that it is zero exactly when no single value has a weight, are formal, and so is that the sum is positive for a non-zero measure carried by finitely many values (`sum_sq_atoms_pos_of_finite_support`); in finite dimension, for a self-adjoint matrix, that $\langle\psi,e^{-itH}\psi\rangle$ is the amplitude of the spectral measure $\mu_\psi$ (`matrix_return_amplitude`), that this measure is carried by the finitely many eigenvalues (`matrixSpectralMeasure_carried`), and that the average tends to $\sum_\lambda\mu_\psi(\{\lambda\})^2$, which is positive for $\psi\ne0$ (`matrix_return_average_limit_pos`), are formal; not formal: in infinite dimension, that $\langle\psi,e^{-itH}\psi\rangle$ is the amplitude of the spectral measure, which is the cited spectral theorem (for unbounded operators) | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.03.T05 | Theorem | the distance of a state from its image under a unitary | `projector_distance`, `projector_distance_rank_one`, `conjugation_phase_independent`, `projector_distance_phase_independent` | L3 | [Outcome weights and projection measurements](#3-outcome-weights-and-projection-measurements) |
| III.04.D01 | Definition | composite state; pure, mixed, product, separable, entangled; reduced state | a definition | NA | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T01 | Theorem | the restriction keeps local expectations, trace and positivity (restates I.15.T05) | `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`; for the remark: `trace_pairing_separates` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.X01 | Example | a pure whole with mixed parts | the text (by computation); `reduced_state_of_diagonal_pair`, `reduced_state_of_diagonal_pair_second`, `diagonal_pair_unit_vector`, `half_identity_not_pure` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T02 | Theorem | product states are uncorrelated (restates I.15.T06, first part) | `prodState_cov`, `cov_eq` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T03 | Theorem | a pure state is a product exactly when the two-by-two minors of its coefficients vanish (restates I.15.T07) | `QuantumTheory.product_iff_minors`, `product_iff_rank_le_one` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T04 | Theorem | the partial transpose of a separable state is positive (restates I.15.T07, second half) | `separable_partialTranspose` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T05 | Theorem | the bound for commuting readings and its violation (restates I.15.T06, second part) | `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`, `two_pairs_sharp_identity`, `chsh_selfadjoint`, `chsh_matrix_upper`, `chsh_matrix_bound`, `chsh_value_fourteen_fifths`, `chsh_value_attained`, `product_state_correlation_bound`, `separable_correlation_bound`, `mean_of_selfadjoint_real`, `state_mean_selfadjoint_real`, `commutator_norm_le_two`, `chsh_square_norm_le`, `chsh_square_le_eight`, `product_state_mean`, `unit_observable_mean`, `product_state_chsh`, `separable_state_chsh`, `fourteen_fifths_lt_two_sqrt_two` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T06 | Theorem | operations preserve positivity and trace; the reduced dynamics is a state (restates I.15.T05 (4) and, in its first part, I.15.C01) | `kraus_posSemidef`, `kraus_trace_preserved`, `reduced_dynamics_state`; for the remark: `reduced_dynamics_kraus` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.T07 | Theorem | restriction to a reducing subspace compared with a compression | proof in the text; `compression_powers`, `compression_second_order`, `compression_commutes_of_second_order`, `compression_commutes_bounded`, `compression_evolution_of_commute`, `compression_second_order_of_evolutions`, `compression_differs_at_some_time` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.04.C01 | Conditional theorem | projections on total labels; weights constant under a common rotation; two two-component systems | `interpolation_projector`, `common_rotation_keeps_weight`, `weight_rate`, `weight_two_spins`, `block_second_moment`, `two_spin_invariant`, `invariant_commutes_generators`, `common_rotation_commutes_invariant`, `total_label_projectors`, `total_generators_brackets`, `common_rotation_is_product`, `mean_constant_of_commute`, `two_spin_values_occur`, `two_spin_weight_in_state` | L3 | [Composite systems and entanglement](#4-composite-systems-and-entanglement) |
| III.05.T01 | Theorem | a vector that every exchange multiplies by a number is symmetric or antisymmetric | `exchange_sector` | L3 | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.05.T02 | Theorem | an antisymmetric function vanishes on repeated labels | `antisymmetric_vanishes_on_repeated`, `symmetric_function_on_repeated` | L3 | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.05.T03 | Theorem | the dimensions of the two sectors | `symmetric_sector_count`, `antisymmetric_sector_count` | L2: the counts are formal; their identification with dimensions is by hand | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.05.T04 | Theorem | the anticommutation relations on the antisymmetric sector; number operators | `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`, `fock_create_twice`, `number_elements`, `car_two_modes`, `number_selfadjoint`, `number_values`, `number_value_is_occupation`, `fock_number_value` | L2: the relations are formal on the exterior algebra, with the $N_j$ commuting idempotents; that the value of $N_j$ on a product of basis vectors is its occupation $n_j$ is formal, on the exterior algebra (`fock_number_value`) and from the relations alone (`number_value_is_occupation`), and that an idempotent has no value other than $0$ and $1$ (`number_values`); that $b^\dagger b$ is self-adjoint is formal in an algebra with involution, where $b^\dagger$ is the image of $b$ (`number_selfadjoint`); by hand: that on the exterior algebra multiplication by a basis vector is the adjoint of the contraction, and the identification of the exterior algebra with antisymmetric functions | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.05.T05 | Theorem | the commutation relations of one symmetric mode and of finitely many | `ccr_same`, `number_apply`, `canonical_pair`, `exists_canonical_family`, `ccr_distinct`, `lower_commute`, `lowerMode`, `raiseMode`, `mode_number_apply`, `mode_commutator_same`, `mode_commutator_distinct`, `exists_bosonic_family` | L3 | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.05.T06 | Theorem | both sectors by one construction | proof in the text; `lower_raise`, `lower_lower`, `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm` | L2: the third relation, for every function of at least one label and every $\varepsilon$, and the first on a sector are formal in this realization (`lower_raise`, `lower_lower`); for $\varepsilon=-1$ the three relations are also formal in the realization on the exterior algebra (`fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`); the third relation on functions of no labels (where $a_i$ is zero), the second relation for general $\varepsilon$, and that $a_j^\dagger$ maps a sector into a sector, and the relation of $a_j^\dagger$ to the adjoint, are by hand and by program | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.05.T07 | Theorem | sums over occupations; means and variances of the two cases | `free_mode_partition`, `partition_diverges_of_nonpos`, `mean_occupation`, `grand_fermi_occupation`, `occupation_exp`, `two_mode_free_closed`, `restricted_occupation_sum`, `bose_second_moment`, `bose_occupation_variance`, `fermi_occupation_variance`, `occupation_sum_product`, `fermi_occupation_ratio` | L3 | [Exchange symmetry and exclusion](#5-exchange-symmetry-and-exclusion) |
| III.06.T01 | Theorem | the commutator of a field operator is the projection kernel of its modes | `ccr_same`, `ccr_distinct`, `lower_commute`, `field_commutator_kernel`, `kernel_is_projection`, `kernel_hermitian`, `kernel_integral`, `field_commutator_finite`, `kernel_projects_on_span`, `kernel_annihilates_orthogonal`, `kernel_integral_apply`, `kernel_projects_on_span_integral`, `kernel_annihilates_orthogonal_integral` | L2: the commutator is formal for any finite number of modes, from $[a_i,a_j^\dagger]=\delta_{ij}$ (`field_commutator_finite`), and on the occupations of two modes; that the kernel is Hermitian and reproduces itself is formal for finitely many modes, for finite sums and for an integral; that it reproduces every combination of the modes and annihilates every function orthogonal to them, so that it is the kernel of the projection on their span, is formal on a finite set of points (`kernel_projects_on_span`, `kernel_annihilates_orthogonal`) and for an integral (`kernel_projects_on_span_integral`, `kernel_annihilates_orthogonal_integral`); by hand: the statements for a complete orthonormal family, on a space of sequences and after smearing with test functions | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.T02 | Theorem | with a cut-off no commutator is the identity | `cutoff_commutator_trace`, `commutator_trace_zero_ne_one` | L3 | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.C01 | Conditional theorem | the scalar action from its response; the equation; the relation of the modes | `wave_operator_symmetric` | L2: one integration by parts in one direction is formal; the symmetry of the response (twice, in each direction), the action, the equation and the relation of the modes are by hand | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.C02 | Conditional theorem | the first-order factorization; a first-order solution solves the second-order equation | `clifford_square`, `clifford_commuting`, `first_order_factorization`, `dirac_implies_second_order`, `first_order_solution_second_order`, `gammaDerivative`, `gamma_derivative_squared`, `smoothFields`, `gammaOperator`, `boxOperator`, `gamma_operator_squared`, `factorization_on_smooth_fields`, `smooth_first_order_solution_second_order` | L3 | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.T03 | Theorem | the field strength as the commutator of covariant derivatives; its conjugation | `curvature_from_commutator`, `curvature_conjugation`, `curvature_from_commutator_module`, `field_strength_gauge_transform`, `transformed_covariant_derivative`, `field_strength_of_transformed_potential` | L3 | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.C03 | Conditional theorem | the quadratic gauge action; its equation | `radial_density`, `density_pairs` | L2: the radial integral and the counting of pairs are formal; the variation and the equation are by hand | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.C04 | Conditional theorem | the scalar equation on a configuration of the spacetime–scale model; its flat form and its form on the static family | `weighted_parts`, `static_density`, `static_form_reciprocal`, `static_scalar_coefficients`; program R01 | L2: the step of variation in one variable and the coefficients of the static form are formal; the assembly of the equation in four variables is by hand | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.C05 | Conditional theorem | the Clifford symbol on a configuration squares to the quadratic form of the scalar equation; the first-order equation on the static family | `clifford_square`, `frame_clifford_square`, `static_connection_coefficient`; program R01 | L2: the symbol in a diagonal frame and the radial coefficient are formal; the equation with its connection terms is by hand and its terms are checked by program | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.06.T04 | Theorem | the phase factor of a scale mode on a configuration and the derivative of a coefficient multiplied by it | `phase_factor_derivative`; program R01 | L3 | [Scalar and gauge fields](#6-scalar-and-gauge-fields) |
| III.07.T02 | Theorem | closure of addition energies; the energy $\epsilon_1n+\epsilon_2m+gnm$ | `endpoint_energy_gives_closure`, `closure_gives_endpoint_energy`, `closure_gives_reciprocity`, `energy_from_increments`, `energy_unbounded_below`, `path_independent`, `closure_iff_reciprocity`, `energy_unique_from_increments`, `energy_bounded_below`, `energy_formula` | L3 | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.T01 | Theorem | the two-mode generator is self-adjoint; its evolution is a unitary group solving the equation | `diagonal_selfadjoint`, `phase_group_law`, `phase_norm`, `phase_strongly_continuous`, `phase_equation_every_time`, `diagonalEvolution`, `diagonalEvolution_add`, `diagonalEvolution_zero`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`, `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt` | L3 | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.T03 | Theorem | the two principles in the two-mode model | `distinct_actions`, `quadratic_relation_on_domain` | L3 | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.C01 | Conditional theorem | the contact terms are controlled by the free form when $2s>d(p-1)$ | `weighted_cauchy_schwarz`, `weight_integrable_iff`, `weight_comparison`, `weight_comparison_lower`, `weight_comparison_real` | L2: the weighted inequality, the comparison of the weight with the free form in both directions, and the criterion of integrability are formal, and so is, for the remark, the upper comparison for every real $s\ge1$ (`weight_comparison_real`); by hand, in Appendix M.3 and M.10: the Fourier transform of the restriction, the extension of $T_{r,n}$ by continuity, the density of the smooth symmetric functions of compact support, the completeness of the form domain, and the assembly on the sectors | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.X01 | Example | where the criterion places three cases | proof in the text; `weight_integrable_iff`, `cases_of_the_criterion`, `criterion_cases`, `border_integral_log` | L2: that the weight in $c$ variables is integrable exactly for $c<2s$, with the three cases ($c=1$, $s=1$ integrable; $c=2$, $s=1$ not; $c=3$ exactly for whole $s\ge2$), is formal (`weight_integrable_iff`, `cases_of_the_criterion`, `criterion_cases`); the radial integral at the border is formal (`border_integral_log`); its identification with the integral of the weight is by hand | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.C02 | Conditional theorem | the closed form, the unique self-adjoint generator, the unitary evolution | `form_identity`, `operator_unique`, `H_selfadjoint`, `H_nonneg`, `strong_unique`, `ham_mem`, `ham_val`, `R_positive`, `ham_nonneg`, `ham_inner_real` | L2: for a closed form given by a continuous map of norm at most one with dense range, the self-adjoint operator, its non-negativity (`ham_nonneg`), its uniqueness, and the uniqueness of differentiable solutions with values in the domain are formal; that the sum over sectors is such a form, that the operator maps each sector into itself, the weak form and its uniqueness are by hand; the unitary group is cited | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.C03 | Conditional theorem | coexistence of contact and collective terms | `operator_of_sum`, `form_identity`, `operator_unique`, `form_norms_equivalent`, `ham_of_sum`, `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg` | L2: for a bounded non-negative added term, the equivalence of the two form norms is formal, as a statement on the norms (`form_norms_comparable`) and as an inequality of numbers (`form_norms_equivalent`), and so are the completeness of the new form space (`new_form_space_complete`) and that the operator of the form with the added term is $H+B$ on the domain of $H$ (`ham_of_sum_nonneg`; with the completeness as a hypothesis `ham_of_sum`, and in resolvent form `operator_of_sum`); the uniqueness of the operator in item 2 is formal (`operator_unique`); by hand: the use on the sectors, the sum over sectors, and item 3, as in III.07.C02 | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.07.T04 | Theorem | a product evolution forces the terms to commute | `product_group_forces_commuting`, `factorization_forces_commuting` | L3 | [Bosons with contact interactions](#7-bosons-with-contact-interactions) |
| III.08.T01 | Theorem | the equilibrium state is a state and has the least free energy among all states | `klein_spectral`, `gibbs_minimizes_general`, `trace_spectral`, `unitary_row_sum`, `unitary_col_sum`, `gibbs_spectral`, `diag_weights`, `entropy_diagonal`, `klein_matrix`, `eigenvalues_sum_of_trace_one`, `gibbs_state`, `partition_trace_spectral`, `free_energy_minimum_matrix`, `gibbs_free_energy_value`, `klein_term`, `free_energy_equality_only_gibbs`, `free_energy_minimum_iff` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.T02 | Theorem | the relation satisfied by the equilibrium state under a shift of time by $i\beta$ | `kms_relation`, `kms_converse`, `shifted_evolution`, `kms_gibbs_instance`, `kms_gibbs_matrix` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.T03 | Theorem | the response covariance is at most the fluctuation | `logMean_le_arith`, `integral_interpolation`, `bkm_le`, `interpolation_equal_levels`, `covariance_expansion`, `interpolation_integral_bounds`, `two_covariances_inequality`, `statePower`, `two_covariances_inequality_general` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.T04 | Theorem | the trace for free modes; the condition for infinitely many | `free_mode_partition`, `partition_diverges_of_nonpos`, `infinite_modes_multipliable`, `occupation_sum_product`, `modes_product_finite_only_if`, `summable_weights_bounded_below_one`, `free_modes_product_of_one_particle_sum` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.T05 | Theorem | two coupled modes: convergence, a bound, the first derivative | `two_mode_partition_summable`, `two_mode_partition_le_closed`, `two_mode_partition_hasDerivAt`, `two_mode_free_closed`, `two_mode_energy_from_log` | L2: the convergence, the bound with equality for $g=0$, the first derivative of $Z$ and $U=-\partial_\beta\ln Z$ are formal; the locally uniform convergence of the moments, the higher derivatives and the variance as $-\partial_\beta U$ are by hand | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.P01 | Proposition | no trace for a free particle on the whole of space; densities per volume | proof in the text; `multiplication_no_eigenfunction_of_null_levels`, `dispersion_level_set_null`, `boltzmann_dispersion_level_set_null`, `boltzmann_dispersion_no_eigenfunction` | L2: that a multiplication with null level sets has no eigenfunction is formal (`multiplication_no_eigenfunction_of_null_levels`), and so is that the level sets of $\epsilon+\kappa\lvert k\rvert^{2s}$ are null (`dispersion_level_set_null`), that those of $k\mapsto e^{-\beta(\epsilon+\kappa\lvert k\rvert^{2s})}$ are null (`boltzmann_dispersion_level_set_null`), and that multiplication by this function has no eigenfunction (`boltzmann_dispersion_no_eigenfunction`); by hand: the Fourier transform, which carries $e^{-\beta h_0}$ to this multiplication, and the densities per volume (sums over the frequencies of a box as Riemann sums); the facts on compact operators are cited | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.C01 | Conditional theorem | the two occupation distributions; the mean number from the chemical potential | `mean_occupation`, `occupation_exp`, `grand_mode_summable_iff`, `grand_bose_all_modes`, `grand_log_deriv`, `grand_bose_mode`, `grand_bose_occupation`, `grand_fermi_occupation`, `bose_second_moment`, `bose_occupation_variance`, `fermi_occupation_variance`, `grand_log_second_deriv`, `bose_occupation_variance_exp`, `fermi_occupation_sum` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.C02 | Conditional theorem | detailed balance for $e^{-\beta(E-\mu N)}$ from a joint step | `reduced_kernel_grand_balance`, `balance_without_number_iff`, `balance_fails_without_number_conservation` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.T06 | Theorem | bounds on the partition function with an interaction | `partition_le_of_energy_ge`, `partition_lower`, `diagonal_sum_le`, `free_energy_bounds`, `diagonal_partition_le_trace`, `partition_le_of_matrix_ge`, `partition_lower_matrix`, `free_energy_bounds_matrix` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.C03 | Conditional theorem | the interacting model on a periodic box: traces, moments, the grand partition function | proof in the text; `partition_le_of_levels_ge`, `symmetric_sector_le_power` | L2: for finitely many levels, that levels not below the free ones give $Z_n\le Z_n^0$, and $Z_n^0\le(Z_1^0)^n$ for the symmetric sector, are formal (`partition_le_of_levels_ge`, `symmetric_sector_le_power`); that $Z_n^0$ is the sum over occupations of products of one-particle weights, the comparison of the eigenvalues (the cited principle), the sum over the frequencies of the box, the moments and item 2 are by hand | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.X01 | Example | the Bose occupation law fails with an interaction | proof in the text; `free_occupation_log` | L2: the relation of a free bosonic mode, $\ln(1+1/n)=x$ for $n=1/(e^x-1)$, is formal (`free_occupation_log`); the expansion with the interaction and the proof that the relation fails at every $\mu$ below the levels are by hand, and the values by direct summation | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.08.T07 | Theorem | counting occupations of independent modes in a window | `occupation_count_bound`, `occupation_count_finite`, `occupation_finite_of_finite_window`, `single_excitations_infinite`; for the remark: `log_levels_partition_diverges`, `occupation_count_bound_finite_window` | L3 | [Gibbs states and occupation numbers](#8-gibbs-states-and-occupation-numbers) |
| III.09.T01 | Theorem | unitary conjugation keeps the spectrum and the entropy, and keeps the mean energy when the unitary commutes with the energy | `unitary_conj_charpoly`, `entropy_unitary`, `energy_kept`, `unitary_conj_trace_pow`, `entropy_eigenvalues` | L3 | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.D01 | Definition | heat and work of a quantum state | a definition; for the two relations in the text: `energy_rate_product_rule`, `closed_evolution_no_heat`, `closed_evolution_heat_rate_zero` | NA | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.X01 | Example | weights of moving levels can change in a closed evolution while the entropy of the state is constant | proof in the text; `unitary_weights_doubly_stochastic`, `sudden_change_entropy`, `sudden_change_weights`, `entropy_of_spectral_weights`, `sudden_change_entropy_larger`, `grouped_levels_entropy`, `degenerate_level_entropy_smaller` | L3 | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.T02 | Theorem | an operation that preserves trace and identity does not lower the entropy; the condition is exact | `unital_entropy_matrix`, `doubly_stochastic_entropy`, `entropy_nondecreasing_keeps_identity`, `decay_lowers_entropy` | L3 | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.T03 | Theorem | the energy is kept when the operators of the operation commute with it | `energy_kept_of_commute`, `energy_not_kept_counterexample` | L3 | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.C01 | Conditional theorem | one contact with an uncorrelated reservoir in equilibrium: $\Delta S_S+\beta\Delta E_R\ge0$; the bound on work | `reservoir_inequality`, `work_bound_of_heat_bound`, `reservoir_work_bound`, `entropy_product_state`; for the remark, in part: `reservoir_quantity_decomposition` | L3 | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.X02 | Counterexample | the quantity in the inequality is not monotone in time | proof in the text; `exchange_quantity_positive_mean`, `exchange_returns`, `exchange_quantity_positive`, `exchangeMatrix`, `exchange_conj_apply`, `exchange_unitary_involution`, `exchange_product`, `gibbs_entropy_value`, `exchange_quantity_after_one`, `exchange_quantity_after_one_pos`, `exchange_quantity_after_two`, `pure_state_ne_gibbs`, `reservoir_after_exchange_not_equilibrium` | L2: for two equal systems of any finite dimension, the exchange as a unitary matrix whose square is the identity (`exchange_unitary_involution`), its action on joint states (`exchange_conj_apply`, `exchange_product`), the quantity of III.09.C01 after one exchange, $-\sum_i\lvert c_i\rvert^2\ln p_i$ (`exchange_quantity_after_one`, with `gibbs_entropy_value`), that it is positive when the reservoir has at least two states (`exchange_quantity_after_one_pos`), and its value zero after two exchanges (`exchange_quantity_after_two`) are formal, with $\ln\gamma$ read through the eigenvalues of $\gamma$; that after one exchange the state is the product of $\gamma$ and the pure state, and that this state of the reservoir is not an equilibrium state for any $\beta$ and any self-adjoint energy when the reservoir has at least two states (`reservoir_after_exchange_not_equilibrium`, `pure_state_ne_gibbs`), are formal; by hand: the remark that in general the state is also correlated, for which no instance is given | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.09.C02 | Conditional theorem | populations with rates in detailed balance | `entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `currents_vanish`, `entropy_production_is_rate`, `vanishing_currents_equilibrium`, `entropy_production_displayed_form`, `population_balance_log_form`, `currents_vanish_at_equilibrium`, `population_entropy_production`, `population_rate_inequality` | L3 | [Entropy under quantum operations](#9-entropy-under-quantum-operations) |
| III.10.T01 | Theorem | two-mode correlations by the direct and the spectral route; the connected four-point function | `comm_energy_lower`, `two_point_value`, `four_point_value`, `two_routes`, `connected_unique`, `lower_evolved`, `phase_ratio`, `connected_value`, `lower₂_evolved`, `two_point_value₂`, `heis_comp` | L3 | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.X01 | Counterexample | equal marginals, different two-point functions (restates I.17.X01) | `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff` | L3 | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.C01 | Conditional theorem | bounds on products of smeared operators; existence of correlations of finite order | `lower_bound_sector`, `raise_bound_sector`, `insertion_at_time_bound`, `insertions_product_bound`, `mixture_correlation_bound`, `smeared_lowering_bound` | L2: the two bounds are formal for the operators of one of two modes on a sector of the total number (`lower_bound_sector`, `raise_bound_sector`); given the bound $\sqrt{k+1}\,c_j$ of each insertion on vectors with at most $k$ particles, the product bound with $\sqrt{(N+m)!/N!}\prod_jc_j$ (`insertions_product_bound`) and that $U(-t)BU(t)$ keeps the bound of $B$ (`insertion_at_time_bound`) are formal; in the continuum, that $\psi\mapsto\int\bar f(x)\,\psi(x,\cdot)\,dx$ has norm at most $\lVert f\rVert$, from which the bound of $a(f)$ follows with the factor $\sqrt n$, is formal for measurable functions (`smeared_lowering_bound`); for mixtures of finitely many vectors with one common bound the correlation has that bound (`mixture_correlation_bound`); by hand: $a(f)$ and $a^\dagger(f)$ as operators on symmetric functions of several points, for which the library has no space, the bound of $a^\dagger(f)$ from the symmetrization, and mixtures with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$ and no bound on the number of particles | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.C02 | Conditional theorem | the spectral route converges to the direct route; connected moments agree | `strong_mul`, `cfc_strong`, `evolution_strong`, `connected_unique`, `binned_phase_error` | L2: the bound of the phases on a bin, the strong limit of a product and the uniqueness of the connected moments are formal; the bound of $U_\Lambda-U$ from the spectral theorem, the boundedness of the insertions on sectors and the assembly are by hand | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.C03 | Conditional theorem | finite-mode calculations converge at each fixed order | `resolvent_is_form_projection`, `powers_converge_strongly`, `isometries_converge_from_dense`, `cfc_strong`, `evolution_strong` | L2: the abstract chain is formal; that the projections on the subspaces built from the $V_M$, orthogonal for the inner product of the form, tend strongly to the identity in the form norm, and the sectors, are by hand | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.T02 | Theorem | compression to two modes; no mode is preserved by the free evolution | `compression_iff_commutes`, `invariant_mode_on_level_set`, `no_invariant_single_mode`, `dispersion_level_set_null`, `dispersion_level_sets_spheres`, `no_mode_kept_by_free_evolution` | L2: the criterion, the steps on level sets, the passage from the level sets of $\epsilon+\kappa\lvert k\rvert^{2s}$ to spheres in $k$ (`dispersion_level_sets_spheres`), that these level sets are null (`dispersion_level_set_null`) and, in the variable of the Fourier transform, that no non-zero amplitude is kept (`no_mode_kept_by_free_evolution`) are formal; by hand: the restricted form, the Fourier transform, and the conclusion on the full evolution read on the span | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.T03 | Theorem | the initial slope of the connected signal; Gaussian packets | `gaussian_overlap`, `slope_every_distance`, `slope_at_nought` | L2: the numbers, and the derivative at zero of the transform of a finite measure with a first moment, are formal; that the measure of $\Phi$ has the first moment $\widetilde q[\Phi]$ and that this is the stated sum are by hand | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |
| III.10.T04 | Theorem | two distances separate the contact and the collective strength | `two_distances`, `one_distance_undetermined`, `three_ratios`, `ratio_decimal_values`, `further_term_bias`, `one_reading_many_pairs`, `ratio_rounded_values`, `three_ratios_any_strength`, `overlap_ratio_at_two_sigma`, `three_ratios_at_two_sigma` | L3 | [Contact and collective couplings read from correlations](#10-contact-and-collective-couplings-read-from-correlations) |


## Map of formal statements

For every statement of the paper that names a formal declaration: the module and the full name of each declaration. Where a short name is declared more than once, every declaration is listed. The names of modules are those of the source files of the formal package; the first part of a name (`AbstractPhysics`, `ArithmeticTensor`, `SDGT`, `SDGTEM`, `SDGTQM`, `SDGTS`, `SDGTG`, `Entities`, `PhaseOne`) is the name of a library of that package and has no further meaning. A name that is broken at the end of a line continues on the next line without a space. 

| Statement | Declaration | Module |
|---|---|---|
| III.01.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.mean_eq_inner` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| III.01.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.inner_toHilbert` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| III.01.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.norm_omega` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| III.01.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.denseRange_toHilbert` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| III.01.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.inner_mul_left` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| III.01.T01 | `PhaseOne.CoverageQuantum.action_well_defined` | `PhaseOne.CoverageQuantum` |
| III.01.T01 | `PhaseOne.CoverageQuantum.action_respects_classes` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.joint_projection_idem` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.joint_projection_orthogonal` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.joint_projection_sum` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.joint_projection_reads_first` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.joint_projection_reads_second` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.joint_projection_reads_product` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.sharp_reading` | `PhaseOne.JointLabels` |
| III.01.T02 | `PhaseOne.joint_selection_rule` | `PhaseOne.JointLabels` |
| III.01.T02 | `AbstractPhysics.AbstractStructure.QuantumTheory.selection_rule` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| III.01.T02 | `PhaseOne.joint_weight_conserved` | `PhaseOne.JointLabels` |
| III.01.T02 | `AbstractPhysics.AbstractStructure.QuantumTheory.label_kept` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| III.01.T02 | `AbstractPhysics.AbstractStructure.QuantumTheory.different_labels_orthogonal` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| III.01.T02 | `AbstractPhysics.AbstractStructure.QuantumTheory.complete_label_names_state_up_to_phase` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| III.01.T02 | `AbstractPhysics.AbstractStructure.QuantumTheory.sector_weights_determine_expectation` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| III.01.T02 | `AbstractPhysics.AbstractStructure.QuantumTheory.outcome_weight_nonneg` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.01.T02 | `PhaseOne.CoverageQuantum.commutes_with_spectral_projection` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantum.spectral_projections_commute` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantum.spectral_pow` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantum.joint_monomial` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantum.joint_monomial_expectation` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantum.joint_weights_sum_one` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantum.joint_projection_selfadjoint` | `PhaseOne.CoverageQuantum` |
| III.01.T02 | `PhaseOne.CoverageQuantumFurther.operator_commutes_with_joint_projection` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T02 | `PhaseOne.CoverageQuantumFurther.joint_polynomial` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T02 | `PhaseOne.CoverageQuantumFurther.joint_polynomial_expectation` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T02 | `PhaseOne.CoverageQuantumFurther.joint_eigenspace_is_range` | `PhaseOne.CoverageQuantumFurther` |
| III.01.X01 | `PhaseOne.noncommuting_with_joint_label` | `PhaseOne.JointLabels` |
| III.01.X01 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_bracket` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.X01 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_sq` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.X01 | `PhaseOne.CoverageQuantum.cross_eq_zero_unit` | `PhaseOne.CoverageQuantum` |
| III.01.X01 | `PhaseOne.CoverageQuantum.no_common_eigenvector` | `PhaseOne.CoverageQuantum` |
| III.01.X01 | `PhaseOne.CoverageQuantumFurther.commute_of_spanning_common_eigenvectors` | `PhaseOne.CoverageQuantumFurther` |
| III.01.X01 | `PhaseOne.CoverageQuantumFurther.joint_labels_do_not_resolve` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T03 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.multiplication_no_eigenfunction` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| III.01.T03 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.multiplication_ae` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| III.01.T03 | `AbstractPhysics.Unification.FurtherStatements.multiplication_no_eigenfunction_of_null_levels` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.01.T03 | `PhaseOne.CoverageQuantum.place_weight_properties` | `PhaseOne.CoverageQuantum` |
| III.01.T03 | `PhaseOne.CoverageQuantum.level_set_eigenfunction` | `PhaseOne.CoverageQuantum` |
| III.01.T03 | `PhaseOne.CoverageQuantumFurther.place_weight_whole_line` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T03 | `PhaseOne.CoverageQuantumFurther.no_eigenfunction_of_null_level` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T03 | `PhaseOne.CoverageQuantumFurther.multiplication_eigenvalue_iff` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.atomic_weights_le` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| III.01.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.mixed_iff_partial_weight` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| III.01.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.all_weight_iff` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| III.01.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.no_weight_iff` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| III.01.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.heavy_levels_card` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| III.01.T04 | `PhaseOne.CoverageQuantumFurther.weighted_levels_countable` | `PhaseOne.CoverageQuantumFurther` |
| III.01.T04 | `PhaseOne.CoverageQuantumCompletion.selfadjoint_symmetric_on_domain` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T04 | `PhaseOne.CoverageQuantumCompletion.eigenvectors_orthonormal_on_domain` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T04 | `PhaseOne.CoverageQuantumCompletion.atomic_weights_le_on_domain` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T04 | `PhaseOne.CoverageQuantumCompletion.heavy_levels_card_on_domain` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T04 | `PhaseOne.CoverageQuantumCompletion.weighted_levels_countable_on_domain` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T04 | `PhaseOne.CoverageQuantumCompletion.point_weight_eq_sum` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T04 | `PhaseOne.CoverageFoundationsCompletion.energy_type_criteria` | `PhaseOne.CoverageFoundationsCompletion` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.orthonormal_family_of_orthogonal_subspaces` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.levelSpace` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.levelSpace_isClosed` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.levelSpace_hasOrthogonalProjection` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.levelSpaces_orthogonal` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.selfadjoint_orthonormal_eigenvectors` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.level_weights_hasSum` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.selfadjoint_level_weights_hasSum` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageQuantumRemainder.selfadjoint_level_weights_le` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.T04 | `PhaseOne.CoverageClosing.selfadjoint_heavy_levels_card` | `PhaseOne.CoverageClosing` |
| III.01.T04 | `PhaseOne.CoverageClosing.selfadjoint_weighted_levels_countable` | `PhaseOne.CoverageClosing` |
| III.01.X02 | `AbstractPhysics.Unification.FurtherStatements.mixed_level_weight` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.01.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.threshold_level_count` | `AbstractPhysics.AbstractStructure.QuantumTheory.CapacityFromCost` |
| III.01.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.threshold_injective_on_low` | `AbstractPhysics.AbstractStructure.QuantumTheory.CapacityFromCost` |
| III.01.C01 | `PhaseOne.CoverageQuantum.bounded_cost_window` | `PhaseOne.CoverageQuantum` |
| III.01.C01 | `PhaseOne.CoverageQuantumFurther.bounded_cost_window_general` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C01 | `PhaseOne.CoverageQuantumCompletion.weighted_sum_level` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.C01 | `PhaseOne.CoverageQuantumRemainder.weighted_infinite_sum_level` | `PhaseOne.CoverageQuantumRemainder` |
| III.01.C02 | `AbstractPhysics.AbstractStructure.CoreForms.factorization` | `AbstractPhysics.AbstractStructure.CoreForms.CocycleAndBianchi` |
| III.01.C02 | `AbstractPhysics.AbstractStructure.CoreForms.partner_factorization` | `AbstractPhysics.AbstractStructure.CoreForms.CocycleAndBianchi` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.hasDerivAt_tanh_real` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.tanh_sq_eq` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.factor_product_first` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.factor_product_second` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.tanh_second_core_form` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.factor_kernel` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.sech_in_kernel` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumFurther.partner_kernel_trivial` | `PhaseOne.CoverageQuantumFurther` |
| III.01.C02 | `PhaseOne.CoverageQuantumCompletion.sech_square_integrable` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.C02 | `PhaseOne.CoverageQuantumCompletion.kernel_of_product_is_kernel` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.T05 | `PhaseOne.label_of_block` | `PhaseOne.JointLabels` |
| III.01.C03 | `AbstractPhysics.AbstractStructure.Action.ladder_bracket` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| III.01.C03 | `AbstractPhysics.AbstractStructure.Action.ladder_weight_raise` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| III.01.C03 | `AbstractPhysics.AbstractStructure.Action.ladder_weight_lower` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| III.01.C03 | `AbstractPhysics.AbstractStructure.Action.ladder_quadratic_invariant` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| III.01.C03 | `AbstractPhysics.AbstractStructure.Action.ladder_terminates` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| III.01.C03 | `AbstractPhysics.AbstractStructure.Action.sum_sq_weights` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| III.01.T06 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_bracket` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.T06 | `AbstractPhysics.AbstractStructure.Action.direction_state` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.T06 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_injective` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.T06 | `AbstractPhysics.AbstractStructure.Action.turning_generator_bracket` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.vector_of_state_of_vector` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| III.01.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_of_vector_of_state` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| III.01.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_reading` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| III.01.T06 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_mul` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| III.01.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_purity` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| III.01.T06 | `PhaseOne.direction_state_minus` | `PhaseOne.FurtherParts` |
| III.01.T06 | `PhaseOne.projection_vector_unit` | `PhaseOne.FurtherParts` |
| III.01.T06 | `PhaseOne.axis_weights_do_not_fix_direction` | `PhaseOne.FurtherParts` |
| III.01.T06 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.state_hermitian` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector` |
| III.01.C04 | `AbstractPhysics.AbstractStructure.Action.projections_of_composition_on` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| III.01.C04 | `AbstractPhysics.AbstractStructure.Action.scaleFamily_coefficients_unique_on` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| III.01.C04 | `AbstractPhysics.AbstractStructure.Action.projection_from_generator` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| III.01.C04 | `AbstractPhysics.AbstractStructure.Action.sum_projections_of_unit` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| III.01.C04 | `AbstractPhysics.AbstractStructure.Action.scaleGenerator_is_derivative` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| III.01.C04 | `PhaseOne.CoverageQuantumCompletion.scale_projections_selfadjoint` | `PhaseOne.CoverageQuantumCompletion` |
| III.01.C04 | `PhaseOne.CoverageFoundationsCompletion.scaleGenerator_is_formal_derivative` | `PhaseOne.CoverageFoundationsCompletion` |
| III.01.T07 | `AbstractPhysics.Unification.FurtherStatements.label_of_product` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.02.C01 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.wave_action_variation` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.C01 | `SDGTQM.waveDensity_expansion` | `SDGTQM.Wave.Functional` |
| III.02.C01 | `SDGTQM.firstVariation_divergence_form` | `SDGTQM.Wave.Functional` |
| III.02.C01 | `SDGTQM.schrodinger_iff` | `SDGTQM.Wave.Functional` |
| III.02.C01 | `SDGTQM.mass_coefficient` | `SDGTQM.Wave.Functional` |
| III.02.C01 | `PhaseOne.CoverageQuantumFurther.wave_variations_determine_equation` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T02 | `SDGTQM.mode_dispersion` | `SDGTQM.Wave.Spectral` |
| III.02.T02 | `SDGTQM.generators_on_mode` | `SDGTQM.Wave.Spectral` |
| III.02.T02 | `SDGTQM.free_energy_momentum` | `SDGTQM.Wave.Spectral` |
| III.02.T02 | `PhaseOne.CoverageQuantum.planeMode` | `PhaseOne.CoverageQuantum` |
| III.02.T02 | `PhaseOne.CoverageQuantum.mode_time_derivative` | `PhaseOne.CoverageQuantum` |
| III.02.T02 | `PhaseOne.CoverageQuantum.mode_space_derivative` | `PhaseOne.CoverageQuantum` |
| III.02.T02 | `PhaseOne.CoverageQuantum.mode_space_second_derivative` | `PhaseOne.CoverageQuantum` |
| III.02.T02 | `PhaseOne.CoverageQuantum.mode_solves_iff` | `PhaseOne.CoverageQuantum` |
| III.02.T02 | `PhaseOne.CoverageQuantumFurther.free_energy_momentum_general` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T02 | `PhaseOne.CoverageQuantumFurther.free_mode_solves_iff` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T03 | `AbstractPhysics.Unification.FurtherStatements.schrodinger_superposition` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.02.T03 | `PhaseOne.CoverageQuantumFurther.wave_superposition_functions` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T04 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.schrodinger_continuity` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T04 | `SDGTQM.flux_divergence` | `SDGTQM.Wave.Conservation` |
| III.02.T04 | `SDGTQM.amplitude_conservation` | `SDGTQM.Wave.Conservation` |
| III.02.T04 | `PhaseOne.CoverageQuantumRemainder.local_conservation_functions` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_of_sum` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.H_selfadjoint` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.H_nonneg` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.form_identity` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ham_mem` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ham_val` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.02.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.R_positive` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.02.C02 | `PhaseOne.CoverageQuantum.ham_domain_iff` | `PhaseOne.CoverageQuantum` |
| III.02.C02 | `PhaseOne.CoverageQuantum.ham_nonneg` | `PhaseOne.CoverageQuantum` |
| III.02.C02 | `PhaseOne.CoverageQuantum.ham_inner_real` | `PhaseOne.CoverageQuantum` |
| III.02.C02 | `PhaseOne.CoverageQuantum.ham_of_sum` | `PhaseOne.CoverageQuantum` |
| III.02.C02 | `PhaseOne.CoverageQuantumFurther.form_norms_comparable` | `PhaseOne.CoverageQuantumFurther` |
| III.02.C02 | `PhaseOne.CoverageQuantumFurther.new_form_space_complete` | `PhaseOne.CoverageQuantumFurther` |
| III.02.C02 | `PhaseOne.CoverageQuantumFurther.ham_of_sum_nonneg` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T01 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.inner_rate_zero` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.UncertaintyBound` |
| III.02.T01 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.norm_conserved_with_potential` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian` |
| III.02.T01 | `PhaseOne.CoverageQuantum.inner_product_conserved` | `PhaseOne.CoverageQuantum` |
| III.02.T01 | `PhaseOne.CoverageQuantum.inner_product_conserved_symmetric` | `PhaseOne.CoverageQuantum` |
| III.02.T01 | `PhaseOne.CoverageQuantum.inner_product_constant` | `PhaseOne.CoverageQuantum` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.heisenberg_position` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.heisenberg_momentum_polynomial` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `AbstractPhysics.AbstractStructure.Statistics.State.ehrenfest_position` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `AbstractPhysics.AbstractStructure.Statistics.State.ehrenfest_momentum` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `SDGTQM.canonical_commutator` | `SDGTQM.Operators.Commutator` |
| III.02.T05 | `SDGTQM.commuting_pairs` | `SDGTQM.Operators.Commutator` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.commutator_H_x` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.EhrenfestCommutators` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.commutator_H_p` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.EhrenfestCommutators` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ehrenfest_rates` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.EhrenfestCommutators` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.canonical_pow` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.canonical_sq` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.canonical_polynomial` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T05 | `PhaseOne.CoverageQuantum.canonical_pow_central` | `PhaseOne.CoverageQuantum` |
| III.02.T05 | `PhaseOne.CoverageQuantum.heisenberg_position_central` | `PhaseOne.CoverageQuantum` |
| III.02.T05 | `PhaseOne.CoverageQuantum.canonical_polynomial_central` | `PhaseOne.CoverageQuantum` |
| III.02.T05 | `PhaseOne.CoverageQuantum.heisenberg_momentum_central` | `PhaseOne.CoverageQuantum` |
| III.02.T05 | `PhaseOne.CoverageQuantumCompletion.position_momentum_commutator_on_functions` | `PhaseOne.CoverageQuantumCompletion` |
| III.02.T05 | `PhaseOne.CoverageQuantumCompletion.coordinates_commute_on_functions` | `PhaseOne.CoverageQuantumCompletion` |
| III.02.T05 | `PhaseOne.CoverageQuantumCompletion.momenta_commute_on_functions` | `PhaseOne.CoverageQuantumCompletion` |
| III.02.T05 | `PhaseOne.CoverageQuantumRemainder.rate_of_position` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.T05 | `PhaseOne.CoverageQuantumRemainder.rate_of_momentum` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.T05 | `PhaseOne.CoverageQuantumRemainder.equations_of_the_means` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.T06 | `AbstractPhysics.Unification.FurtherStatements.trace_pairing_separates` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.02.T06 | `AbstractPhysics.Unification.FurtherStatements.pure_states_separate` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.02.T06 | `PhaseOne.CoverageQuantum.mean_rate_pairing` | `PhaseOne.CoverageQuantum` |
| III.02.T06 | `PhaseOne.CoverageQuantum.constant_mean_iff_commute` | `PhaseOne.CoverageQuantum` |
| III.02.T06 | `PhaseOne.CoverageQuantumFurther.matrix_states_separate` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T06 | `PhaseOne.CoverageQuantumFurther.constant_mean_iff_commute_states` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T06 | `PhaseOne.CoverageQuantumFurther.mean_rate_derivative` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T06 | `PhaseOne.CoverageQuantumFurther.conserved_iff_commute_matrices` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T06 | `PhaseOne.CoverageQuantumFurther.conserved_iff_commute_of_separating` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T06 | `PhaseOne.CoverageQuantumCompletion.evolution_commutes_iff_generator_commutes` | `PhaseOne.CoverageQuantumCompletion` |
| III.02.T06 | `PhaseOne.CoverageQuantumCompletion.mean_constant_of_commute` | `PhaseOne.CoverageQuantumCompletion` |
| III.02.T06 | `PhaseOne.CoverageQuantumCompletion.mean_constant_in_time_iff_commute` | `PhaseOne.CoverageQuantumCompletion` |
| III.02.T06 | `PhaseOne.CoverageQuantumRemainder.mean_constant_in_time_iff_commute_of_separating` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.T06 | `PhaseOne.CoverageQuantumRemainder.mean_constant_in_time_iff_commute_states_separate` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.T06 | `PhaseOne.CoverageQuantumRemainder.mean_constant_in_time_iff_commute_bounded` | `PhaseOne.CoverageQuantumRemainder` |
| III.02.T07 | `AbstractPhysics.AbstractStructure.Statistics.State.robertson_schrodinger` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| III.02.T07 | `AbstractPhysics.AbstractStructure.Statistics.State.canonical_uncertainty` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.canonical_bound` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.UncertaintyBound` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.centred_bound` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.UncertaintyBound` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.position_momentum_identity_domain` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.commutator_form` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.vector_uncertainty` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.uncertainty_with_means` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian` |
| III.02.T07 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.canonical_pow` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T07 | `PhaseOne.CoverageQuantum.no_bounded_canonical_pair` | `PhaseOne.CoverageQuantum` |
| III.02.T08 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.madelung` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T08 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.madelung_identity` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T08 | `SDGTQM.amplitude_phase_parts` | `SDGTQM.Wave.AmplitudePhase` |
| III.02.T08 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.madelung_converse_pointwise` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T08 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.continuity_density` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T08 | `PhaseOne.CoverageQuantum.madelung_identity_functions` | `PhaseOne.CoverageQuantum` |
| III.02.T08 | `PhaseOne.CoverageQuantum.madelung_statistical_form` | `PhaseOne.CoverageQuantum` |
| III.02.T08 | `PhaseOne.CoverageQuantumFurther.madelung_identity_on_region` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T08 | `PhaseOne.CoverageQuantumFurther.madelung_statistical_functions` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T09 | `AbstractPhysics.AbstractStructure.Statistics.State.cramer_rao` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T09 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.kinetic_decomposition` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T09 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.fisher_pointwise` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T09 | `PhaseOne.CoverageQuantum.kinetic_two_variances` | `PhaseOne.CoverageQuantum` |
| III.02.T09 | `PhaseOne.CoverageQuantumFurther.density_score_identity` | `PhaseOne.CoverageQuantumFurther` |
| III.02.T10 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.stationary_riccati` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalEvolutionAndMadelungForm` |
| III.02.T10 | `PhaseOne.CoverageQuantum.stationary_riccati_pointwise` | `PhaseOne.CoverageQuantum` |
| III.02.T11 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.rate_uncertainty` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.02.T11 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.no_exact_rate` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.02.T11 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.group_rate_derivative` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.02.T11 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.rate_commutator` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.02.T11 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.rate_derivative_lower_bound` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.02.T11 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.carried_spread` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.02.T11 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.vector_uncertainty` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.ScalarHamiltonian` |
| III.02.T11 | `PhaseOne.CoverageQuantumFurther.group_rate_strictMono` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.effect_weight_nonneg` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.effect_weight_nonneg_general` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.outcome_weight_nonneg` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.outcome_weights_sum` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.03.T01 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.weight_is_squared_norm` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.SquaredNormWeight` |
| III.03.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.complete_projections_orthogonal` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T01 | `PhaseOne.effect_weight_cyclic` | `PhaseOne.FurtherParts` |
| III.03.T01 | `PhaseOne.CoverageQuantum.trace_vecMulVec_mul` | `PhaseOne.CoverageQuantum` |
| III.03.T01 | `PhaseOne.CoverageQuantum.projection_weight_squared_norm` | `PhaseOne.CoverageQuantum` |
| III.03.T01 | `PhaseOne.CoverageQuantum.basis_weight_squared_overlap` | `PhaseOne.CoverageQuantum` |
| III.03.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.frequency_mean_square` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| III.03.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.frequency_mean_square_div` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| III.03.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.wrong_frequency_weight` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.productVector` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.actOnCopy` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.sectorVector` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.projection_parts` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.productVector_eq_sum_sectors` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.actOnCopy_sectorVector` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.frequency_deviation_norm` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T02 | `PhaseOne.CoverageQuantumCompletion.wrong_frequency_part_norm` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.normalized_update_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_repeats` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_excludes` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.nonselective_update_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_trace` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.complete_projections_orthogonal` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.T03 | `PhaseOne.normalized_update_repeats_excludes` | `PhaseOne.FurtherParts` |
| III.03.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.kraus_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.03.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.kraus_trace_preserved` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.03.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.weights_fix_effect` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.update_unique` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.C01 | `PhaseOne.update_unique_of_states` | `PhaseOne.FurtherParts` |
| III.03.C01 | `PhaseOne.CoverageQuantumFurther.constant_update_is_operation` | `PhaseOne.CoverageQuantumFurther` |
| III.03.C01 | `PhaseOne.CoverageQuantumFurther.constant_update_properties` | `PhaseOne.CoverageQuantumFurther` |
| III.03.C01 | `PhaseOne.CoverageQuantumFurther.constant_update_differs` | `PhaseOne.CoverageQuantumFurther` |
| III.03.C02 | `AbstractPhysics.AbstractStructure.QuantumTheory.coupled_selective_update` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| III.03.C02 | `PhaseOne.CoverageQuantum.nonselective_reduction` | `PhaseOne.CoverageQuantum` |
| III.03.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.time_average_limit` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| III.03.T04 | `PhaseOne.CoverageQuantumFurther.return_amplitude_double_integral` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T04 | `PhaseOne.CoverageQuantumFurther.time_average_kernel` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T04 | `PhaseOne.CoverageQuantumFurther.time_average_return_probability` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T04 | `PhaseOne.CoverageQuantumFurther.return_probability_average_limit` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T04 | `PhaseOne.CoverageQuantumFurther.diagonal_mass_zero_iff` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T04 | `PhaseOne.CoverageQuantumCompletion.diagonal_mass_eq_sum_sq` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T04 | `PhaseOne.CoverageQuantumCompletion.return_probability_average_tends_to_sum` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T04 | `PhaseOne.CoverageQuantumCompletion.sum_sq_atoms_pos_of_finite_support` | `PhaseOne.CoverageQuantumCompletion` |
| III.03.T04 | `PhaseOne.CoverageQuantumRemainder.matrixSpectralMeasure` | `PhaseOne.CoverageQuantumRemainder` |
| III.03.T04 | `PhaseOne.CoverageQuantumRemainder.matrix_return_amplitude` | `PhaseOne.CoverageQuantumRemainder` |
| III.03.T04 | `PhaseOne.CoverageQuantumRemainder.matrixSpectralMeasure_carried` | `PhaseOne.CoverageQuantumRemainder` |
| III.03.T04 | `PhaseOne.CoverageQuantumRemainder.matrix_return_average_limit_pos` | `PhaseOne.CoverageQuantumRemainder` |
| III.03.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.projector_distance` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| III.03.T05 | `PhaseOne.CoverageQuantum.projector_distance_rank_one` | `PhaseOne.CoverageQuantum` |
| III.03.T05 | `PhaseOne.CoverageQuantumFurther.conjugation_phase_independent` | `PhaseOne.CoverageQuantumFurther` |
| III.03.T05 | `PhaseOne.CoverageQuantumFurther.projector_distance_phase_independent` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_local_expectation` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_trace` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.partialTrace_product` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.product_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T01 | `AbstractPhysics.Unification.FurtherStatements.trace_pairing_separates` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.04.X01 | `AbstractPhysics.Unification.FurtherStatements.reduced_state_of_diagonal_pair` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.04.X01 | `AbstractPhysics.Unification.FurtherStatements.reduced_state_of_diagonal_pair_second` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.04.X01 | `PhaseOne.CoverageQuantum.diagonal_pair_unit_vector` | `PhaseOne.CoverageQuantum` |
| III.04.X01 | `PhaseOne.CoverageQuantum.half_identity_not_pure` | `PhaseOne.CoverageQuantum` |
| III.04.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.prodState_cov` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.VectorStates` |
| III.04.T02 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_eq` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| III.04.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.product_iff_minors` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T03 | `PhaseOne.CoverageQuantum.product_iff_rank_le_one` | `PhaseOne.CoverageQuantum` |
| III.04.T04 | `AbstractPhysics.AbstractStructure.QuantumTheory.separable_partialTranspose` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.chsh_square` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| III.04.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.chsh_commuting` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| III.04.T05 | `AbstractPhysics.AbstractStructure.Statistics.State.sq_mean_le` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| III.04.T05 | `AbstractPhysics.AbstractStructure.Statistics.State.chsh_classical` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| III.04.T05 | `AbstractPhysics.Unification.FurtherStatements.two_pairs_sharp_identity` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| III.04.T05 | `PhaseOne.CoverageQuantum.chsh_selfadjoint` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantum.chsh_matrix_upper` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantum.chsh_matrix_bound` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantum.chsh_value_fourteen_fifths` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantum.chsh_value_attained` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantum.product_state_correlation_bound` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantum.separable_correlation_bound` | `PhaseOne.CoverageQuantum` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.mean_of_selfadjoint_real` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.state_mean_selfadjoint_real` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.commutator_norm_le_two` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.chsh_square_norm_le` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.chsh_square_le_eight` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.product_state_mean` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.unit_observable_mean` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.product_state_chsh` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumFurther.separable_state_chsh` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T05 | `PhaseOne.CoverageQuantumCompletion.fourteen_fifths_lt_two_sqrt_two` | `PhaseOne.CoverageQuantumCompletion` |
| III.04.T06 | `AbstractPhysics.AbstractStructure.QuantumTheory.kraus_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T06 | `AbstractPhysics.AbstractStructure.QuantumTheory.kraus_trace_preserved` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T06 | `AbstractPhysics.AbstractStructure.QuantumTheory.reduced_dynamics_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.04.T06 | `PhaseOne.CoverageQuantumFurther.reduced_dynamics_kraus` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T07 | `AbstractPhysics.Unification.FurtherStatements.compression_powers` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.04.T07 | `AbstractPhysics.Unification.FurtherStatements.compression_second_order` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.04.T07 | `PhaseOne.CoverageQuantum.compression_commutes_of_second_order` | `PhaseOne.CoverageQuantum` |
| III.04.T07 | `PhaseOne.CoverageQuantumFurther.compression_commutes_bounded` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T07 | `PhaseOne.CoverageQuantumFurther.compression_evolution_of_commute` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T07 | `PhaseOne.CoverageQuantumFurther.compression_second_order_of_evolutions` | `PhaseOne.CoverageQuantumFurther` |
| III.04.T07 | `PhaseOne.CoverageQuantumFurther.compression_differs_at_some_time` | `PhaseOne.CoverageQuantumFurther` |
| III.04.C01 | `AbstractPhysics.AbstractStructure.Composition.interpolation_projector` | `AbstractPhysics.AbstractStructure.Composition.AggregationSectors` |
| III.04.C01 | `AbstractPhysics.AbstractStructure.Composition.common_rotation_keeps_weight` | `AbstractPhysics.AbstractStructure.Composition.AggregationSectors` |
| III.04.C01 | `AbstractPhysics.AbstractStructure.Composition.weight_rate` | `AbstractPhysics.AbstractStructure.Composition.AggregationSectors` |
| III.04.C01 | `AbstractPhysics.AbstractStructure.Composition.weight_two_spins` | `AbstractPhysics.AbstractStructure.Composition.AggregationSectors` |
| III.04.C01 | `AbstractPhysics.AbstractStructure.Composition.block_second_moment` | `AbstractPhysics.AbstractStructure.Composition.AggregationSectors` |
| III.04.C01 | `PhaseOne.CoverageQuantum.two_spin_invariant` | `PhaseOne.CoverageQuantum` |
| III.04.C01 | `PhaseOne.CoverageQuantumFurther.invariant_commutes_generators` | `PhaseOne.CoverageQuantumFurther` |
| III.04.C01 | `PhaseOne.CoverageQuantumFurther.common_rotation_commutes_invariant` | `PhaseOne.CoverageQuantumFurther` |
| III.04.C01 | `PhaseOne.CoverageQuantumFurther.total_label_projectors` | `PhaseOne.CoverageQuantumFurther` |
| III.04.C01 | `PhaseOne.CoverageQuantumCompletion.total_generators_brackets` | `PhaseOne.CoverageQuantumCompletion` |
| III.04.C01 | `PhaseOne.CoverageQuantumCompletion.common_rotation_is_product` | `PhaseOne.CoverageQuantumCompletion` |
| III.04.C01 | `PhaseOne.CoverageQuantumCompletion.mean_constant_of_commute` | `PhaseOne.CoverageQuantumCompletion` |
| III.04.C01 | `PhaseOne.CoverageQuantumCompletion.two_spin_values_occur` | `PhaseOne.CoverageQuantumCompletion` |
| III.04.C01 | `PhaseOne.CoverageQuantumCompletion.two_spin_weight_in_state` | `PhaseOne.CoverageQuantumCompletion` |
| III.05.T01 | `AbstractPhysics.QuantumPhysics.ManyBody.exchange_sector` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T02 | `AbstractPhysics.QuantumPhysics.ManyBody.antisymmetric_vanishes_on_repeated` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T02 | `PhaseOne.symmetric_function_on_repeated` | `PhaseOne.FurtherParts` |
| III.05.T03 | `AbstractPhysics.QuantumPhysics.ManyBody.symmetric_sector_count` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T03 | `AbstractPhysics.QuantumPhysics.ManyBody.antisymmetric_sector_count` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T04 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_car` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T04 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_annihilate_anticomm` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T04 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_create_anticomm` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T04 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_create_twice` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T04 | `AbstractPhysics.QuantumPhysics.ManyBody.number_elements` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T04 | `AbstractPhysics.QuantumPhysics.ManyBody.car_two_modes` | `AbstractPhysics.QuantumPhysics.ManyBody.FermionicMode` |
| III.05.T04 | `PhaseOne.CoverageQuantum.number_selfadjoint` | `PhaseOne.CoverageQuantum` |
| III.05.T04 | `PhaseOne.CoverageQuantum.number_values` | `PhaseOne.CoverageQuantum` |
| III.05.T04 | `PhaseOne.CoverageQuantumFurther.number_value_is_occupation` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T04 | `PhaseOne.CoverageQuantumFurther.fock_number_value` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T05 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ccr_same` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.05.T05 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.number_apply` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.05.T05 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.Fock.canonical_pair` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalPairModel` |
| III.05.T05 | `AbstractPhysics.QuantumPhysics.ManyBody.exists_canonical_family` | `AbstractPhysics.QuantumPhysics.ManyBody.CanonicalPairsAtSites` |
| III.05.T05 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ccr_distinct` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.05.T05 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.lower_commute` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.05.T05 | `PhaseOne.CoverageQuantumFurther.lowerMode` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T05 | `PhaseOne.CoverageQuantumFurther.raiseMode` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T05 | `PhaseOne.CoverageQuantumFurther.mode_number_apply` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T05 | `PhaseOne.CoverageQuantumFurther.mode_commutator_same` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T05 | `PhaseOne.CoverageQuantumFurther.mode_commutator_distinct` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T05 | `PhaseOne.CoverageQuantumFurther.exists_bosonic_family` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T06 | `AbstractPhysics.Unification.FurtherStatements.lower_raise` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.05.T06 | `AbstractPhysics.Unification.FurtherStatements.lower_lower` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.05.T06 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_car` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T06 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_annihilate_anticomm` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T06 | `AbstractPhysics.QuantumPhysics.ManyBody.fock_create_anticomm` | `AbstractPhysics.QuantumPhysics.ManyBody.ExchangeSymmetry` |
| III.05.T07 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.free_mode_partition` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.05.T07 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.partition_diverges_of_nonpos` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.05.T07 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.mean_occupation` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.05.T07 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_fermi_occupation` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.05.T07 | `AbstractPhysics.AbstractStructure.Statistics.occupation_exp` | `AbstractPhysics.AbstractStructure.Statistics.FreeGeneration` |
| III.05.T07 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.two_mode_free_closed` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.05.T07 | `PhaseOne.CoverageQuantum.restricted_occupation_sum` | `PhaseOne.CoverageQuantum` |
| III.05.T07 | `PhaseOne.CoverageQuantum.bose_second_moment` | `PhaseOne.CoverageQuantum` |
| III.05.T07 | `PhaseOne.CoverageQuantum.bose_occupation_variance` | `PhaseOne.CoverageQuantum` |
| III.05.T07 | `PhaseOne.CoverageQuantum.fermi_occupation_variance` | `PhaseOne.CoverageQuantum` |
| III.05.T07 | `PhaseOne.CoverageQuantumFurther.occupation_sum_product` | `PhaseOne.CoverageQuantumFurther` |
| III.05.T07 | `PhaseOne.CoverageQuantumFurther.fermi_occupation_ratio` | `PhaseOne.CoverageQuantumFurther` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ccr_same` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ccr_distinct` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.lower_commute` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.field_commutator_kernel` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.kernel_is_projection` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.kernel_hermitian` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.06.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.kernel_integral` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.06.T01 | `PhaseOne.CoverageQuantum.field_commutator_finite` | `PhaseOne.CoverageQuantum` |
| III.06.T01 | `PhaseOne.CoverageQuantum.kernel_projects_on_span` | `PhaseOne.CoverageQuantum` |
| III.06.T01 | `PhaseOne.CoverageQuantum.kernel_annihilates_orthogonal` | `PhaseOne.CoverageQuantum` |
| III.06.T01 | `PhaseOne.CoverageQuantumFurther.kernel_integral_apply` | `PhaseOne.CoverageQuantumFurther` |
| III.06.T01 | `PhaseOne.CoverageQuantumFurther.kernel_projects_on_span_integral` | `PhaseOne.CoverageQuantumFurther` |
| III.06.T01 | `PhaseOne.CoverageQuantumFurther.kernel_annihilates_orthogonal_integral` | `PhaseOne.CoverageQuantumFurther` |
| III.06.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.cutoff_commutator_trace` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.06.T02 | `AbstractPhysics.Unification.FurtherStatements.commutator_trace_zero_ne_one` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.06.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.wave_operator_symmetric` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields` |
| III.06.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.clifford_square` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FirstOrderOperator` |
| III.06.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.clifford_commuting` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FirstOrderOperator` |
| III.06.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.first_order_factorization` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields` |
| III.06.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.dirac_implies_second_order` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FirstOrderOperator` |
| III.06.C02 | `PhaseOne.CoverageQuantumCompletion.first_order_solution_second_order` | `PhaseOne.CoverageQuantumCompletion` |
| III.06.C02 | `PhaseOne.CoverageQuantumRemainder.gammaDerivative` | `PhaseOne.CoverageQuantumRemainder` |
| III.06.C02 | `PhaseOne.CoverageQuantumRemainder.gamma_derivative_squared` | `PhaseOne.CoverageQuantumRemainder` |
| III.06.C02 | `PhaseOne.CoverageClosing.smoothFields` | `PhaseOne.CoverageClosing` |
| III.06.C02 | `PhaseOne.CoverageClosing.gammaOperator` | `PhaseOne.CoverageClosing` |
| III.06.C02 | `PhaseOne.CoverageClosing.boxOperator` | `PhaseOne.CoverageClosing` |
| III.06.C02 | `PhaseOne.CoverageClosing.gamma_operator_squared` | `PhaseOne.CoverageClosing` |
| III.06.C02 | `PhaseOne.CoverageClosing.factorization_on_smooth_fields` | `PhaseOne.CoverageClosing` |
| III.06.C02 | `PhaseOne.CoverageClosing.smooth_first_order_solution_second_order` | `PhaseOne.CoverageClosing` |
| III.06.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.curvature_from_commutator` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields` |
| III.06.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.curvature_conjugation` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields` |
| III.06.T03 | `PhaseOne.CoverageQuantumCompletion.curvature_from_commutator_module` | `PhaseOne.CoverageQuantumCompletion` |
| III.06.T03 | `PhaseOne.CoverageQuantumCompletion.field_strength_gauge_transform` | `PhaseOne.CoverageQuantumCompletion` |
| III.06.T03 | `PhaseOne.CoverageQuantumRemainder.transformed_covariant_derivative` | `PhaseOne.CoverageQuantumRemainder` |
| III.06.T03 | `PhaseOne.CoverageQuantumRemainder.field_strength_of_transformed_potential` | `PhaseOne.CoverageQuantumRemainder` |
| III.06.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.radial_density` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields` |
| III.06.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.density_pairs` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FreeAndGaugeFields` |
| III.06.C04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.weighted_parts` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.06.C04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_density` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.06.C04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_form_reciprocal` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.06.C04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_scalar_coefficients` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.06.C05 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.clifford_square` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FirstOrderOperator` |
| III.06.C05 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.frame_clifford_square` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FirstOrderOperator` |
| III.06.C05 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_connection_coefficient` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.06.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.phase_factor_derivative` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| III.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.endpoint_energy_gives_closure` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies` |
| III.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.closure_gives_endpoint_energy` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies` |
| III.07.T02 | `Entities.FieldTheory.closure_gives_reciprocity` | `Entities.FieldTheory` |
| III.07.T02 | `Entities.FieldTheory.energy_from_increments` | `Entities.FieldTheory` |
| III.07.T02 | `Entities.FieldTheory.energy_unbounded_below` | `Entities.FieldTheory` |
| III.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.path_independent` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies` |
| III.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.closure_iff_reciprocity` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies` |
| III.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.energy_unique_from_increments` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies` |
| III.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.energy_bounded_below` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies` |
| III.07.T02 | `PhaseOne.energy_formula` | `PhaseOne.FurtherParts` |
| III.07.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.diagonal_selfadjoint` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalOperator` |
| III.07.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.phase_group_law` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalPhases` |
| III.07.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.phase_norm` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalPhases` |
| III.07.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.phase_strongly_continuous` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalPhases` |
| III.07.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.phase_equation_every_time` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.DiagonalPhases` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution_add` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution_zero` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution_norm` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution_continuous` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution_domain` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T01 | `PhaseOne.CoverageQuantumCompletion.diagonalEvolution_hasDerivAt` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.T03 | `AbstractPhysics.AbstractStructure.CoreForms.distinct_actions` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| III.07.T03 | `PhaseOne.CoverageQuantum.quadratic_relation_on_domain` | `PhaseOne.CoverageQuantum` |
| III.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weighted_cauchy_schwarz` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FormsAndWeights` |
| III.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_integrable_iff` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.CollisionIntegrability` |
| III.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_comparison` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FormsAndWeights` |
| III.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_comparison_lower` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FormsAndWeights` |
| III.07.C01 | `PhaseOne.CoverageQuantumCompletion.weight_comparison_real` | `PhaseOne.CoverageQuantumCompletion` |
| III.07.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.weight_integrable_iff` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.CollisionIntegrability` |
| III.07.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.cases_of_the_criterion` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.CollisionIntegrability` |
| III.07.X01 | `AbstractPhysics.Unification.FurtherStatements.criterion_cases` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.07.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.border_integral_log` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.form_identity` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.H_selfadjoint` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.H_nonneg` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.strong_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ham_mem` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ham_val` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.07.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.R_positive` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.07.C02 | `PhaseOne.CoverageQuantum.ham_nonneg` | `PhaseOne.CoverageQuantum` |
| III.07.C02 | `PhaseOne.CoverageQuantum.ham_inner_real` | `PhaseOne.CoverageQuantum` |
| III.07.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_of_sum` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.07.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.form_identity` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.07.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| III.07.C03 | `Entities.FieldTheory.form_norms_equivalent` | `Entities.FieldTheory` |
| III.07.C03 | `PhaseOne.CoverageQuantum.ham_of_sum` | `PhaseOne.CoverageQuantum` |
| III.07.C03 | `PhaseOne.CoverageQuantumFurther.form_norms_comparable` | `PhaseOne.CoverageQuantumFurther` |
| III.07.C03 | `PhaseOne.CoverageQuantumFurther.new_form_space_complete` | `PhaseOne.CoverageQuantumFurther` |
| III.07.C03 | `PhaseOne.CoverageQuantumFurther.ham_of_sum_nonneg` | `PhaseOne.CoverageQuantumFurther` |
| III.07.T04 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.product_group_forces_commuting` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution` |
| III.07.T04 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.factorization_forces_commuting` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.klein_spectral` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.gibbs_minimizes_general` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.trace_spectral` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.unitary_row_sum` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.unitary_col_sum` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.gibbs_spectral` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.diag_weights` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.entropy_diagonal` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality` |
| III.08.T01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.klein_matrix` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality` |
| III.08.T01 | `PhaseOne.CoverageQuantum.eigenvalues_sum_of_trace_one` | `PhaseOne.CoverageQuantum` |
| III.08.T01 | `PhaseOne.CoverageQuantum.gibbs_state` | `PhaseOne.CoverageQuantum` |
| III.08.T01 | `PhaseOne.CoverageQuantum.partition_trace_spectral` | `PhaseOne.CoverageQuantum` |
| III.08.T01 | `PhaseOne.CoverageQuantum.free_energy_minimum_matrix` | `PhaseOne.CoverageQuantum` |
| III.08.T01 | `PhaseOne.CoverageQuantum.gibbs_free_energy_value` | `PhaseOne.CoverageQuantum` |
| III.08.T01 | `PhaseOne.CoverageQuantumFurther.klein_term` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T01 | `PhaseOne.CoverageQuantumFurther.free_energy_equality_only_gibbs` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T01 | `PhaseOne.CoverageQuantumFurther.free_energy_minimum_iff` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T02 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.kms_relation` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.KmsRelation` |
| III.08.T02 | `PhaseOne.CoverageQuantum.kms_converse` | `PhaseOne.CoverageQuantum` |
| III.08.T02 | `PhaseOne.CoverageQuantumFurther.shifted_evolution` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T02 | `PhaseOne.CoverageQuantumFurther.kms_gibbs_instance` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T02 | `PhaseOne.CoverageQuantumFurther.kms_gibbs_matrix` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.logMean_le_arith` | `AbstractPhysics.AbstractStructure.Statistics.LogarithmicAndTimeMeans` |
| III.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.integral_interpolation` | `AbstractPhysics.AbstractStructure.Statistics.LogarithmicAndTimeMeans` |
| III.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.bkm_le` | `AbstractPhysics.AbstractStructure.Statistics.LogarithmicAndTimeMeans` |
| III.08.T03 | `PhaseOne.CoverageQuantum.interpolation_equal_levels` | `PhaseOne.CoverageQuantum` |
| III.08.T03 | `PhaseOne.CoverageQuantumCompletion.covariance_expansion` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.T03 | `PhaseOne.CoverageQuantumCompletion.interpolation_integral_bounds` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.T03 | `PhaseOne.CoverageQuantumCompletion.two_covariances_inequality` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.T03 | `PhaseOne.CoverageQuantumRemainder.statePower` | `PhaseOne.CoverageQuantumRemainder` |
| III.08.T03 | `PhaseOne.CoverageQuantumRemainder.two_covariances_inequality_general` | `PhaseOne.CoverageQuantumRemainder` |
| III.08.T04 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.free_mode_partition` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T04 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.partition_diverges_of_nonpos` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T04 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.infinite_modes_multipliable` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T04 | `PhaseOne.CoverageQuantumFurther.occupation_sum_product` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T04 | `PhaseOne.CoverageQuantumFurther.modes_product_finite_only_if` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T04 | `PhaseOne.CoverageQuantumCompletion.summable_weights_bounded_below_one` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.T04 | `PhaseOne.CoverageQuantumCompletion.free_modes_product_of_one_particle_sum` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.T05 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.two_mode_partition_summable` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T05 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.two_mode_partition_le_closed` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T05 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.two_mode_partition_hasDerivAt` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T05 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.two_mode_free_closed` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.T05 | `PhaseOne.CoverageQuantum.two_mode_energy_from_log` | `PhaseOne.CoverageQuantum` |
| III.08.P01 | `AbstractPhysics.Unification.FurtherStatements.multiplication_no_eigenfunction_of_null_levels` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.08.P01 | `PhaseOne.CoverageQuantumFurther.dispersion_level_set_null` | `PhaseOne.CoverageQuantumFurther` |
| III.08.P01 | `PhaseOne.CoverageQuantumCompletion.boltzmann_dispersion_level_set_null` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.P01 | `PhaseOne.CoverageQuantumCompletion.boltzmann_dispersion_no_eigenfunction` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.mean_occupation` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition` |
| III.08.C01 | `AbstractPhysics.AbstractStructure.Statistics.occupation_exp` | `AbstractPhysics.AbstractStructure.Statistics.FreeGeneration` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_mode_summable_iff` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_bose_all_modes` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_log_deriv` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_bose_mode` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_bose_occupation` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.grand_fermi_occupation` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C01 | `PhaseOne.CoverageQuantum.bose_second_moment` | `PhaseOne.CoverageQuantum` |
| III.08.C01 | `PhaseOne.CoverageQuantum.bose_occupation_variance` | `PhaseOne.CoverageQuantum` |
| III.08.C01 | `PhaseOne.CoverageQuantum.fermi_occupation_variance` | `PhaseOne.CoverageQuantum` |
| III.08.C01 | `PhaseOne.CoverageQuantum.grand_log_second_deriv` | `PhaseOne.CoverageQuantum` |
| III.08.C01 | `PhaseOne.CoverageQuantumFurther.bose_occupation_variance_exp` | `PhaseOne.CoverageQuantumFurther` |
| III.08.C01 | `PhaseOne.CoverageQuantumFurther.fermi_occupation_sum` | `PhaseOne.CoverageQuantumFurther` |
| III.08.C02 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.reduced_kernel_grand_balance` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| III.08.C02 | `PhaseOne.CoverageQuantumCompletion.balance_without_number_iff` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.C02 | `PhaseOne.CoverageQuantumCompletion.balance_fails_without_number_conservation` | `PhaseOne.CoverageQuantumCompletion` |
| III.08.T06 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.partition_le_of_energy_ge` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.InteractingPartition` |
| III.08.T06 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.partition_lower` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.InteractingPartition` |
| III.08.T06 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.diagonal_sum_le` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.InteractingPartition` |
| III.08.T06 | `PhaseOne.CoverageQuantum.free_energy_bounds` | `PhaseOne.CoverageQuantum` |
| III.08.T06 | `PhaseOne.CoverageQuantumFurther.diagonal_partition_le_trace` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T06 | `PhaseOne.CoverageQuantumFurther.partition_le_of_matrix_ge` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T06 | `PhaseOne.CoverageQuantumFurther.partition_lower_matrix` | `PhaseOne.CoverageQuantumFurther` |
| III.08.T06 | `PhaseOne.CoverageQuantumFurther.free_energy_bounds_matrix` | `PhaseOne.CoverageQuantumFurther` |
| III.08.C03 | `AbstractPhysics.Unification.FurtherStatements.partition_le_of_levels_ge` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.08.C03 | `AbstractPhysics.Unification.FurtherStatements.symmetric_sector_le_power` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.08.X01 | `AbstractPhysics.Unification.FurtherStatements.free_occupation_log` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| III.08.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.occupation_count_bound` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| III.08.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.occupation_count_finite` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| III.08.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.occupation_finite_of_finite_window` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| III.08.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.single_excitations_infinite` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| III.08.T07 | `PhaseOne.CoverageQuantum.log_levels_partition_diverges` | `PhaseOne.CoverageQuantum` |
| III.08.T07 | `PhaseOne.CoverageQuantumCompletion.occupation_count_bound_finite_window` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.unitary_conj_charpoly` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.09.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.entropy_unitary` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralEntropy` |
| III.09.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.energy_kept` | `AbstractPhysics.AbstractStructure.QuantumTheory.StatesAndUnitaryEvolution` |
| III.09.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.unitary_conj_trace_pow` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| III.09.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.entropy_eigenvalues` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralEntropy` |
| III.09.D01 | `PhaseOne.CoverageQuantum.energy_rate_product_rule` | `PhaseOne.CoverageQuantum` |
| III.09.D01 | `PhaseOne.CoverageQuantum.closed_evolution_no_heat` | `PhaseOne.CoverageQuantum` |
| III.09.D01 | `PhaseOne.CoverageQuantum.closed_evolution_heat_rate_zero` | `PhaseOne.CoverageQuantum` |
| III.09.X01 | `AbstractPhysics.Unification.FurtherStatements.unitary_weights_doubly_stochastic` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.09.X01 | `AbstractPhysics.Unification.FurtherStatements.sudden_change_entropy` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.09.X01 | `PhaseOne.CoverageQuantum.sudden_change_weights` | `PhaseOne.CoverageQuantum` |
| III.09.X01 | `PhaseOne.CoverageQuantum.entropy_of_spectral_weights` | `PhaseOne.CoverageQuantum` |
| III.09.X01 | `PhaseOne.CoverageQuantum.sudden_change_entropy_larger` | `PhaseOne.CoverageQuantum` |
| III.09.X01 | `PhaseOne.CoverageQuantumCompletion.grouped_levels_entropy` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X01 | `PhaseOne.CoverageQuantumCompletion.degenerate_level_entropy_smaller` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.T02 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.unital_entropy_matrix` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.OpenEvolution` |
| III.09.T02 | `AbstractPhysics.AbstractStructure.Statistics.doubly_stochastic_entropy` | `AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy` |
| III.09.T02 | `PhaseOne.CoverageQuantum.entropy_nondecreasing_keeps_identity` | `PhaseOne.CoverageQuantum` |
| III.09.T02 | `PhaseOne.CoverageQuantum.decay_lowers_entropy` | `PhaseOne.CoverageQuantum` |
| III.09.T03 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.energy_kept_of_commute` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.OpenEvolution` |
| III.09.T03 | `PhaseOne.CoverageQuantum.energy_not_kept_counterexample` | `PhaseOne.CoverageQuantum` |
| III.09.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.reservoir_inequality` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ReservoirInequality` |
| III.09.C01 | `AbstractPhysics.Unification.FurtherStatements.work_bound_of_heat_bound` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.09.C01 | `PhaseOne.CoverageQuantum.reservoir_work_bound` | `PhaseOne.CoverageQuantum` |
| III.09.C01 | `PhaseOne.CoverageQuantumFurther.entropy_product_state` | `PhaseOne.CoverageQuantumFurther` |
| III.09.C01 | `PhaseOne.CoverageQuantumFurther.reservoir_quantity_decomposition` | `PhaseOne.CoverageQuantumFurther` |
| III.09.X02 | `AbstractPhysics.Unification.FurtherStatements.exchange_quantity_positive_mean` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.09.X02 | `AbstractPhysics.Unification.FurtherStatements.exchange_returns` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.09.X02 | `AbstractPhysics.Unification.FurtherStatements.exchange_quantity_positive` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchangeMatrix` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchange_conj_apply` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchange_unitary_involution` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchange_product` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.gibbs_entropy_value` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchange_quantity_after_one` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchange_quantity_after_one_pos` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumCompletion.exchange_quantity_after_two` | `PhaseOne.CoverageQuantumCompletion` |
| III.09.X02 | `PhaseOne.CoverageQuantumRemainder.pure_state_ne_gibbs` | `PhaseOne.CoverageQuantumRemainder` |
| III.09.X02 | `PhaseOne.CoverageQuantumRemainder.reservoir_after_exchange_not_equilibrium` | `PhaseOne.CoverageQuantumRemainder` |
| III.09.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| III.09.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_eq_zero_iff` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| III.09.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.currents_vanish` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| III.09.C02 | `PhaseOne.CoverageQuantum.entropy_production_is_rate` | `PhaseOne.CoverageQuantum` |
| III.09.C02 | `PhaseOne.CoverageQuantum.vanishing_currents_equilibrium` | `PhaseOne.CoverageQuantum` |
| III.09.C02 | `PhaseOne.CoverageClassical.entropy_production_displayed_form` | `PhaseOne.CoverageClassical` |
| III.09.C02 | `PhaseOne.CoverageQuantumFurther.population_balance_log_form` | `PhaseOne.CoverageQuantumFurther` |
| III.09.C02 | `PhaseOne.CoverageQuantumFurther.currents_vanish_at_equilibrium` | `PhaseOne.CoverageQuantumFurther` |
| III.09.C02 | `PhaseOne.CoverageQuantumFurther.population_entropy_production` | `PhaseOne.CoverageQuantumFurther` |
| III.09.C02 | `PhaseOne.CoverageQuantumFurther.population_rate_inequality` | `PhaseOne.CoverageQuantumFurther` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.comm_energy_lower` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.two_point_value` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.four_point_value` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.two_routes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.connected_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ConnectedMoments` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.lower_evolved` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.phase_ratio` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.10.T01 | `PhaseOne.connected_value` | `PhaseOne.FurtherParts` |
| III.10.T01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.lower₂_evolved` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.T01 | `PhaseOne.two_point_value₂` | `PhaseOne.FurtherParts` |
| III.10.T01 | `PhaseOne.heis_comp` | `PhaseOne.FurtherParts` |
| III.10.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixtures_marginals_equal` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixtures_two_point_differ` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| III.10.X01 | `PhaseOne.ph_eq_one_iff` | `PhaseOne.FurtherParts` |
| III.10.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ph_ne_zero` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.10.X01 | `PhaseOne.mixtures_difference_zero_iff` | `PhaseOne.FurtherParts` |
| III.10.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.lower_bound_sector` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.10.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.raise_bound_sector` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModes` |
| III.10.C01 | `PhaseOne.CoverageQuantumCompletion.insertion_at_time_bound` | `PhaseOne.CoverageQuantumCompletion` |
| III.10.C01 | `PhaseOne.CoverageQuantumCompletion.insertions_product_bound` | `PhaseOne.CoverageQuantumCompletion` |
| III.10.C01 | `PhaseOne.CoverageQuantumCompletion.mixture_correlation_bound` | `PhaseOne.CoverageQuantumCompletion` |
| III.10.C01 | `PhaseOne.CoverageQuantumCompletion.smeared_lowering_bound` | `PhaseOne.CoverageQuantumCompletion` |
| III.10.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.strong_mul` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.cfc_strong` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.evolution_strong` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.connected_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ConnectedMoments` |
| III.10.C02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.binned_phase_error` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution` |
| III.10.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.resolvent_is_form_projection` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| III.10.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.powers_converge_strongly` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.isometries_converge_from_dense` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.cfc_strong` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.C03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.evolution_strong` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.StrongConvergence` |
| III.10.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.compression_iff_commutes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| III.10.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.invariant_mode_on_level_set` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| III.10.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.no_invariant_single_mode` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| III.10.T02 | `PhaseOne.CoverageQuantumFurther.dispersion_level_set_null` | `PhaseOne.CoverageQuantumFurther` |
| III.10.T02 | `PhaseOne.CoverageCorrespondences.dispersion_level_sets_spheres` | `PhaseOne.CoverageCorrespondences` |
| III.10.T02 | `PhaseOne.CoverageCorrespondences.no_mode_kept_by_free_evolution` | `PhaseOne.CoverageCorrespondences` |
| III.10.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.gaussian_overlap` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| III.10.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.slope_every_distance` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Signals` |
| III.10.T03 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.slope_at_nought` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Signals` |
| III.10.T04 | `Entities.FieldTheory.two_distances` | `Entities.FieldTheory` |
| III.10.T04 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.one_distance_undetermined` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.10.T04 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.three_ratios` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| III.10.T04 | `PhaseOne.CoverageQuantum.ratio_decimal_values` | `PhaseOne.CoverageQuantum` |
| III.10.T04 | `PhaseOne.CoverageQuantum.further_term_bias` | `PhaseOne.CoverageQuantum` |
| III.10.T04 | `PhaseOne.CoverageQuantumFurther.one_reading_many_pairs` | `PhaseOne.CoverageQuantumFurther` |
| III.10.T04 | `PhaseOne.CoverageQuantumFurther.ratio_rounded_values` | `PhaseOne.CoverageQuantumFurther` |
| III.10.T04 | `PhaseOne.CoverageQuantumCompletion.three_ratios_any_strength` | `PhaseOne.CoverageQuantumCompletion` |
| III.10.T04 | `PhaseOne.CoverageQuantumCompletion.overlap_ratio_at_two_sigma` | `PhaseOne.CoverageQuantumCompletion` |
| III.10.T04 | `PhaseOne.CoverageQuantumCompletion.three_ratios_at_two_sigma` | `PhaseOne.CoverageQuantumCompletion` |
