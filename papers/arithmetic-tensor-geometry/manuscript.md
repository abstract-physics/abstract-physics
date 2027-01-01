# Abstract Physics Topics I: Arithmetic Structures in Electromagnetic Systems

*The first paper of the series Abstract Physics Topics. The architecture of the theory is the series Abstract Physics (Papers I to IV).*

**Zhoumin Xie**

## Abstract

This paper applies Abstract Physics, a theory that rests on two principles about actions on objects, to selected problems in which integers characterize electromagnetic systems. When the phases of all kinds of charged matter return together, charge is an integer multiple of a common unit, and the flux period $P_n$ of carriers of the label $n\neq0$ satisfies $\log(P_1/P_n)=\sum_pv_p(n)\log p$, the sum of its losses at the primes. We derive this, and the source-free electromagnetic equations, from named conditions. A superconducting state has a common label $g$; under stated premises $g$ is an even number where the charge is carried by electrons, and the transition temperature of a layer with the label $g$ satisfies $k_BT_c\le E_F/2g^2$, with $E_F$ the highest occupied energy of free carriers of the same density. The parts of free light have three integer labels, which generate the lattice of the integer triples with an even sum. The interaction of charges can be written as a weighted sum of squares of integers; for the charges in balls of all centres and radii, with a stated weight, the term of two unit charges is the inverse distance. One unit at one of three steps of a closed scale direction, compared with the mean over the steps, reads two thirds there and minus one third at the other two. In a crystal with a $k$-fold axis, circularly polarized light along the axis is converted without winding only into harmonics $h\equiv\pm1\pmod k$. The tool is arithmetic tensor geometry: the agreement of the shift with a multiplication fixes a sequence beginning with one as the powers of an element, and under independent composition these are the tensor powers of one tensor. Every theorem, conditional theorem and example is verified in Lean 4, in full or in part; the theorems cited from the literature are not. The theory was conceived by the author and developed with the assistance of an AI system.

## Principles of Abstract Physics

Abstract Physics is a physical theory whose primitive concept is the action: an operation $A$ that is applied to an object $G$ and gives an outcome $AG$. The word does not denote the action functional $S$. The theory rests on two principles, which are stated and explained in Paper I of the series Abstract Physics.

**Principle 1 (Abstract Equivalence Equation).** *Two distinct actions on one object have equivalent outcomes:*

$$AG\doteq BG,\qquad A\neq B .\tag{1}$$

Here $A$ and $B$ are actions, $G$ is an object, and $\doteq$ is the abstract equality action: the comparison of the two outcomes gives zero, where zero is itself an action and not a fixed number (Paper I, chapter 20).

**Principle 2 (Abstract Generative Equation).** *An action on an element together with an action on its self-composition equals a source:*

$$\mathcal L(X)+\mathcal R(X^2)=K .\tag{2}$$

Here $X$ is an element, $X^2$ its composition with itself, $\mathcal L$ and $\mathcal R$ are actions, and $K$ is a source, given independently of the solution. Equations (1) and (2) are called the first and the second principle.

## Introduction

When a phase returns to its initial value, the number of its full turns is an integer, and a flux period measures the absolute value of this integer. This paper determines which integers characterize coherent matter, free light and materials, and what the prime factors of these integers imply for the flux period of a superconductor, the upper bound on the transition temperature of a film and the harmonics that a crystal permits.

The equations start from the two principles of Abstract Physics. The agreement of a shift with a multiplication gives the powers of one element, and with the second principle two steps multiply by the source. The agreement of a full turn of the phase with the identity, on all charged matter, gives $q=nu$ with an integer $n$. The loss of such an integer $n$ at the prime $p$ is $v_p(n)\log p$.

The chapters treat, in order, powers, primes and returns; the field with charge and flux; superconductors and films; rotation labels, free light, the interaction of charges and optical conversion in materials; and last the mathematical tool, tensors in the plane and their comparison at all primes.

The proofs, the conditions in full and the examples are in Appendix A.

## Principal equations

This paper applies the theory to selected electromagnetic systems. Its principal equations are the following, each derived under premises named in its chapter.

**Integer charge and flux period.**

$$e^{2\pi iq/u}=1\iff q/u\in\mathbb Z;\qquad\qquad P_n=\frac h{u|n|},\quad\log\frac{P_1}{P_n}=\sum_pv_p(n)\log p .$$

Here $q$ is a charge and $u$ the unit of charge; $P_n$ is the flux period of the label $n=q/u\neq0$, $P_1$ that of the unit, $h$ the action constant times $2\pi$, and $v_p(n)$ the exponent of the prime $p$ in $n$.

**Free electromagnetic field.**

$$i\,\partial_t\mathbf F=c_{\rm EM}\,\nabla\times\mathbf F,\quad\nabla\cdot\mathbf F=0,\qquad\mathbf F=\sqrt{\epsilon_s}\,\mathbf E+i\,\mathbf B/\sqrt\kappa .$$

Here $\mathbf E$, $\mathbf B$ are the electric and the magnetic field, $\epsilon_s$, $\kappa$ the two constants of the field, and $c_{\rm EM}^2=1/(\epsilon_s\kappa)$.


## 0. Conditions on composition, placement and scalars

*Topical paper, chapter 0.*

### 0.1 Composition, the plane and the scalars

The two principles (I.02.F01, I.02.F02) are not changed in this paper; tensors, the plane and the primes enter under three conditions.

Under C1, independent composition, each system composed has finitely many sites, with a finite-dimensional vector space with a basis at each site; the composition is linear in the input at each site separately, factors at one site can be regrouped, every local linear map and every block labelled by the same index at all sites is allowed, and the empty composition is the unit from which the powers start. Under C2, planar realization, complex tensors are placed at points of the Euclidean plane, with the metric and the normalization of OpenAI (2026a). Under C3, scalar realization, for each finite test the scalars lie in a commutative domain of characteristic zero whose additive group is finitely generated, with the placements, the normalization of the absolute values and the Euclidean reading of coefficients at the infinite places of OpenAI (2026c).

C1 is a condition on the representation, and a system that does not satisfy it is not covered; C2 and C3 are the domains of the cited theorems. None of them is derived from the two principles. Appendix A.0 holds the statements of Papers I to IV used here, and the convention on a quantity that vanishes.


## 1. Powers generated by a shift

*Topical paper, chapter 1.*

### 1.1 Shift and left multiplication

$$AG=B_XG,\quad G_0=1\qquad\Longleftrightarrow\qquad G_n=X^n . \qquad\text{(ATG.01.T02)}$$

$G=(G_n)_{n\ge0}$ is a sequence in a unital associative algebra $\mathcal B\ne0$, $X$ an element of $\mathcal B$, $(AG)_n=G_{n+1}$ the shift and $(B_XG)_n=XG_n$ the left multiplication; the two are distinct, since on the sequence $(0,1,0,\dots)$ they give $1$ and $0$ at $n=0$. This is the first principle, realized by the choice of the sequences with these two actions; the index $n$ counts compositions and is not a time. The agreement reads

$$G_{n+1}=XG_n ,$$

and induction from $G_0=1$ gives the powers. The second principle, with the choices $\mathcal L=0$, $\mathcal R=\mathrm{id}$, is $X^2=K$; two steps give $G_{n+2}=X^2G_n$, which is $KG_n$ with this source. The first principle with $G_0=1$ already fixes the sequence; the second, with $K=X^2$, states the corresponding relation for two steps.

### 1.2 Powers of a tensor at every site

Under condition C1, with the free tensor algebra $\mathcal B=\bigoplus_{n\ge0}V^{\otimes n}$ of $V=\bigotimes_{x\in S}V_x$ chosen as the algebra and $X=T\in V$, the term of index $n$ is $G_n=T^{\otimes n}$, and the regrouping $\rho_n$ of $\big(\bigotimes_xV_x\big)^{\otimes n}$ onto $\bigotimes_xV_x^{\otimes n}$, which exchanges the order "copy first" with the order "site first", gives the $n$-th power grouped by site and, for local linear maps $f_x$ (ATG.01.T04),

$$\rho_n\Big(\big(\textstyle\bigotimes_xf_x\big)^{\otimes n}G_n\Big)=\big(\textstyle\bigotimes_xf_x^{\otimes n}\big)\,\rho_n(G_n) ,$$

so that a local restriction commutes with repetition.

Appendix A.1 gives the proofs, the test for an existing realization, and examples, among them one in which both principles hold and every real value that adds on products vanishes on the common solutions (ATG.01.X01).


## 2. Prime exponents and logarithmic loss

*Topical paper, chapter 2.*

### 2.1 The balance over the primes

$$\sum_p\lambda\,v_p(m)\log p=\lambda\log m . \qquad\text{(ATG.02.T01)}$$

$m$ is a positive integer, $v_p(m)$ the exponent of the prime $p$ in $m$, and $\lambda>0$ the arithmetic scale; $\lambda\,v_p(m)\log p$ is the loss of $m$ at $p$. The balance is the factorization into primes (I.21.T04) with the loss of $p$ calibrated to $\log p$, which is a choice; conversely, coefficients $c_p$ with $\sum_pv_p(m)\,c_p=\lambda\log m$ for every positive integer $m$ are $c_p=\lambda\log p$.

Each loss is of first degree in the scale (ATG.02.X03): as $\lambda$ tends to zero the losses of every positive integer tend to zero, and the slopes

$$v_p(m)\log p$$

at all primes determine the integer; $12$ has the slopes $2\log2$ and $\log3$, and $18$ has $\log2$ and $2\log3$. The common zero is a zero of a reading in the sense of I.20.X01.

### 2.2 The product formula of a number field

For $x\ne0$ in a number field $K$ of degree $d$, with the theory of Dedekind (ATG.02.K01),

$$\sum_vn_v\log|x|_v=0 \qquad\text{(ATG.02.T03)}$$

the sum over all places $v$, with $n_v=e_vf_v/d$ at a finite place above $p$, where $e_v$, the depth of $p$ at $v$, is the ramification index and $p^{f_v}$ the number of elements of the residue field, and $n_v=[K_v:\mathbb R]/d$ at an infinite one; $|x|_v=p^{-r_v(x)/e_v}$ at a finite place, with $r_v(x)$ the depth (valuation) of $x$, and the usual absolute value at an infinite one. It follows by counting one quotient in two ways: for integral $a\ne0$ the size of $\mathcal O_K/a\mathcal O_K$ is $\prod_vp^{f_vr_v(a)}$ over the finite places by the factorization of ideals, and, as the index of a lattice, $|\det M_a|=\prod_\sigma|\sigma(a)|$ over the embeddings, $M_a$ the multiplication by $a$. The logarithms, divided by $d$, give the formula for $a$, and quotients give it for every $x\ne0$.

Appendix A.2 gives the proofs, examples in which the conditions on the scalars fail, and the comparison of loss and height for integer matrices (ATG.02.T05).


## 3. Recurrence of states and of observations

*Topical paper, chapter 3.*

### 3.1 Return of a reading and return of a state

$$O\Phi=\bar\Phi O,\quad O(\Phi^Nx)=O(x)\ \Longrightarrow\ O(\Phi^{N+j}x)=O(\Phi^jx)\ \text{ for all }j\ge0 .\qquad\text{(ATG.03.T01)}$$

$N\ge1$, $\Phi$ is one operation on the states, $O$ a selected reading, and $\bar\Phi$ the operation on the values of the reading, which exists when the reading descends; the operation and the reading are chosen for each system. The result follows from

$$O(\Phi^{N+j}x)=\bar\Phi^j\,O(\Phi^Nx)=\bar\Phi^j\,O(x)=O(\Phi^jx),$$

and no inverse of $\Phi$ is needed. Without descent one return of the reading need not repeat: on a cycle of three states with the readings $0,0,1$ the first two readings agree and the next two differ. A return of the reading is a return of the state when $O$ is injective on the points concerned. A distribution $\mu$ returns when $(\Phi^N)_*\mu=\mu$, and no single state need then return. With external driving, the phase of the controller, the memory and the variables of the environment that enter the next step belong to the state. When $O\circ\Phi^N$ and $O$ are distinct maps, their equality at $x$ is an instance of the first principle.

### 3.2 A quantity that never decreases

A quantity that does not decrease in a step is constant on a closed orbit (ATG.03.T02):

$$V(\Phi x)\ge V(x)\ \text{ at every step},\quad\Phi^Nx=x\ \Longrightarrow\ V(\Phi^jx)=V(x)\ \text{ for all }j ;$$

if it increases strictly at every step there is no closed orbit. This applies to a cumulative production of entropy, a loss in one direction and a record that is not erased. If a reading returns while $V$ rises, the reading omits part of the state.

### 3.3 One oscillation with three periods

Two channels of two levels each share one excitation, with $\mathcal H=E_*+\hbar\omega\sigma_x$ on the space spanned by $|10\rangle$ and $|01\rangle$, $\omega>0$, $E_*\ne0$ and $\sigma_x$ the exchange of the two; the coupling is the choice of the model, and the common phase is removed. With $X=-i\omega\sigma_x$ and the start $|10\rangle$ (ATG.03.C06),

$$\dot\psi=X\psi,\qquad X^2=-\omega^2,\qquad\psi(t)=\cos(\omega t)|10\rangle-i\sin(\omega t)|01\rangle .$$

The mean energy of the first channel is $E_*\cos^2\omega t$, with the least period $\pi/\omega$, which is also that of the ray; the local entropy does not change when the two occupations are exchanged and has the least period $\pi/(2\omega)$; the vector first returns after $2\pi/\omega$. Three readings of one solution have three different least periods. Differentiation and multiplication by $X$ are different maps that agree on this solution, an instance of the first principle; the second principle is $X^2=K$ with $K=-\omega^2$, and on the solution it reads $\ddot\psi=-\omega^2\psi$. The negative square comes from the chosen coupling and selects oscillation; a positive square would give exponential growth.

Appendix A.3 holds the proofs, the balances of energy, mass and entropy over a cycle, and the tests of a physical recurrence (ATG.03.P01).


## 4. Electromagnetic evolution, charge and flux

*Topical paper, chapter 4.*

### 4.1 Charge as an integer multiple of a unit

$$e^{2\pi iq/u}=1\iff\frac qu\in\mathbb Z,\qquad\text{so that}\qquad q=nu,\ \ n\in\mathbb Z .\qquad\text{(ATG.04.C05)}$$

The premise (Z) is that the phase of charged matter is a cycle: one turning of the phase, with the real parameter $s$, acts on all kinds of matter, on a kind of charge $q$ by $e^{2\pi isq/u}$ with one constant $u>0$, and the full turn $s=1$ acts as the identity on every kind. The displayed equivalence then gives $q=nu$; conversely, charges that are integer multiples of one $u$ satisfy the premise. The integer $n=q/u$ is the label of the kind of matter. A body whose total charge is smaller than $u$ in absolute value has the charge zero, since the total is $Nu$ with an integer $|N|<1$. The existence of a unit of charge is thus the statement that the phase returns for all matter at once, a recurrence in the sense of ATG.03.T01. With $u$ every $u/k$, $k=1,2,\dots$, has the same property, so the unit is named in each application, and labels and losses are relative to it.

### 4.2 The flux period

A flux $\Phi$ is confined to a tube, with no field where the matter is, and the matter, of charge $q\ne0$, is described by the wave of II.07.C01. Under the premise (Z), for carriers of the label $n\ne0$ the least period, in the enclosed flux, of the energy levels and of the interference of two paths round the tube is (ATG.04.C06)

$$P_n=\frac{P_1}{|n|},\quad P_1=\frac hu,\qquad\log\frac{P_1}{P_n}=\sum_pv_p(n)\log p ,$$

with $h$ the action constant times $2\pi$ and $v_p(n)$ the exponent of the prime $p$ in $n$: the right side is the sum over the primes of the losses at scale one (ATG.02.T01). The period comes from the levels of a ring of radius $R$ round the tube, for inertia $m$ and no other potential,

$$\frac{\hbar^2}{2mR^2}(l-\nu)^2,\qquad l\in\mathbb Z,\qquad\nu=\frac{nu\Phi}h ,$$

whose set is unchanged by $\nu\to\nu+1$, with $l\to l+1$, and contains zero only at integer $\nu$, so that its least period is one; the interference, with the phase $2\pi\nu$, has the same period. The sum of the losses of an integer is here the logarithm of the ratio of two measured fluxes. For several kinds of carriers, with labels not all zero, the least common period of their separate readings is $P_1/g$, with $g$ the greatest common divisor of the labels. In a plane system whose coupled cycles have the integer matrix $K$ and the coupling $t$ to the flux, the return of the cycles gives the conductance $(t^{\mathsf T}K^{-1}t)\,e^2/h$ (ATG.04.C07, on premise HC).

### 4.3 The free field as one rotation

With constant $\epsilon_s$ and $\kappa$, $c_{\rm EM}^2=1/(\epsilon_s\kappa)$ and $\mathbf F=\sqrt{\epsilon_s}\,\mathbf E+i\,\mathbf B/\sqrt\kappa$, the two evolution equations of II.06.C01 without sources, $\rho=0$ and $\mathbf J_{\rm eff}=0$, are one relation (ATG.04.T01):

$$i\,\partial_t\mathbf F=c_{\rm EM}\,\nabla\times\mathbf F .$$

Its imaginary and real parts are $\partial_t\mathbf E=c_{\rm EM}^2\nabla\times\mathbf B$ and $\partial_t\mathbf B=-\nabla\times\mathbf E$. The rate and the curl are two distinct actions that agree on $\mathbf F$, an instance of the first principle; a rotation is here an operator $J$ with $J^2=-1$ on a plane, and a turning of a body in space is not presupposed. At each wave vector $\mathbf k\ne0$ this operator is the quarter turn $J_{\mathbf k}\mathbf v=\hat{\mathbf k}\times\mathbf v$ of the plane transverse to $\mathbf k$: the curl is $i|\mathbf k|J_{\mathbf k}$, so that $\partial_t\mathbf F=c_{\rm EM}|\mathbf k|\,J_{\mathbf k}\mathbf F$. Applied twice, with $\nabla\cdot\mathbf F=0$, the relation gives $\partial_t^2\mathbf F=c_{\rm EM}^2\nabla^2\mathbf F$.

Up to their constants the free equations follow from four conditions (ATG.04.C01): the fields in space are real, and the field at each wave vector is a pair of transverse vectors with a linear evolution of first order in the time (R1); the evolution is unchanged under the turnings of space and under the reflection $\mathbf r\mapsto-\mathbf r$, one vector changing its sign under the reflection and the other not (R2); a positive quadratic form $\frac12(\alpha_e|\mathbf e|^2+\alpha_b|\mathbf b|^2)$ is conserved (R3); the rate is of first degree in the wave number (R4). The curl is derived and is not among the conditions. An operator of the transverse plane that commutes with the turnings about $\mathbf k$ is $x+yJ_{\mathbf k}$, and $J_{-\mathbf k}=-J_{\mathbf k}$: between two vectors of opposite behaviour under the reflection only the part in $J_{\mathbf k}$ remains, and the conserved form excludes the coupling of each vector to itself. With R4 the coupling is a constant times $i|\mathbf k|J_{\mathbf k}$, which is the curl.

Appendix A.4 holds the premises in full, the proofs, the equations with sources from the work of the sources (ATG.04.C09), and the conditions of refutation (ATG.04.P01).


## 5. Coherent charge and superconducting flux

*Topical paper, chapter 5.*

### 5.1 The common label of a coherent state

$$\omega\ \text{is unchanged by}\ z\iff z^n=1\ \text{for every coherent}\ n\iff z^g=1 . \qquad\text{(ATG.05.T01)}$$

$\omega$ is the state of a large system, a linear functional on its quantities; $z$, with $|z|=1$, is a turning of the phase, which carries a quantity $A$ of the label $n$ into $z^nA$. A label $n$ is coherent if $\omega(A)\ne0$ for some $A$ of this label, and the common label $g\ge0$ is the greatest common divisor of the coherent labels, with $g=0$ if none other than $0$ is coherent (ATG.05.D01). The relation holds where the quantities are finite sums of local quantities with a label, and limits of such sums, on which the state and the turnings are continuous (premise S1).

The state takes on a turned quantity the value

$$\omega(z^nA)=z^n\,\omega(A) ,$$

and the integers $n$ with $z^n=1$ form a group, which contains the coherent labels exactly when it contains $g$. For $g\ge1$ the phases that leave the state unchanged are the $g$-th roots of unity, and for $g=0$ they are all phases. This is an instance of the first principle: for $g>1$ the turnings by two phases whose ratio $z$ is a $g$-th root of unity have the same outcome on the state, and they are distinct actions where some quantity other than zero has a label $n$ with $z^n\ne1$.

### 5.2 The sign under exchange and the prime two

Where the charge is carried by electrons, the product of a local quantity $A$ of odd label with a distant copy $A_j$ changes its sign when the two are exchanged (premise X), and the mean of a product of distant quantities tends to the product of the means (premise S2). Then no odd label is coherent (ATG.05.C01):

$$AA_j=-A_jA,\qquad \omega(AA_j),\ \omega(A_jA)\to\omega(A)^2\qquad\Longrightarrow\qquad\omega(A)^2=-\omega(A)^2,\qquad g\ \text{even} .$$

A state with $g>0$ has at the prime two a loss $v_2(g)\log2$ of at least $\log2$. The prime two comes from the sign under exchange, which has the order two; no attraction between electrons and no mechanism enters. For $g>0$ the least total loss allowed, $\sum_pv_p(g)\log p=\log g$, is that of $g=2$, the label of the usual superconducting state; that this value and not a larger even one occurs does not follow.

### 5.3 Flux period and frequency

On a loop without current the enclosed flux, and between two parts at a constant voltage $V>0$ the frequency of the relative phase, depend on the common label $g\ge1$ (ATG.05.C02):

$$\Phi\in P_g\,\mathbb Z,\qquad P_g=\frac{P_1}{g},\qquad f_g=\frac{gV}{P_1},\qquad f_gP_g=V .$$

$P_1=h/u$ with the unit of charge $u$, which is $e$ for electrons in a solid, where the label is counted so that the electron has the label $1$, so that $g=2$ gives the period $h/2e$. The relation of the flux holds where the order parameter of each coherent label on the loop is one wave in the sense of II.07.C01, with a density that vanishes nowhere and no change of sign from one part of the loop to the next: the phase of the order parameter of each coherent label $n$ closes on the loop, so that $n\Phi/P_1$ is an integer (ATG.04.C03), and with it $g\Phi/P_1$. The frequency holds where each part has a coherent quantity of the label $g$ and the voltage is the only difference of energy between them: $hf_g=guV$, and with $P_g=h/gu$ the product is $f_gP_g=V$. The voltage multiplied by the time of one turn of the phase is one period of the flux.

Appendix A.5 gives the premises in full, the proofs, the relation between temperature, stiffness and flux period of a film (ATG.05.C03), and the order of the reported periods (ATG.05.X01).


## 6. Film stiffness and the onset of coherence

*Topical paper, chapter 6.*

### 6.1 The stiffness and the number of carriers

$$J\le\frac{\hbar^2n}{m} . \qquad\text{(ATG.06.T01)}$$

$J$ is the stiffness, the response of the least free energy $F(\mathbf A_s)$, per area or per volume, to a uniform $\mathbf A_s$: $F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)=J\,u^2A_s^2/\hbar^2$ to second order; for a film it is the stiffness of the phase (premise S3 of ATG.05.C03). $n$ is the density and $m$ the inertia of the carriers of the label $1$, and $u$ the unit of charge. The bound holds whatever the interaction, at every temperature at which the response exists, on two premises: the state at the temperature $T$ is the one of least free energy (premise E), and each carrier has the kinetic energy $|\mathbf p-u\mathbf A_s|^2/2m$ while the interaction does not contain the field (premise K).

The state of least free energy without field, taken as a trial state in the field, keeps its entropy and its interaction; its kinetic energy changes, per unit of area or volume, by a term linear in $\mathbf A_s$ and by $u^2A_s^2n/2m$. The least free energy in the field is not larger than that of the trial state, and the sum for $\mathbf A_s$ and $-\mathbf A_s$ removes the linear term:

$$F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)\le\frac{u^2A_s^2\,n}{m} .$$

### 6.2 The upper bound on the transition temperature of a layer

In a film, a layer in which coherence is lost by free vortices, $k_BT_c=\pi J_c/2g^2$, where the label $g\ge1$ of the film is formed from correlations that fall as a power of the distance and not from means, with $J_c$ the stiffness at large distances just below $T_c$ (ATG.05.C03, on its premises). With the bound for $J$, and with $E_F=\pi\hbar^2n/m$, the highest occupied energy of free carriers of the same density $n$ per area, for $T_c>0$,

$$k_BT_c\le\frac{E_F}{2g^2},\qquad\log\frac{E_F}{2k_BT_c}\ge2\sum_pv_p(g)\log p . \qquad\text{(ATG.06.C01)}$$

For the labels $2$, $4$, $6$ the upper bound is $E_F/8$, $E_F/32$, $E_F/72$; the first is that of Hazra et al. (2019). In a crystal $m$ is the inertia of the free electron and $n$ counts all electrons; the inertia of a band may stand for $m$ only where the band is parabolic over the occupied states and the interaction restricted to it does not contain the field. At fixed $E_F$ every loss at a prime lowers the bound, on the logarithmic scale by twice the amount by which it shortens the flux period. The bound does not use that $g$ is even; for electrons $g$ is even, in a lattice film with interactions of finite range by a cited theorem (Hastings (2004); Appendix A.5) and otherwise as a premise, and the least such label, $g=2$, has the highest bound.

### 6.3 The condition for the onset of order

In the collective model the levels lie at the distances $\xi_k\ge0$ from a chemical potential held fixed, with weights $c_k\ge0$, not all zero, and every pair of opposite states acts on every other with the same attraction $V>0$ (premise CM). For many levels, with $\beta=1/k_BT$,

$$\text{order forms}\iff V\chi(\beta)>1,\qquad\chi(\beta)=\sum_kc_k\,\frac{\tanh(\beta\xi_k/2)}{2\xi_k} . \qquad\text{(ATG.06.T02)}$$

At $\xi_k=0$ the quotient has the value $\beta/4$. With $f(x)$ the free energy as a function of the square $x\ge0$ of the amplitude of the order parameter, $f(x)-f(0)\ge x\,(1/V-\chi)$ for $x>0$, because $\log\cosh$, as a function of the square of its argument, lies below its tangents; so no $x$ lowers the free energy if $V\chi\le1$. In the other direction $f(x)-f(0)\le x\,(1/V-\chi_x)$, where $\chi_x$ is $\chi$ with $\sqrt{\xi_k^2+x}$ in the place of $\xi_k$; since $\chi_x$ tends to $\chi$ as $x$ tends to zero, a small $x$ lowers it if $V\chi>1$. The response $\chi$ increases strictly with $\beta$, so that there is at most one temperature $T_c$ with $V\chi=1$, with order below it and none at or above it, and $k_BT_c\le\frac V4\sum_kc_k$. The criterion is that the response of the carriers to an order, times the action of the order on the carriers, exceeds one; it concerns the sum over all levels and no single level.

Appendix A.6 gives the premises in full, the proofs, the temperature of tightly bound composites (ATG.06.C02), and the attraction through a shared deformation (ATG.06.T03).


## 7. Rotation labels and scale coordinates

*Topical paper, chapter 7.*

### 7.1 The lattice of a body

$$\theta\ \text{leaves a body unchanged}\iff\langle n,\theta\rangle\in\mathbb Z\ \ \text{for every}\ n\in\Lambda(S) . \qquad\text{(ATG.07.T02)}$$

A turn of a system is a one-parameter family of transformations that returns every reading to itself after a full circle; $\theta=(\theta_1,\dots,\theta_r)$ are the angles of $r$ commuting turns, counted in full circles, and $\langle n,\theta\rangle=\sum_in_i\theta_i$. A part has the label $n\in\mathbb Z^r$ if the turn by $\theta$ multiplies it by $e^{2\pi i\langle n,\theta\rangle}$. A body is a sum of parts, $S$ is the set of the labels whose part is not zero, and $\Lambda(S)$, the group that they generate, is the lattice of the body (ATG.07.D01). The body may have finitely many parts, or infinitely many whose sum converges in a norm that the turns keep.

Parts with different labels are linearly independent, so the body is unchanged exactly when each part is; for infinitely many parts the mean of the turned body over all $\theta$ with the factor $e^{-2\pi i\langle n,\theta\rangle}$ is the part of the label $n$, which gives the same conclusion. The $n$ with $\langle n,\theta\rangle\in\mathbb Z$ form a group, which contains $S$ exactly when it contains $\Lambda(S)$. Two distinct turns whose difference satisfies the condition have the same outcome on the body, an instance of the first principle. A composite, a product of parts with the labels $n_1,\dots,n_k$, has the one label

$$n_1+\dots+n_k .$$

A sum of parts has the labels of all its parts, and a composite has the sum of the labels of its factors; so the charge of a composite, its label for the turn of the phase, is the net number of units of charge in it. A turn need not be a rotation in space: the change of the phase is one. For one turn the condition is that of ATG.05.T01: the lattice of a body generalizes the common label of a coherent state to several turns.

### 7.2 Generators with two labels or three

Let $J$ be the generator of a turn on a complex space, the derivative at zero with respect to the angle in radians, with $Jv=in\,v$ on a part of the label $n$. From $J^2v=-n^2v$ and $J^3v=-in^3v$,

$$J^2=-1\ \Longrightarrow\ n^2=1,\qquad J^3=-J\ \Longrightarrow\ n^3=n . \qquad\text{(ATG.07.T03)}$$

In the first case the labels are among $1$ and $-1$, in the second among $-1$, $0$, $1$. In three dimensions the turn about a direction $\hat k$, $J=\hat k\times$, is of the second kind, and $\hat k$ has the label zero. The equation gives the labels that are allowed; which of them occur depends on the system.

### 7.3 The scale as a coordinate

Let time and place change with the scale $s$ by one and the same factor $e^{as}$, $a\ne0$, with a flat metric of place, a constant clock rate at one scale and a constant coefficient of the scale, and let the three be joined in one quadratic form in which the time has the sign opposite to that of place and scale (premise SC; Paper I allows these choices in the lift of I.11.T03 and does not require them, and the joint form is added). With $z=e^{-as}$ the joint form is, up to a constant factor and a change of units,

$$\frac{-dt^2+d\mathbf x^2+dz^2}{z^2} . \qquad\text{(ATG.07.C01)}$$

Three of its motions, which commute in pairs, are used: $T_{ts}$, of time with scale, $T_{xs}$, of place with scale, and $T_x$, of place. In the six coordinates $T=t/z$, $X_i=x_i/z$ and $U$, $V$ with $U+V=1/z$, $U-V=(\mathbf x^2+z^2-t^2)/z$ the model is a part of the quadric $U^2+T^2-\mathbf X^2-V^2=1$, on which the three are the rotations of the planes $(U,T)$, $(X_1,V)$ and $(X_2,X_3)$. On the quadric each is the identity after a full circle and none before; a motion along $T_{ts}$ leaves the model within the circle, since $1/z=U+V$ vanishes there.

Appendix A.7 gives the proofs, the three motions in coordinates, the parts that change sign after a full circle, and the primes two and three as turns (ATG.07.T04).


## 8. The label lattice of free light

*Topical paper, chapter 8.*

### 8.1 The parity of the three labels

$$\Lambda=\{(n,a,b)\in\mathbb Z^3:\ n+a+b\ \text{even}\} \qquad\text{(ATG.08.T02)}$$

is the lattice generated by the labels of free light; it has the index two in $\mathbb Z^3$. A body of free light is a complex field $\mathbf F$ with $i\,\partial_t\mathbf F=\nabla\times\mathbf F$ and $\nabla\cdot\mathbf F=0$ (ATG.04.T01, in units in which its rate is one), for which the energy $\mathcal E$ and $\mathcal K=\int r^2u\,d^3x$ at the central time $t=0$, with the density of energy $u=\frac12|\mathbf F|^2$, are finite (premise PL). $(n,a,b)$ are the labels of its parts for the three turns $T_{ts}$, $T_{xs}$, $T_x$ of ATG.07.C01, taken on the places alone, at $z=0$, where they keep the equation of the field and are defined without the premise SC.

The triples $(2,0,0)$, $(3,1,0)$, $(2,1,1)$ and $(2,1,-1)$ occur and generate every triple of even sum, and every triple that occurs has an even sum. The half circle of all three turns together multiplies a part by $(-1)^{n+a+b}=1$ and so leaves every body of free light unchanged (ATG.07.T02). By the index two of $\Lambda$ free light has the joint loss $\log2$ at the prime two and none at any other prime: the counterpart, for three turns, of the even common label of a superconductor (ATG.05.C01). A particular body can have a smaller lattice and further losses.

### 8.2 The labels that occur

For one sense, the part of $\mathbf F$ on which $\nabla\times$ on the closed space described below is positive, the labels that occur are exactly those with

$$n\ge2,\qquad n+a+b\ \text{even},\qquad|a+b|\le n,\qquad|a-b|\le n-2 \qquad\text{(ATG.08.C01)}$$

and for the other sense those with $b$ replaced by $-b$; each sense has $n^2-1$ linearly independent parts of the label $n$. The source is the invariance of the equation found by Cunningham (1910) and Bateman (1910): the flow of $T_{ts}$ is the displacement in time on a closed space, the sphere of radius one, on which a body of PL is a square-integrable field without divergence. There

$$\nabla\times=2+2\,\mathbf L\cdot\mathbf S,\qquad\text{with the eigenvalues}\quad 2j+2,\quad0,\quad-2j$$

where $\mathbf L$ acts on the places in the representation $j=0,\frac12,1,\dots$ and $\mathbf S$ on the three components in the representation $1$; the eigenvalue $0$ occurs for $j\ge\frac12$ and $-2j$ for $j\ge1$. The label $n$ is the absolute value of the eigenvalue, the negative eigenvalues belonging to the other sense, whose labels are read on the complex conjugate. The part of the eigenvalue zero consists of the gradients and is absent from a body without source. The least value of $n$ is two. The integers of a body of light belong to its turns; none of them is an amount of energy.

### 8.3 Energy, momentum and angular momentum

A body of one sense with the amount $N$ and the labels $(n,a,b)$ for turns that refer to the size $R$ has the energy, the momentum along the direction of $T_{xs}$ and the angular momentum about this direction, the last two in absolute value,

$$\mathcal E=\frac{nN}R,\qquad|P|=\frac{|a|N}R,\qquad|L|=|b|N,\qquad\mathcal K=R^2\mathcal E;\qquad\mathcal E\,\mathcal K\ge4N^2 . \qquad\text{(ATG.08.C02)}$$

The amount $N>0$ is the size of the reading of the turn $\mathbf F\mapsto e^{i\chi}\mathbf F$, and the action constant is one. The equalities hold for a body with one triple of labels, the inequality for every body of one sense: with parts of the labels $n_i$ and the amounts $N_i$, $\sum_iN_i=N$, the reading of $T_{ts}$ at the size $R$ is

$$\tfrac12\Big(R\,\mathcal E+\frac{\mathcal K}R\Big)=\sum_in_iN_i\ge2N ,$$

and $R=\sqrt{\mathcal K/\mathcal E}$ gives $\mathcal E\,\mathcal K\ge4N^2$, with equality exactly when at this size all parts have $n=2$. At one size the energies for one amount are the multiples $2,3,4,\dots$ of $N/R$. Whether the amount is itself counted in integers is a separate question.

Appendix A.8 gives the proofs, the bodies with linked core lines (ATG.08.C03), and the displacement in time as a limit of the turns (ATG.08.T03).


## 9. Charge interactions across positions and scales

*Topical paper, chapter 9.*

### 9.1 The interaction as a sum of squares of integers

$$E=\frac12\sum_Bw_B\,N_B^2\ \ge0 . \qquad\text{(ATG.09.T01)}$$

A block $B$ is a set of places and scales, $N_B$ is the charge label in it, an integer in a stated unit of charge (ATG.04.C05), and $w_B\ge0$ is its weight, for any family of blocks. Since

$$(N+N')^2-N^2-N'^2=2NN' ,$$

two charges $q$, $q'$, counted in this unit, add to their separate energies $qq'$ times the total weight of the blocks that contain both.

Let a charge be the boundary of an order, a number on each link of a network, and let this order have the least energy (premise CO). On a finite connected network with an outward link and the matrix $\mathsf K$ of its links, two carriers with the labels $n_1$, $n_2$ and the densities $\rho_1$, $\rho_2$ of total one change the energy by $n_1n_2\,\rho_1\cdot\mathsf K^{-1}\rho_2$ with $\rho_1\cdot\mathsf K^{-1}\rho_2>0$ at every distance: two labels of the same sign raise the energy. In a continuous space of three directions with a closed scale direction at every place (premise CS, stated in Appendix A.9) this energy falls with the distance for equal distributions over the scales, so that labels of the same sign repel. Two densities of the same sign that deform a free structure of the same matrix attract one another (ATG.09.C01).

### 9.2 The inverse distance and a closed scale

Let the blocks be the balls of all centres in space and all radii $\varrho$, with the weight $d^3x\,d\varrho/\pi\varrho^5$. Two balls of the radius $\varrho$ whose centres are $r$ apart have the common volume $\frac\pi{12}(4\varrho+r)(2\varrho-r)^2$ for $\varrho\ge r/2$, and none otherwise. The term $qq'$ of the two charges, taken in each ball before the sum, therefore has the weight

$$\int_{r/2}^\infty\frac{(4\varrho+r)(2\varrho-r)^2}{12\,\varrho^5}\,d\varrho=\frac1r ,$$

so that two charges at the distance $r$ have the interaction $qq'/r$, in the unit with $4\pi\epsilon=1$ (ATG.09.C02); the separate energies of point charges are infinite for this weight. Among the weights continuous in the radius it is the only one with the law $1/r$ (ATG.09.T04); it is fixed by the premise that the term of two charges takes the factor $\ell^{-1}$ when places and radii take the factor $\ell$, together with the coefficient one for two unit charges, a premise on scaling and on a unit. With other weights the same sum of squares gives other laws of distance: the sum of squares of integers is common to all of them, and the inverse distance belongs to this weight.

Where every place has a closed scale direction of the length $L$, with one weight $\epsilon_4$ of the links in all directions and $\epsilon=L\epsilon_4$ (premises CO and CS), two carriers with the labels $n_1$, $n_2$ at the same scale have the interaction

$$\frac{n_1n_2}{4\pi\epsilon\,r}\coth\frac{\pi r}L \qquad\text{(ATG.09.C02)}$$

which is $n_1n_2/4\pi^2\epsilon_4r^2$ for $r\ll L$ and $n_1n_2/4\pi\epsilon r$ for $r\gg L$: from distances small against $L$ to distances large against $L$ the exponent changes from that of four directions to that of three. Only the mode that is constant along the closed scale contributes a term in $1/r$; the part of every other mode falls exponentially with the distance (ATG.09.C01).

### 9.3 Thirds of a unit

Let integers $x_1,\dots,x_M$ stand at the $M$ steps of a closed scale direction, and let the reading of the step $i$ relative to the mean be $x_i-\frac1M\sum_jx_j$. One unit at one step then reads

$$\frac{M-1}M\ \ \text{there},\qquad-\frac1M\ \ \text{at every other step};\qquad M=3:\quad\frac23,\ -\frac13,\ -\frac13 . \qquad\text{(ATG.09.T03)}$$

The two values $\frac23$ and $-\frac13$ are one integer unit compared with its mean over three steps. Further, $a$ readings $\frac23$ with $b$ readings $-\frac13$ have an integer sum exactly when $3$ divides $a+b$: the rule by which bodies of constituents with these charges have integer charge. The charge read at a step is the response of a test label there, in units of the response of the constant mode at the same distance, which is the whole response at large distance. The relative readings add to zero and have no part in the constant mode, so that under CS their contribution falls exponentially with the distance, and with growing distance the charge read at every step tends to the total, one (ATG.09.C03). If the charges in thirds of the constituents of hadrons are of this kind, a third is read only at distances at which the steps of the scale are distinguished, and not far away; that they are of this kind is a hypothesis.

Appendix A.9 gives the premises in full, the proofs, the law of distance for other weights (ATG.09.T04), and the orders of carriers on two and three sublattices (ATG.09.C05).


## 10. Optical conversion in materials

*Topical paper, chapter 10.*

### 10.1 Labels kept modulo the lattice of a material

$$x-y\in\mathsf M\iff x\ \text{and}\ y\ \text{have the same class in}\ \mathsf L/\mathsf M . \qquad\text{(ATG.10.T01)}$$

$\mathsf L$ is the group of the labels for the turns considered, and $\mathsf M\subset\mathsf L$ the lattice of the material, the group generated by the labels of its parts; a conversion of parts with the total label $x$ into parts with the total label $y$ is called permitted when $x-y\in\mathsf M$ (ATG.10.D01). The premise is that the light that leaves is a sum of composites of parts of the light that enters and of parts of the material, that the law of interaction between light and material is unchanged by the turns, and that the material is in the same state before and after (premise R). The labels of a composite add (ATG.07.T02), so every conversion that occurs is permitted. The converse does not hold: a permitted conversion may have the strength zero. For one turn and $\mathsf M=mn\mathbb Z$, with $m$ and $n$ without common factor, the condition holds exactly when it holds modulo $m$ and modulo $n$, and so it can be tested for each prime power separately.

### 10.2 Harmonics in a crystal

Let a material at rest have a $k$-fold axis (the order $k$ of the material), so that its lattice in the labels (order, turn) is $\{0\}\times k\mathbb Z$; let the labels of the light that enters along the axis be generated by $(1,\sigma)$, and let a part with the label $(h,\sigma')$ leave, $\sigma,\sigma'=\pm1$ being the senses of circular polarization and neither part having a winding of its pattern. It is permitted exactly when

$$k\mid h\sigma-\sigma',\qquad\text{that is}\qquad h\equiv\sigma\sigma'\pmod k . \qquad\text{(ATG.10.T02)}$$

With either sense leaving, the orders permitted are $h\equiv\pm1\pmod k$. For $k=6$ these are the orders divisible neither by two nor by three: the rule at the prime two together with the rule at the prime three. They are the rules of Tang and Rabin (1971) and of Alon, Averbukh and Moiseyev (1998). For a coherent pump of one sense with the common label $g\ge1$, a mean field without winding is permitted at the order $h$ exactly when $h\equiv\pm1\pmod k$ and $g\mid h$ (ATG.10.C01, on premises R and CP).

### 10.3 Steps of the scale as matched conversions

Let a change of size by the factor $b>1$ carry the labels of displacement (wave numbers) of the order of the converting places into themselves, the rates (angular frequencies) of the parts of light on neighbouring steps being $w_n=w_0b^n$ (premise MS), and let the advance of light in the material, its wave number as a function of the rate $w$, be $\kappa(w)=\sum_j\beta_jw^j$, a finite sum over positive odd $j$ (premise A). For a step with $b^2=tb+1$, $t\ge1$ an integer,

$$w_n+t\,w_{n+1}=w_{n+2},\qquad\text{mismatch from}\ \beta_jw^j:\quad(L_j-t)\,\beta_jw_0^j\,b^{\,jn+j} \qquad\text{(ATG.10.C02)}$$

with the integer $L_j=b^j+(-1/b)^j$. The first relation is $b^2=tb+1$ multiplied by $w_0b^n$: it describes a conversion of $t+1$ parts into one whose rates are matched at every step. For the second,

$$\beta_jw_0^j\,b^{\,jn}\big(b^{2j}-t\,b^j-1\big),\qquad b^{2j}=L_jb^j-(-1)^j ,$$

because $b^j$ and $(-1/b)^j$ are the roots of $X^2-L_jX+(-1)^j$. The linear term gives no mismatch; the cubic term gives $(t^3+2t)\,\beta_3w_0^3\,b^{3n+3}$, with the integer $3$ for the golden step $t=1$ and $12$ for the silver step $t=2$. If the labels of displacement of the order are closed under multiplication by $b$ and contain the constants $\beta_jw_0^j$, the mismatch $\kappa(w_{n+2})-t\,\kappa(w_{n+1})-\kappa(w_n)$ of every step, upward and, since $1/b=b-t$, downward, is a label: one condition for each term of the advance matches all steps, and it is sufficient.

Appendix A.10 gives the premises in full, the proofs, the strength of a conversion along a cascade (ATG.10.C03), the orders of primes (ATG.10.C05), and two proposed tests.


## 11. Invariant means under transformations

*Topical paper, chapter 11.*

### 11.1 The criterion for an invariant mean

$$M(f\circ R)=M(f)\ \ (R\in\mathcal R)\ \text{ has a solution }M\ \iff\ \text{no }b\in B\text{ has }\inf_Xb>0 . \qquad\text{(ATG.11.T02)}$$

$X$ is a non-empty set, $\mathcal R$ a family of self-maps of $X$, with no inverse, angle or period assumed, $M$ a linear functional on the bounded real functions of $X$ with $M(1)=1$ and $M(f)\ge0$ for $f\ge0$, and $B=\mathrm{span}\{f-f\circ R\}$ the space of differences. That the observations are the bounded real functions and the means are positive linear functionals is a choice. An invariant mean vanishes on $B$, so that $b\ge\varepsilon>0$ would give $M(b)\ge\varepsilon$; conversely, since $B=-B$, the condition gives $\sup b\ge0$ for every $b\in B$, the zero functional on $B$ lies below the supremum, which is sublinear, and the Hahn–Banach theorem extends it to $M\le\sup$ on all bounded functions. Applied to $f$ and $-f$ this gives $\inf f\le M(f)\le\sup f$, so that $M$ is positive and $M(1)=1$.

One self-map $R$, with or without an inverse, always has an invariant mean (ATG.11.T03), since

$$g-g\circ R\ge\varepsilon>0\ \Longrightarrow\ g(x)-g(R^nx)\ge n\varepsilon$$

contradicts the boundedness of $g$.

### 11.2 The mean of a square

For finitely many real values $\varphi$ with positive weights of total one (ATG.11.T04, which restates I.17.T04),

$$M(\varphi^2)=M(\varphi)^2\iff\varphi\ \text{is constant on the support} ,$$

because the difference of the two sides is $M\big((\varphi-M(\varphi))^2\big)$. Hence an average of characters is multiplicative exactly when, for each argument, the characters agree on the support. A direct average over the actions therefore does not in general produce the evaluations of chapter 12.

Appendix A.11 gives the proofs, the factorization of an invariant map (ATG.11.T01), and two maps without a common mean (ATG.11.X01).


## 12. Additive values of tensor products

*Topical paper, chapter 12.*

### 12.1 The logarithmic law

$$H=w\log\varphi,\qquad H(T\otimes U)=H(T)+H(U) .\qquad\text{(after ATG.12.T03)}$$

Under condition C1, $T\otimes U$ is the product of independent composition, and an evaluation $\varphi$ is a non-negative real function of the tensors on supports of at least two sites with $\varphi(0)=0$, $\varphi(1)=1$, which is additive on block sums, multiplicative on products and does not increase under restriction by local linear maps; $w\ge0$ is a constant. For tensors with $\varphi>0$ the law holds because $\varphi$ multiplies on products, and up to the constant $w$ it is the only non-decreasing function of $\varphi$ with this property, since the values of $\varphi$ contain the positive integers (ATG.12.T05) and are closed under products; on all positive reals a non-decreasing function on the positive reals with

$$g(xy)=g(x)+g(y)\quad\text{is}\quad g(x)=w\log x,\qquad w=g(e)\ge0 \qquad\text{(ATG.12.T03)}$$

with no continuity assumed. Since $\varphi$ adds on block sums, for $w>0$ $H\big(\bigoplus_jT_j\big)=w\log\sum_je^{H(T_j)/w}$, the soft maximum $\mathrm{soft}_w$ of the values $H(T_j)$.

### 12.2 Shared labels and block sums

A shared label of $d$ values on a set $I$ of sites is $D_I(d)=\sum_{j\le d}\bigotimes_{x\in I}e_j$. On its own support it is a block sum of $d$ units, so that for the evaluation of section 12.1 $\varphi(D_I(d))=d$ and $H(D_I(d))=w\log d$. For any additive value $H$ that does not decrease in $d$ and is unchanged by trivial factors at further sites (from ATG.12.T05),

$$H(D_I(d))=W(I)\log d ,$$

with a weight $W(I)\ge0$ of the support; chapter 13 gives it in the plane.

The law of block sums holds without being assumed (ATG.12.T06): if $P$ adds on independent products, is unchanged by local permutations, relabellings and padding by zeros, does not increase under block projections, and the value of an ordinary sum of $k$ terms exceeds the largest value of a term by at most $C\log k$, then for non-zero $T_i$, with the $w$ of the shared labels, $h(t)=-\sum_it_i\log t_i$ and $\mathrm{soft}_0$ the maximum,

$$P\Big(\bigoplus_{i=1}^mT_i\Big)=\max_{t_i\ge0,\ \sum t_i=1}\Big\{\sum_it_iP(T_i)+w\,h(t)\Big\}=\mathrm{soft}_w\big(P(T_i)\big) ,$$

because the powers of a block sum group by types, and the words of one type form a shared label whose number of values is the multinomial coefficient.

Appendix A.12 gives the proofs, the objects of condition C1, and the rank as the only evaluation at two sites (ATG.12.T02).


## 13. Planar weight and convex perimeter

*Topical paper, chapter 13.*

### 13.1 The weight of a set of sites

$$W(S)=\tfrac14\int_0^{2\pi}b_S(n)\,d\theta=\tfrac12\,\mathrm{per}(\mathrm{conv}\,S) . \qquad\text{(ATG.13.T01)}$$

$S$ is a non-empty finite set of sites in the Euclidean plane, $n=(\cos\theta,\sin\theta)$ a unit vector, and $b_S(n)=\max_{x\in S}n\cdot x-\min_{x\in S}n\cdot x$ the width of $S$ in the direction $n$; a segment is counted twice in the perimeter and a single site as zero. The weight is $c\,M(b_S)$, with the width chosen as the reading and $M$ the rotation-invariant mean over the directions, which is unique on continuous functions. A segment of length $d$ has the mean width $2d/\pi$, so that its weight is its length exactly for $c=\pi/2$. The perimeter follows from the edges of the convex hull, each of which contributes

$$\int_0^{2\pi}d\,|\cos\theta|\,d\theta=4d$$

to the total variation of the projection of the boundary, which is twice the width.

### 13.2 Shared labels and distances in the plane

On complex tensors placed at the finite sets of points of the plane (condition C2) there are compatible spectral functionals $H$ with

$$H(D_I(d))=\Delta(I)\log d ,$$

$\Delta(I)$ the half-perimeter; this is the cited theorem ATG.13.K01 of OpenAI (2026a), not verified here, and the form of ATG.12.T05.

Symmetric distances $d_{ij}\ge0$ with zero diagonal on the sites $0,\dots,m$ have an exact realization in the plane, sites at the distance zero coinciding, exactly when (ATG.13.T02)

$$B_{ij}=\tfrac12\big(d_{i0}^2+d_{j0}^2-d_{ij}^2\big)$$

is positive semidefinite of rank at most two, $B$ being the array of the products $(x_i-x_0)\cdot(x_j-x_0)$.

Appendix A.13 gives the proofs, the source of the cited existence, and the example of three and four sites at mutual distance one (ATG.13.X01).


## 14. Prime losses bounded by the height of a tensor

*Topical paper, chapter 14.*

### 14.1 The bound at all primes

$$P_\lambda(T)\le H(T),\qquad\sum_p\mathbb E_{\lambda,p}\big[H(T)-P_\lambda(T)\big]\le\lambda\,h_\infty(T) .\qquad\text{(ATG.14.K03)}$$

$T$ is a non-zero integral placed tensor over $\overline{\mathbb Q}$ and $\lambda>0$ the scale; $H$ is one geometric tensor functional; $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ is a local functional at the placement $\mathbf x$ of the sites, the functional $P_1$ at the scale one being drawn, together with a place above the prime $p$, from one probability law for each prime; $h_\infty(T)=\frac1{[K:\mathbb Q]}\sum_\sigma\log\|\sigma T\|_F$ is the height at infinity, $K$ a number field that contains the coefficients and $\sigma$ its embeddings. The comparison is a cited theorem, OpenAI (2026c), Theorem 1.3, not verified here. For a fixed tensor and a fixed sample the loss $L(\lambda)=H-P_\lambda$ is concave and non-decreasing, and $L(\lambda)/\lambda$ is non-increasing.

### 14.2 The finite losses of one number field

Under C3 with a totally imaginary number field $K$, let $F_v(T)$ be the largest absolute value of a coefficient at a finite place and the Euclidean norm at an infinite place, and $n_v$ the weights of the places. Suppose, for a geometric value $H(T)$ and expected local values $\mathbb EP_v(T)$, the two inequalities that the cited comparison gives for one number field,

$$P_v(T)\le H(T)+\log F_v(T)\ \text{ at every place},\qquad\sum_vn_v\big(\mathbb EP_v(T)-H(T)\big)\ge0 .$$

Then for a non-zero tensor of algebraic integers (ATG.14.C02)

$$0\le\sum_{v\nmid\infty}n_v\big(H-\mathbb EP_v\big)\le\sum_{v\mid\infty}n_v\big(\mathbb EP_v-H\big)\le h_\infty(T).$$

At the finite places $F_v(T)\le1$, so that $P_v\le H$; the finite terms of the second inequality are then separated from the infinite ones. Without the second inequality the separate upper bounds give no bound on the sum of the finite losses.

Appendix A.14 holds the route of the sources to the comparison, the criterion for common probability laws with its proof (ATG.14.T02), and block sums under a change of scale (ATG.14.T03).


## 15. Stability under errors of norm and divisibility

*Topical paper, chapter 15.*

### 15.1 A norm error and a divisibility error

$$(1-\alpha-\beta)\big(\mathcal P(Y)-\mathcal P(Z)\big)\le(\alpha+\beta)\,\mathrm{diam}(S)\log_2D_Y+\Delta(S)\log_23 .\qquad\text{(ATG.15.C01)}$$

$Y$ is a product of shared labels on a finite set $S$ of the plane (C2), with $D_Y$ entries, and $Y=Z+G+L$, the entries of $Z$ in $2^{-b}\mathbb Z$ and those of $G$ in $2^q\mathbb Z$, $b\ge0$ and $q\ge1$ integers, and $L$ the error of norm; $\alpha=\log_2(1+3\|L\|_F/\|Y\|_F)$ and $\beta=b/(b+q)$, with $\alpha+\beta<1$; $\Delta(S)$ is the half-perimeter, and $\mathcal P$ the supremum of the values, in logarithms to the base two, of the compatible planar spectral systems of ATG.13.K01. The estimate is conditional on the cited inequality of OpenAI (2026a) (ATG.15.K01): with $\theta=1-\alpha-\beta$, $d=\mathcal P(Y)-\mathcal P(Z)$ and $K_A=\max(0,\mathcal P(A)-\mathcal P(Y))$,

$$\theta d\le\alpha K_L+\beta K_G+\Delta(S)\,h_2(\theta,\alpha,\beta).$$

The cited work bounds the two correction terms, $K_L,K_G\le\mathrm{diam}(S)\log_2D_Y$, since moving all legs to one point of $S$ costs at most that much; and the entropy $h_2$ of three classes, to the base two with $0\log_20=0$, is at most $\log_23$.

### 15.2 The lower bound for tensor powers

Let $Y$ be fixed and $Z_n$ approximate $Y^{\otimes n}$ with $\alpha_n\to0$ and $\beta_n\to0$. If the estimate holds for every $n$, then for every $\varepsilon>0$ (ATG.15.C02)

$$\frac{\mathcal P(Z_n)}n\ge\mathcal P(Y)-\varepsilon\qquad\text{for all large }n,$$

because $\log_2D_{Y^{\otimes n}}=n\log_2D_Y$ and $\mathcal P(Y^{\otimes n})=n\mathcal P(Y)$.

Appendix A.15 holds the proofs, the steps of the proof of the cited inequality in that work, and the monotonicity used in its reduction (ATG.15.T01).


## 16. Planar and arithmetic bounds for each copy of a tensor

*Topical paper, chapter 16.*

### 16.1 Powers of a tensor from the two principles

$$G_n=T^{\otimes n},\qquad\rho_n(G_n)\in\bigotimes_{x\in S}V_x^{\otimes n} .\qquad\text{(ATG.16.C01)}$$

For every tensor $T$ admitted by C1 there is a joint realization of the two principles, the second with the source $K=T^2$, whose term $G_n$ of index $n$ is the $n$-th tensor power of $T$; the regrouping $\rho_n$ makes it a tensor on the sites $x\in S$, with the space $V_x^{\otimes n}$ at the site $x$ (ATG.01.T02, ATG.01.T04). The regrouping permutes the basis, so that divisibility, largest absolute value and Euclidean norm of the coefficients are unchanged.

### 16.2 The planar value and the prime losses of each copy

Under C2, on the cited theorems ATG.13.K01 and ATG.15.K01 and with the bounds of the correction terms assumed in ATG.15.C01 for every power, let $T=Y$ be a product of shared labels with supports $I_\nu$ and alphabets $d_\nu$, with approximants $Z_n$ as in ATG.15.C02. Then

$$\mathcal P(\rho_n(G_n))=n\sum_\nu\Delta(I_\nu)\log_2d_\nu,\qquad\liminf_{n\to\infty}\frac{\mathcal P(Z_n)}n\ge\sum_\nu\Delta(I_\nu)\log_2d_\nu .$$

Under C3, on the cited comparison ATG.14.K03, for $T$ non-zero and integral and $U_n=\rho_n(G_n)$,

$$0\le\frac1n\sum_p\mathbb E_{\lambda,p}\big[H(U_n)-P_\lambda(U_n)\big]\le\lambda\,h_\infty(T),$$

with one law for each prime on the functionals at scale one, the same for all $T$ and $n\ge1$ and carried to every $\lambda>0$ by $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$. The three values add on the powers, $H(U_n)=nH(T)$, $P_\lambda(U_n)=nP_\lambda(T)$, $h_\infty(U_n)=nh_\infty(T)$, and the comparison for $U_n$ is divided by $n$.

### 16.3 One realization for each tensor

Taking $n=1$ returns the comparison for an arbitrary admissible $T$, because a realization is constructed for each $T$; one realization covers only the terms it generates. The two estimates enter as cited theorems of the theory of spectra and of heights and are not consequences of the two principles; the realization does not use them.

Appendix A.16 holds the proof and a table of what is proved, cited or conditional in the paper (ATG.16.P01).


## 17. Physical readings kept by a tensor encoding

*Topical paper, chapter 17.*

### 17.1 The encoding of a system

$$O=D\circ E,\quad E\circ\Phi=U\circ E\ \Longrightarrow\ O(\Phi^nx)=D(U^nE(x))\ \text{ for all }n .\qquad\text{(ATG.17.T01)}$$

$\Phi$ is the operation on the states and $O$ the reading; $E$ is an encoding into placed tensors, $U$ the representation of the operation and $D$ the decoding of the reading. These are fixed for each system and are not given by the theory, and the two conditions hold on the domain tested, a set of states that $\Phi$ maps into itself. It is the criterion for maps of Paper IV (IV.02.T01) with the encoding as the map: $E\Phi^n=U^nE$ by induction, and $D$ is applied. The converse holds for a family of decodings $D$ that separates all states of the description into which $E$ maps, those outside the image of $E$ included (IV.02.T08). If $E$ is not injective, only the part that is read is recovered, and one encoding has to serve on the whole domain tested.

### 17.2 The local gap, unchanged by scalars

With the loss $L_{v,T}(\lambda)=H(T)-P_{v,\lambda}(T)$ and the local gap $\Gamma_v(T)=H(T)+\lambda\log F_v(T)-P_{v,\lambda}(T)$, the rule of scalars of ATG.14.K03, at fixed placement and basis,

$$H(cT)=H(T),\qquad F_v(cT)=|c|_vF_v(T),\qquad P_{v,\lambda}(cT)=P_{v,\lambda}(T)+\lambda\log|c|_v ,$$

gives, for a non-zero integer $m$ and a non-zero scalar $c$ of the field (ATG.17.T02),

$$L_{v,mT}(\lambda)-L_{v,T}(\lambda)=-\lambda\log|m|_v,\qquad\Gamma_v(cT)=\Gamma_v(T).$$

If $T$ represents a ray, $T$ and $mT$ represent the same state: the loss is not a reading of the ray, and the gap is unchanged by scalars. For the local functionals of one number field, $\Gamma_v\ge0$ by the cited local inequality at the same scale, $P_{v,\lambda}(T)\le H(T)+\lambda\log F_v(T)$.

Appendix A.17 holds the possible physical interpretations of the mathematical objects (ATG.17.D01) and two examples of the gap at the prime five (ATG.17.X02, ATG.17.X03).


## Flux periods and optical selection rules

When the phases of all kinds of charged matter return together (premise Z), charge is an integer multiple of one unit (ATG.04.C05), and the flux period of carriers of the label $n\neq0$ gives the sum of the losses of $n$ at the primes (ATG.04.C06):

$$e^{2\pi iq/u}=1\iff\frac qu\in\mathbb Z,\qquad\log\frac{P_1}{P_n}=\sum_pv_p(n)\log p .$$

The free field is one rotation, $i\,\partial_t\mathbf F=c_{\rm EM}\,\nabla\times\mathbf F$ (ATG.04.T01), and its equations follow, up to their constants, from conditions on transversality, reflection, a conserved form and the degree of the rate (ATG.04.C01). The flux enclosed by a loop without current, in a coherent state with the common label $g\ge1$, is an integer multiple of $P_1/g$ (ATG.05.C02); for electrons, the sign under exchange and the independence of distant quantities make $g$ even (ATG.05.C01), and the transition temperature of a layer in which coherence is lost by free vortices satisfies $k_BT_c\le E_F/2g^2$ with the label $g$ that is formed from its correlations (ATG.06.C01).

The labels of free light generate the lattice of triples with $n+a+b$ even (ATG.08.T02). The interaction of charges can be written as a weighted sum of squares of integers, which for the charges in balls of all centres and radii, with a stated weight, gives the inverse distance (ATG.09.T01, ATG.09.C02); one unit at one of three steps of a closed scale direction, compared with the mean over the steps, reads $\tfrac23$ there and $-\tfrac13$ at the other two (ATG.09.T03). In a crystal with a $k$-fold axis the harmonics of circularly polarized light along the axis that are permitted without winding are $h\equiv\pm1\pmod k$ (ATG.10.T02).

The mathematical tool is general. The first principle fixes a sequence beginning with one as the powers of an element (ATG.01.T02), under independent composition the tensor powers of one tensor, for which the cited planar and arithmetic bounds hold for each copy (ATG.16.C01); and a reading that descends repeats its later sequence after one return (ATG.03.T01).

Three questions are open: why the scale takes part in the ways assumed in chapters 7 to 10; which materials have the labels of displacement that match every step of a cascade of conversions (ATG.10.C02); and whether the common return of the phases of all charged matter and the sign under exchange follow from the two principles with a condition on matter. Appendix B gives the full account of what is conditional and what is open. The paper treats selected questions of some electromagnetic systems and gives no systematic theory; further topics follow in later papers of the series.


## Statements, verification and the role of AI

### The numbered statements and how to read them

Each of chapters 1 to 17 opens with its equation and shows its main results in at most three sections; the statements in full, the proofs and the formal declarations are in Appendix A, section by section. The identifier of a numbered statement gives the paper (here ATG), the chapter, a letter for its class (F an original form of the theory, one of the two principles A0 and A1, D a definition, T a theorem, P a proposition, C a conditional theorem, X an example or counterexample, K a known result) and a number; the numbers within a chapter need not be consecutive or in the order of the text. The identifiers follow the order of the chapters. After the class, a heading says "formal" when the declarations cited state the whole claim with its hypotheses, and "formal in part" when the table of statements says which part is by hand or cited. "Follows" is used throughout in the sense of validity in every model of the premises; finite and continuous models are therefore both admitted as counterexamples. A reader who wants the mathematics alone can read chapters 1 and 2 and 11 to 16; a reader who wants the physical meaning can read chapter 0, the statement ATG.16.C01 and chapters 3 to 10 and 17.

### The place of the paper and the kinds of statement

*The place of the paper.* Papers I to IV of the series Abstract Physics set out the theory: its foundations, the classical part, the quantum part and their relations. This paper is the first of a second series, Abstract Physics Topics, whose papers each develop one subject from the theory. Its subject is the arithmetic structures of electromagnetic systems: integers, their primes and lattices of integer labels as they occur in the readings of the electromagnetic field, of charge, of superconducting states, of light, and of light in materials. Chapters 3 and 17, on cycles and on the transfer to physical systems, are general. Its mathematical tool is arithmetic tensor geometry, which it joins with the theory; it derives what the two give together, namely tensor structures and their comparison, criteria for the return of a system, the source-free electromagnetic field, charge as an integer with losses at the primes, the common label of superconducting states, the labels of bodies of light, a form of the interaction of charges as a sum of squares of integers, and what a material keeps of the labels of light. The systems considered are cases in which this arithmetic yields definite statements; each chapter addresses selected problems for one class of systems, and other systems are left to further papers of the series. The paper is thus one contribution to a series of topical studies: it applies the methods of the theory to selected problems, by derivation and discussion, and does not aim at a systematic or complete account of the fields concerned. The general framework is that of Papers I to IV. This paper changes no premise of the theory, and Papers I to IV do not rest on it; the physical premises of chapters 4 to 10 are named there and hold for those chapters only.

**Three kinds of statement.** Every numbered statement is *proved here* (classes T, P, X, D), *cited* (class K) or *conditional* (class C: proved here from a cited theorem, from a named condition, or within a physical model whose choices are named). A statement of class T that uses a cited property says so in its heading; one that concerns only objects, states or models with named properties (ATG.05.T01, ATG.05.T05, ATG.06.T01 to ATG.06.T04) names them. The table ATG.16.P01 lists the kind of every part. A statement proved here may be known; where its content appears in a cited work, the statement says so, and the class T makes no claim of priority. The source of a statement, the source of its proof and the meaning given to it are kept apart: a theorem of a cited work may have a proof of its own here, and an interpretation given here may rest wholly on cited theorems. In the formal proofs a cited theorem is never an axiom; it is a hypothesis of the theorems that use it.

### Known results and existing work

Arithmetic tensor geometry is the subject of three recent works, OpenAI (2026a), OpenAI (2026b), OpenAI (2026c): the first gives spectral functionals for tensors placed in the plane and a two-error estimate, the second an adelic comparison over a number field, the third the comparison at all primes and scales at once. Paper I cites the third in its chapter "Discrete and continuous representations" and derives one bound from its hypotheses. Paper II treats the production of entropy with exchange of heat (II.10.C06) and derives the electromagnetic equations and the charged wave used in chapters 4 and 5 (II.06.C01, II.06.T03, II.07.C01); Paper III, in its chapter 4, chooses the tensor composition for distinguishable systems in finite dimension; Paper IV states when the agreement of readings follows from a relation between two evolutions and when the converse holds (IV.02.T01, IV.02.T08), and uses the scale laws of arithmetic tensor geometry to compare readings on dense samples of scales (IV.08.K01, IV.08.T01). The three works are preprints produced, as their repository states, by an AI system, at different stages of verification; in the catalogue of formal statements of that repository, as read on 27 December 2026, no theorem of these three manuscripts is listed with a Lean formalization. Their theorems are therefore used here as cited results (class K), kept apart from what is proved here, and every statement that rests on one of them is conditional on it (class C) or, where it is of class T, names the cited property in its heading (ATG.14.T01, ATG.17.T02).

*Two directions.* The correspondence is examined here in both directions. Given an admissible tensor, a system of actions that generates all its powers is constructed; this is done for each tensor separately. Given a physical system, an encoding has to be found that keeps composition, local operations and readings; this needs one encoding valid on the whole domain concerned. Chapter 17 gives the test for the second direction, and chapter 3 shows, on one model, that the state vector, its local energy and its local entropy return with different periods.

The present paper states which results of these works can be derived from the two principles of Abstract Physics under explicit conditions, which must be cited from these works, and what they imply for the notion of a cycle. The classical results used — invariant means, the method of types, Cauchy's formula for the mean width, Schoenberg's criterion for Euclidean distances, Dedekind theory and the product formula, the Smith normal form — are named in the sections of Appendix A under *Known results*. For electromagnetism, the quantized conductance, superconductivity, light, the interaction of charges and the conversion of light in materials the earlier results are named under *Known results* in sections A.4 to A.10, with what is added here.

### Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in two manuscripts and gave them to an AI system (Claude, Anthropic).

From these manuscripts the AI system checked and completed the derivations under the author's direction, wrote the formal proofs and the programs, and wrote the formal text. The cited works were read in their sources by the AI system, except those named below.

The questions of chapters 4 and 5 are also the author's: whether the mechanism of electromagnetism corresponds to a rotation, whether charge corresponds to integers with two extreme cases in arithmetic tensor geometry, and the treatment of superconductivity with both. The derivations of these two chapters were made by the AI system.

The subjects of chapters 6 to 9 were set by the author as problems to be attempted: the formation of superconducting states, light as a system, charge and its thirds, and carriers on lattices. The derivations were made by the AI system, in part in exchanges with a further model of its provider and with ChatGPT, whose contributions were verified before use. The relation of weight and law in ATG.09.T04 and the thresholds of ATG.09.C06 arose in these exchanges; the comparison of the states with one spinor on each sublattice in the proof of ATG.09.C06 was supplied in a review, by a model of the provider and in another form by ChatGPT, the reduction of all states of one carrier to these follows a remark of the same review, and the argument for the infimum in ATG.10.C04 was supplied in a review by ChatGPT. Landau (1937) is cited in chapter 9 for a rule in general use and was not read.

For chapter 10 the author set the directions: that light in materials be treated before light in vacuum, that the structure along the scale need not be continuous, and that the primes be tried as steps of the scale. The questions treated there were proposed, on his request, by the AI system and by two further models, and were selected and derived by the AI system. Of the works cited in chapter 10 the following were read in full: Baake and Grimm (2010), Lenz and Strungaru (2014), Lifshitz, Arie and Bahabad (2005), Rubo (2007), Pisanty et al. (2019), Jedrzejewski and Johnson (2013) and Marrucci, Manzo and Paparo (2006). In the parts used were read: Strungaru (2013) and Pleasants, Baake and Roth (1996). Of the following the abstracts were read at the publishers, the texts not being accessible: Tang and Rabin (1971), Alon, Averbukh and Moiseyev (1998) and Saito et al. (2017). Further: Zhu, Zhu and Ming (1997) and Fejer et al. (1992) are cited as Lifshitz, Arie and Bahabad cite them, and Patterson (1944) through Jedrzejewski and Johnson.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program of the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.


## Symbols of this paper

This table lists the principal symbols. Several letters have more than one meaning; the chapters in which each meaning occurs are given, and each section of Appendix A states under *Notation* which it uses. Symbols that occur in one statement only are defined there. A *place* is a position in space, and in chapters 2, 10, 14 and 17 also a place of a number field; the *rate* of a part of light is its angular frequency.

| Symbol | Meaning | Chapters |
|---|---|---|
| $A$, $B$; $G$ | two actions; their common object | 0, 1, 3 |
| $A$, $B_X$ | the shift and the left multiplication by $X$ on sequences | 1 |
| $\mathcal L$, $\mathcal R$, $K$ | the two maps and the source of the second principle | 0, 1, 16 |
| $K$ | a number field; $d=[K:\mathbb Q]$ its degree | 2, 14 |
| $\mathcal B$, $M$, $D$, $\nabla$ | an associative algebra, a module, a derivation, a map with the product rule | 0, 1 |
| $X$ | an element of an algebra; a set with self-maps; the fixed element of the two-channel model | 1; 11; 3 |
| $\rho_n$ | the regrouping of an $n$-th power by site; a reading of a term | 1, 16 |
| $\mathcal R$; $R$ | a family of self-maps; one of them | 11; 11, 13 |
| $q$, $\bar F$ | the quotient map; the map on the quotient | 11 |
| $B$ | the span of the differences $f-f\circ R$ | 11 |
| $M$ | an invariant mean | 11, 13 |
| $\Omega$, $\ell_\omega$; $b_S$, $W_c$ | directions and their readings; the directional width and the candidate weight | 13 |
| $B_{ij}$; $d_{ij}$ | the array formed from pairwise distances; the distances | 13 |
| $S$; $V_x$ | a finite set of sites; the space at a site | 1, 12 to 15; 1, 12 |
| $V$ | the tensor space; a quantity that does not decrease; the level of a branch | 1, 12; 3; 0, 3 |
| $T$, $U$; $\oplus$, $\otimes$ | tensors; block sum and product of independent composition | 1 to 3, 12 to 17 |
| $\varphi$; $H$ | an evaluation; its additive scale, the geometric value | 12; 2, 3, 12 to 14, 16, 17 |
| $w$; $W(S)$, $\Delta(S)$ | the width of an aggregation; the weight of a set of sites, in the plane half the perimeter of its convex hull | 3, 12, 14; 1, 3, 12 to 16 |
| $\mathrm{soft}_w$; $h$, $h_2$ | the soft maximum; the entropy in natural and in binary logarithms | 12, 14; 12, 15 |
| $D_I(d)$ | a shared label of $d$ values on the support $I$ | 12, 13 |
| $d_j$; $d$ | invariant factors; the difference of two values | 2; 15 |
| $v$, $p$; $r_v$, $e_v$, $f_v$, $n_v$ | a place, a prime; depth, ramification, residue degree, weight | 2, 14, 17 |
| $c_v$ | the coefficient of the loss at a place; the cost $H+\log F_v$ of a term | 2; 14 |
| $\lvert\cdot\rvert_v$; $F_v$ | the absolute value at a place; the size of the coefficients of a tensor there | 2, 14, 17 |
| $\lambda$ | the arithmetic scale | 0, 2, 3, 14, 16, 17 |
| $P_{v,\lambda}$, $P_\lambda$; $p_v$, $r_v(T)$ | a local value, $P_1$ in chapters 14 and 16 being that at the scale one; the local envelope and the infimum over decompositions | 2, 3, 14, 16, 17; 14 |
| $\Sigma$; $C_v$, $\mu_v$ | a finite set of places; the evaluations at a place, a law on them | 14 |
| $\mathbb E$ | an expectation | 3, 14, 16 |
| $\Sigma$ | the entropy produced | 3 |
| $h_\infty$; $\sigma T$ | the height at the infinite places; the image of a tensor under an embedding | 3, 14, 16; 14 |
| $Y$, $Z$, $G$, $L$ | a product of shared labels, its approximant, the divisible error, the norm error | 15 |
| $\alpha$, $\beta$, $\theta$; $p_L$, $p_G$, $p_Z$ | the two error fractions and the main fraction; fractions of occurrences | 15 |
| $D_Y$, $K_L$, $K_G$, $\mathrm{diam}(S)$ | the number of entries, the two correction terms, the diameter | 15 |
| $\mathcal P$ | the supremum of the planar spectral values | 15, 16 |
| $\Phi$, $O$; $E$, $U$, $D$ | an operation and a reading; encoding, represented operation, decoding | 3, 17; 17 |
| $L(\lambda)$; $\Gamma_v$ | the loss; the local gap | 0, 3, 14, 17; 17 |
| $Q$ | a rotation or reflection; a rational orthogonal matrix; heat | 13; 17; 3 |
| $u$, $v$; $D$ | the sum and the difference of two distances; the distance of the end points | 3 |
| $E_i$, $J_{ij}$, $P_i$ | stores of energy, directed flows, external powers | 3 |
| $\omega$, $k$, $\Omega$; $a$, $C$, $c$, $m$ | frequency, wave number, frequency at zero wave number; action constant, reference, constant of a branch, inertia | 0, 3 |
| $s$; $q$ | the scale state of the theory; a factor of dilation | 3, 17; 3 |
| $p$, $q$ | probabilities of a step forwards and backwards on a ring | 3 |
| $M_n$, $Q_n$ | a family of integer matrices and the rational rotations formed from them | 17 |
| $z$, $j$; $r$, $\phi$, $\delta$ | the readings of imbalance and of current; a third reading, a phase and an offset | 3 |
| $\mathcal H$, $E_*$, $\hbar$; $J_{A\to B}$ | the energy of the two-channel model, its excitation energy, the action constant; the current | 3 |
| $\theta$, $p$; $S_A$ | $\omega t$ and the occupation $\cos^2\theta$; the local entropy | 3 |
| $\alpha$ | the coefficient of a detector of scale; the amplitude of a driven scale | 3 |
| $U(\theta)$ | the two-component representation of a turn | 3 |
| $\mathbf E$, $\mathbf B$, $\mathbf F$; $\epsilon_s$, $\kappa$, $c_{\rm EM}$ | the electric and magnetic fields, their complex combination; the constants of the field | 4, 5 |
| $\mathbf e$, $\mathbf b$, $J_{\mathbf k}$ | the transverse vectors at a wave vector, the quarter turn about it | 4 |
| $\mathbf A_s$; $\mathbf C$ | the vector potential; the density of the electric current | 4 to 6; 4, 5 |
| $\alpha_e$, $\alpha_b$ | the weights of the conserved form | 4 |
| $v_p(n)$ | the exponent of the prime $p$ in $n$ | 2 to 6 |
| $\varrho$, $\psi$; $L$ | the distance from an axis, the flux function; an angular momentum, and in ATG.05.C03 the size of a film | 4; 4, 5 |
| $n_s$; $w$ | the density of the carriers; the number of turns of the phase on a loop | 5 |
| $\Phi$; $\theta$, $\nu$ | the flux through a loop; the angle $q\Phi/\hbar$ and the fraction $\theta/2\pi$ | 4, 5; 4 |
| $q$, $u$, $n$; $e$, $h$ | charge, unit of charge, label; the charge of the proton, $2\pi\hbar$ | 4, 5 |
| $K$, $t$, $N$, $m$; $\sigma$ | the matrix of coupled cycles, its coupling to the flux, the counts, the first return; the conductance | 4 |
| $\omega$, $S(\omega)$, $g$; $\Omega(g)$ | a state, its coherent labels, the common label; the number of prime factors | 5 |
| $P_1$, $P_n$, $P_g$; $f_g$ | the flux periods of the unit, of the label $n$ and of the common label; the frequency under a voltage | 4 to 6 |
| $F(\delta)$, $m$; $r$ | the response of a junction and the index of a line; the common label of a reference | 5 |
| $U$, $V$; $L_{p,\lambda}$, $d_{p,\lambda}$ | the hidden part at the beginning and at the end; an expected loss and a difference of losses | 3 |
| $r_i$; $D$ | the ratio of a charge to one charge; the least common multiple of the denominators | 4 |
| $E_F$, $T_F$; $n$, $m$ | the highest occupied energy of the free carriers and its temperature; density and inertia of the carriers | 6 |
| $T$; $F(\mathbf A_s)$ | the temperature, in ATG.06.T04 in units of energy; the least free energy in a uniform $\mathbf A_s$ | 6 |
| $V$, $\xi_k$, $c_k$, $\chi$, $\chi_x$; $x$, $f$ | attraction, levels, weights and response of the collective model, the response with $\sqrt{\xi_k^2+x}$ for $\xi_k$; the square of the amplitude of the order parameter, the free energy | 6 |
| $k$, $l$, $U$, $w$, $C$ | stiffness and coupling of a deformation, repulsion, binding of a pair, capacity of a place | 6 |
| $t$, $z$, $N_s$; $\kappa$, $p$ | amplitude of a step, number of neighbours, number of places; energy of motion and share of single carriers for each place | 6 |
| $T_{ts}$, $T_{xs}$, $T_x$; $\theta$; $\omega$ | the turns of time with scale, place with scale, and place; a turn in full circles; a third of a turn | 7 to 10 |
| $J$ | a rotation, $J^2=-1$; the generator of a turn | 4; 7, 8 |
| $T$, $X_i$, $U$, $V$; $z$ | the coordinates of the quadric of the scale model; $e^{-as}$ | 7 |
| $\Lambda(S)$; $g=\gcd(p,q)$ | the lattice of the labels $S$ of a body; divisor of two labels | 7, 8 |
| $A_j$, $F_{ij}$, $G_{ij}$, $J_j$, $\Delta_i$ | integers on links, on faces, an antisymmetric order, its source, a difference | 8 |
| $(n,a,b)$; $R$, $N$, $\mathcal E$, $\mathcal K$ | the labels of a body of light; size, amount, energy, $r^2$ reading | 8 |
| $\mathbf L$, $\mathbf S$ | the actions on the places and on the three components of a field on the closed space | 8 |
| $q$, $\kappa$, $\hat\sigma$ | advance along place and along the scale, direction of the scale | 8 |
| $L$; $\epsilon_4$, $\epsilon=L\epsilon_4$; $\ell_m$, $\omega_m$ | length of a closed scale direction; weight of the links in all directions, response far away; decay length and least rate of a mode | 8, 9 |
| $a$, $b$, $c$, $m$; $Q_x$ | net numbers of the charges $\frac23$, $-\frac13$, $-1$ and number of neutral parts of the odd kind; total of a configuration | 9 |
| $w_B$, $N_B$; $\mathsf K$; $w(\sigma)$; $\varrho$ | weight of a block and the charge in it; matrix of a network; distribution over the scales; radius of a ball | 9 |
| $W$, $\theta_X$, $\mathbf S_X$, $d_S$ | collective number, phase and spin of a sublattice, structural label | 9 |
| $w(\varrho)$, $V(r)$, $\mu$, $\ell$; $t$, $g$, $n$, $\lambda=gn$, $D$, $\psi_X$ | weight of the balls, law of distance, a decay, factor of a change of size; in ATG.09.C06: size of the element of the motion, coupling, density, their product, field, spinor on a sublattice | 9 |
| $J$, $J_c$, $T_c$; $\ell$ | the stiffness, its value just below the transition, the transition temperature; the penetration depth | 5, 6; 5 |
| $\mathsf L$, $\mathsf M$, $\mathsf G$; $h$, $s$, $j$; $k$, $c$; $\sigma$, $\sigma'$ | group of the labels, lattice of a material, lattice of the coherent labels of a pump; order, sense, total label; order of a material, class of a defect; the senses of the light that enters and that leaves | 10 |
| $w_n$; $L_j$ | rate on the step $n$; the integer $b^j+(-1/b)^j$ | 10 |
| $b$, $b'$, $t$; $\kappa(w)$, $\beta_j$; $c_0M$; $F$, $\delta$, $N$; $\lvert q\rvert_p$; $\Psi$ | step of the scale, its conjugate and trace; advance of light in a material and its coefficients; labels of displacement of an order; strength, distance of two lines, size of a norm; size at the prime $p$; order of the links of a layer | 10 |


## References

### Literature

- Aharonov and Bohm (1959) — Y. Aharonov and D. Bohm, Significance of electromagnetic potentials in the quantum theory, *Physical Review* 115 (1959) 485–491.
- Alon, Averbukh and Moiseyev (1998) — O. E. Alon, V. Averbukh and N. Moiseyev, Selection rules for the high harmonic generation spectra, *Physical Review Letters* 80 (1998) 3743–3746.
- Baake and Grimm (2010) — M. Baake and U. Grimm, Diffraction of limit periodic point sets, arXiv:1007.0707 (2010).
- Bardeen et al. (1957) — J. Bardeen, L. N. Cooper and J. R. Schrieffer, Theory of superconductivity, *Physical Review* 108 (1957) 1175–1204.
- Bateman (1910) — H. Bateman, The transformation of the electrodynamical equations, *Proceedings of the London Mathematical Society* (2) 8 (1910) 223–264.
- Berg et al. (2009) — E. Berg, E. Fradkin and S. A. Kivelson, Charge-4e superconductivity from pair-density-wave order in certain high-temperature superconductors, *Nature Physics* 5 (2009) 830–833.
- Białynicki-Birula and Białynicka-Birula (2013) — I. Białynicki-Birula and Z. Białynicka-Birula, The role of the Riemann–Silberstein vector in classical and quantum theories of electromagnetism, *Journal of Physics A: Mathematical and Theoretical* 46 (2013) 053001.
- Blackett and Occhialini (1933) — P. M. S. Blackett and G. P. S. Occhialini, Some photographs of the tracks of penetrating radiation, *Proceedings of the Royal Society of London A* 139 (1933) 699–726.
- Bressi et al. (2011) — G. Bressi, G. Carugno, F. Della Valle, G. Galeazzi, G. Ruoso and G. Sartori, Testing the neutrality of matter by acoustic means in a spherical resonator, *Physical Review A* 83 (2011) 052101.
- Byers and Yang (1961) — N. Byers and C. N. Yang, Theoretical considerations concerning quantized magnetic flux in superconducting cylinders, *Physical Review Letters* 7 (1961) 46–49.
- Callen (1985) — H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Wiley, New York, 1985.
- Cano et al. (2014) — J. Cano, M. Cheng, M. Mulligan, C. Nayak, E. Plamadeala and J. Yard, Bulk-edge correspondence in (2+1)-dimensional Abelian topological phases, *Physical Review B* 89 (2014) 115116.
- Capoferri and Vassiliev (2023) — M. Capoferri and D. Vassiliev, Beyond the Hodge theorem: curl and asymmetric pseudodifferential projections, arXiv:2309.02015 (2023).
- Chen et al. (2026) — P. Chen, K. Zhang, J. Wu, L. Sun, C. Li, Y. Wu, D. Yuan, Z. Wang and Q. Chen, Effective theory of charge-6e condensation in kagome superconductors, arXiv:2612.33329 (2026).
- Csiszár and Körner (2011) — I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge University Press, Cambridge, 2011.
- Cunningham (1910) — E. Cunningham, The principle of relativity in electrodynamics and an extension thereof, *Proceedings of the London Mathematical Society* (2) 8 (1910) 77–98.
- Day (1957) — M. M. Day, Amenable semigroups, *Illinois Journal of Mathematics* 1 (1957) 509–544.
- Deaver and Fairbank (1961) — B. S. Deaver, Jr. and W. M. Fairbank, Experimental evidence for quantized flux in superconducting cylinders, *Physical Review Letters* 7 (1961) 43–46.
- Fefferman and de la Llave (1986) — C. Fefferman and R. de la Llave, Relativistic stability of matter, I, *Revista Matemática Iberoamericana* 2 (1986) 119–213.
- Fejer et al. (1992) — M. M. Fejer, G. A. Magel, D. H. Jundt and R. L. Byer, Quasi-phase-matched second harmonic generation: tuning and tolerances, *IEEE Journal of Quantum Electronics* 28 (1992) 2631–2654.
- Fekete (1923) — M. Fekete, Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit ganzzahligen Koeffizienten, *Mathematische Zeitschrift* 17 (1923) 228–249.
- Ge et al. (2024) — J. Ge, P. Wang, Y. Xing, Q. Yin, A. Wang, J. Shen, H. Lei, Z. Wang and J. Wang, Charge-4e and charge-6e flux quantization and higher charge superconductivity in kagome superconductor ring devices, *Physical Review X* 14 (2024) 021025.
- Graham and Lahoz (1980) — G. M. Graham and D. G. Lahoz, Observation of static electromagnetic angular momentum in vacua, *Nature* 285 (1980) 154–155.
- Hainzl and Seiringer (2002) — C. Hainzl and R. Seiringer, General decomposition of radial functions on $\mathbb R^n$ and applications to $N$-body quantum systems, *Letters in Mathematical Physics* 61 (2002) 75–84.
- Hainzl et al. (2008) — C. Hainzl, E. Hamza, R. Seiringer and J. P. Solovej, The BCS functional for general pair interactions, *Communications in Mathematical Physics* 281 (2008) 349–367.
- Han and Nambu (1965) — M. Y. Han and Y. Nambu, Three-triplet model with double SU(3) symmetry, *Physical Review* 139 (1965) B1006–B1010.
- Hardy and Wright (2008) — G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, Oxford, 2008.
- Hastings (2004) — M. B. Hastings, Decay of correlations in Fermi systems at nonzero temperature, *Physical Review Letters* 93 (2004) 126402.
- Hazra et al. (2019) — T. Hazra, N. Verma and M. Randeria, Bounds on the superconducting transition temperature: applications to twisted bilayer graphene and cold atoms, *Physical Review X* 9 (2019) 031049.
- Hofmann et al. (2022) — J. S. Hofmann, D. Chowdhury, S. A. Kivelson and E. Berg, Heuristic bounds on superconductivity and how to exceed them, *npj Quantum Materials* 7 (2022) 83.
- Horn and Johnson (2013) — R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge, 2013.
- Jaynes (1957) — E. T. Jaynes, Information theory and statistical mechanics, *Physical Review* 106 (1957) 620–630.
- Jedrzejewski and Johnson (2013) — F. Jedrzejewski and T. Johnson, The structure of Z-related sets, arXiv:1304.6608 (2013).
- Josephson (1962) — B. D. Josephson, Possible new effects in superconductive tunnelling, *Physics Letters* 1 (1962) 251–253.
- Kedia et al. (2013) — H. Kedia, I. Bialynicki-Birula, D. Peralta-Salas and W. T. M. Irvine, Tying knots in light fields, *Physical Review Letters* 111 (2013) 150404.
- Krauss and Wilczek (1989) — L. M. Krauss and F. Wilczek, Discrete gauge symmetry in continuum theories, *Physical Review Letters* 62 (1989) 1221–1223.
- Landau (1937) — L. D. Landau, On the theory of phase transitions, *Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki* 7 (1937) 19–32.
- Lanford and Robinson (1968) — O. E. Lanford III and D. W. Robinson, Mean entropy of states in quantum-statistical mechanics, *Journal of Mathematical Physics* 9 (1968) 1120–1125.
- Lang (2002) — S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002.
- Laughlin (1981) — R. B. Laughlin, Quantized Hall conductivity in two dimensions, *Physical Review B* 23 (1981) 5632–5633.
- Lechtenfeld and Kumar (2020) — O. Lechtenfeld and K. Kumar, On rational electromagnetic fields, arXiv:2002.01005 (2020).
- Lechtenfeld and Zhilin (2018) — O. Lechtenfeld and G. Zhilin, A new construction of rational electromagnetic knots, *Physics Letters A* 382 (2018) 1528–1533.
- Lenz and Strungaru (2014) — D. Lenz and N. Strungaru, Note on the set of Bragg peaks with high intensity, arXiv:1412.7377 (2014).
- Lifshitz, Arie and Bahabad (2005) — R. Lifshitz, A. Arie and A. Bahabad, Photonic quasicrystals for nonlinear optical frequency conversion, *Physical Review Letters* 95 (2005) 133901.
- Lin and Zhang (2026) — T.-Y. Lin and G.-M. Zhang, Multiple-charge coherent phases from phase fluctuations of Cooper pairs in kagome lattice systems, arXiv:2610.41161 (2026).
- London and London (1935) — F. London and H. London, The electromagnetic equations of the supraconductor, *Proceedings of the Royal Society of London A* 149 (1935) 71–88.
- Mack and Todorov (1969) — G. Mack and I. Todorov, Irreducibility of the ladder representations of U(2,2) when restricted to the Poincaré subgroup, *Journal of Mathematical Physics* 10 (1969) 2078–2085.
- Marrucci, Manzo and Paparo (2006) — L. Marrucci, C. Manzo and D. Paparo, Optical spin-to-orbital angular momentum conversion in inhomogeneous anisotropic media, *Physical Review Letters* 96 (2006) 163905.
- The mathlib Community (2020) — The mathlib Community, The Lean mathematical library, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381.
- Moriya (2006) — H. Moriya, On fermion grading symmetry, arXiv:math-ph/0410020v8 (2006).
- de Moura and Ullrich (2021) — L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, Springer, Cham, 2021, pp. 625–635.
- Mukerjee et al. (2006) — S. Mukerjee, C. Xu and J. E. Moore, Topological defects and the superfluid transition of the $s=1$ spinor condensate in two dimensions, *Physical Review Letters* 97 (2006) 120406.
- Nakagawa et al. (2021) — Y. Nakagawa, Y. Kasahara, T. Nomoto, R. Arita, T. Nojima and Y. Iwasa, Gate-controlled BCS-BEC crossover in a two-dimensional superconductor, *Science* 372 (2021) 190–195.
- Nelson and Kosterlitz (1977) — D. R. Nelson and J. M. Kosterlitz, Universal jump in the superfluid density of two-dimensional superfluids, *Physical Review Letters* 39 (1977) 1201–1205.
- Neukirch (1999) — J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, Berlin, 1999.
- von Neumann (1929) — J. von Neumann, Zur allgemeinen Theorie des Maßes, *Fundamenta Mathematicae* 13 (1929) 73–116.
- Newman (1972) — M. Newman, *Integral Matrices*, Academic Press, New York, 1972.
- Nielsen and Chuang (2010) — M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary ed., Cambridge University Press, Cambridge, 2010.
- OpenAI (2026a) — OpenAI, Arithmetic tensor geometry, OpenAI Math Release preprint, edition of 11 December 2026, identifier OAI:Arithmetic-tensor-geometry-December-11-2026, https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf.
- OpenAI (2026b) — OpenAI, Adelic comparison for tensors and Hodge filtrations, OpenAI Math Release preprint, edition of 11 December 2026, identifier OAI:Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026, https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf.
- OpenAI (2026c) — OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, OpenAI Math Release preprint, edition of 14 December 2026, identifier OAI:Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026, https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf.
- Patterson (1944) — A. L. Patterson, Ambiguities in the X-ray analysis of crystal structures, *Physical Review* 65 (1944) 195–201; cited through Jedrzejewski and Johnson (2013).
- Pisanty et al. (2019) — E. Pisanty, G. J. Machado, V. Vicuña-Hernández, A. Picón, A. Celi, J. P. Torres and M. Lewenstein, Knotting fractional-order knots with the polarization state of light, *Nature Photonics* 13 (2019) 569–574, arXiv:1808.05193.
- Pleasants, Baake and Roth (1996) — P. A. B. Pleasants, M. Baake and J. Roth, Planar coincidences for N-fold symmetry, *Journal of Mathematical Physics* 37 (1996) 1029–1058, arXiv:math/0511147.
- Rauch et al. (1978) — H. Rauch, A. Wilfing, W. Bauspiess and U. Bonse, Precise determination of the 4$\pi$-periodicity factor of a spinor wave function, *Zeitschrift für Physik B* 29 (1978) 281–284.
- Rubo (2007) — Y. G. Rubo, Half vortices in exciton polariton condensates, *Physical Review Letters* 99 (2007) 106401, arXiv:0704.2721.
- Rudin (1991) — W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991.
- Saito et al. (2017) — N. Saito, P. Xia, F. Lu, T. Kanai, J. Itatani and N. Ishii, Observation of selection rules for circularly polarized fields in high-harmonic generation from a crystalline solid, *Optica* 4 (2017) 1333–1336.
- Sakurai and Napolitano (2021) — J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed., Cambridge University Press, Cambridge, 2021.
- Schnakenberg (1976) — J. Schnakenberg, Network theory of microscopic and macroscopic behavior of master equation systems, *Reviews of Modern Physics* 48 (1976) 571–585.
- Schneider (2014) — R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014.
- Schoenberg (1935) — I. J. Schoenberg, Remarks to Maurice Fréchet's article "Sur la définition axiomatique d'une classe d'espace distanciés vectoriellement applicable sur l'espace de Hilbert", *Annals of Mathematics* 36 (1935) 724–732.
- Strungaru (2013) — N. Strungaru, On the Bragg diffraction spectra of a Meyer set, *Canadian Journal of Mathematics* 65 (2013) 675–701.
- Tang and Rabin (1971) — C. L. Tang and H. Rabin, Selection rules for circularly polarized waves in nonlinear optics, *Physical Review B* 3 (1971) 4025.
- Tonomura et al. (1986) — A. Tonomura, N. Osakabe, T. Matsuda, T. Kawasaki, J. Endo, S. Yano and H. Yamada, Evidence for Aharonov–Bohm effect with magnetic field completely shielded from electron wave, *Physical Review Letters* 56 (1986) 792–795.
- Tsui et al. (1982) — D. C. Tsui, H. L. Stormer and A. C. Gossard, Two-dimensional magnetotransport in the extreme quantum limit, *Physical Review Letters* 48 (1982) 1559–1562.
- Wen and Zee (1992) — X.-G. Wen and A. Zee, Classification of Abelian quantum Hall states and matrix formulation of topological fluids, *Physical Review B* 46 (1992) 2290–2301.
- Yang (1962) — C. N. Yang, Concept of off-diagonal long-range order and the quantum phases of liquid He and of superconductors, *Reviews of Modern Physics* 34 (1962) 694–704.
- Yang (1970) — C. N. Yang, Charge quantization, compactness of the gauge group, and flux quantization, *Physical Review D* 1 (1970) 2360.
- Young and Householder (1938) — G. Young and A. S. Householder, Discussion of a set of points in terms of their mutual distances, *Psychometrika* 3 (1938) 19–22.
- Yue et al. (2026) — Y.-G. Yue, J. Lou and Y. Chen, Thermally reentrant charge-2e coherence in a charge-4e superconductor, arXiv:2611.36964 (2026).
- Zhu, Zhu and Ming (1997) — S. N. Zhu, Y. Y. Zhu and N. B. Ming, Quasi-phase-matched third-harmonic generation in a quasi-periodic optical superlattice, *Science* 278 (1997) 843–846.


## Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

### A.0 Conditions on composition, placement and scalars

**The two principles.** The paper starts from the two principles of the theory (I.02.F01, I.02.F02):

$$
\mathrm{A0}:\quad A\ne B,\quad AG\doteq BG;\qquad\qquad \mathrm{A1}:\quad \mathcal L(X)+\mathcal R(X^2)=K .
$$

A0 says that two distinct actions have the same outcome on at least one common object. In A1 the square is formed with a specified associative product; $\mathcal L$ and $\mathcal R$ are maps, and their letters imply neither linearity nor a rotation; the source $K$ is prescribed or chosen in a realization. The forms are not changed in this paper.

**Three kinds of statement.** Every numbered statement of this paper is of one of three kinds, and the kind is part of its heading.

- *Proved here* (classes T, P, X, D): the proof is in the paper. Its formal state says how much of the proof is checked in Lean 4. A theorem that concerns only objects, states or models with named properties names them (ATG.05.T01, ATG.05.T05, ATG.06.T01 to ATG.06.T04).
- *Cited* (class K): a theorem of the three works on arithmetic tensor geometry, OpenAI (2026a), OpenAI (2026b), OpenAI (2026c), or of the standard literature. It is stated with its source and is not proved again. In the formal part it is never an axiom: it enters as a hypothesis of the theorems that use it.
- *Conditional* (class C): proved here from a cited theorem, from one of the conditions C1 to C3, or from another condition named in the statement, such as the choices of a physical model. The condition is in the statement.

**The three conditions.**

- *C1, independent composition.* Each system composed has finitely many sites, with a finite-dimensional vector space with a basis at each site. The composition is linear in the input at each site separately; factors at one site can be regrouped; every local linear map and every block labelled by the same index at all sites is allowed. The empty composition is the unit from which the powers start.
- *C2, planar realization.* Complex tensors placed at points of the Euclidean plane, with the metric and the normalization of OpenAI (2026a).
- *C3, scalar realization.* For each finite test the scalars lie in a commutative domain of characteristic zero whose additive group is finitely generated; the placements, the normalization of the absolute values and the Euclidean reading of coefficients at the infinite places are those of OpenAI (2026c).

C1 is a condition on the representation; C2 and C3 are the domains of the cited theorems. None of them is derived from the two principles.

#### What is taken from Paper I

The statements are restated in the wording needed here; their proofs and their formal states are those of Paper I.

**I.02.F01 (Original form A0).** $AG\doteq BG$ with $A\ne B$.

**I.02.F02 (Original form A1).** $\mathcal L(X)+\mathcal R(X^2)=K$.

**I.02.T02 (Theorem, the bridge; formal).** In a product realization with a derivation $D$ and a map $\nabla$ with $\nabla(bG)=D(b)G+b\nabla G$, the first-order relation $\nabla G=XG$ gives $\nabla^2G=(D(X)+X^2)G$, with no inverse of $G$.

**I.02.X01 (Example; formal).** On the real numbers, $A(g)=g$, $B(g)=g^2$, $X=g$, $\mathcal L(X)=X$, $\mathcal R(Y)=-Y$, $K=0$: both principles select exactly $0$ and $1$. The model has distinct actions, solutions and exclusions and uses no scale, no rotation and no continuity. Chapter 1 sharpens it.

**I.01.D05 (Definition).** Two actions $A\ne B$ are *equivalent on a class* $K$ of objects when $AG=BG$ for every $G\in K$. Agreement in one test, equivalence on a class of preparations, and equivalence after every later operation are three strengths.

**I.03.D01 (Definitions).** Local, collective, self and cross-scale actions; an action *descends* to the readings when it respects the fibres of the reading.

**I.03.T02 (Theorem; formal).** Local actions on different members commute, and a descended action respects the fibres of the reading.

**I.03.P01 (Proposition; formal).** The weighted aggregation of values $G_i$ with positive weights $w_i$ of total one is $\sum_iw_iG_i$. A change of values that is applied to every member commutes with it, for all weights and all families of values, exactly when it is affine on the convex set of values.

**I.20.D01 (Definition).** The comparison of two outcomes is the element $Z=\mathcal E_\lambda(AG,BG)$, which keeps the data of the comparison; compatibility is the vanishing of the reading $F=P_\lambda(Z)$.

**I.20.X01 (Example, the structured zero; formal).** For $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component has derivative $2$: a zero of the reading is not the absence of structure.

*Convention of this paper.* Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

**I.08.C01 (Conditional theorem, the square-root branch; formal).** For the branch $\omega(k)=\sqrt{\Omega^2+c^2k^2}$, $\Omega>0$, $c>0$, with an action constant $a$ and a reference $C$, and with the force rule as input: the inertia at rest is $m=a/\omega''(0)=a\Omega/c^2$ and the rest energy is $C+a\Omega=C+mc^2$. The constant $c$ belongs to the branch.

**I.08.X02 (Counterexample, a rest level that carries no mass; formal).** For the branch $a\omega=bk^2+V$ with $a\ne0$, $b\ne0$ the inertia is $a^2/(2b)$ whatever the level $V$.

**I.13.C01 (Conditional theorem; formal).** For finitely many fixed levels in exchange with one reservoir, with positive rates, constant in time, that satisfy detailed balance relative to the Gibbs weights at the inverse temperature $\beta$ of the reservoir, with $S$ the entropy and $\dot Q$ the rate of heat received: $\dot S-\beta\dot Q\ge0$ along every solution with positive weights, with equality exactly at the Gibbs weights.

**I.21.T04 (Theorem; formal).** A positive rational ratio is given by finitely many integer exponents $n_p$ at the primes, and its logarithm is $\sum_pn_p\log p$.

**I.21.K01 (Known results; cited, not verified).** The comparison theorem of arithmetic tensor geometry, here ATG.14.K03.

**I.21.C01 (Conditional theorem, under condition A; formal).** Let $F(r)=\sum_kr^kP_k$, with $k$ in a finite set of integers, be matrices over a field of characteristic zero with $F(rt)=F(r)F(t)$ for all $r$, $t$ of an infinite set of non-zero ratios and $F(1)=1$. Then the $P_k$ are complementary projections, and the eigenvalues of the generator $\sum_kk\,P_k$ are the integers $k$ with $P_k\ne0$, the *weights*.

**I.21.C02 (Conditional theorem, on the hypotheses of I.21.K01; formal).** If a loss $L\ge0$ is non-decreasing in the scale, $L(\lambda)/\lambda$ is non-increasing and the integral of $L(\lambda)$ over a measure space is at most $\lambda h$, then for $0<a<b$: $0\le L(b)-L(a)\le\frac{b-a}aL(a)$, and the integral of $|L(b)-L(a)|$ is at most $(b-a)h$.

**I.11.D01 (Definitions).** *Independent scale*: the scale $s$ is a coordinate of its own, and the data of the deformation theory, the metric $g$ of place, the clock rate $N$ and the coefficient $h$ of the scale direction, depend on $(t,x,s)$. *Fixed slice*: the scale is held at a value $s_0$. *Configuration*: the scale is a function of place and time, and the data are read on its graph.

**I.11.T03 (Theorem, a right inverse that is not unique; formal).** For any prescribed positive metric $g_0$ and clock rate $N_0$ and any $a$, $b$, the lift $g(s)=e^{2b(s-s_0)}g_0$, $N(s)=e^{a(s-s_0)}N_0$ returns $g_0$ and $N_0$ on the slice $s=s_0$; two lifts with different $b$ differ on every other slice. Premise SC of chapter 7 is a choice among these lifts.

**I.11.T01 (Theorem, the gap of an additional independent direction; formal).** In a complete real inner product space of readings, with $K_0$ the closed span of the responses already present and $b$ a candidate direction, the gap $\lVert b-P_{K_0}b\rVert^2$ is non-negative and vanishes exactly when $b$ lies in $K_0$.

**I.17.T04 (Theorem; formal).** For positive weights of total one, the average of a square equals the square of the average exactly when the quantity does not vary over the support.

#### What is taken from Paper II

**II.06.C01 (Conditional theorem, the Maxwell form; formal).** For a stationary pair of potentials of the deformation, with constant $\epsilon_s$ and $\kappa$,

$$
\nabla\cdot\mathbf E=\frac\rho{\epsilon_s},\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E ,
$$

with $\rho$ the density of charge, $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$, $\mathbf C$ the density of the electric current and $\mathbf M$ a magnetization; here $\mathbf M=0$ unless it is named.

**II.06.T03 (Theorem, the freedom of the representation; formal in part).** With the potentials $\Phi$, $\mathbf A_s$, $\mathbf E=-\partial_t\mathbf A_s-\nabla\Phi$ and $\mathbf B=\nabla\times\mathbf A_s$, the replacement $\mathbf A_s\to\mathbf A_s+\nabla\chi$, $\Phi\to\Phi-\partial_t\chi$ leaves $\mathbf E$ and $\mathbf B$ unchanged.

**II.07.C01 (Conditional theorem, matter as a charged wave; formal at a point).** With constants $a,b>0$ and a real potential $V_0$, matter of charge $q$ is a complex wave $\psi_m$ with

$$
ia\,\mathcal D_t\psi_m+b\,\boldsymbol{\mathcal D}^2\psi_m-V_0\psi_m=0,\qquad\mathcal D_t=\partial_t+\frac{iq}a\Phi,\qquad\boldsymbol{\mathcal D}=\nabla-\frac{iq}a\mathbf A_s ,
$$

with the densities $\rho=q|\psi_m|^2$ and $\mathbf C=q\,\frac{2b}a\,\mathrm{Im}(\psi_m^*\boldsymbol{\mathcal D}\psi_m)$; its energy and its momentum are balanced with those of the field.

*In this paper* $a=\hbar$ and $b=\hbar^2/2m$, so that the inertia of I.08.X02 is $a^2/2b=m$; for $\psi_m=\sqrt{n_s}\,e^{i\varphi}$ the current is $\mathbf C=\frac{n_sq}m(\hbar\nabla\varphi-q\mathbf A_s)$. Under the replacement of II.06.T03 the wave takes the factor $e^{iq\chi/\hbar}$.

**II.10.C06 (Conditional theorem, entropy production with exchange of heat; under P4; formal).** For finitely many levels with positive weights and several reservoirs, each with positive rates in detailed balance at its own $\beta_r$, $\dot S-\sum_r\beta_r\dot Q_r\ge0$.

#### What is taken from Paper III

**III.01.T06 (Theorem, a discrete label with its continuous object; two components; formal).** For a unit vector $u$ and the three matrices $\sigma_x,\sigma_y,\sigma_z$ of a system with two components, the readings of $M(u)=u_x\sigma_x+u_y\sigma_y+u_z\sigma_z$ are $1$ and $-1$: the two labels of spin.

**III.08.T01 (Theorem, the equilibrium state: normalization and the free energy; formal).** In finite dimension, for a self-adjoint $H$ and $T=1/\beta>0$ in units of energy, every state satisfies $\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ge-T\ln\mathrm{Tr}\,e^{-\beta H}$, with equality exactly for $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$.

**III.08.C01 (Conditional theorem, the distributions of Bose and of Fermi; under E1 to E3; formal).** A mode of energy $\epsilon$ without interaction, in exchange with a reservoir at $\beta$ and the potential $\mu$, has the mean occupation $1/(e^{\beta(\epsilon-\mu)}-1)$ for bosons, $\mu<\epsilon$, and $1/(e^{\beta(\epsilon-\mu)}+1)$ for fermions.

Chapter 4 of Paper III chooses, for distinguishable systems in finite dimension, the tensor product as the composition. That choice belongs to the quantum branch. In the general theory, commuting operations on separate members do not give separate linearity: independent replacements on finite sets commute without any addition of vectors. Condition C1 states the separate linearity as a condition.

#### What is taken from Paper IV

**IV.02.T01 (Theorem, readings agree when the map intertwines the evolutions and preserves the readout; restates I.18.T01; formal).** If $F\,U_t=V_t\,F$ and $O_1=O_2\,F$, then $O_1\,U_t=O_2\,V_t\,F$ for every $t$ at which both evolutions are defined.

**IV.02.T08 (Theorem, a converse when the readings separate states; formal).** If the readings $O_2^\alpha$ separate the states of the second description, $O_1^\alpha=O_2^\alpha F$ and $O_1^\alpha U_t=O_2^\alpha V_tF$ for every $\alpha$, then $FU_t=V_tF$.

#### The equations of chapter 0, with their domains and conditions

| Relation | Domain | Source |
|---|---|---|
| $AG\doteq BG$, $A\ne B$ | one common object | I.02.F01 |
| $\mathcal L(X)+\mathcal R(X^2)=K$ | a specified associative product | I.02.F02 |
| $\nabla^2G=(D(X)+X^2)G$ | a product realization with a derivation | I.02.T02 |
| the sum over the primes of the expected losses is at most the scale times the height at infinity | non-zero tensors of algebraic integers placed in the plane | I.21.K01 |

#### Conditions and open points of chapter 0

**Conditional results.** Every result of class C of chapters 14, 15 and 16 rests on C2 or C3 and on the cited theorems named in its statement. In chapter 3, ATG.03.C02 and ATG.03.C03 rest on the cited properties of the loss, and ATG.03.C08 on ATG.13.K01, ATG.14.K03 and the equivalence it names; the others rest on the model named in each. Those of chapters 4 to 10 rest on the premises named there.

**Representability alone.** C1 is a condition on a representation; a system that does not satisfy it is not covered.

**Missing steps.** The two principles do not give C1, C2 or C3 (chapters 1, 2, 11 and 13 give the counterexamples).

### A.1 Powers generated by a shift

**Original forms used.** A0 and A1 (I.02.F01, I.02.F02).

**Results used.** The bridge (I.02.T02); the example I.02.X01.

**Choices introduced in this chapter.** (i) The sequence module $\mathcal B^{\mathbb N_0}$ with the shift and the left multiplication. (ii) In A1, $\mathcal L=0$, $\mathcal R=\mathrm{id}$ and the source $K=X^2$. (iii) The free tensor algebra $\bigoplus_{n\ge0}V^{\otimes n}$ as $\mathcal B$. These are choices of a realization; the forms do not prescribe them.

**Notation.** $(AG)_n=G_{n+1}$; $(B_XG)_n=XG_n$; $G_0=1$. The index $n$ counts compositions; it is not a time and imposes no discreteness of space or time.

**Known results.** The tensor algebra and the isomorphism that regroups a power of a tensor product by its factors are standard, see Lang (2002).

#### What the two principles do not give

**ATG.01.X01 (Counterexample, both principles, with no non-zero value that adds on products; formal).** Take the model of I.02.X01: $A(g)=g$, $B(g)=g^2$, $X=g$, $\mathcal L(X)=X$, $\mathcal R(Y)=-Y$, $K=0$ over the reals. The common solutions are exactly $0$ and $1$. On an element with $x^2=x$ every real evaluation $P$ with $P(xy)=P(x)+P(y)$ vanishes, because $P(x)=2P(x)$. A shared bit of positive weight (chapter 12) has the value $W\log2>0$; the multiplication of this model therefore cannot carry such an evaluation. The symbol $1$ here is the number one. *(Formal: `idempotent_solutions`, `additive_evaluation_vanishes`.)*

#### The general product realization

**ATG.01.T01 (Theorem, the second-order relation of a product realization; restates I.02.T02; formal).** Let $\mathcal B$ be an associative algebra, $M$ a left module, $D$ a derivation of $\mathcal B$ and $\nabla$ an additive map of $M$ with $\nabla(bG)=D(b)G+b\nabla G$. If $\nabla G=XG$, then $\nabla^2G=(D(X)+X^2)G$. With $\mathcal L=D$, $\mathcal R=\mathrm{id}$ in A1 and $D(X)+X^2=K$ this is $\nabla^2G=KG$. No inverse of $G$ is used. Conversely, from the first-order relation and $\nabla^2G=KG$ one obtains only $(D(X)+X^2-K)G=0$; equality of the coefficients needs a cancellation. *(Formal: `bridge`, `bridge_source`, `second_derivative_of_first_order`; `bridge_converse`, for the converse, and `bridge_converse_not_equal`, an instance in which the coefficients differ.)*

#### A joint realization that generates all powers

**ATG.01.D01 (Definition, the realization by shift and left multiplication).** For a unital associative algebra $\mathcal B\ne0$ and $X\in\mathcal B$, on the sequences $M=\mathcal B^{\mathbb N_0}$: $(AG)_n=G_{n+1}$ and $(B_XG)_n=XG_n$.

**ATG.01.T02 (Theorem, the first principle fixes the powers; formal).** (1) $A\ne B_X$. (2) $AG=B_XG$ with $G_0=1$ holds exactly for $G_n=X^n$. (3) On that solution $G_{n+2}=X^2G_n$; with the source $K=X^2$: $G_{2j}=K^j$, $G_{2j+1}=K^jX$. *(Formal: `shift_ne_leftMul`, `powers_of_agreement`, `agreement_iff_powers`, `two_step`, `two_step_even_odd`.)*

*Proof.* (1) The sequence $U=(0,1,0,\dots)$ has $(AU)_0=1$ and $(B_XU)_0=0$. (2) The relation is $G_{n+1}=XG_n$; induction. (3) Two steps. ∎

The shift satisfies the hypothesis of ATG.01.T01 with $D=0$, since $A(bG)=bA(G)$. In this realization A1 holds by the choice of the source: A0 already fixes the sequence, and A1 expresses its compatibility at the second order. A source prescribed in advance restricts the realization to the $X$ with $X^2=K$.

**ATG.01.T03 (Theorem, the two-step relation needs two initial values; formal).** If $G_{n+2}=X^2G_n$ for all $n$, $G_0=1$ and $G_1=X$, then $G_n=X^n$. Without the second initial value the odd terms are not determined: over the reals with $X=1$ the sequences $(1,1,1,\dots)$ and $(1,5,1,5,\dots)$ both satisfy the relation. *(Formal: `two_step_converse`, `two_step_needs_second_value`.)*

#### From separate linearity to the powers of a tensor

Under C1 let $V=\bigotimes_{x\in S}V_x$ for a finite set $S$ of sites, and let $\mathcal B=\bigoplus_{n\ge0}V^{\otimes n}$ with $V^{\otimes0}=k$ and the product $(u,v)\mapsto u\otimes v$. The direct sum here grades by the degree; it is not the block sum of chapter 12, which labels every site by a common index.

**ATG.01.T04 (Theorem, the term of index $n$ is the $n$-th power at every site; formal).** For $X=T\in V$ the solution of ATG.01.T02 has $G_n=T^{\otimes n}$, and the regrouping

$$
\rho_n:\Big(\bigotimes_{x\in S}V_x\Big)^{\otimes n}\ \xrightarrow{\ \cong\ }\ \bigotimes_{x\in S}V_x^{\otimes n}
$$

which exchanges the order "copy first" with the order "site first" on pure tensors, gives $\rho_n(G_n)=\rho_n(T^{\otimes n})$, the $n$-th power of $T$ as a tensor on the sites, with the space $V_x^{\otimes n}$ at the site $x$. For local linear maps $f_x$: $\rho_n\big((\bigotimes_xf_x)^{\otimes n}G_n\big)=(\bigotimes_xf_x^{\otimes n})\rho_n(G_n)$, so that a local restriction commutes with repetition. *(Formal, in coordinates: `tensorPow_succ`, `regroup`, `regroup_power`, `restrict_power`; in the tensor space: `coefficients_of_tensor_power`, the coefficients of the tensor of $n$ copies, and `coefficients_of_restriction`, those of a restriction by local linear maps; `regroupTensor`, $\rho_n$ as a linear isomorphism of the two tensor spaces, with a basis at each site as in C1; `regroupTensor_coefficients`, that it permutes the coefficients; `regroupTensor_pure` and `regroupTensor_unique`, that it exchanges the two orders on pure tensors and is the only linear map that does, so that it does not depend on the bases; `regroupTensor_power`, the coefficients of $\rho_n(T^{\otimes n})$; `regroupTensor_restriction`, the last equation, for every element of the $n$-fold tensor space.)*

*Proof.* $\rho_n$ is the linear map that permutes the factors of pure tensors; the inverse permutation gives its inverse; pure tensors span. Both sides of the second equation agree on pure tensors. In coordinates, a tensor is the family of its coefficients on the multi-indices; the coefficient of the $n$-th power at $n$ multi-indices is the product of the coefficients; the regrouping is the bijection of the index sets that exchanges the two orders; and the restriction of each copy has, as its matrix of coefficients, the product over the sites of the matrices of the local maps on all copies. ∎

For mixed products one applies successive left multiplications in the order wished, or takes a block sum and projects a power onto the word wished. Each format has its own realization: no single $G$ is required to solve different source equations. The regrouping permutes the coordinates of the basis, so it keeps the divisibility of coefficients, the largest absolute value of a coefficient and the Euclidean norm; the estimates of chapters 14 and 15 for powers therefore apply to this realization unchanged. *(Formal: `regroup_keeps_coefficients`, `regroup_keeps_sizes`.)*

**ATG.01.T05 (Theorem, the stepwise test for an existing realization; formal).** Let an existing realization have elements $g_n$ and readings $\rho_n$ with values in a monoid. Then $\rho_0(g_0)=1$ and $\rho_{n+1}(g_{n+1})=T\rho_n(g_n)$ for all $n$ hold exactly when $\rho_n(g_n)=T^n$ for all $n$. *(Formal: `stepwise_test_iff`, `stepwise_test`.)*

Only the terms that are reached enter the test; no isomorphism of the whole algebra is needed for the powers alone. Results on local maps and block sums are transferred only when the reading is also compatible with those operations; the free construction has this property, an arbitrary existing realization need not.

**ATG.01.X02 (Example, two sites; formal).** With $V_x=\mathbb Q^2$ at two sites at unit separation and $T=e_1\otimes e_1+e_2\otimes e_2$ the terms of degree $0$ to $3$ are, as matrices, the identities of size $1,2,4,8$; their ranks $2^n$ give the logarithmic value $n\log2$ (chapter 12). Replacing the identity by $\mathrm{diag}(1,2)$ leaves the rank unchanged, while chapter 2 gives it a positive loss at the prime two: both realizations satisfy the two principles, with equal ranks in every degree and different losses, so that the two principles and the rank do not determine the arithmetic reading. *(Formal: `identity_kronecker`, `rank_identity`, `rank_identity_block`; `diagonal_power_rank`, the terms of every degree as matrices of size $2^n$ and their ranks; `loss_of_diag_one_two`, the losses of the two matrices. Program Q01.)*

#### The equations of chapter 1, with their domains and conditions

| Relation | Domain |
|---|---|
| $G_{n+1}=XG_n$, $G_0=1$ $\iff$ $G_n=X^n$ | any monoid |
| $G_{n+2}=KG_n$, $K=X^2$ | on that solution |
| $G_n=T^{\otimes n}$, regrouped by site to $\rho_n(G_n)$ | C1; the free tensor algebra |

#### Conditions and open points of chapter 1

**Conditional results.** None.

**Representability alone.** For every tensor $T$ that C1 admits there is a realization of both principles whose terms are the powers of $T$. This is the existence of a realization. It does not give an arbitrary existing system of the theory such a representation, and one solution covers only the terms it generates.

**Missing steps.** The two principles alone do not give a non-zero value that adds on products (ATG.01.X01).

### A.2 Prime exponents and logarithmic loss

**Results used.** I.21.T04 (the logarithm of a ratio as a sum over the primes, behind ATG.02.T01); I.20.X01 and ATG.14.K03 (in ATG.02.X03); I.03.D01, I.03.P01 and I.21.C01 (in ATG.02.X02); chapters 1 and 12 for repetition.

**Choices introduced in this chapter.** (i) C3. (ii) The loss at a prime counts the depth in the powers of a prime ideal; the global reading is a determinant. (iii) The calibration of the loss of the rational prime $p$ to $\log p$. (iv) At the infinite places the Euclidean norm of the coefficients. The theory does not prescribe these for every observable.

**Notation.** $v_p(m)$ the exponent of $p$ in $m$; $|m|_p=p^{-v_p(m)}$; for a place $v$ above $p$: $r_v$ the depth, $e_v=r_v(p)$, $p^{f_v}$ the size of the residue field, $n_v=e_vf_v/d$ with $d=[K:\mathbb Q]$; for an infinite place $n_v=[K_v:\mathbb R]/d$, with the usual absolute value, so that a real embedding has the weight $1/d$ and a pair of conjugate complex embeddings $2/d$. $\lambda>0$ the arithmetic scale.

**Known results.** Rings of integers of number fields are Dedekind domains, with unique factorization of ideals, the theorem of the units and the finiteness of the class group (ATG.02.K01), see Neukirch (1999). The Smith normal form and Hadamard's inequality are standard, see Newman (1972) and Horn and Johnson (2013).

#### The balance over the integers

**ATG.02.T01 (Theorem, the balance and its characterization; formal).** For a positive integer $m$ and a scale $\lambda$: $\sum_p\lambda v_p(m)\log p=\lambda\log m$. Conversely, if coefficients $c_p$ at the primes satisfy $\sum_pv_p(m)c_p=\lambda\log m$ for every positive integer $m$, then $c_p=\lambda\log p$. *(Formal: `scalar_balance`, `scalar_characterization`.)*

**ATG.02.X03 (Example, one zero and different slopes; formal).** For a positive integer $m$ the loss at the prime $p$ is $\lambda v_p(m)\log p$ (ATG.02.T01), of first degree in the scale. As the scale tends to zero the losses of each positive integer tend to zero, and the slopes $v_p(m)\log p$ differ: $12$ has the slopes $2\log2$ and $\log3$, and $18$ has $\log2$ and $2\log3$. The slopes at all primes determine the integer. The common zero is a zero of a reading in the sense of I.20.X01: the integers are distinguished by the derivative of the reading with respect to the scale. For integral tensors the slope is the first-order loss of the cited corollary (ATG.14.K03, stated in chapter 14). The integer $0$ is divisible by every prime to every order; the statements cited are for non-zero tensors, and no loss is assigned to it here. *(Formal: `losses_common_zero`, `slopes_determine`, `same_zero_different_slopes`.)*

**ATG.02.X01 (Counterexample, the normalization is a separate input; formal in part).** Replace the absolute value at two by its square. It is still multiplicative and non-archimedean; directions, rotations, the local rings and the multiplicative laws are unchanged. For $m=2$, $\lambda=1$ the sum is $2\log2$ against $\log2$. *(Formal: `changed_normalization`; `squared_absolute_value_at_two`, for the changed absolute value and its local ring; that directions, rotations and the multiplicative laws are unchanged, by hand.)*

#### One test of finiteness

**ATG.02.T02 (Theorem, the finiteness test; formal).** For finitely many elements $a_1,\dots,a_s$ of a commutative ring, the ring $\mathbb Z[a_1,\dots,a_s]$ is finitely generated as a module over the integers exactly when every $a_i$ is a root of a monic polynomial with integer coefficients. *(Formal: `finitely_generated_iff_integral`.)*

The counts themselves come from repetition: distinguishable blocks count as $m+n$, independent choices as $mn$ (chapters 1 and 12); formal differences give the integers and fractions the rationals, provided $n\cdot1\ne0$ for all positive $n$. A1 does not say that every element satisfies a monic quadratic equation over the integers: arbitrary monic recurrences are needed.

**ATG.02.K01 (Known result, Dedekind theory).** Let $R$ be an integral domain of characteristic zero that is generated as a ring by finitely many elements integral over the integers (condition C3; ATG.02.T02). Then $K=\mathbb Q\otimes R$ is a number field, and its ring of integers $\mathcal O_K$ has unique factorization of ideals, discrete valuation rings at the non-zero prime ideals, units of the rank given by the theorem of Dirichlet and a finite class group.

At a maximal ideal $\mathfrak p$ the multiplication by $a$ on the residue field fails to be invertible exactly when $a\in\mathfrak p$; the depth $r_{\mathfrak p}(a)=\max\{j:a\in\mathfrak p^j\}$ extends to fractions and satisfies $r_v(xy)=r_v(x)+r_v(y)$, $r_v(x+y)\ge\min(r_v(x),r_v(y))$. An additive loss that depends only on the depth and vanishes on units is $c_vr_v$; calibrating the loss of $p$ to $\log p$ forces $c_v=\log p/e_v$ and $|x|_v=p^{-r_v(x)/e_v}$ (by hand). Neither a prime nor a valuation was assumed beforehand. Two tests of coefficients from different sources can be compared only after their fields are embedded in one algebraic closure; separate choices of conjugates need not agree.

#### The product formula from two counts

**ATG.02.T03 (Theorem, the product formula, with ATG.02.K01; formal in part).** For $x\ne0$ in a number field, $\sum_vn_v\log|x|_v=0$, the sum over all places with the weights $n_v$. *(Formal: `number_field_product_formula`, the product formula of the library. Program Q02.)*

*Proof.* For integral $a\ne0$ the quotient $\mathcal O_K/a\mathcal O_K$ is counted twice. By the factorization of ideals and the Chinese remainder theorem each layer at $v$ has $p^{f_v}$ elements, so the size is $\prod_vp^{f_vr_v(a)}$. As the index of a lattice it is $|\det M_a|=\prod_\sigma|\sigma(a)|$, the product over the embeddings. Take logarithms, divide by $d$, and pass to quotients. Setting $a=p$ gives $\sum_{v\mid p}e_vf_v=d$. ∎

The weights above one prime add to one; the weights over all primes do not form one probability law. *Check:* in $\mathbb Z[i]$, $a=1+i$ has determinant two; $2=-i(1+i)^2$, so the place above two has $e=2$, $f=1$, absolute value $2^{-1/2}$, and the complex absolute value is $\sqrt2$.

#### The boundary

**ATG.02.X02 (Example, where the construction stops; formal in part).** (1) Let $K=\mathbb Q(t)$, with the order of vanishing at $t=0$ as depth $v$. The shift and the left multiplications of chapter 1 are defined on the sequences in $K$. On a finite family of elements of $K$, the multiplication of one member by a fixed element, the others being unchanged, is a local action (I.03.D01); the weighted mean $\sum_iw_iG_i$ exists for positive rational weights of total one, which is the weighted aggregation of I.03.P01 with rational weights; and the substitutions $(F(r)f)(t)=f(rt)$, $r\in\mathbb Q^\times$, form a scale action that keeps the depth, with $F(r)t^k=r^kt^k$, so that on every space spanned by finitely many monomials $t^k$, $k\in\mathbb Z$, it has the integral weights $k$ as in I.21.C01 (on the whole of $K$ it has no decomposition into weights). For $\lambda>0$ the loss $\lambda v$ adds on products and is not zero, being $\lambda$ on $t$; yet every non-zero rational integer has depth zero and is a unit of the ring of the elements of non-negative depth: no rational prime need have a positive loss. (2) The additive group of $\mathbb Z[1/2]$ has rank one and is not finitely generated: a finite list has a common denominator $2^m$ and does not generate $2^{-(m+1)}$. The two principles do not force that the additive group of the ring of the scalars is finitely generated: with $X=1/2$ and $G(n)=X^n$ both hold in the realization of chapter 1, and the ring generated is $\mathbb Z[1/2]$. A reading with finitely many decimals does not show that a value is an algebraic integer: $1/2=0.5$ is not one, by (2) and ATG.02.T02. *(Formal: `dyadic_not_finitely_generated`, `dyadic_not_generated_by_finite`, `dyadic_rank_one`, for (2); `rational_functions_no_prime_of_positive_depth`, for (1), that every non-zero rational integer is a unit of depth zero; `rational_functions_four_structures`, for (1): the shift and the left multiplications on sequences; the depth, which adds on products and is on a sum at least the smaller depth; the least depth of finitely many coefficients, as in ATG.02.T04; and the loss $\lambda$ times the depth, which adds on products and vanishes on the non-zero rational integers. By hand: the local action on one member, the weighted mean with rational weights, the substitutions with their weights, and the last two sentences of (2). Program Q02.)*

**ATG.02.T04 (Theorem, the two aggregations of coefficients; formal).** At a finite place, for coefficients $a_i$ that are not all zero, the least size $|b|_v$ of a non-zero scalar $b$ with every $a_i/b$ in the local ring is $\max_i|a_i|_v$. At an infinite place, a norm on the coordinates that is homogeneous, has the value one on a basis vector and is unchanged by every unitary map is $\sqrt{\sum_i|a_i|^2}$. *(Formal: `denominator_size`, `least_denominator_size`, for the first sentence; `unitary_invariant_size`, for the second.)*

*Proof.* The $a_i/b$ are all integral exactly when $|b|_v\ge|a_i|_v$ for all $i$. A unitary map carries a vector onto a multiple of the first basis vector. ∎

Unitary invariance is a further condition on the representation; permutations and compatibility with products also allow the other norms $\ell^q$. Raising all absolute values, finite and infinite, to one power $0<s<1$ rescales the logarithms and the balance together and keeps the triangle inequalities: a reference unit is needed to fix the common scale.

#### The scalar and the tensor

For a non-zero coefficient $a$ of a tensor $T$, $F_v(T)\ge|a|_v$ and the product formula give $\sum_vn_v\log F_v(T)\ge0$. This is the non-negativity of a height. It says nothing about approximants of lower cost; that is the content of the obstruction cited in chapter 14.

#### Integer matrices

**ATG.02.T05 (Theorem, the comparison for integer matrices; the inequality is stated in OpenAI (2026c), the proof here is direct; formal in part).** Let $T$ be a non-zero integer matrix of rank $r$ at two sites of weight one (unit separation), with invariant factors $d_1,\dots,d_r$. With $H(T)=\log r$ and $P_{p,\lambda}(T)=\log\sum_j|d_j|_p^\lambda$:

$$
0\le H-P_{p,\lambda}\le-\frac\lambda r\sum_j\log|d_j|_p,\qquad\sum_p\big(H(T)-P_{p,\lambda}(T)\big)\le\frac\lambda r\log\prod_jd_j\le\lambda\log\|T\|_F .
$$

*(Formal: `mean_log_le_log_mean`, `local_loss_bound`, `matrix_comparison_diagonal`, for the two upper bounds in the invariant factors; `local_loss_nonneg`, for the lower bound. By hand: the reduction to the Smith normal form and Hadamard's inequality. Program Q02.)*

*Proof.* Unimodular maps and their inverses are integral at every prime, so the local values are those of the Smith normal form. The first inequality is that of the arithmetic and geometric means; summing over the primes uses ATG.02.T01. The product $\prod_jd_j$ is the greatest common divisor of the minors of order $r$, one of which is not zero and is at most $\|T\|_F^r$ by Hadamard's inequality. ∎

*Check:* $T=\mathrm{diag}(1,2)$, $\lambda=1$: only the prime two contributes, $\log(4/3)<\tfrac12\log5$; the entries have no common divisor, so the content alone misses this loss. Tensors on more sites have no such normal form.

#### The equations of chapter 2, with their domains and conditions

| Relation | Domain |
|---|---|
| $\sum_p\lambda v_p(m)\log p=\lambda\log m$ | positive integers |
| $\mathbb Z[a_1,\dots,a_s]$ finitely generated $\iff$ all $a_i$ integral | commutative rings |
| $\sum_vn_v\log\lvert x\rvert_v=0$ | number fields |
| $\sum_p(H-P_{p,\lambda})\le\lambda\log\lVert T\rVert_F$ | integer matrices |

#### Conditions and open points of chapter 2

**Conditional results.** None.

**Representability alone.** C3 is a condition of eligibility of the coefficients. Normalization, placement and norms are separate choices.

**Missing steps.** The scalar balance does not give the comparison for tensors on more than two sites (Appendix A.2 (The scalar and the tensor) and the remark after ATG.02.T05).

### A.3 Recurrence of states and of observations

**Original forms used.** A0 and A1 (I.02.F01, I.02.F02).

**Results used.** I.20.X01, I.08.C01, I.08.X02, I.13.C01, I.21.C02, I.11.T01; II.10.C06; ATG.01.T02, ATG.12.T03, ATG.13.D01, ATG.13.K01, ATG.13.T01, ATG.13.T02, ATG.14.K03, ATG.17.X01. The statements ATG.03.T03, ATG.03.T11, ATG.03.C02, ATG.03.C03, ATG.03.C08 and ATG.03.P01 use definitions and results of chapters 12 to 14 and 17, which use no statement of this chapter; they can be read after those chapters.

**Choices introduced in this chapter.** (i) One operation $\Phi$ and a selected reading $O$. (ii) For ATG.03.T03 the additional equality of two block sums. (iii) For ATG.03.C04, ATG.03.C01 and ATG.03.C05 the accounting of energy and entropy of standard thermodynamics, used as accounting. (iv) For ATG.03.C06 two channels with two levels each, the coupling $\hbar\omega\sigma_x$ on the space of one excitation ($\hbar$ the value of the action constant $a$ in this model), and two readings named there. The constant $c$ of ATG.03.C01 is the constant of a branch. The statements of class C of this chapter hold in the model each of them names.

**Notation.** $y\sim_Oz$ when $O(\Phi^jy)=O(\Phi^jz)$ for all $j\ge0$. $L(\lambda)=H-P_\lambda$ the loss of a fixed tensor at a fixed sample. $\theta=\omega t$, $p=\cos^2\theta$.

**Known results.** The balance of energy and of entropy of a cycle, with the entropy produced non-negative, is classical thermodynamics, see Callen (1985). The relative entropy of a path against its reverse as a measure of irreversibility is that of Schnakenberg (1976). The sign of a two-component vector after one turn and the oscillation of an excitation between two coupled levels are standard, see Sakurai and Napolitano (2021). The approximation of a real number by fractions used in ATG.03.T07 is the theorem of Dirichlet, see Hardy and Wright (2008).

#### Return of a state, of a reading, of a distribution

**ATG.03.T01 (Theorem, the criteria of recurrence; formal in part).** (1) The whole later sequence of the reading repeats after $N$ steps exactly when $\Phi^Nx\sim_Ox$. (2) If the reading descends, $O\Phi=\bar\Phi O$, one return $O(\Phi^Nx)=O(x)$ gives $O(\Phi^{N+j}x)=O(\Phi^jx)$ for all $j$. (3) If $O$ is injective on the points concerned, a return of the reading is a return of the state. (4) A distribution $\mu$ returns after $N$ steps when $(\Phi^N)_*\mu=\mu$, that is $\mu\big((\Phi^N)^{-1}A\big)=\mu(A)$ for every measurable $A$; the whole later sequence of distributions then repeats, since $(\Phi^{N+j})_*\mu=(\Phi^j)_*(\Phi^N)_*\mu$, and no single state need return (a cyclic permutation keeps the uniform law). *(Formal: `reading_iterate_of_descent`, `return_repeats_of_descent`, `state_return_of_injective`; `distribution_returns`, `cyclic_permutation_keeps_uniform`, for (4); part (1) is the definition of the equivalence and has no formal statement of its own.)*

For a semigroup in continuous time all $t\ge0$ replace $j$. With external driving, the phase of the controller, memory and the variables of the environment that are needed belong to the state, so that the rule of the next step is fixed. No inverse is needed. Without descent one return of the reading need not repeat: on a cycle of three states with the readings $0,0,1$ the first two readings agree and the next two differ.

*Relation to A0.* When $O\circ\Phi^N$ and $O$ are distinct maps, their equality at $x$ is an instance of A0; identical maps do not meet the requirement of distinctness. *Relation to A1.* The two-step relation of ATG.01.T02 allows growth, decay and oscillation: for a complex multiplier $z$, $G_n=z^n$ returns exactly when $z^N=1$ for some positive $N$; modulus one keeps the size, and an angle that is an irrational fraction of a turn gives no exact return. When the terms have different tensor degrees they lie in different spaces, and a common reading has to be defined first.

**ATG.03.T02 (Theorem, the obstruction from monotonicity; formal).** If $V(\Phi x)\ge V(x)$ at every step, then $V$ is constant on a closed orbit. If $V(\Phi x)>V(x)$ at every step, there is no closed orbit. *(Formal: `monotone_cycle_constant`, `no_cycle_of_strict_increase`.)*

This applies to a cumulative production of entropy, a loss in one direction and a record that is not erased. If a reading returns while $V$ rises, the reading omits part of the state.

**ATG.03.T10 (Theorem, a reading that returns while another has increased; formal).** Let $F(\Phi^Nx)=F(x)$ and $G(\Phi^Nx)>G(x)$ for two readings $F$, $G$. Then $\Phi^Nx\ne x$, and $G$ is not a function of $F$ on any set that contains $x$ and $\Phi^Nx$. If moreover $G(\Phi y)\ge G(y)$ for every $y$, then $\Phi^mx\ne x$ for every $m\ge1$. *(Formal: `returning_reading_not_state`, `no_return_after_increase`.)*

*Proof.* Equal states, or a factorization of $G$ through $F$, would give equal values of $G$. If $\Phi^mx=x$ with $m\ge1$, then $\Phi^{mN}x=x$ and, $G$ being non-decreasing along the orbit, $G(x)=G(\Phi^{mN}x)\ge G(\Phi^Nx)>G(x)$. ∎

If $F$ descends, then by ATG.03.T01 (2) the whole sequence of $F$ has the period $N$, while the state has not returned at $N$ and, if $G$ never decreases, does not return at all: a state space that includes a cumulative record has no return once the record has increased, and the statement concerns the state space specified.

#### A combinatorial cycle

**ATG.03.X01 (Example, from two discrete pairs to a circle; formal in part).** Take $U=\{A,B\}$ and $D=\{0,\infty\}$ as two pairs labelled by their role, and all four formal pairs as the edges of the bipartite graph on them, oriented from $U$ to $D$. This construction gives no meaning to $0G$ or to $\infty G$.

(1) *The combinatorial cycle.* With $e_{ud}=e_u\otimes e_d$ for the edge from $u$ to $d$ and $\partial e_{ud}=e_d-e_u$, the chain $Z=(e_A-e_B)\otimes(e_0-e_\infty)$ has $\partial Z=0$, and four edges minus four vertices plus one gives one independent cycle.

(2) *Cancellation in a common reading.* A0 gives $(\widetilde F_G\otimes1)Z=0$ for the linear extension of $F_G(u)=uG$: a formal cycle that is not zero can have image zero.

(3) *The continuous completion.* Keep only the combinations across the two pairs, allow on each edge the points that divide it in the ratio $m:n$ of positive integers, compatible under refinement, and complete in the metric of shortest paths. Four closed intervals joined end to end give the join of two pairs of points, which is a circle; with edges of length one, the translation $[r]\mapsto[r+t]$ on $\mathbb R/4\mathbb Z$ is a continuous rotation.

(4) *Another completion.* Allowing arbitrary mixtures of all four labels gives the filled simplex of dimension three, in which the loop contracts.

*(Formal: `bipartite_cycle_boundary`, `bipartite_cycle_cancels`, for the boundary in (1) and for (2); the count of independent cycles by program Q03.)*

Two extreme labels therefore do not determine one continuous geometry: the combinations admitted, the subdivision of the edges and the completion determine whether a circle arises. Neither construction makes matter move along the edges.

#### A closed curve from an equality of block sums

In the plane of C2 let two end points $A,B$ be at distance $D>0$ and let a third point $P$ have distances $a$, $b$ to them, with $W=(a+b+D)/2$. Require in addition that the block sum of the two wires of two values $AP$ and $PB$ have the value of the block sum of a unit and the wire $AB$, all padded to the three points; when $P$ is one of the end points the wire on the coincident sites is a label on a single site, whose weight is zero (ATG.13.D01). With the evaluations of ATG.13.K01, the law of block sums of chapter 12 (after ATG.12.T03) and the weight of ATG.13.T01, in binary logarithms,

$$
2^{a/W}+2^{b/W}=1+2^{D/W}.
$$

That this equation expresses the equality of the two block sums rests on ATG.13.K01; ATG.03.T03 and ATG.03.T11 concern the curve that it defines and do not use the cited theorem.

**ATG.03.T03 (Theorem, the level curve; formal in part).** With $u=a+b\ge D$, $v=a-b\in[-D,D]$ and $f(u,v)=2^{(u+v)/(u+D)}+2^{(u-v)/(u+D)}-1-2^{2D/(u+D)}$: (1) $f(D,v)\le0$, with equality only at $v=\pm D$; (2) $f$ increases strictly in $u$ on $u\ge D$ and tends to $2$; (3) hence for each $v$ there is exactly one root $u(v)$, continuous, equal to $D$ at the two ends and larger in between; (4) the solutions form two arcs $y=\pm\sqrt{(u(v)^2-D^2)(D^2-v^2)}/(2D)$, $x=(D^2+u(v)v)/(2D)$, that meet only at the end points: a closed curve homeomorphic to a circle. For $D=1$, $v=0$: $u\approx1.15791748$ and $|y|\approx0.29187878<1/2$, so the curve is not a circle. *(Formal: `two_pow_sum_le_three`, `level_at_D_nonpos`, `level_at_D_neg`, `level_strictMono`, `level_pos_far`, `level_root_existsUnique`, `level_at_D_eq_zero_iff`; the equation of the curve from the evaluations, the limit in (2), the continuity of the root, the two arcs and the homeomorphism by hand. Program Q03.)*

*Proof.* (1) At $u=D$ the exponents are $x$, $1-x$ and $1$ with $x\in[0,1]$, and $2^x+2^{1-x}\le3$ because $(2^x-1)(2^x-2)\le0$. (2) The first two exponents have the derivatives $(D\mp v)/(u+D)^2\ge0$ in $u$, and the last decreases strictly. (3) The intermediate value theorem and (2). (4) Each point of the curve determines $v$; a continuous bijection of a compact space onto a Hausdorff space is a homeomorphism. ∎

The closure comes from the additional equality and from keeping all its solutions. It gives no direction of motion, no rate and no source of energy, and it does not use $0G=\infty G$.

**ATG.03.T11 (Theorem, the quotient of the level curve by the distance readings; formal in part).** On the curve of ATG.03.T03 the pair of distances $(a,b)$ has the same value at the two points of equal $v$, and the quotient of the curve by this identification is homeomorphic to the interval $[-D,D]$. With an orientation of the plane fixed and $A=(0,0)$, $B=(D,0)$, the distances together with the signed area of the parallelogram, $\det(B-A,P-A)=Dy$, determine the point: $x=(D^2+a^2-b^2)/(2D)$ and $y$ from the area. *(Formal: `position_from_distances`, `signed_area`; the homeomorphism by hand.)*

*Proof.* $v=a-b$ is constant on each class, and $u(v)$ gives back $a=(u+v)/2$, $b=(u-v)/2$; the induced map is a continuous bijection of a compact quotient onto a Hausdorff interval. ∎

The locus is homeomorphic to a circle and its image under the two distance readings is an interval: the topology of the configurations is not that of the readings.

**ATG.03.X03 (Example, four loci of one form of equality; formal).** With the reading the identity, $A(x,y)=0$ and $B(x,y)$ equal in turn to $1$, $x^2+y^2$, $y$ and $x^2+y^2-1$, the set on which the two outcomes agree is empty, a point, a line and a circle. The form of the equality does not select the locus; the actions do. *(Formal: `locus_examples`.)*

#### Energy: return, circulation and work

**ATG.03.C04 (Conditional theorem, the balance of stores, for stores that exchange energy by directed flows; formal).** For finitely many stores $E_i$ with directed flows $J_{ij}$ and external powers $P_i$, $\dot E_i=\sum_j(J_{ji}-J_{ij})+P_i$ gives $\dot E_{\rm tot}=\sum_iP_i$. *(Formal: `internal_flows_cancel`; `rate_of_total_energy`, the rate of the total energy; `steady_circulation`, the example of the circulation below; `periodic_exchange_no_net_transfer`, the periodic exchange, by the example of two stores with the flow $J_0\sin\omega t$; `closed_substance_cycle`; `no_net_power_when_stores_return`, the last sentence below. Program Q03.)*

A constant flow $J>0$ along $1\to2\to3\to1$ with no other flow and no external power leaves every store stationary while each edge carries $J\tau$ in a time $\tau$: continuity allows it, and the laws of transport and dissipation decide whether it lasts. Conversely two channels can exchange energy periodically with no net transfer in a period. Stored amounts and directed currents together tell the cases apart. For a closed working substance with no other channel, $\Delta U=Q-W$, with $U$ the internal energy, $Q$ the heat received and $W$ here the work done; a cycle with $\Delta U=0$ gives $W=Q$. If device, environment and all stores return, the external powers being continuous in time, and there is no net input, there is no positive net output.

#### Mass and energy on a branch

**ATG.03.C01 (Conditional theorem, a cycle of mass and energy on the square-root branch; restates I.08.C01; formal in part).** With one calibration $a$, one reference $C$ and the branch $\omega(k)=\sqrt{\Omega^2+c^2k^2}$, $\Omega>0$, $c>0$ as in I.08.C01, along one direction of the wave number: $m=a/\omega''(0)=a\Omega/c^2$ and $E_{\rm rest}=C+a\Omega=C+mc^2$. For fixed $c$ and $C$ a subsystem that passes from a higher to a lower rest configuration has $\Delta m=\Delta E_{\rm rest}/c^2$. In general, between two branches,

$$
E'_{\rm rest}-E_{\rm rest}=(C'-C)+c^2(m'-m)+m'(c'-c)(c'+c).
$$

*(Formal: the inertia and the rest energy, `inertia_at_rest`, `sqrt_branch_mass`, `rest_energy_with_reference`; the relation of the two differences for fixed $c$ and $C$, `mass_difference_from_readings`; the change between two branches, `rest_energy_change`. By hand: the accounting of the cycle in the next paragraph.)*

At fixed $c$ and $C$, for the first mass reading to return in the second half of a cycle, an energy equal to the decrease must be supplied and a coupling must restore $\Omega$; where the receiver is the only source, the released energy must stay available there. With all other stores and the interaction in $E_{\rm other}$ and no external input, $\Delta E_{\rm rest}+\Delta E_{\rm other}=0$. Once the rest energy is counted, adding $mc^2$ again counts it twice. Here $c$ is the constant of the branch.

**ATG.03.X02 (Counterexample, a periodic rest energy with constant inertia; restates I.08.X02; formal).** In the branch $a\omega=bk^2+V$ with $a\ne0$, $b\ne0$ the inertia is $a^2/(2b)$ whatever $V$: varying $V$ periodically at fixed $a$, $b$ gives a periodic rest energy with unchanged inertia. A cycle of the frequency alone does not separate the three contributions above; the intercept and the curvature of the dispersion both have to be measured. *(Formal: `rest_level_carries_no_mass`; `periodic_level_constant_inertia`, for a level that varies periodically.)*

#### Entropy

**ATG.03.C05 (Conditional theorem, cycles of entropy, in the accounting of thermodynamics and in the model of I.13.C01; restates I.13.C01 in its second part; formal).** (1) With heat counted positive inwards, reservoirs at temperatures $T_j>0$ and $\Sigma\ge0$ the entropy produced, $\Delta S_{\rm sys}=\sum_j\int\delta Q_j/T_j+\Sigma$; for a working substance that returns, the entropy exported equals $\Sigma$. Example: $600$ J absorbed at $600$ K and $400$ J given off at $300$ K give $200$ J of work and $1/3$ J/K to the reservoirs. (2) In the model of I.13.C01 (fixed levels, one reservoir, every rate positive and constant in time, detailed balance) a distribution that is exactly periodic is the equilibrium throughout. *(Formal: `two_reservoir_example`, `entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `zero_production_iff_gibbs`, `production_is_entropy_rate_minus_heat`; `rate_zero_of_periodic`, `periodic_distribution_is_gibbs`, for (2) with positive weights; `detailed_balance_log_form`, the logarithmic form of the balance, in which these declarations take it; `exported_entropy_of_cycle`, the accounting in (1); `periodic_distribution_positive`, `periodic_distribution_is_equilibrium`, for (2) with weights only supposed not negative. Program Q03.)*

*Proof of (2).* The weights are positive at every time: a weight that vanished at some time would have its least value there, hence the rate zero, while its rate would be the sum of the other weights, each times a positive rate, which is positive because the weights add to one. Over a period $\Delta S=0$ and, the levels being fixed, $\oint\delta Q=\sum_iE_i\Delta p_i=0$. The rate $\dot S-\beta\dot Q\ge0$ integrates to zero, so it vanishes at every time, which holds only at the Gibbs weights. ∎

Driven levels, several reservoirs and isolated components change the premises; for several reservoirs the production of entropy is that of II.10.C06.

#### Scale

The scale state $s$ of the theory need not be the logarithm of a ratio of lengths; its independence is tested by I.11.T01. Four phenomena are to be kept apart:

<!-- caption: Four phenomena of scale -->

| Phenomenon | Criterion | What follows |
|---|---|---|
| the scale returns in time | $s(t+\tau)=s(t)$ | going back along a line of scales suffices |
| a reading repeats across scales | $F(s+\sigma)=F(s)$ | one reading repeats under a translation of the scale |
| a closed scale coordinate | the states identify $s\sim s+\sigma$ | every admitted reading and operation respects the identification |
| a transformation left over on a loop of scales | the controls return and the transported state does not | dependence on the path, in a phase, a direction or a memory |

Three changes are to be kept apart: a probe can vary its scale at a fixed tensor and sample; a tensor can evolve in time; a change of the encoding can change the lattice. The monotonicity cited in ATG.14.K03 concerns only the first of these.

**ATG.03.T09 (Theorem, a monotone function with a multiplicative period is constant; formal).** Let $L$ be non-decreasing on the positive reals and $L(q\lambda)=L(\lambda)$ for all $\lambda>0$ and one $q>1$. Then $L$ is constant. If moreover $0\le L(\lambda)\le\lambda h$ for all $\lambda>0$, then $L=0$. *(Formal: `scale_period_constant`, `scale_period_zero`.)*

*Proof.* For $0<a<b$ choose $n$ with $q^na\ge b$: $L(a)\le L(b)\le L(q^na)=L(a)$. A constant bounded by $\lambda h$ for all $\lambda$ is zero. ∎

**ATG.03.C02 (Conditional theorem, no period of the loss under dilation, on ATG.14.K03; formal in part).** For a fixed integral placed tensor and a fixed sample, a loss that repeats under a dilation by $q>1$ at every positive scale is constant; the sum over the primes of the expected losses, if it repeats, is zero. If the choice $\lambda=e^s$ is made, a shift of $s$ by $\sigma$ is the dilation by $q=e^\sigma$. *(Formal: `scale_period_constant`, `scale_period_zero`, through ATG.03.T09.)*

*Proof.* By ATG.14.K03 the loss is non-decreasing, and the sum of the expected losses lies between $0$ and $\lambda h_\infty(T)$; apply ATG.03.T09. ∎

For one sample the conclusion is constancy; that the constant is zero needs, in addition, that the loss of that sample tends to zero with the scale, for which a finite initial slope $\lim_{\lambda\downarrow0}L(\lambda)/\lambda$ is sufficient, since the bound on the expectation excludes a positive constant only almost surely. A non-constant loss of one tensor cannot repeat exactly under a dilation. What remains possible: the scale going back in time, a reading of direction or phase, or a tensor that itself changes with the scale; the last two need further dynamics. On a scale coordinate that is itself closed, every single-valued reading has to respect the closure.

**ATG.03.C03 (Conditional theorem, a bound between two scales, on ATG.14.K03; restates I.21.C02; formal).** Let the loss be integrable at each scale, non-negative and non-decreasing in the scale, with $L(\lambda)/\lambda$ non-increasing and the sum over the primes of its expectations at most $\lambda h_\infty(T)$, as ATG.14.K03 gives. For $0<a<b$ and the same samples: $0\le L(b)-L(a)\le\frac{b-a}aL(a)$ and $\sum_p\mathbb E|L(b)-L(a)|\le(b-a)h_\infty(T)$, the primes and the samples being taken together as one measure space. *(Formal: `pointwise_scale_change`, `mean_scale_change`.)*

If the nearest measured scale is within $\delta$ of the target, the total mean absolute error of using it is at most $\delta h_\infty(T)$ plus the error of measurement there (by hand, from ATG.03.C03). Measurements at a dense set of scales determine the curve in the mean; finitely many give a band. This is no identification of discrete and continuous systems.

#### Phase, a two-component vector, transport

**ATG.03.T06 (Theorem, three returns that differ; formal).** (1) If $\psi(\tau)=e^{i\phi}\psi(0)$ the density matrix has returned; if one of two coherent paths alone acquires the phase, the probability of recombination with equal weights is $(1+\cos\phi)/2$. (2) In the representation $U(\theta)=\mathrm{diag}(e^{-i\theta/2},e^{i\theta/2})$, $U(2\pi)=-1$ and $U(4\pi)=1$: the return of the vector differs from the return of the ray. (3) For transports $A$, $B$ with inverse return paths round a rectangle, the total $B^{-1}A^{-1}BA$ is the identity exactly when $AB=BA$. *(Formal: `density_matrix_phase`, `interference_probability`, `two_component_turn`, `commutator_trivial_iff`.)*

The representation in (2) is a specified one; neither form nor C2 selects it, and the distances of ATG.13.T02 do not count one turn against two. A geometric value that is unchanged by scalars does not recover a common phase of the tensor; whether it reads a relative phase depends on the encoding, and for the diagonal encoding of ATG.03.C06 it does not. In the deformation readings of the theory the reading $F^{\mathsf T}F$ of a deformation gradient $F$ is unchanged by an orthogonal factor on the left: a marker of the material can have turned while the reading of the shape has returned. Without a law of transport no phase and no moment follows from (3).

#### Currents, information, hysteresis, several periods

**ATG.03.T07 (Theorem, returns that hide a direction; formal).** (1) On a ring of three states with probabilities $p$ forwards and $q$ backwards, $p,q>0$, $p+q<1$, the uniform law is stationary with the current $(p-q)/3$ on each edge, and the relative entropy of a step against its reverse is $(p-q)\log(p/q)\ge0$, zero only for $p=q$. (2) For $x=X\cos t$, $y=Y\cos(t-\phi)$: $\oint y\,dx=-\pi XY\sin\phi$. (3) Two non-zero frequencies have a common positive period exactly when their ratio is rational; for an irrational ratio there are returns as close as wished and no exact period. *(Formal: `ring_stationary`, `ring_current`, `ring_relative_entropy`, `path_asymmetry_nonneg`, `hysteresis_area`, `common_period_iff_rational`, `near_returns`, `near_common_returns`. Program Q03.)*

In (1) the entropy of the distribution is constant while the paths have a direction; its reading as dissipation needs local detailed balance and a model of the reservoir. Two fair bits can be independent or equal with the same local laws, with mutual information zero or one bit: a local return does not certify a joint return, and a device can run periodically while it writes into fresh memory at every run. In (2) the area is a signed work only for conjugate quantities calibrated as such. In (3) repeated peaks at finite precision do not certify a common period.

#### A model with three periods

**ATG.03.C06 (Conditional theorem, the two-channel model; formal).** On the space spanned by $|10\rangle$, $|01\rangle$ let $\mathcal H=E_*+\hbar\omega\sigma_x$ with $\omega>0$, $E_*\ne0$ and $\sigma_x$ the exchange of $|10\rangle$ and $|01\rangle$, and remove the common phase. With $X=-i\omega\sigma_x$ and the start $|10\rangle$:

$$
\dot\psi=X\psi,\qquad X^2=-\omega^2,\qquad\ddot\psi=-\omega^2\psi,\qquad\psi(t)=\cos(\omega t)|10\rangle-i\sin(\omega t)|01\rangle .
$$

(1) Differentiation and multiplication by $X$ are different maps that agree on this solution: an instance of A0; A1 is here $X^2=K$ with $K=-\omega^2$, the second-order equation. (2) $E_A=E_*p$, $E_B=E_*(1-p)$, $J_{A\to B}=-\dot E_A=E_*\omega\sin2\theta$; $S_A=S_B=-p\log p-(1-p)\log(1-p)$, $S_{AB}=0$. (3) The least positive period of the local entropy is $\pi/(2\omega)$; that of the local energy and of the ray is $\pi/\omega$; that of the vector is $2\pi/\omega$. (4) For the encoding $\mathrm{diag}(1,2)$ of the state at $\tan\theta=2$ the loss at the prime two is $\log\frac{2}{1+2^{-\lambda}}$: it increases strictly with the scale and lies between $0$ and $\log2$. *(Formal: `two_channel_components`, `two_channel_first_order`, `energy_current`, `occupation_quarter_turn`, `occupation_half_turn`, `binary_entropy_symm`, `entropy_quarter_period`, `occupation_least_period`, `entropy_least_period`, `vector_least_period`, `vector_full_turn`, `loss_two_strictMono`, `loss_two_bounds`; `ray_least_period`, that the ray returns after $\pi/\omega$ and that no smaller step multiplies the whole solution by one factor; `ray_no_earlier_return`, the same for a factor that depends on the time; `two_channel_reduced_states`, the reduced states and their entropy; `two_channel_joint_state_pure`, $S_{AB}=0$; `loss_of_diag_one_two`, the loss of the encoding; `differentiation_ne_multiplication`, that the two maps of (1) agree on the solution and differ on a constant vector. Program Q03.)*

The negative square comes from the chosen coupling; a positive square would give exponential growth: this is the input that selects oscillation. The time $t$ of the model is not the count $n$ of chapter 1.

<!-- caption: Occupation, energies and local entropy at five angles -->

| $\theta$ | $E_A/E_*$ | $E_B/E_*$ | $S_A$ |
|---|---|---|---|
| $0$ | $1$ | $0$ | $0$ |
| $\pi/4$ | $1/2$ | $1/2$ | $\log2$ |
| $\pi/2$ | $0$ | $1$ | $0$ |
| $3\pi/4$ | $1/2$ | $1/2$ | $\log2$ |
| $\pi$ | $1$ | $0$ | $0$ |

The entries are expectations in the state of the model at the angle named, read in the channel named; $S_{AB}=0$ in (2) is the entropy of the two channels taken together in that state. A zero in the table is a zero of such a reading in the sense of I.20.X01: at $\theta=\pi/2$, $E_A/E_*=\cos^2\theta$ vanishes together with its first derivative, and its second derivative with respect to $\theta$ equals $2$. The tabulated values are values of the solution at the angles named; a measured reading is a mean over an interval of time and a region of space and differs from the tabulated value by at most the variation of the solution over them. At $\pi/4$ and $3\pi/4$ the tabulated readings agree and the currents are opposite; adding $J$ tells the two passages apart. *Two further readings, as assumptions.* If the two levels of channel $A$ are the rest configurations of two square-root branches with one $a$, one $C$ and one $c$, separated by $E_*$, its expected excess of mass is $E_A/c^2$ (ATG.03.C01). A detector of scale that depends on the occupation, $s=s_0+\alpha(2p-1)$, is a function of $p$ and gives no independent dimension of scale. The model has no law of scattering for the creation or annihilation of particles.

*With C1 to C3.* C1 gives a matrix of coefficients at two sites, $\mathrm{diag}(\cos\theta,\sin\theta)$ after a fixed permutation and convention of phase. At unit separation the geometric value is the logarithm of the rank: $\log2$ when both entries are non-zero and $0$ otherwise. The local entropy varies continuously, with a continuous first derivative, while this reading jumps: a continuous evolution of the state need not make every reading of the tensor continuous. At $\theta=\pi/4$ take the integral representative $I_2$, and at $\tan\theta=2$ take $\mathrm{diag}(1,2)$; C3 is applied to these two encodings only. They have the same rank and the losses at two

$$
L_2^{(1)}(\lambda)=0,\qquad L_2^{(2)}(\lambda)=\log\frac{2}{1+2^{-\lambda}},\qquad\frac{dL_2^{(2)}}{d\lambda}=\frac{\log2}{1+2^\lambda}>0 .
$$

The derivative is by hand; the two losses, and that the second increases, are formal (`loss_of_diag_one_two`, `loss_two_strictMono`). Equal geometric readings thus allow different arithmetic responses. With the second encoding and the scale driven as $\lambda(t)=\exp(\alpha\cos2\omega t)$ the loss repeats in time; along a sweep of $\lambda$ that only increases it increases strictly towards $\log2$. The two protocols separate a return driven in time from a period of the scale. Amplitudes at a general time are not algebraic integers, and clearing denominators anew at each time does not define an evolution.

**ATG.03.C07 (Conditional theorem, the phase from imbalance and current, and a third channel; part (1) in the model of ATG.03.C06; formal).** (1) The readings $z=(E_A-E_B)/E_*$ and $j=J_{A\to B}/(E_*\omega)$ of that model are $z=\cos2\theta$, $j=\sin2\theta$, with $z^2+j^2=1$; together they determine $2\theta$ modulo $2\pi$, while $z$ alone leaves two passages at each interior value. (2) If three readings calibrated beforehand satisfy $z=\cos\phi$, $j=\sin\phi$ and $r=\cos(\phi+\delta)$ with a fixed offset $\delta$, then $r=z\cos\delta-j\sin\delta$; and if measured values $\hat z$, $\hat j$, $\hat r$ are within $\varepsilon_z$, $\varepsilon_j$, $\varepsilon_r$ of these and $\hat\delta$ within $\varepsilon_\delta$ of $\delta$, then
$$
|\hat r-\hat z\cos\hat\delta+\hat j\sin\hat\delta|\le\varepsilon_r+\varepsilon_z|\cos\hat\delta|+\varepsilon_j|\sin\hat\delta|+\varepsilon_\delta .
$$
*(Formal: `imbalance_and_current`, `shared_phase_identity`, `shared_phase_residual`, for the identities and the bound; `energy_current`, for the current of the model; `phase_from_imbalance_and_current`, that the pair determines the phase and $z$ alone leaves $\phi$ and $-\phi$.)*

*Proof.* (1) $E_A-E_B=E_*(2p-1)$ and ATG.03.C06 (2). (2) The addition formula; for the bound, $\hat z\cos\hat\delta-\hat j\sin\hat\delta$ differs from $\cos(\phi+\hat\delta)$ by at most $\varepsilon_z|\cos\hat\delta|+\varepsilon_j|\sin\hat\delta|$, and $|\cos(\phi+\delta)-\cos(\phi+\hat\delta)|\le|\delta-\hat\delta|$. ∎

The local entropy depends on $|z|$ only, which is why its period is half that of $z$. A third reading computed from $z$ and $j$ tests only the consistency of the computation; a channel read by a separate instrument and withheld from the calibration tests the relation, and a residual above the bound contradicts the common phase, the calibration or the bounds of error. Whether the readings of a family of systems share one phase in this sense is not derived here.

#### Tests of a physical recurrence

**ATG.03.P01 (Proposition, five tests; a list assembled from the statements it cites).**

1. *Say what returns.* Record controls, local and joint readings, coherent references and external storage separately, and fix the equivalence of observations before the outcome is examined (ATG.03.T01).
2. *Test the operation.* If only a total is kept, test whether preparations with equal totals stay equal after the same intervention; if not, add phase, direction of current or memory (ATG.17.X01, ATG.03.T07).
3. *Test C1 to C3.* Test the local labels and restrictions, the array of distances (ATG.13.T02), the lattice of coefficients and the units. Geometric conclusions can survive a failure of C3. A numerical rank does not certify an exact rank.
4. *Separate the controls.* Compare sweeps of the scale forwards and backwards with an evolution in time at fixed scale; with placement, encoding and law of the samples fixed, a departure of the loss from monotonicity that exceeds the uncertainty speaks against the correspondence or the model (ATG.14.K03, ATG.03.C02). To compare a recurrence in the scale with one in time, hold encoding and samples fixed and first increase the scale monotonically, then vary the scale of the probe periodically; if a period appears in the second protocol only, the contribution of the drive itself has to be tested.
5. *Account for a whole cycle.* List heat, work, matter, records, exported entropy and geometric transport, each on its own (ATG.03.C04, ATG.03.C05, ATG.03.T06). Finitely many observations support a return within the stated tolerance and class of tests only.

#### A part of the cycle that is not observed

**ATG.03.C08 (Conditional theorem, what a hidden part must take up, on ATG.13.K01 and ATG.14.K03; formal in part).** Let $n$ runs of a two-step process have the records $A$ and $B$ in two ways of carrying it out, with an unobserved part that begins as $U$ and ends as $V$, all non-zero integral tensors placed on the same sites, and let

$$
U\otimes A^{\otimes n}\simeq V\otimes B^{\otimes n}
$$

by permutations of the bases at the sites and regroupings, which preserve every evaluation. Let $h_\infty(U)\le a$ and $h_\infty(V)\le b$. With $L_{p,\lambda}(T)=\mathbb E_{\lambda,p}[H(T)-P_\lambda(T)]$ and $d_{p,\lambda}=L_{p,\lambda}(A)-L_{p,\lambda}(B)$, for every finite set of primes $p$ and a scale $\lambda_p>0$ chosen for each,

$$
n\sum_p\frac{\max(d_{p,\lambda_p},0)}{\lambda_p}\le b,\qquad n\sum_p\frac{\max(-d_{p,\lambda_p},0)}{\lambda_p}\le a .
$$

If, for one functional $H$ of ATG.13.K01, the planar values of $U$ and $V$ lie in $[0,c]$, then $n\,|H(A)-H(B)|\le c$ for this $H$, which need not be that of the losses. *(Formal: `separate_scales`, `hidden_part_bound`, with the properties of the losses as hypotheses; `hidden_part_planar_bound`, the planar inequality; `balance_of_additive_value`, `hidden_part_bound_of_additive`, the balance on the two sides and the two inequalities, from the additivity on products.)*

*Proof.* Losses and planar values add on products and are the same on both sides, so $L(U)+nL(A)=L(V)+nL(B)$ at each prime and scale. The losses are not negative; hence $n\max(d,0)\le L(V)$ and $n\max(-d,0)\le L(U)$. By ATG.14.K03 the sum over the primes of $L_{p,\lambda}(V)$ is at most $\lambda h_\infty(V)$ at one common scale, and $L_{p,\lambda}/\lambda$ does not increase with $\lambda$; so the sum of $L_{p,\lambda_p}(V)/\lambda_p$ is at most the sum at the smallest of the scales, that is at most $b$. The planar bound is the same equality for $H$. ∎

So a process whose observed labels all return can be excluded from going on for ever with a bounded hidden part: a difference $d\ne0$ at one prime and one scale bounds $n$. This is the use of the full comparison, at all primes with separate scales, for a cycle.

*An example in which the limits of small and of large scale do not decide and every scale between them does.* On three sites that are not on a line, with half-perimeter $w$, let $D(c)=\sum_ic_i\,e_i\otimes e_i\otimes e_i$. For integers $c_i$, with the law of block sums, of the same width $w$ for $H$ and for every local functional, the normalization of shared labels and the rule of scalars (chapters 12 and 14), $H=w\log k$ for $k$ non-zero terms, and for every sample, hence also in the mean,

$$
L_{p,\lambda}(D(c))=w\log\frac{k}{\sum_ip^{-\lambda v_p(c_i)/w}} .
$$

For $A=D(1,2,32)$ and $B=D(1,8,8)$ the planar values, the slopes $2\log2$ at small scale, and the limits of $L/\lambda$ at large scale (zero) agree at the prime two. At $\lambda=w$ the sums are $49/32$ and $40/32$, so $d=-w\log\frac{49}{40}$ (at any scale, with $x=2^{-\lambda/w}$, the sums differ by $x(1-x^2)^2>0$), and $n\log\frac{49}{40}\le a$: with $h_\infty(U)\le a$ there are at most $a/\log\frac{49}{40}$ runs. *(Formal: `two_diagonal_tensors_example`, the sums at every scale and the difference at $\lambda=w$; `loss_of_diagonal_tensor`, `loss_of_three_terms`, the formula of the loss, from the law of block sums and the values on the single terms; `diagonal_example_small_and_large_scale`, the slopes and the limits, from this formula. By hand: the sign of $d$ at every scale, from that of the difference of the sums, and the bound on the number of runs, the case of one prime of the inequality. The numbers also by program Q06.)*

*Standing.* That a physical process has such integral records and such an equivalence is a strong assumption, made here and not derived; currents or resistances do not show it. The laws of ATG.14.K03 are given by an existence theorem, so that for general tensors bounds valid for every admissible law are needed. The statement does not apply to the superconducting states of chapter 5 without such records.

#### The equations of chapter 3, with their domains and conditions

| Relation | Domain |
|---|---|
| $O(\Phi^{N+j}x)=O(\Phi^jx)$ from one return | a reading that descends |
| $V$ constant on a closed orbit | $V$ non-decreasing in a step |
| $2^{a/W}+2^{b/W}=1+2^{D/W}$ | C2 with the additional equality |
| $L(q\lambda)=L(\lambda)\Rightarrow L$ constant | $L$ non-decreasing (ATG.03.T09); cited for the loss |
| periods $\pi/(2\omega)$, $\pi/\omega$, $2\pi/\omega$ | the two-channel model |

#### Conditions and open points of chapter 3

**Conditional results.** ATG.03.C01 on the branch; ATG.03.C02 and ATG.03.C03 on the cited properties of the loss; ATG.03.C04, ATG.03.C05, ATG.03.C06 and ATG.03.C07 in the models and under the calibrations they name; ATG.03.C08 on the cited comparison and the equivalence it names.

**Representability alone.** The model of ATG.03.C06 represents one excitation shared by two channels; its two further readings are assumptions.

**Missing steps.** A return has several levels, each with its own test; the correspondence with arithmetic tensor geometry supplies no general law of cycles. A physical prediction needs a mechanism of change and readings that can tell that mechanism from others.

### A.4 Electromagnetic evolution, charge and flux

**The word rotation.** A rotation is here an operator $J$ with $J^2=-1$ on a plane, and the family it generates. A turning of a body in space is one realization and is not presupposed. *Turning* is used for the change of a direction in space, or of a phase, by an angle.

**Original forms used.** A0 and A1 (I.02.F01, I.02.F02).

**Results used.** II.06.C01, II.06.T03, II.07.C01; ATG.02.T01, ATG.03.T01, ATG.03.X01, ATG.03.T06, ATG.03.T07, ATG.03.C06, ATG.03.T10.

**Premises of this chapter.** They are named where they are used, and no result of chapters 1 to 3 and 11 to 17 depends on them.

- *(R1)* The state of the free field at each wave vector $\mathbf k\ne0$ is a pair of vectors $\mathbf e,\mathbf b$ of the plane transverse to $\mathbf k$; the fields in space are real; the evolution is linear, of first order in the time, and the same at every place and at every time. A field that is uniform in space is not considered.
- *(R2)* The evolution is unchanged under the turnings of space and under the reflection $\mathbf r\mapsto-\mathbf r$, under which $\mathbf e$ changes its sign and $\mathbf b$ does not.
- *(R3)* One form $\frac12(\alpha_e|\mathbf e|^2+\alpha_b|\mathbf b|^2)$ with constants $\alpha_e,\alpha_b>0$ is conserved for every initial state.
- *(R4)* The rate of the evolution is of first degree under a change of scale $\mathbf k\mapsto r\mathbf k$, $r>0$.
- *(Z)* The phase of charged matter is a cycle: one turning of the phase, with the real parameter $s$, acts on all kinds of matter, on a kind of charge $q$ by $e^{2\pi isq/u}$ with one constant $u>0$, and the full turn $s=1$ acts as the identity on every kind. With $u$ every $u/k$, $k=1,2,\dots$, has the same property; the unit is therefore named in each application, and labels and losses are relative to it.
- *(N)*, *(W)* The comparisons between kinds of matter and the work of the sources, stated at ATG.04.C08 and ATG.04.C09.
- *(HC)* The response of a plane system to an enclosed flux, stated at ATG.04.C07.

**Notation.** $\mathbf E$, $\mathbf B$, $\epsilon_s$, $\kappa$, $c_{\rm EM}^2=1/(\epsilon_s\kappa)$ as in II.06. $\mathbf A_s$ the vector potential, $\mathbf B=\nabla\times\mathbf A_s$; $\mathbf C$ the density of the electric current. $J_{\mathbf k}\mathbf v=\mathbf k\times\mathbf v/|\mathbf k|$, the quarter turn of the transverse plane. $\hbar$ the action constant, $h=2\pi\hbar$, $e$ the charge of the proton. $v_p(n)$ the exponent of the prime $p$ in the integer $n$. For a flux $\Phi$ and a charge $q$: $\theta=q\Phi/\hbar$ and $\nu=\theta/2\pi=q\Phi/h$.

**Known results.** The complex field of ATG.04.T01 is that of Riemann and Silberstein, see Białynicki-Birula and Białynicka-Birula (2013). The effect of a flux on a charge outside it is that of Aharonov and Bohm (1959), and the periodicity in the enclosed flux is due to Byers and Yang (1961). That a closed group of phases gives charges that are multiples of a unit is due to Yang (1970). The argument with an inserted flux for the conductance is that of Laughlin (1981). The description of the response by an integer matrix is that of Wen and Zee (1992), and the analysis of such matrices prime by prime is in Cano et al. (2014). Other derivations of the free equations from symmetry are known. What is added here is the derivation from the set of conditions R1 to R4 (ATG.04.C01), the reading of flux periods as arithmetic losses (ATG.04.C06), the criterion for several kinds of matter (ATG.04.T05), and the place of all of them under the criteria of return of chapter 3. No earlier statement of ATG.04.C06 was found; this is a report on a limited search and no claim of priority.

#### The free field as one rotation

**ATG.04.T01 (Theorem, two fields in one rotation; formal in part).** With $\mathbf F=\sqrt{\epsilon_s}\,\mathbf E+i\,\mathbf B/\sqrt\kappa$ the two evolution equations of II.06.C01 without sources are the one relation

$$
i\,\partial_t\mathbf F=c_{\rm EM}\,\nabla\times\mathbf F .
$$

The rate and the curl are two distinct actions that agree on $\mathbf F$: an instance of A0. Applied twice, with $\nabla\cdot\mathbf F=0$, the relation gives $\partial_t^2\mathbf F=c_{\rm EM}^2\nabla^2\mathbf F$. *(Formal: `one_rotation_two_fields`, for the values of the fields, of their rates and of their curls at a point; `wave_equation_one_wave_vector`, the last equation for a field of one wave vector; for a general field by hand.)*

**ATG.04.C01 (Conditional theorem, from turning and reflection to the source-free equations; formal in part).** Under R1, R2 and R3 there is a real function $\beta$ of $|\mathbf k|$ with

$$
\dot{\mathbf e}=i\beta J_{\mathbf k}\mathbf b,\qquad\dot{\mathbf b}=-\frac{\alpha_e}{\alpha_b}\,i\beta J_{\mathbf k}\mathbf e .
$$

Under R4 also, $\beta=\beta_1|\mathbf k|$ with one constant $\beta_1$, and in space

$$
\partial_t\mathbf e=\beta_1\nabla\times\mathbf b,\qquad\partial_t\mathbf b=-\frac{\alpha_e}{\alpha_b}\beta_1\nabla\times\mathbf e .
$$

With $\alpha_e=\epsilon_s$, $\alpha_b=1/\kappa$ and $\beta_1=c_{\rm EM}^2$ these are the evolution equations of II.06.C01 without sources; the two divergence equations are the transversality in R1. *(Formal: `source_free_from_rotation`, `rate_of_first_degree`; the passage from the wave vectors to the fields in space by hand.)*

*Proof.* Write $\dot{\mathbf e}=A\mathbf e+B\mathbf b$, $\dot{\mathbf b}=C\mathbf e+D\mathbf b$. An operator of the transverse plane that commutes with one turning about $\mathbf k$ other than the half and the full turn is $x+yJ_{\mathbf k}$ with complex $x,y$; by the other turnings $x$ and $y$ depend on $|\mathbf k|$ only. Now $J_{-\mathbf k}=-J_{\mathbf k}$. By the reflection $A$ and $D$ are even in $\mathbf k$ and $B$ and $C$ odd: $A$, $D$ have no part in $J$, and $B$, $C$ have no other part. The fields in space being real, the operators at $-\mathbf k$ are the complex conjugates of those at $\mathbf k$: $A$ and $D$ are real numbers, and $B=i\beta J_{\mathbf k}$, $C=i\gamma J_{\mathbf k}$ with real $\beta$, $\gamma$. R3 with $\mathbf b=0$, and with $\mathbf e=0$, gives $A=D=0$, and with both different from zero $\alpha_e\beta+\alpha_b\gamma=0$. Under R4, $\beta(r|\mathbf k|)=r\beta(|\mathbf k|)$. Finally $i|\mathbf k|J_{\mathbf k}=i\mathbf k\times$ is the curl. ∎

*Conditions and results.* The curl, the exchange of the two fields and the single constant are results. The transversality, the two kinds of behaviour under reflection, the conserved form and the first degree are put in. For $\beta\ne0$ the generator $G$ of the evolution satisfies $G^2=-\frac{\alpha_e}{\alpha_b}\beta^2$, an instance of A1 with $\mathcal L=0$, $\mathcal R=\mathrm{id}$: divided by $\sqrt{\alpha_e/\alpha_b}\,|\beta|$ it is a rotation in the sense of Appendix A.4, and the conserved form makes it so. If both vectors changed their sign under the reflection, the same argument would leave $\dot{\mathbf e}=\beta\mathbf b$, $\dot{\mathbf b}=-\frac{\alpha_e}{\alpha_b}\beta\mathbf e$, also a rotation, but without $J_{\mathbf k}$ and so without the curl; under R4 its rate $\beta_1|\mathbf k|$ is not that of a local operator in space. The opposite behaviour under reflection is what brings in the curl. The premises admit $\beta=0$, a field that does not change; that $\beta_1\ne0$ is taken from observation. The conditions do not say why nature has such a pair, and the statement concerns the free field.

**ATG.04.C02 (Conditional theorem, the exchange of electric and magnetic energy; formal).** In a plane standing wave of one frequency $\omega$ and linear polarization, with the time counted from a maximum of $\mathbf E$, the total electric and magnetic energies in a volume between two nodal planes of $\mathbf E$ are $U\cos^2\omega t$ and $U\sin^2\omega t$. Their sum is constant, their least period is $\pi/\omega$, and that of the field is $2\pi/\omega$: the relation of the local energies to the state vector in ATG.03.C06. *(Formal: `occupation_half_turn`, `occupation_least_period`, `vector_least_period`; `standing_wave_energies`, the equations and the energies of the wave of the proof between two neighbouring nodal planes; `standing_wave_energies_between_nodal_planes`, the energies between any two of the nodal planes $z=(j-\frac12)\pi/k$, $j$ an integer; `nodal_planes_iff`, that there are no other nodal planes.)*

*Proof.* Take $\mathbf E=E_0\cos kz\cos\omega t\,\hat{\mathbf x}$; by the equations $\mathbf B=(E_0/c_{\rm EM})\sin kz\sin\omega t\,\hat{\mathbf y}$ with $\omega=c_{\rm EM}k$. The means of $\cos^2kz$ and $\sin^2kz$ over half a wavelength are equal, and $\epsilon_s=1/(\kappa c_{\rm EM}^2)$. ∎

*The field of a charge at rest* is a gradient and has no part of rotation: the statements above do not make every electric field a rotation. The rotation belongs to the transverse part, the constraint $\nabla\cdot\mathbf E=\rho/\epsilon_s$ to the other.

#### Couplings on open chains and on loops

Charged matter is a wave whose phase turns (II.07.C01). On a chain of sites the coupling to the field is one angle $a_j$ for each link, and a change of the phases $\chi_j$ at the sites replaces $a_j$ by $a_j+\chi_{j+1}-\chi_j$ (II.06.T03 on a chain).

**ATG.04.T02 (Theorem, open chains and loops; formal).** (1) On an open chain any two couplings are carried into one another by a change of the phases at the sites. (2) On a loop, with real numbers $\chi_j$ and $\chi_N=\chi_0$, this is so exactly when their sums round the loop are equal. (3) Since $\chi_j$ is a phase, only $\chi_N-\chi_0\in2\pi\mathbb Z$ is required; then it is so exactly when the sums agree up to a multiple of $2\pi$. *(Formal: `open_chain_equivalent`, `loop_equivalent_iff`, `loop_equivalent_mod_iff`.)*

*Proof.* (1) $\chi_j=\sum_{i<j}(a_i'-a_i)$. (2) The same $\chi$ closes, $\chi_N=\chi_0$, exactly when the sums agree; conversely the sum of $\chi_{j+1}-\chi_j$ round the loop is zero. (3) It is $\chi_N-\chi_0$, any multiple of $2\pi$. ∎

*Relation to A0.* Two couplings whose sums differ by no multiple of $2\pi$ are two distinct actions. On every object supported on an open part of the loop they have the same outcome up to the choice of the phases; on an object that goes round they need not. What is left over on the loop is the angle $\theta=q\Phi/\hbar$, with $\Phi$ the flux through it.

**ATG.04.C03 (Conditional theorem, a region without field round a flux, for the wave of II.07.C01; formal in part).** Let a flux $\Phi$ be confined to a tube, with $\mathbf E=\mathbf B=0$ where the matter is. Let $q\ne0$. (1) Two coherent paths of equal weight that together go once round the tube recombine, in the balanced comparison of ATG.03.T06, with the probability $\frac12(1+\cos(\phi_0+\theta))$, $\phi_0$ the difference of phase without flux. (2) On a ring of radius $R$ round the tube, for inertia $m$ and no other potential, the levels are $\frac{\hbar^2}{2mR^2}(l-\nu)^2$, $l\in\mathbb Z$; the set of levels has the period one in $\nu$, that is $h/|q|$ in the flux. (3) If matter of charge $q$ in one state has a density without zero on a loop and its current vanishes there, then the flux through the loop is an integer multiple of $h/|q|$. *(Formal: `interference_probability`, `ring_wave`, `ring_levels_shift`; the rest by hand.)*

*Proof.* (1) By ATG.04.T02 the relative phase of the two paths is $\theta$; ATG.03.T06 (1). (2) With $A_\varphi=\Phi/(2\pi R)$ the momentum along the ring acts on $e^{il\varphi}$ as $\frac\hbar R(l-\nu)$. The substitution $l\mapsto l-1$ gives the period. (3) The current is a non-zero multiple of $|\psi|^2(\hbar\nabla\varphi-q\mathbf A_s)$. Where it vanishes, $\hbar\nabla\varphi=q\mathbf A_s$; round the loop the left side gives $2\pi\hbar l$ with an integer $l$, because the state is single-valued, and the right side $q\Phi$. ∎

#### The angular momentum of a static field

**ATG.04.T03 (Theorem, the angular momentum of a static field with an axis; formal in part).** Let a static charge density $\rho$ and a static magnetic field $\mathbf B=\nabla\times(A\hat{\boldsymbol\varphi})$ be symmetric about the $z$-axis and smooth, with $\epsilon_s\nabla\cdot\mathbf E=\rho$, and let the fields be those of their sources in a bounded region alone, so that far away $\mathbf E$ falls as $1/r^2$ and $\psi$ as $1/r$. With $\psi=\varrho A$, $\varrho$ the distance from the axis, $2\pi\psi$ is the flux through the circle about the axis at the place concerned, and

$$
\Big[\int\mathbf r\times\epsilon_s(\mathbf E\times\mathbf B)\,dV\Big]_z=\int\rho\,\psi\,dV .
$$

*Proof.* $B_\varrho=-\partial_zA$ and $B_z=\frac1\varrho\partial_\varrho(\varrho A)$, so $[\mathbf r\times(\mathbf E\times\mathbf B)]_z=\varrho(E_zB_\varrho-E_\varrho B_z)=-\mathbf E\cdot\nabla\psi$. Integrate by parts with $\epsilon_s\nabla\cdot\mathbf E=\rho$. The term $-\epsilon_s\oint\psi\,\mathbf E\cdot d\mathbf S$ over a large sphere vanishes under the conditions far away. *(Formal: `axial_momentum_density`, for the identity of the densities at a point. An example by program Q04.)* ∎

An outer field that does not fall off, for example a uniform $\mathbf B$, is excluded: the term over the sphere then need not vanish.

**ATG.04.C04 (Conditional theorem, one angle in three readings; formal in part).** A ring of charge $q$ and radius $R$ encloses the flux $\Phi(t)$ of a coaxial source, changing slowly enough that radiation is neglected; the flux produced by the motion of the ring itself is neglected, and no other torque about the axis acts. (1) The angular momentum $L$ of the ring obeys $L+q\Phi/2\pi=$ constant. (2) For a static configuration the second term is the angular momentum of the electric field of the ring with the magnetic field of the source (ATG.04.T03, in the limit of smooth densities of the total charge $q$ that concentrate on the ring); charges in the source would add their own. (3) With $\theta=q\Phi/\hbar$ it is $\hbar\theta/2\pi=\hbar\nu$. So the angle $\theta$ of the loop is read in three ways: as the shift of an interference, as the shift of the levels of a ring, and as the angular momentum given up when the flux is taken away. The first two return with every whole turn of $\theta$; the third reads the flux itself, whole turns included, and two fluxes that differ by $h/q$ differ by $\hbar$ in it. The return of the first two readings is thus not a return of the third (ATG.03.T10). *(Formal: `momentum_and_flux_conserved`, for (1) from the torque.)*

*Proof.* By $\nabla\times\mathbf E=-\partial_t\mathbf B$ the electric field along the ring is $-\dot\Phi/(2\pi R)$ and its torque $-q\dot\Phi/2\pi$. For (2), $\rho$ is concentrated at $\psi=\Phi/2\pi$. In the wave of ATG.04.C03 (2) the reading of $L$ is $\hbar(l-\nu)$, and $L+\hbar\nu=\hbar l$ keeps its value while $\nu$ changes. ∎

The static configuration has an angular momentum although no matter moves; it is read when the flux is removed.

#### Charge as the integer of a cycle

**ATG.04.C05 (Conditional theorem, the unit of charge; formal).** (1) Under Z every charge is an integer multiple of $u$; conversely, charges that are integer multiples of one $u$ satisfy Z. (2) Two non-zero charges have a common return of their phases exactly when their ratio is rational. (3) Under Z a body whose total charge is smaller than $u$ in absolute value has the charge zero. *(Formal: `full_turn_iff_integer_label`, `common_period_iff_rational`, `neutral_of_lt_unit`.)*

*Proof.* (1) $e^{2\pi iq/u}=1$ exactly when $q/u$ is an integer. (2) ATG.03.T07 (3), with the charges in the place of the frequencies. (3) The total is $Nu$ with an integer $N$, and $|N|<1$. ∎

So the existence of a unit of charge is the statement that the phase returns for all matter at once: a recurrence in the sense of ATG.03.T01. The integer $n=q/u$ is called the *label* of the kind of matter.

**ATG.04.T04 (Theorem, the two labels without loss; formal).** For a label $n\ne0$ the following are equivalent: (a) no loss at any prime, $v_p(n)=0$ for all $p$; (b) the label distinguishes all phases: $z^n=1$ only for $z=1$; (c) every integer is an integer multiple of $n$; (d) $n=1$ or $n=-1$. For any $n\ne0$ the number of phases that act as the identity is $|n|$, and $\log|n|=\sum_pv_p(n)\log p$, the sum of the losses at scale one (ATG.02.T01). *(Formal: `label_no_loss_iff`, `label_faithful_iff`, `label_generates_iff`, `phases_acting_trivially`, `phases_acting_trivially_int`, `scalar_balance`, the last at the positive integer $|n|$.)*

*Proof.* (a) and (d): an integer without prime factor is a unit of $\mathbb Z$. (b) and (d): the solutions of $z^n=1$ are the $|n|$ roots of unity. (c) and (d): $1=kn$ makes $n$ a unit. ∎

*Two extremes and one cycle.* In ATG.03.X01 two pairs of extreme labels, $\{A,B\}$ and $\{0,\infty\}$, give one cycle $Z=(e_A-e_B)\otimes(e_0-e_\infty)$, and every integral cycle of the graph is $nZ$ with $n\in\mathbb Z$. Exchange of one pair of extremes carries $Z$ into $-Z$; exchange of both restores $Z$ *(formal: `exchange_of_extremes`)*. The two generators $Z$ and $-Z$ are the two senses of the circle obtained by completion. A charge is, in this correspondence, the number of times and the sense in which the phase of the matter goes round while the common phase goes round once; the positive and the negative elementary charge are the two generators. The correspondence is one of structures: it identifies the group of labels with the group of integral cycles, and does not derive premise Z from the two pairs.

*The label zero* belongs to matter on which every phase acts as the identity. It is an action, the trivial one, and no absence of structure: a body made of equally many labels $1$ and $-1$ has it. By (b) and its complement, for $|n|\ge2$ two distinct phases have the same outcome on the matter concerned, an instance of A0.

**ATG.04.T05 (Theorem, several kinds of matter, prime by prime; formal).** For finitely many labels $n_1,\dots,n_r$, not all zero, with greatest common divisor $g$: (1) a phase acts as the identity on all of them exactly when it does so on $g$; (2) together they distinguish all phases exactly when at every prime at least one of the labels different from zero has no loss; (3) the number of phases that act as the identity on all of them is $g$, and $\log g=\sum_p\min_iv_p(n_i)\log p$, the minimum over the labels different from zero. *(Formal: `trivial_on_all_iff`, `jointly_faithful_iff`, `phases_not_told_apart`; `exponent_of_gcd_of_labels`, `log_gcd_of_labels`, for the formula in (3).)*

*Proof.* (1) The integers $k$ with $z^k=1$ are the multiples of one integer; it divides all $n_i$ exactly when it divides $g$. (2) By (1) and ATG.04.T04 the condition is $g=1$, that is, no prime divides all labels. (3) $v_p(g)=\min_iv_p(n_i)$. ∎

No single kind need be free of loss: labels $2$ and $3$ lose at different primes and together lose nothing. This is a passage from every prime to the whole in the sense of chapter 2. If the unit is $u=e/3$, as for quarks, the constituents have the labels $2$ and $-1$ and together lose nothing, while every isolated body observed has an integral charge in units of $e$, and so a label divisible by $3$; this is taken from observation and does not follow from Z. Isolated bodies then have the joint loss $\log3$ at the prime $3$ and, since the electron and the proton have the labels $-3$ and $3$, at no other prime. Measured in the unit $e$ the electron and the proton are the two labels $-1$ and $1$.

**ATG.04.C06 (Conditional theorem, a flux period reads the arithmetic losses; under Z and in the setting of ATG.04.C03; formal in part).** For carriers with the label $n\ne0$ the period of the levels and of the interference in the enclosed flux is $P_n=P_1/|n|$, $P_1=h/u$, and

$$
\log\frac{P_1}{P_n}=\sum_pv_p(n)\log p ,
$$

the sum over the primes of the losses at scale one. For a system with several kinds of carriers, with labels that are not all zero and $g$ their greatest common divisor, the least common period of their separate readings is $P_1/g$. *(Formal: `flux_period_loss`; the periods by hand from ATG.04.C03 and ATG.04.T05.)*

*Proof.* The levels depend on the flux through $\nu=nu\Phi/h$ and have the period one in $\nu$. A flux that is a period for all carriers is one for which $n_i\Phi/P_1$ is an integer for every $i$; these are the multiples of $P_1/g$. ∎

In the unit $u=e$ the flux in a superconducting ring is found in multiples of $h/2e$ (Appendix O). If neighbouring multiples of the period of the carriers occur, so that no numbers of turns are left out, the label of the carriers is two, with the loss $\log2$ at the prime $2$ and none elsewhere; an order of the label four restricted to even numbers of turns would show the same multiples. The sum of the losses that chapter 2 defines for an integer is here the logarithm of the ratio of two measured fluxes. A ring in which carriers of the labels $2$ and $1$ both keep their coherence has the common period $h/e$, and one with carriers of the labels $2$ and $3$ also, though neither kind alone has it; in the second case the oscillation can consist of components of the periods $h/2e$ and $h/3e$. A single measured curve can miss some of the components; its period is then not that of the system. Chapter 5 develops this for superconducting states.

**ATG.04.C08 (Conditional theorem, a unit of charge from comparisons; formal).** *Premise N.* One real control $s$ turns the phase of every kind of matter, a kind of charge $q_i$ by $e^{2\pi isq_i}$. Every kind of charged matter is connected with one kind of charge $q_0\ne0$ by finitely many comparisons; in a comparison $a$ copies of one kind and $b$ copies of another, $a,b$ non-zero integers, are turned alike by every $s$; a negative number of copies means that the phase is counted in the opposite sense, so that $a$ and $-b$ copies together are neutral. Then: (1) in each comparison $aq_i=bq_j$, and round a closed chain of comparisons the product of the ratios is one. (2) Every charge is $r_iq_0$ with $r_i$ rational. (3) The charges have a common unit exactly when the denominators of the $r_i$ have a common multiple; the largest unit is then $|q_0|/D$ with $D$ the least common multiple, and

$$
\log D=\sum_p\sup_i\max\big(0,-v_p(r_i)\big)\log p .
$$

(4) For finitely many kinds this is always so, and Z holds for them; neutral matter satisfies Z in any case. *(Formal: `equal_phases_equal_charges`, `loop_product_one`, `unit_iff_bounded_denominators`, `unit_of_finite_network`, `charge_rational_along_chain`, `largest_unit`; `exponent_of_denominator`, `log_of_common_denominator`, for the formula; `neutral_matter_common_unit`, for the last clause of (4).)*

*Proof.* (1) $e^{2\pi isx}=e^{2\pi isy}$ for all $s$ gives $x=y$. (2) Multiply the ratios along a chain. (3) If $q_i=n_iu$, then $q_0=n_0u$ and $r_i=n_i/n_0$; conversely take $u=|q_0|/D$. A power of $p$ divides $D$ exactly when it divides some denominator. (4) The product of the denominators is a common multiple. ∎

A comparison is an instance of A0. On the collections made of copies of the two kinds, the turning of the first kind alone and the turning of the second kind alone are two distinct actions, since a single copy of a charged kind is changed by the one and not by the other; on the collection of $a$ copies of the first and $b$ copies of the second they have the same outcome for every $s$. So Z is reduced to a statement on matter: that its kinds are connected by such comparisons, with bounded denominators. For finitely many kinds the bound is no condition. For infinitely many it is one: a chain in which each charge is half the one before has an exact comparison at every step and no common unit *(formal: `halving_chain_no_unit`)*. In arithmetic terms the sum of the deficits over all primes has to be finite; a bound at every single prime is not enough, as the charges $q_0/p$ for all primes show. Kinds of matter that no comparison connects, with charges in the ratio $1:\sqrt2$, would have no common return (ATG.04.C05 (2)). A decay relates several charges by one sum and is a comparison of two kinds only when the others are known multiples of one of them. The premise can be tested: in a closed chain the last ratio is predicted by the others.

#### The field with sources

**ATG.04.C09 (Conditional theorem, the equations with sources from the work; formal in part).** Let $\mathbf E$, $\mathbf B$ now be arbitrary vectors at each $\mathbf k\ne0$, with R1 except for the transversality, so that the evolution is linear, of first order in the time and the same at every place and at every time, and the fields in space are real, with R2, with R3 for the weights $\epsilon_s$, $1/\kappa$, and with R4 and $\beta_1=c_{\rm EM}^2$, for the evolution without sources. *Premise W.* Given sources $\rho$, $\mathbf C$ without a part that is uniform in space, with $\partial_t\rho+\nabla\cdot\mathbf C=0$, add to the rates of $\mathbf E$ and $\mathbf B$ terms that do not depend on the fields, and the rate of the density of the energy changes by $-\mathbf E\cdot\mathbf C$ whatever the values of the fields. Then

$$
\partial_t\mathbf E=c_{\rm EM}^2\nabla\times\mathbf B-\frac{\mathbf C}{\epsilon_s},\qquad\partial_t\mathbf B=-\nabla\times\mathbf E,
$$

and $\epsilon_s\nabla\cdot\mathbf E-\rho$ and $\nabla\cdot\mathbf B$ do not change in time. If they vanish at one time, all four equations of II.06.C01 hold, with $\mathbf C$ for the total effective source. *(Formal: `drives_from_work`, `residual_rate_zero`; the free part by hand.)*

*Proof.* The evolution being the same at every place, it acts at each $\mathbf k$ by itself. Along $\mathbf k$ the fields have one component each. A half turn about a transverse axis keeps the coefficients between these components while it carries $\mathbf k$ to $-\mathbf k$; the reflection changes the sign of the mixed ones, which therefore vanish, and the other two are real and vanish by R3. A turning about $\mathbf k$ forbids a mixing with the transverse parts, for which ATG.04.C01 holds. So the free rates are the two curls. The added terms $\mathbf F$, $\mathbf G$ satisfy $\epsilon_s\mathbf E\cdot\mathbf F+\mathbf B\cdot\mathbf G/\kappa=-\mathbf E\cdot\mathbf C$ for all $\mathbf E$, $\mathbf B$; hence $\mathbf F=-\mathbf C/\epsilon_s$, $\mathbf G=0$. The divergence of a curl vanishes, and continuity gives the last statement. ∎

The law of the work is an input, and so is the vanishing of the two quantities at one time; continuity and the divergence law alone would admit a further transverse term. Where there is no charge, the transversality that R1 assumes for the free field is here a consequence of the initial state.

#### Several cycles

**ATG.04.T06 (Theorem, returns of several coupled cycles; formal).** Let $K$ be an integer matrix of size $r$ with $\det K\ne0$ and $t\in\mathbb Z^r$. For a number $\phi$ of periods let the counts $N$ be the solution of $KN=\phi\,t$. (1) At $\phi=|\det K|$ the counts are integers. (2) The least positive integer $m$ at which they are integers divides $\det K$. (3) They are integers at $\phi=1$ for every $t$ exactly when $\det K=1$ or $\det K=-1$. (4) The denominator of $t^{\mathsf T}K^{-1}t$ in lowest terms divides $m$; hence each of its primes divides $\det K$. *(Formal: `returns_after_det`, `return_multiplicity_dvd`, `returns_at_once_iff`; `returns_after_abs_det`, `counts_integers_at_abs_det`, for (1) at $\lvert\det K\rvert$; `denominator_of_form_dvd`, `prime_of_den`, for (4).)*

*Proof.* (1) $N=\pm\mathrm{adj}(K)\,t$, with $\mathrm{adj}(K)$ the adjugate matrix, whose entries are integers. (2) The $\phi\in\mathbb Z$ with integral counts form a group, which contains $\det K$ and is generated by $m$. (3) $K$ has an inverse with integer entries exactly when $\det K$ is a unit. (4) $m\,t^{\mathsf T}K^{-1}t=t\cdot N$ is an integer. ∎

For $r=1$, (3) is ATG.04.T04: the two labels $\pm1$ become the matrices of determinant $\pm1$. The integer $m$ is the multiplicity of the return in the sense of ATG.03.T01, and at each prime $v_p(m)\le v_p(\det K)$.

**ATG.04.C07 (Conditional theorem, the conductance of a plane system; formal).** *Premise HC.* A plane system in a ring has $r$ inner cycles; when the enclosed flux grows slowly by $\phi\ne0$ periods $h/e$ their counts change by $N$ with $KN=\phi\,t$, $K$ symmetric with integer entries, $\det K\ne0$, $t\in\mathbb Z^r$; the charge carried across is $e\,t\cdot N$; and after a whole number of periods the system has returned exactly when the counts are integers. The voltage is counted positive when the flux grows. Then the ratio of the mean current across to the mean voltage round the ring, both taken over the time in which the flux grows, is

$$
\sigma=\big(t^{\mathsf T}K^{-1}t\big)\frac{e^2}h ,
$$

a rational multiple of $e^2/h$ in which no length and, apart from the integers $K$ and $t$, no property of the material occurs; it is constant in any range in which HC holds with the same $K$ and $t$; it is $n/m$ in these units when $n$ charges have crossed at the first return after $m$ whole periods; and a prime in its denominator is a prime of $\det K$. *(Formal: `plateau_conductance`; `prime_of_den`, for the denominator; `charge_carried_after_periods`, the charge carried after $m$ periods and the reading at the first return; `conductance_of_counts`, the formula for $\sigma$ for every $\phi\ne0$; `plateau_conductance_real`, the ratio for any real charge.)*

*Proof.* In a time $\tau$ in which the flux grows by $m$ periods the mean voltage is $m(h/e)/\tau$ and the mean current $e\,t\cdot N/\tau$ with $N=mK^{-1}t$. ∎

<!-- caption: Four matrices, their returns and conductances -->

| $K$ | $t$ | $\det K$ | First return $m$ | Charges carried | $\sigma h/e^2$ |
|---|---|---|---|---|---|
| $(1)$ | $(1)$ | $1$ | $1$ | $1$ | $1$ |
| $(3)$ | $(1)$ | $3$ | $3$ | $1$ | $1/3$ |
| $\begin{pmatrix}3&2\\2&3\end{pmatrix}$ | $(1,1)$ | $5$ | $5$ | $2$ | $2/5$ |
| $\begin{pmatrix}3&1\\1&3\end{pmatrix}$ | $(1,1)$ | $8$ | $4$ | $2$ | $1/2$ |

In the last line the return needs four periods while the conductance has the denominator two: the multiplicity of the return holds more than the conductance shows. An exact plateau is thus the reading of a return, and its exactness that of an integer.

#### Four phenomena

**ATG.04.P01 (Proposition, what is explained and what is not; a list assembled from the statements it cites).**

<!-- caption: Four phenomena, what follows and what remains open -->

| Phenomenon | Difficulty | What follows here | What remains open |
|---|---|---|---|
| a flux acts on charges that never enter its field | an action at a place where there is no field, or a potential that is not fixed by any reading | the two couplings agree on every open part and differ on the loop: the angle is a property of the closed object, and no action at a distant place is needed (ATG.04.T02, ATG.04.C03) | how the angle comes about while the matter spreads round the tube |
| a static arrangement of charge and magnet holds angular momentum | nothing moves | the angle of the loop is a stored rotation, $\hbar\theta/2\pi$, given up when the flux is removed (ATG.04.T03, ATG.04.C04) | nothing in the balance itself |
| the charges of electron and proton are equal in size to one part in $10^{21}$ | in the equations of the field any real charges are allowed | if the phase of all matter returns together, a total smaller than the unit is exactly zero (ATG.04.C05); in the unit $e$ the two are the two labels without loss (ATG.04.T04) | why all kinds of matter are connected by comparisons (ATG.04.C08), the size of the unit, and why the proton has the label $1$ and not another |
| the conductance of a plane system is a rational multiple of $e^2/h$, independent of the sample | the samples are irregular, the value is exact | it counts charges per return; its denominator holds only primes of $\det K$ (ATG.04.T06, ATG.04.C07) | premise HC, which matrices $K$ occur, and the width of a plateau |

For the first, second and fourth, established theory computes the same values; what is added is that they are one structure, the return with something left over, and the arithmetic of the third and fourth. For the third, established theory in its simplest form leaves the charges free; known ways to restrict them are a closed group of phases, which is premise Z, a magnetic pole, a larger group that contains the phases, and the condition that anomalies cancel.

*Conditions of refutation.* These concern the statements together with the identification of the reading. A total charge of an atom that is not zero and smaller than the unit named beforehand ($e$, or $e/3$ with quarks) would refute Z with that unit. A coherent ring in the setting of ATG.04.C03 for whose levels and interference, read completely, the least common period in the flux is not $h/u$ divided by an integer would refute ATG.04.C06. A plateau whose conductance differs from the charge counted per period of the flux would refute ATG.04.C07.

#### The equations of chapter 4, with their domains and conditions

| Relation | Domain |
|---|---|
| $i\,\partial_t\mathbf F=c_{\rm EM}\nabla\times\mathbf F$ | no sources, constant $\epsilon_s$, $\kappa$ |
| $\partial_t\mathbf e=\beta_1\nabla\times\mathbf b$, $\partial_t\mathbf b=-\frac{\alpha_e}{\alpha_b}\beta_1\nabla\times\mathbf e$ | R1 to R4 |
| levels $\frac{\hbar^2}{2mR^2}(l-\nu)^2$ | the wave of II.07.C01 on a ring in a region without field |
| $L+q\Phi/2\pi=$ constant | symmetry about an axis, slow change |
| $q\in u\mathbb Z$ | Z, or N with bounded denominators |
| $\partial_t\mathbf E=c_{\rm EM}^2\nabla\times\mathbf B-\mathbf C/\epsilon_s$ | R1 without the transversality, R2 to R4, W |
| $\log(P_1/P_n)=\sum_pv_p(n)\log p$ | Z, coherent carriers of one label |
| $\sigma=(t^{\mathsf T}K^{-1}t)\,e^2/h$ | HC |

#### Conditions and open points of chapter 4

**Conditional results.** ATG.04.C01 on R1 to R4; ATG.04.C02 on II.06.C01; ATG.04.C03 and ATG.04.C04 on the wave of II.07.C01 and the equations of II.06.C01; ATG.04.C05 and ATG.04.C06 on Z; ATG.04.C07 on HC; ATG.04.C08 on N; ATG.04.C09 on R1 without the transversality, R2 to R4 and W.

**Representability alone.** The correspondence of the labels with the integral cycles of ATG.03.X01 is an identification of two groups.

**Missing steps.** A reason within the theory for the comparisons of N, for the work law W and for HC; the vanishing of $\epsilon_s\nabla\cdot\mathbf E-\rho$ at one time; the size of the unit of charge.

### A.5 Coherent charge and superconducting flux

**The point of view.** A superconducting state is described here by what the phase does *not* act on. The description needs no mechanism that forms the state and gives none.

**Original forms used.** A0 (I.02.F01).

**Results used.** II.06.C01, II.07.C01; ATG.02.T01 (for $\log g=\sum_pv_p(g)\log p$), ATG.03.T02, ATG.04.C03, ATG.04.C05 and ATG.04.C06 (for premise Z and the periods); ATG.06.T03 is named in ATG.05.P01 only.

**Premises of this chapter.**

- *(Z)* As in chapter 4, with the unit $u$; $P_1=h/u$. For electrons in a solid $u=e$; labels are counted here with the sign that gives the electron the label $1$, opposite to that of chapter 4.
- *(S1)* The quantities of a large system form an algebra over the complex numbers with a unit and adjoints, complete in a norm, on which the state and the turnings of the phase are linear and continuous; they are finite sums of local quantities with a label, and limits of such sums: $A$ has the label $n$ if a turning $z$ of the phase carries it into $z^nA$. The turnings respect products and adjoints, keep the norm, and depend continuously on $z$, so that labels add on products. A state is a linear functional $\omega$ on them with $\omega(A^*)=\overline{\omega(A)}$ and $\omega(1)=1$.
- *(S2)* In the state considered, the mean of a product of distant quantities, in either order, tends to the product of the means; copies at distant places have the same label and the same mean.
- *(X)* A local quantity whose label is odd changes the sign of its product with a distant copy when the two are exchanged. This holds where the charge is carried by electrons.
- *(S3)* In a film the free energy of slow changes of the phase $\vartheta$ of the unit is $\frac J2\int|\nabla\vartheta-u\mathbf A_s/\hbar|^2d^2r$, with a stiffness $J$, for sizes below the magnetic screening length of the film.

**Notation.** $\mathbf A_s$, $\mathbf B$, $\mathbf C$, $\kappa$ as in chapter 4. $S(\omega)$ the set of the coherent labels. $v_p(g)$ the exponent of the prime $p$ in $g$; the *loss* of the state at $p$ is $v_p(g)\log p$. $P_g=P_1/g$. $\Omega(g)=\sum_pv_p(g)$ the number of prime factors with their multiplicity. $k_B$ the Boltzmann constant.

**Known results.** Order over a long range in reduced density matrices, for fermions in particular that of pairs, is the subject of Yang (1962). That a state of fermions which is invariant under translations gives the mean zero to every quantity of odd degree is known in the theory of the algebra of the anticommutation relations, see Lanford and Robinson (1968) and the account in Moriya (2006); ATG.05.C01 is this result, read as a loss at the prime two. The equations of the field in a superconductor are those of London and London (1935), the frequency under a voltage is that of Josephson (1962), and the jump of the stiffness of a film is that of Nelson and Kosterlitz (1977). States of charge $4e$ were studied by Berg et al. (2009). That a condensate of charge $N$ leaves $N$ phases without effect is known from the theory of discrete gauge groups, see Krauss and Wilczek (1989); ATG.05.T01 states it for any set of coherent labels. For the label two of a neutral superfluid the fourfold jump of the stiffness is in Mukerjee et al. (2006). Orders of the labels $4$, $6$ and $12$ in one model are in Lin and Zhang (2026). The arithmetic of the losses, the bound ATG.05.T03, the conclusions of ATG.05.X01 on a sequence of states, and the form of ATG.05.C03 with the flux period in the place of the label were not found in the literature searched; the search was limited and no priority is claimed.

#### One integer for a coherent state

**ATG.05.D01 (Definition).** A label $n$ is *coherent* in the state $\omega$ if $\omega(A)\ne0$ for some quantity $A$ of the label $n$. The *common label* $g\ge0$ of $\omega$ is the non-negative generator of the group of integers generated by the coherent labels: their greatest common divisor, and $g=0$ if no label other than $0$ is coherent.

**ATG.05.T01 (Theorem, the common label; formal).** Under S1: (1) a turning $z$ of the phase leaves the state unchanged exactly when $z^n=1$ for every coherent $n$. (2) This holds exactly when $z^g=1$. (3) For a real number $x$, $nx$ is an integer for every coherent $n$ exactly when $gx$ is an integer. *(Formal: `residual_phases_iff`, for finite sums of quantities with a label; `residual_phases_iff_of_dense`, `state_unchanged_iff`, for (1) with the limits of such sums; `state_unchanged_iff_common_label`, for (2); `common_label`, `residual_phases_common_label`, for the common label and (3).)*

*Proof.* (1) $\omega$ takes the value $z^n\omega(A)$ on the turned quantity; so the equality holds on the finite sums of quantities with a label, and for limits it follows by continuity. (2), (3) The integers $n$ with $z^n=1$, and those with $nx\in\mathbb Z$, form groups; a group contains the coherent labels exactly when it contains $g$. ∎

For $g\ge1$ the phases that leave the state unchanged are the $g$-th roots of unity; for $g=0$ they are all. *Relation to A0.* For $g>1$ the turnings by two phases that differ by a root of unity of order $g$ have the same outcome on the state, and they are distinct actions where some quantity other than zero has a label $n$ with $z^n\ne1$, $z$ being the ratio of the two phases. The normal state and a state with $g=1$ are the two extremes: in the first the state is unchanged by every phase, in the second only by the phase one.

**ATG.05.T05 (Theorem, the coherent labels are all multiples of the common label; under S1 and S2; formal).** The set of the coherent labels is $g\mathbb Z$; for $g\ge1$ the label $g$ itself is coherent. Every label coherent in a second state is coherent in a first exactly when the common label of the first divides that of the second. The labels coherent in both of two states are the multiples of the least common multiple of their common labels. *(Formal: `product_coherent`, `coherent_labels_all_multiples`, `labels_of_both`; the projection of the proof and the step to local quantities, `labelPart_integrand_continuous`, `labelPart_hasLabel`, `labelPart_of_hasLabel`, `labelPart_sub`, `labelPart_norm_le`, `labelPart_mem`, `label_limit_of_local`, `coherent_label_has_local`; `labelled_sums_union_closed_invariant`; `mul_hasLabel`, `star_hasLabel`, `one_hasLabel`, the labels of a product, of the adjoint and of the unit; `coherent_labels_multiples_of_common`, the first sentence from S1 and S2; `coherent_in_first_iff_dvd`, the second.)*

*Proof.* A coherent label has a local quantity that shows it: the mean over all turnings $z$, weighted with $z^{-n}$, projects a finite local sum near $A$ onto its part of the label $n$. If $\omega(A)\ne0$ and $\omega(B)\ne0$ for local quantities of the labels $n$ and $m$, then $\omega(AB_j)$ tends to $\omega(A)\omega(B)\ne0$ for distant copies $B_j$, and $AB_j$ has the label $n+m$. $A^*$ has the label $-n$ and $1$ the label $0$. So the coherent labels form a group. ∎

**ATG.05.C01 (Conditional theorem, why the common label is even; under S1, S2 and X; formal).** No odd label is coherent. Hence $g$ is even, and a coherent state other than the normal one has at the prime two a loss of at least $\log2$. *(Formal: `exchange_odd_not_coherent`, `common_label_even`, `loss_at_two`; `label_limit_of_local`, `label_mean_zero_of_local`, `labelled_sums_union_closed_invariant`, for the last sentence of the proof; `no_odd_label_coherent`, the statement with S1, S2 and X as hypotheses.)*

*Proof.* Let $A$ be local with an odd label and let $A_j$ be its copies at places that recede. Then $AA_j=-A_jA$. By S2, $\omega(AA_j)$ and $\omega(A_jA)$ both tend to $\omega(A)^2$, so $\omega(A)^2=-\omega(A)^2$. By the projection in the proof of ATG.05.T05 every quantity of an odd label is a limit of local ones of that label, so its mean is zero too. ∎

The prime two has a definite origin: it is the order of the sign under exchange. No attraction between electrons and no mechanism enters. The least loss allowed is that of $g=2$, the usual superconducting state; that this value and not a larger even one occurs does not follow. Matter with carriers of an odd label that keep their sign under exchange is not subject to the conclusion, and may have $g=1$.

#### The order of the states

**ATG.05.T02 (Theorem, where coherence is only lost no loss decreases; formal).** Let $g$ and $g'$ be the common labels of two states and let every label coherent in the second be coherent in the first. If $g'\ne0$, then $g$ divides $g'$, and $v_p(g)\le v_p(g')$ at every prime. *(Formal: `losses_grow`.)*

*Proof.* $g$ divides every label coherent in the first state, so also the generator of a smaller set. ∎

So along a sequence of states in which coherence is only lost each loss is a non-decreasing quantity in the sense of ATG.03.T02. The spacing $P_1/g$ then stays or becomes shorter by an integer factor, as long as $g\ne0$.

**ATG.05.X01 (Example, the sequence two, four, six; formal in part).** The step from $g=2$ to $g=4$ can be a loss of coherence, and is one under S2 (ATG.05.T05): the loss at two grows by $\log2$. The step from $g=4$ to $g=6$ cannot: the loss at three grows by $\log3$, and the loss at two *decreases* by $\log2$. If the labels $4$ and $6$ are coherent in one state, its common label divides $2$, and for electrons it is $2$ (ATG.05.C01). *(Formal: `four_then_six`.)*

*The experiment.* Ge et al. (2024) report, in small rings of CsV$_3$Sb$_5$, oscillations of the resistance with the periods $h/2e$, $h/4e$ and $h/6e$ in this order with rising temperature; in their larger rings the period changes from $h/2e$ to $h/6e$, and $h/4e$ is not reported. The change from $2$ to $6$ can be a loss of coherence alone (ATG.05.T02); what follows concerns the small rings. In one of these, oscillations with the period $h/e$ were seen beside those with $h/6e$; electrons that are not part of the order can give them, and they are not read here as a label of the order. If the three periods in a small ring are those of the common labels $2$, $4$, $6$, the following is derived, by hand from the statements named.

1. The second change is not a further loss of coherence of the state before it. Coherence of a label divisible by $6$ and not by $4$ (under S2, of the label $6$ itself) must be gained with rising temperature, or the two orders belong to different parts of the sample or of the device.
2. If the two labels were coherent together in the whole ring, the common period would be $h/2e$ (ATG.05.C01). In the oscillation this can appear as components of the periods $h/4e$ and $h/6e$ side by side, with a weak component of the period $h/2e$ or none. Otherwise there is an intermediate state in which $4$ is lost and $6$ not yet gained (common label $0$, or a positive multiple of $12$, if the first step is only a loss and the second only a gain), or both change at one point, or the two are separated in space. The intermediate state need not fill a range of temperature: independent sites with a phase $\varphi$ of the label $2$ and the density $(1+a\cos2\varphi+b\cos3\varphi)/2\pi$, where $a$ falls to zero and $b$ then grows from zero, pass continuously from $g=4$ to $g=6$ through a single point with $g=0$.
3. A succession of losses alone that passes through $4$ and ends with a factor $3$ would show $h/12e$ or a period smaller by an integer factor, not $h/6e$.
4. Where two orders with the labels $4$ and $6$ compete and only what is coherent in both remains, the common label is $12$ (ATG.05.T05).

The oscillations were seen in the resistance, in a range where the coherence is not complete; the labels then are those of the coherence over the size of the ring, and this identification is an assumption. The period seen is that of the strongest component and need not be that of the common label. If the labels $2$, $4$ and $6$ lose their coherence over the ring one after another, the strongest component can have the periods $h/2e$, $h/4e$, $h/6e$ in turn while the common label is $2$, $2$, $6$: coherence is then only lost, and items 1 to 4 do not apply. The two cases differ in the middle range: in the second some quantity of the label $6$, and in a state with S2 also one of the label $2$, is still coherent there (ATG.05.T05). A label $6$ established independently in the middle state excludes $g=4$; that no component of the period $h/6e$ is seen in the resistance decides nothing, because the resistance can miss a coherent label, and a component can be a harmonic of another or come from another part of the sample. ATG.05.C05 gives a criterion that uses only what is seen; it can exclude $g=4$ and cannot establish it. The interpretation of the measurement is under discussion; the statements above hold for any material.

*Models.* Three calculations show patterns of this kind, each with its own criterion of order, which is not that of ATG.05.D01. In a model of Lin and Zhang (2026) a state of the label $12$ appears where the states of the labels $4$ and $6$ compete (item 4). In a model of Yue et al. (2026) heating brings back the coherence of the label $2$ between two ranges of the label $4$: a gain of coherence with temperature, as item 1 requires for the second change, is possible. In a model of Chen et al. (2026) the change between the labels $6$ and $2$ is discontinuous. None of them was made to test the statements here.

**ATG.05.T03 (Theorem, a bound for the number of stages; formal).** In a sequence of states in which the common label changes $k$ times, from $g_0$ to $g_k\ne0$, each time to a proper multiple, $k\le\Omega(g_k)-\Omega(g_0)$. Read in the other direction it bounds the number of successive gains of coherence. *(Formal: `number_of_stages`.)*

*Proof.* A proper multiple has at least one more prime factor. ∎

From a state with $g=4$ or $g=6$ a gain of coherence reaches $g=2$ in one stage, and by ATG.05.C01 nothing follows it for electrons. From $g=12$ there are at most two, through $4$ or through $6$: the factors three and two are removed from $g$ in one order or the other.

#### Three readings of the common label

**ATG.05.C02 (Conditional theorem, flux and frequency; formal in part).** (1) Let the order parameter of each coherent label on a loop be one wave in the sense of II.07.C01, with a density without zero and no change of sign from one part of the loop to the next. If the current of each vanishes on the loop, the enclosed flux is an integer multiple of $P_g=P_1/g$, for $g\ge1$; whether every multiple occurs depends on which numbers of turns the state can take. (2) Let two parts have a coherent quantity of the label $g$ each, and let a constant voltage $V>0$ be the only difference of energy between them. The relative phase turns with the frequency $f_g=gV/P_1$, and $f_gP_g=V$ for every $g$. A line at $f_g$ is seen only if the reading contains the first harmonic. *(Formal: `residual_phases_common_label`, third part, and `three_readings`; the rest by hand.)*

*Proof.* (1) For each coherent $n$ the phase of the order parameter of the label $n$ closes on the loop, so $n\Phi/P_1$ is an integer (ATG.04.C03 (3)); ATG.05.T01 (3). (2) By II.07.C01 the phase of label $n$ turns at the rate $nuV/\hbar$. ∎

Fixed offsets of the phases between the parts of a loop, such as changes of sign, add a constant to these values where they are compatible with one another, and leave the spacing $P_g$. An order with several components whose phases can wind separately is not covered.

The second relation says that the voltage multiplied by the time of one turn of the phase is one period of the flux.

**ATG.05.C03 (Conditional theorem, a relation for films that does not contain the label; under S3 and the balance of free vortices; formal in part).** Consider a film in which the means of charged quantities vanish; here a label is called coherent if $\omega(A^*A_j)$ falls only as a power of the distance for some $A$ of that label, and $g\ge1$ is formed from these labels. The proof of ATG.05.C01 does not cover this definition; the relation below does not use that $g$ is even. Let the phases of the coherent labels be locked to one phase $\vartheta$, let vortices in which $\vartheta$ grows by $2\pi/g$ be possible and cost no energy that grows with the size beyond that of S3, and let $J_c$ be the stiffness at large distances just below the temperature $T_c$ at which they become free. Then

$$
k_BT_c=\frac\pi2\,\frac{J_c}{g^2}=\frac\pi2\,J_c\Big(\frac{P_g}{P_1}\Big)^2,
\qquad
\log\frac{\pi J_c}{2k_BT_c}=2\sum_pv_p(g)\log p .
$$

*(Formal: `film_relation`, the algebra; `vortex_energy_entropy`, the multiples of $2\pi/g$, the energy as an integral over the radius and the logarithm of the number of places; `film_relation_log_form`, the logarithmic form. By hand: that $g\vartheta$ is single-valued, that the least multiple occurs, the passage from the area to the radius, and the comparison of energy and entropy in the free energy. The relation for the changed stiffness is cited.)*

*Proof.* In a state with common label $g$ the phase $g\vartheta$ is single-valued, so round any vortex $\vartheta$ grows by a multiple of $2\pi/g$; by assumption the least multiple occurs. If the least growth that occurred were $d$ times this, the energy of the vortex would be larger by the factor $d^2$, and $J_c$ at a given $T_c$ smaller by this factor. In a film of size $L$, below the screening length, where the vector potential of its own current adds nothing that grows with the size, its energy with a core $\xi$ is $\frac J2\int(gr)^{-2}\,d^2r=\frac{\pi J}{g^2}\log\frac L\xi$ and its entropy $2k_B\log\frac L\xi$. The free energy changes its sign at $\pi J/g^2=2k_BT$. That the relation holds for the stiffness as changed by bound pairs of vortices is the result of Nelson and Kosterlitz (1977), applied to the phase $g\vartheta$. ∎

*Remark (why the label of a film of electrons is even; by hand, from a cited theorem).* For a large class of films the evenness of $g$ is a consequence and not a premise. Let the film be a lattice of sites on which the charge is carried by electrons, with an energy that is a sum of terms of finite range and uniformly bounded size, each of which conserves the charge, and let its state be the grand canonical state at a temperature $T>0$, or a limit of such states for growing size. The interaction may be of any strength. A local quantity $A$ of the label $n$ is a sum of products in which the number of electron operators has the parity of $n$; for odd $n$ both $A^*$ and $A_j$ are therefore sums of products of an odd number of them. By the theorem of Hastings (2004) the mean of the product of two such quantities at the distance $d$ is at most a constant times $e^{-d/\xi}$, with a length $\xi$ that is finite at every $T>0$ and a constant that does not depend on the size. So $\omega(A^*A_j)$ falls exponentially, no odd label is coherent in the sense of ATG.05.C03, and $g$ is even. The origin is again the sign under exchange: in the grand canonical state that sign gives the mean of a product in terms of the anticommutator at different times, with a weight that falls off in time as $e^{-\pi k_BTt/\hbar}$, and in this time the anticommutator spreads over a finite distance only. The theorem covers neither a continuous space, nor interactions of long range or of unbounded size, nor the temperature zero; there the evenness of $g$ remains a premise.

Period, frequency and the stiffness of a film are three different measurements, and each reads the same losses at the primes. The relation between $T_c$, $J_c$ and $P_g$ has no free number and can be tested without knowing $g$; the test takes the measured flux period to be $P_g$, that is, that a loop of the film reads the label formed here and that neighbouring multiples of the period occur (ATG.05.C02). By S3 the current in the film is $-(u^2/\hbar^2)J\mathbf A_s$ per unit of width where the phase is uniform, so that $J=\hbar^2/(u^2L_s)$ with the inductance $L_s$ of a square of the film, and the relation reads $k_BT_c=P_g^2/(8\pi L_s)$ (by hand), which contains neither $g$ nor $u$. $L_s$ is the inductance of the moving carriers alone. In a film of finite size the relation is a statement of scaling for sizes large against the core and small against the screening length. A transition by another process is not covered. For $g=2$ it is the known relation of a film of pairs. If one sample shows the period $h/4e$ as a property of its order, its stiffness at the transition, in terms of the unit phase, must be four times that of a film with $g=2$ and the same $T_c$; if the shorter period comes from another cause, such as a second harmonic of the pair oscillation, the relation with $g=2$ remains. This separates two explanations that the period alone does not separate.

**ATG.05.C05 (Conditional theorem, a bound for the common label from the lines that are seen; formal in part).** *Premise J.* A junction joins the state considered, with the common label $g\ge1$, to a reference state with the common label $r\ge1$; its response $F$ is an integrable function of the relative phase $\delta$ of the unit that depends on nothing else than the two states. A *line* of index $m$ is a non-zero coefficient of $e^{im\delta}$ in $F$. Then every line has an index divisible by $g$ and by $r$. Hence, for lines of the indices $m_1,\dots,m_k$ in any number of junctions with the same state,

$$
g\ \text{ divides }\ \gcd(m_1,\dots,m_k),
$$

and for electrons $g$ is even as well. *(Formal: `line_divisible`, `lines_divisible_gcd`, `certified_label`, `labels_of_both`; that the response is unchanged by $1/g$ of a turn, from premise J and ATG.05.T01, by hand.)*

*Proof.* A turning of the state by $2\pi/g$ leaves it unchanged (ATG.05.T01), so $F(\delta+2\pi/g)=F(\delta)$. The coefficient of the index $m$ is then multiplied by $e^{2\pi im/g}$ and is also unchanged; where it is not zero, $g$ divides $m$. The same holds for $r$. ∎

The conclusion uses only lines that are seen, and no line need be complete or strong. It is a bound from above: lines of the indices $4$ and $8$ alone are compatible with $g=2$ and with $g=4$. For electrons the lines fix $g$ exactly when their greatest common divisor is $2$; they can exclude $g=4$ or $g=6$ and cannot establish them. *Consequences for electrons.* Lines of the indices $6$ and $10$, or $4$ and $6$, in one state give $g=2$, although no line of the index $2$ is seen. A line of the index $6$ excludes $g=4$. If a state with $g=4$ is established at one temperature by another reading and a line of the index $6$ at a higher one, then coherence was gained in between (ATG.05.T02). The label that ATG.05.C03 gives for a film is formed from correlations and not from means; it can serve as this reading only where it is known to be the common label to which premise J refers. A junction between a state with $g=4$ and one with $g=6$ has only lines whose index is a multiple of $12$. That a line is not seen proves nothing. *What can mislead:* a contact that itself creates order, further states with a memory in the junction, a driven mixing of frequencies, and domains; the index has to be found from the slope $m/P_1$ of the frequency against the voltage or from the period in the relative phase, and to be checked with the references exchanged.

#### The field and the current

**ATG.05.C04 (Conditional theorem, the rotation is kept at the boundary; for matter in one state of uniform density in the wave of II.07.C01, static field; formal in part).** Let coherent matter have carriers of charge $q$, density $n_s$ and inertia $m$. Then: (1) $\nabla\times\mathbf C=-\frac{n_sq^2}m\mathbf B$. (2) In the interior $\nabla^2\mathbf B=\mathbf B/\ell^2$ with $\ell^2=m/(\kappa n_sq^2)$. (3) On every loop in the matter

$$
\Phi+\frac m{n_sq^2}\oint\mathbf C\cdot d\mathbf l=w\,\frac h{q},\qquad w\in\mathbb Z .
$$

*Proof.* The current of II.07.C01 is $\mathbf C=\frac{n_sq}m(\hbar\nabla\varphi-q\mathbf A_s)$ for a uniform density, with $\varphi$ the phase. Its curl is (1). With II.06.C01 for static fields, $\nabla\times\mathbf B=\kappa\mathbf C$ and $\nabla\cdot\mathbf B=0$ give (2). Integration round a loop gives (3). ∎ *(Formal: `field_in_coherent_matter`, for a mode of the static field, and `flux_and_circulation`, for the algebra of (3).)*

The magnetic field is a rotation of the generator of deformation (II.06). Where matter is coherent, its own turning, the curl of $\mathbf C$, is opposite to the field at every place, and in a body that is large against $\ell$ both fall off from its boundary over the length $\ell$: the field and the current at the boundary are two sides of one order, and neither is stated as the cause of the other. What cannot be removed is the integer $w$.

**ATG.05.T04 (Theorem, the number of turns is conserved; formal).** On a ring of finitely many links let the differences of phase on the links vary continuously and let their sum be $2\pi w(t)$ with an integer $w(t)$ at every time. Then $w$ is constant. *(Formal: `winding_constant`.)*

*Proof.* $w$ is a continuous function on the line with values in the integers. ∎

A change of $w$ needs a discontinuity of a counted difference of phase: a link whose difference passes half a turn, so that its value between $-\pi$ and $\pi$ jumps, or a place at which the coherence vanishes for a moment. While $w$ keeps a value other than zero, the flux and the circulation of the current cannot both vanish (ATG.05.C04 (3)). In a thin uniform ring with the outer flux $\Phi_o$ and the geometric and kinetic inductances $L_g$, $L_k$ the current is, by ATG.05.C04 (3), $I=(wh/q-\Phi_o)/(L_g+L_k)$. While $w$, $\Phi_o$ and the inductances keep their values a current that is not zero persists; it changes continuously with the inductances, and drops to another value of $w$ only by such events. How rare they are is a question of energy, which this statement does not answer.

#### What is explained and what is not

**ATG.05.P01 (Proposition, what is explained and what is not; a list assembled from the statements it cites).**

<!-- caption: Superconductivity: what is explained and what is not -->

| Question | Answer here | What remains open |
|---|---|---|
| Why the flux period is $h/2e$ and not $h/e$ | the sign under exchange excludes odd labels (ATG.05.C01); $2$ is the least even label | why the label is $2$ and not a larger even one; in part answered in chapter 6 (ATG.06.T03) |
| Why the value is exact and the same in all materials with the same common label | it is the reading of an integer (ATG.05.T01, ATG.05.C02) | nothing in the value itself |
| Which sequences of superconducting states are possible | those ordered by division where coherence is only lost (ATG.05.T02, ATG.05.T03) | which of them a given material takes |
| Whether a period $h/4e$ or $h/6e$ is a new order | ATG.05.C05 can exclude it from the lines seen; ATG.05.C03 separates it from a harmonic of a pair order in a film | the measurement |
| Why currents persist | the number of turns is conserved, and with it the current at fixed outer flux and inductances (ATG.05.T04, ATG.05.C04) | the rate of the events that change it |
| When a state becomes coherent, and at which temperature | chapter 6 | the interaction in the materials with high transition temperature |

*Conditions of refutation.* Order of electrons with an odd common label; a loss of coherence, established by a reading other than the flux period, with which the flux period grows, which would refute the identification of the period with the common label; a film for which period, frequency and stiffness give different $g$.

#### The equations of chapter 5, with their domains and conditions

| Relation | Domain |
|---|---|
| $\omega$ unchanged by $z$ $\Leftrightarrow$ $z^g=1$ | S1 |
| $g$ even | S1, S2, X |
| $g\mid g'$ and $v_p(g)\le v_p(g')$ | coherence only lost, $g'\ne0$ |
| $k\le\Omega(g_k)-\Omega(g_0)$ | common labels that change to proper multiples |
| $\Phi\in P_g\mathbb Z$; $f_gP_g=V$ | a loop without current; a constant voltage |
| $k_BT_c=\frac\pi2J_c(P_g/P_1)^2$ | films below the screening length, S3, balance of energy and entropy of one vortex |
| $g\mid m$ for every line of the index $m$ | S1, J |
| $\nabla^2\mathbf B=\mathbf B/\ell^2$ | uniform density, static field |

#### Conditions and open points of chapter 5

**Conditional results.** ATG.05.C01 on S1, S2 and X; ATG.05.C02 on Z and the wave of II.07.C01; ATG.05.C03 on S3 and the balance of free vortices; ATG.05.C04 for uniform density; ATG.05.C05 on S1 and J.

**Representability alone.** The state $\omega$ with mean values of charged quantities is an idealization of a large system in one selected phase.

**Missing steps.** The formation of the coherent state and its temperature are treated in chapter 6, with further premises. No temperature follows from labels and losses: if the energy of every state and the temperature are multiplied by one number, all weights of the states, and with them all labels, stay as they were, so that a scale of energy has to come from elsewhere. Where an upper bound $J_{\max}$ of the stiffness is known, ATG.05.C03 bounds the temperature at which vortices become free by $\pi J_{\max}/(2k_Bg^2)$. Also missing are a dynamics for the events that change the number of turns, and the derivation of X within the theory for a local quantity of odd label.

### A.6 Film stiffness and the onset of coherence

**Original forms used.** A0 (I.02.F01), through chapter 5.

**Results used.** III.01.T06, III.08.T01, III.08.C01; ATG.02.T01 (for the sum of the losses), ATG.05.C01, ATG.05.C03, ATG.05.T03.

**Premises of this chapter.** Those of chapter 5 where its statements are used, and

- *(E)* The state at the temperature $T$ is the one of least free energy, mean energy minus $T$ times entropy (III.08.T01). In this premise and in ATG.06.T04 with its proof $T$ is the temperature in units of energy, $k_BT$, as in III.08.T01; elsewhere the Boltzmann constant is written.
- *(K)* Carriers of the label $1$ with the inertia $m$ and the density $n$, per area or per volume, move with the kinetic energy $|\mathbf p-u\mathbf A_s|^2/2m$ each. The interaction, of any kind and strength, does not contain the field; this excludes forces that depend on the momentum and a coupling of the spin to the motion.
- *(TC)* All carriers are bound in composites of the label $g$, so tightly that only the inertia $gm$ and the density $n/g$ of the composites and $\hbar$ enter their temperature of coherence, in $d$ dimensions.
- *(CM)* The collective model: levels at the distances $\xi_k\ge0$ from the chemical potential, which is held fixed when the temperature changes, with weights $c_k\ge0$, each of a pair of opposite states that can be empty, singly or doubly occupied; every pair acts on every other with the same attraction $V>0$; the free energy is taken for many levels, where it depends on the order only through its amplitude (stated at ATG.06.T02).
- *(DF)* A place where carriers meet can be deformed, with the stiffness $k$; $n$ carriers couple to the deformation $x$ with the energy $l\,n\,x$, repel one another with the energy $U$ for each pair, and at most $C$ of them fit in. Motion between places and forces between places are left out, which is justified only where the energy of motion is small against the binding.
- *(LM)* The lattice model with motion: $N_s$ places, each with one orbital state and $z$ neighbours, on which two electrons of opposite spin gain the energy $w>0$ of ATG.06.T03; a carrier passes to a neighbouring place with the amplitude $t>0$; the number of carriers is fixed and even. The field enters through the phase of $t$.

**Notation.** $E_F=\pi\hbar^2n/m$ in a layer: the highest occupied energy of the same number of free carriers with two values of spin; $T_F=E_F/k_B$, and in three dimensions $k_BT_F=\hbar^2(3\pi^2n)^{2/3}/2m$. $\beta=1/k_BT$. Where a temperature is compared with an energy in words or in a table, $k_BT$ is meant. $J$ the stiffness of ATG.05.C03. $v_p(g)$ and the losses as in chapter 5.

**Known results.** That a layer with the label two has $k_BT_c\le E_F/8$ is due to Hazra et al. (2019); Hazra et al. also give the form of a minimum of a temperature of pairing and one of coherence. Hofmann et al. (2022) discuss such bounds and give models in which $T_c$ exceeds a suitably defined Fermi energy, and others in which it exceeds the stiffness at zero temperature. That order exists exactly when a linear condition holds, and that this fixes one temperature, was proved for general pair interactions by Hainzl et al. (2008); ATG.06.T02 is the case of one constant attraction, with an elementary proof that is verified formally. The collective model and its temperature at weak attraction are those of Bardeen et al. (1957). The condensation of composites is that of a Bose gas. What was not found in the literature searched, which was limited: the bounds and temperatures as functions of the losses at the primes, and an explicit bound of the form ATG.06.C04 with a proof for all temperatures. That $t^2/w$ governs strong attraction is known.

#### Upper bounds on the transition temperature

**ATG.06.T01 (Theorem, the stiffness is bounded by the number of carriers; under E and K; formal in part).** Let $F(\mathbf A_s)$ be the least free energy, per area or per volume, in a uniform $\mathbf A_s$, and let $J$ be its response, $F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)=J\,u^2A_s^2/\hbar^2$ to second order in $\mathbf A_s$; for a film this is the stiffness of S3. Whatever the interaction, $J\le\hbar^2n/m$ at every temperature at which this response exists. *(Formal: `stiffness_bound`.)*

*Proof.* Let the system be closed on itself in the direction of the field, so that a change of the phase that is single-valued cannot cancel a uniform $\mathbf A_s$; the size is held fixed while $\mathbf A_s$ tends to zero. Let $\rho_0$ be the state of least free energy without field. In a uniform field $\mathbf A_s$ take the same state as a trial: its entropy and its interaction are unchanged, and its kinetic energy changes, per unit of area or volume, by a term linear in $\mathbf A_s$ and by $u^2A_s^2n/2m$. The least free energy in the field is not larger than that of the trial. Adding the results for $\mathbf A_s$ and $-\mathbf A_s$ removes the linear term: $F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)\le u^2A_s^2n/m$. For $\mathbf A_s$ so small that no change of the number of turns lowers the energy, the left side is $J\,u^2A_s^2/\hbar^2$ to second order. For a film S3 gives this expression, its phase $\vartheta$ being uniform. ∎

**ATG.06.C01 (Conditional theorem, an upper bound for a layer of every label; under E, K and the premises of ATG.05.C03; formal in part).** In a layer with the label $g\ge1$ of ATG.05.C03, for $T_c>0$ in the second relation,

$$
k_BT_c\le\frac{E_F}{2g^2},\qquad
\log\frac{E_F}{2k_BT_c}\ge2\sum_pv_p(g)\log p .
$$

*(Formal: `film_temperature_bound`, `layer_ceiling_log_form`, with the relation of ATG.05.C03 and the bound of ATG.06.T01 as hypotheses.)*

*Proof.* ATG.05.C03 and ATG.06.T01. ∎

For the labels $2$, $4$, $6$ the upper bound is $E_F/8$, $E_F/32$, $E_F/72$. Every loss at a prime lowers it, on the logarithmic scale by twice the amount by which it shortens the flux period. In a crystal the statement holds with the inertia of the free electron and all electrons, the potential of the lattice being part of what does not contain the field; this bound is far too high to be useful. The inertia of a band may be put for $m$ only where the band is parabolic over the occupied states and the interaction, restricted to the band, does not contain the field. In narrow bands the second condition can fail although no other band is mixed in: Hofmann et al. (2022) give a flat band, of infinite inertia, that has a stiffness and a temperature above zero.

**ATG.06.C02 (Conditional theorem, composites; under TC; formal in part).** The temperature of coherence of composites of the label $g$, at a given density of carriers, is

$$
T_g=T_1\,g^{-(1+2/d)},\qquad\log\frac{T_1}{T_g}=\Big(1+\frac2d\Big)\sum_pv_p(g)\log p,\qquad\frac{T_g}{T_1}=\Big(\frac{P_g}{P_1}\Big)^{1+2/d},
$$

with $T_1$ the value of the same formula at $g=1$. In three dimensions, for even $g$, one internal state of a composite and no interaction between composites, $k_BT_g=\frac{2\pi\hbar^2}{gm}\big(\frac{n}{g\,\zeta(3/2)}\big)^{2/3}$, which is $0.218$, $0.069$ and $0.035$ of $T_F$ for the labels $2$, $4$, $6$. *(Formal: `composite_temperature`, `composite_temperature_log_form`, `composite_temperature_period_form`; the constant by hand, checked by program Q07.)*

*Proof.* With $\hbar$, an inertia $M$ and a density $\nu$ the only energy is $\hbar^2\nu^{2/d}/M$. Put $M=gm$, $\nu=n/g$. For even $g$ the exchange of two composites exchanges each of the $g$ carriers of one with each of the other, $g^2$ changes of sign and so none in all; the composites have the Bose distribution (III.08.C01), whose number above the lowest level is at most $\zeta(3/2)(gmk_BT/2\pi\hbar^2)^{3/2}$ per volume for one internal state, a bound that is reached in a large system when the chemical potential reaches the lowest level; $T_g$ is the temperature at which it equals $n/g$. ∎

For $d=2$ the exponent is that of the bound ATG.06.C01. In a layer composites without any interaction do not condense at a temperature above zero; the law then refers to composites whose stiffness at $T_c$ is the largest that ATG.06.T01 allows, for which ATG.05.C03 gives $T_g=E_F/2g^2k_B$. One arithmetic quantity, the sum of the losses, is thus read by the flux period with the factor $1$ and by the temperature with the factor $1+2/d$: $5/3$ in space and $2$ in a layer.

*Consequences.* The label of a layer in ATG.06.C01 is the one of ATG.05.C03, formed from correlations, and the bound does not use that it is even. That it is even for electrons, as the common label of ATG.05.C01 is, follows for lattice films with interactions of finite range and bounded size at $T>0$ (the remark after ATG.05.C03, from a cited theorem), and is a premise elsewhere. With it, of all positive labels allowed for electrons the least, $g=2$, has the highest upper bound, and a gas of tight composites of the label $2$ has a higher temperature of coherence than one of the label $4$ or $6$ with the same carriers. This compares states of which only one can be present, since TC binds all carriers in composites of one label; which composites are present is decided by their binding (ATG.06.T03) and not by this order. It is therefore not a reason that the label two occurs; it says that larger labels, where they occur, are limited to lower temperatures. For the sequence of Ge et al. (2024) nothing follows from ATG.06.C02 alone: composites of the label $4$ can condense, and the label $2$ can be gained on further cooling (ATG.05.T03).

#### The condition for the onset of order

**ATG.06.T02 (Theorem, the condition for formation in the collective model; formal).** For finitely many levels, $\beta>0$ and the square $x\ge0$ of the amplitude of the order let

$$
f(x)=\frac xV-\sum_kc_k\,\frac2\beta\log\cosh\frac{\beta\sqrt{\xi_k^2+x}}2,\qquad
\chi(\beta)=\sum_kc_k\,\frac{\tanh(\beta\xi_k/2)}{2\xi_k},
$$

the free energy up to a part without $x$, and the response, with $\beta/4$ for the quotient at $\xi_k=0$. Let some $c_k$ be positive. (1) There is an $x>0$ with $f(x)<f(0)$ exactly when

$$
V\chi(\beta)>1 .
$$

(2) $\chi$ increases strictly with $\beta$; so there is at most one temperature $T_c$ with $V\chi=1$, with order below it and none at or above it. (3) $k_BT_c\le\frac V4\sum_kc_k$, with equality when all levels lie at zero. (4) If a level of positive weight lies at zero, order forms at some temperature for every $V>0$; if none does, there is no order at any temperature unless $V\sum_kc_k/2\xi_k>1$, the sum over the levels of positive weight. *(Formal: `formation_iff`, `response_strictMono`, `temperature_unique`, `temperature_bound`, `forms_with_zero_level`, `no_formation_below`; `temperature_eq_of_levels_at_zero`, for the equality in (3).)*

*Proof.* $\frac{d}{dy}\log\cosh y=y\,r(y)$ with $r(y)=\tanh y/y$, which decreases for $y>0$. So $\log\cosh$, as a function of $y^2$, lies below its tangents: $f(x)-f(0)\ge x(1/V-\chi)$, which is not negative if $V\chi\le1$. In the other direction $f(x)-f(0)\le x\,(1/V-\chi_x)$, where in $\chi_x$ the levels are $\sqrt{\xi_k^2+x}$; $r$ is continuous, so $\chi_x>1/V$ for small $x$ if $\chi>1/V$. (2) $\tanh$ increases strictly. (3) $\tanh y\le y$. (4) At a level at zero $c_k\beta/4$ grows without bound; otherwise $\tanh<1$. ∎

At a fixed number of carriers the $\xi_k$ change with the temperature; part (1), the bound in (3) and the second half of (4) then hold at each temperature with the $\xi_k$ of that temperature, but (2) can fail, and so can the first half of (4) unless a level of positive weight stays at zero as the temperature falls to zero.

*The meaning.* The order forms when the response of the carriers to an order, times the action of the order on the carriers, exceeds one: the order then sustains itself. It is a collective effect: it is a property of the sum over all levels, of no level alone, and it exists sharply only for many levels. That $f$ is the free energy of the model for many levels is known; program Q07 checks it for levels at zero by an exact count of all states of up to $120$ levels.

*What sets the temperature.* For levels whose energies, measured from the chemical potential, are spread with the constant density $\nu$ from $-W$ to $W$, so that the $\xi_k$ have the density $2\nu$, $k_BT_c$ is $\frac{2e^\gamma}\pi W\,e^{-1/V\nu}$ up to a factor that tends to one as $V\nu\to0$, $\gamma\approx0.577$ the Euler constant (by hand): a small number, because the levels are spread. For levels close to zero it is nearly $\frac V4\sum_kc_k$, proportional to the attraction. A high temperature of formation needs a strong attraction or many levels in a narrow range.

**ATG.06.C03 (Conditional theorem, two upper bounds; under the premises of ATG.06.C01 and premise P; formal in part).** *Premise P.* The pairs of the layer form at a temperature $T_p$ for which the collective model with $\sum_kc_k=1$ is an approximation, good enough that its bound $k_BT_p\le V/4$ (ATG.06.T02) holds, and there is no coherence above it, $T_c\le T_p$. Then, for the label two,

$$
k_BT_c\le\min\Big(\frac V4,\ \frac{E_F}8\Big).
$$

*(Formal: `temperature_bound`, `film_temperature_bound`.)*

*Proof.* ATG.06.C01 with $g=2$, and P. ∎

The collective model itself has no free vortices; the two bounds refer to a layer with an attraction of finite range, for which the model gives $T_p$ approximately. The two bounds depend on the width of the levels in opposite ways. Narrow levels bring $T_p$ nearer to the first at given $V$; where the conditions stated after ATG.06.C01 hold, they mean a large inertia and so a small $E_F$. In numbers, a coherent layer at $300$\ K needs, under these premises, an attraction of at least $0.10$ eV and at least $8.6\times10^{13}$ carriers per cm$^2$ times the ratio of their inertia to that of the free electron. These are necessary conditions and not sufficient ones. Between the two temperatures, where pairs exist and their coherence does not, the state has composites without a common label.

#### Attraction by deformation and the label two

**ATG.06.T03 (Theorem, attraction by deformation and the capacity of a place; under DF; formal).** (1) The least energy of the deformation with $n$ carriers is $-l^2n^2/2k$. (2) With the single energy $\varepsilon$ the energy of $n$ carriers at one place is

$$
E_n=n\Big(\varepsilon-\frac{l^2}{2k}\Big)-w\,\frac{n(n-1)}2,\qquad w=\frac{l^2}k-U .
$$

(3) If $w>0$, no distribution of a given number of carriers has an energy below the number times the energy for each carrier in a full place, with $C$ carriers; it is attained when the occupied places are full. If $w<0$ single carriers lie lowest. *(Formal: `deformation_minimum`, `binding`, `full_place_lowest`, `full_place_attained`, `single_carriers_lowest`.)*

*Proof.* (1) $\frac k2x^2+l\,n\,x=\frac k2\big(x+\frac{l\,n}k\big)^2-\frac{l^2n^2}{2k}$. (2) Insert. (3) The energy for each carrier is $\varepsilon-\frac{l^2}{2k}-\frac w2(n-1)$, which decreases with $n\le C$ for $w>0$ and increases for $w<0$. ∎

Equal charges attract one another here through the deformation that they share: each finds the place already deformed by the others. The reading of the theory is that attraction is an expression of a deformation and not a further force between the charges.

*The label.* A place with one orbital state holds at most two electrons, one for each of the two labels of spin (III.01.T06), because of the sign under exchange (premise X). With $w>0$ and little motion between places it is full with two: the composite has the label $2$. For binding at one place two statements thus lead to the label two: exchange allows even labels only (ATG.05.C01), and one orbital state has room for two. A place with $M$ orbital states that share one deformation holds $2M$, and composites of the label $2M$ then lie lowest where $w$ is large against the energy of motion and places do not attract one another; labels $4$ and $6$ are to be looked for where two or three orbital states share one deformation. Pairs that extend over many places, at weak attraction, are not described by this argument.

#### Strong attraction

In ATG.06.C03 two models are joined by a premise. The lattice model LM contains both the binding and the motion, so that the effect of the attraction on the coherence can be derived in one model, without P.

**ATG.06.T04 (Theorem, binding hinders motion; for LM under E; formal in part).** Let $\kappa N_s$ be the mean of minus the energy of motion in the state at the temperature $T$, and $pN_s$ the mean number of places with a single carrier. Then

$$
\kappa\le2zt\sqrt p+zt\,p,\qquad\frac{wp}4\le\kappa+T\log\big(1+2e^{-w/4T}\big),\qquad\kappa\le\frac{54\,z^2t^2}w+T\,e^{-w/4T}.
$$

*(Formal: `motion_bound`, for the third inequality from the first two, `choose_pair_le`; the first two by hand. Checked by program Q07 on a small lattice.)*

*Proof.* *First inequality.* A step of one carrier either moves a single carrier past an empty or a full place, which leaves the number $S$ of single places as it is, or changes $S$ by two. A configuration has at most $zS$ steps of the first kind, so their mean is at most $zt\langle S\rangle$ in size. A step that raises $S$ starts from a full place beside an empty one; a configuration has at most $zN_s$ of them, and a configuration with $S$ single places is reached from at most $zS$ others. For a pure state with the amplitudes $\psi_a$ the Cauchy–Schwarz inequality bounds the sum of $|\psi_a||\psi_b|$ over the steps $a\to b$ by the root of the product of $\sum|\psi_a|^2\le zN_s$ and $\sum|\psi_b|^2\le z\langle S\rangle$. The mean of these steps is thus at most $zt\sqrt{N_s\langle S\rangle}$ in size, and with their reverses twice that; signs from the exchange do not matter. For a mixture the bound follows because the root is concave.

*Second inequality.* The energy is $-\kappa N_s-\frac w2(N-\langle S\rangle)$ for $N$ carriers. Compare the free energy with that of the equal mixture of all distributions of $N/2$ pairs: energy $-wN/2$, no energy of motion, entropy $\log\binom{N_s}{N/2}$. So $\frac w2\langle S\rangle\le\kappa N_s+T\big(S_\rho-\log\binom{N_s}{N/2}\big)$, with $S_\rho$ the entropy of the state. By III.08.T01 for the energy $\frac w4S$, $TS_\rho-\frac w4\langle S\rangle\le T\log\sum_S\binom{N_s}S2^S\binom{N_s-S}{(N-S)/2}e^{-wS/4T}$, and $\binom{N_s-S}{(N-S)/2}\le\binom{N_s}{N/2}$. The sum is then at most $\binom{N_s}{N/2}(1+2e^{-w/4T})^{N_s}$.

*Third inequality.* Since $p\le1$, $\kappa^2\le9z^2t^2p\le\frac{36z^2t^2}w(\kappa+2Te^{-w/4T})$, and $ab\le\frac{a^2}2+\frac{b^2}2$. ∎

**ATG.06.C04 (Conditional theorem, the upper bound of the temperature falls at strong attraction; for LM on the square lattice, under E and the premises of ATG.05.C03; formal in part).** For the label two

$$
k_BT_c\le\frac{14\,z^2t^2}w=\frac{224\,t^2}w,\qquad k_BT_c\le\frac{\pi}{8}\cdot\frac{8t}{\pi^2}\approx0.32\,t .
$$

*(Formal: `strong_attraction_bound`, for the first bound; `strong_attraction_second_bound`, for the second from $J\le\kappa/2$ and $\kappa\le16t/\pi^2$; these two by hand.)*

*Proof.* The argument of ATG.06.T01 on the lattice, where the phase $\alpha$ of a step changes the energy of motion along one direction by the factor $\cos\alpha$, gives $J\le\kappa/2$ for the two equivalent directions. With ATG.05.C03 and $g=2$, $k_BT_c=\frac\pi8J\le\frac{\pi\kappa}{16}$. Insert ATG.06.T04, whose $T$ is here $k_BT_c$, and $e^{-w/4T}\le1$; $\frac{54\pi}{16-\pi}<14$. For the second bound, in the limit of a large lattice, to which $J_c$ and $T_c$ refer, $\kappa$ is at most $16t/\pi^2$, the value for free carriers in a half-filled band: with all levels of negative energy filled by both spins it is $4t$ times the mean $4/\pi^2$ of the positive part of $\cos x+\cos y$. ∎

So in one model, at every density, a stronger attraction alone does not raise the temperature without limit: beyond some strength the upper bound falls as $t^2/w$, because the composites hardly move, and the temperature tends to zero with it. The temperature is bounded by the motion, and the binding is needed besides; that the best case lies where the two are comparable is expected and is not proved here. The numbers $14$ and $224$ are those of a simple proof and are far from sharp: the first bound is the smaller one only for $w>700\,t$. What is proved is the power of $w$ in the upper bound, and that the bound for the motion holds at all temperatures.

#### What is explained and what is not

**ATG.06.P01 (Proposition, what is explained and what is not; a list assembled from the statements it cites).**

<!-- caption: Formation and temperature: what is explained and what is not -->

| Question | Answer here | What remains open |
|---|---|---|
| How high the temperature can be | at most $E_F/2g^2$ in a layer, for any interaction that does not contain the field (ATG.06.C01); in the lattice model at most a number times $t$, and times $t^2/w$ (ATG.06.C04) | a bound of this kind in three dimensions |
| When order forms | exactly when attraction times response exceeds one, in the collective model (ATG.06.T02) | interactions of short range, where the model is an approximation |
| At which temperature | at fixed chemical potential the solution of $V\chi=1$, of which there is at most one, and at most $\frac V4\sum_kc_k$ (ATG.06.T02); for a layer with the label two, under the premises of ATG.06.C03, at most the smaller of $V/4$ and $E_F/8$ | the values of $V$ and of the levels in a given material |
| Why the label is two | exchange (ATG.05.C01); for binding at one place, the capacity of one orbital state (ATG.06.T03) | materials in which several orbital states share a deformation |
| What the attraction is | one source: a shared deformation (ATG.06.T03) | whether it is this one, or an order of spins or charges, in the materials with high transition temperature |

*Conditions of refutation.* A layer in which K holds and coherence is lost by free vortices as in ATG.05.C03, with $k_BT_c>E_F/2g^2$ for its measured label. Two gases of tight composites of the same carriers at the same density, without interaction between composites and with one internal state of a composite in each, whose temperatures do not stand in the ratio of ATG.06.C02.

#### The equations of chapter 6, with their domains and conditions

| Relation | Domain |
|---|---|
| $J\le\hbar^2n/m$ | E, K |
| $k_BT_c\le E_F/2g^2$ | a layer; E, K and the premises of ATG.05.C03 |
| $T_g=T_1g^{-(1+2/d)}$ | TC |
| order $\Leftrightarrow V\chi(\beta)>1$ | CM |
| $E_n=n(\varepsilon-l^2/2k)-wn(n-1)/2$ | DF |
| $k_BT_c\le14z^2t^2/w$ | LM on the square lattice, E and the premises of ATG.05.C03 |

#### Conditions and open points of chapter 6

**Conditional results.** The theorems concern states and models with named properties: ATG.06.T01 on E and K, ATG.06.T02 for CM, ATG.06.T03 for DF, ATG.06.T04 for LM under E. ATG.06.C01 on E, K and the premises of ATG.05.C03; ATG.06.C02 on TC; ATG.06.C03 on the premises of ATG.06.C01 and P; ATG.06.C04 on LM, E and the premises of ATG.05.C03.

**Representability alone.** The collective model represents a material by one number $V$ and a set of levels; the deformation of one place by one variable.

**Missing steps.** The interaction and the levels of a given material from its constituents; the passage from an attraction at one place to the attraction $V$ between pairs; a proof that order forms, and not only bounds, with interactions of short range; bounds of the kind of ATG.06.C04 with sharp numbers and for several orbital states; the mechanism in the materials with high transition temperature; that the label of a film, formed from correlations, is even for electrons in a continuous space or with interactions of long range; a statement of the bounds of this chapter in which the temperature of thermodynamics does not enter.

### A.7 Rotation labels and scale coordinates

**Original forms used.** A0 (I.02.F01): two distinct turns whose difference leaves a body unchanged have the same outcome on it (ATG.07.T02 (1)).

**Results used.** I.11.D01 (for the scale as a coordinate), I.11.T03; ATG.03.T06, ATG.04.T01, ATG.04.T04, ATG.05.T01.

**Premises of this chapter.**

- *(SC)* In the lift of I.11.T03 the form of place is flat and the clock rate constant at one scale; the time and the place change with the scale $s$ by one and the same factor $e^{as}$, $a\ne0$; the coefficient of the scale is constant. The three are joined in one quadratic form in which the time has the sign opposite to that of place and scale. Paper I allows these choices and does not require them; the joint form is added here.

**Notation.** $\theta$: a turn, counted in full circles. $\langle n,\theta\rangle=\sum_in_i\theta_i$. $T_{ts}$, $T_{xs}$, $T_x$: the turns of time with scale, of place with scale, and of place. $\omega$: a third of a turn, $\omega^2+\omega+1=0$.

**Known results.** That the subgroup of a torus that fixes a character $n$ has $\gcd(n)$ components is standard, as are the behaviour of the primes two and three in the rings generated by $i$ and by $\omega$ and the largest group of motions of a space of constant curvature. The use made of them here, for the labels of bodies and with the scale as a coordinate, is that of this paper.

#### Labels of several turns

**ATG.07.D01 (Definition).** A *turn* of a system is a one-parameter family of transformations that returns every reading to itself after a full circle. A part of the system has the *label* $n\in\mathbb Z$ for a turn if the turn by $\theta$ multiplies it by $e^{2\pi in\theta}$; for $r$ commuting turns the label is a vector in $\mathbb Z^r$. A *body* is a sum of parts, on which a turn acts part by part; those of one label are taken together as one part, $S$ is the set of the labels whose part is not zero, and the group $\Lambda(S)$ that they generate is its *lattice*. A *composite* is a product of parts, on every factor of which the turn acts. A part is of the *even kind* for a turn if a full circle leaves it unchanged, and of the *odd kind* if a full circle changes its sign; the labels of the odd kind are counted in half circles and are odd: with the label $m$ the turn by $\theta$ multiplies the part by $e^{\pi im\theta}$. Where parts of the odd kind occur, all labels for this turn are counted in half circles, a label $n$ of the even kind becoming $2n$, and in ATG.07.T01 and ATG.07.T02 the angle of this turn is counted in double circles.

A turn need not be a rotation in space: the change of the phase is one, and so is the exchange of the two fields of ATG.04.T01. That the return is asked of the readings and not of the parts is what admits the odd kind (ATG.03.T06).

**ATG.07.T01 (Theorem, the labels of two turns; formal).** Let a part have the labels $(p,q)\ne(0,0)$, $g=\gcd(p,q)$, $p=gp'$, $q=gq'$. (1) It is unchanged by $(\theta_1,\theta_2)$ exactly when $p\theta_1+q\theta_2\in\mathbb Z$. (2) These turns form $g$ pieces, the $k$-th given by $p'\theta_1+q'\theta_2\in k/g+\mathbb Z$, $0\le k<g$, and every piece occurs. (3) Each piece is a closed curve that winds $q'$ times in the first turn and $-p'$ times in the second. (4) $v_\ell(g)=\min(v_\ell(p),v_\ell(q))$ at every prime $\ell$, with $v_\ell(0)=\infty$. (5) The turns that change the part at most by its sign form $2g$ pieces. *(Formal: `pieces_two`, `piece_unique`, `piece_nonempty`, `piece_direction`, `piece_closes`, `pieces_prime_by_prime` for labels other than zero, `up_to_sign`; `turnFactor_eq_one_iff`, for (1); `piece_connected`, for (3); `exponent_of_gcd_of_labels`, for (4) where one label is zero; `piece_closes_first_at_one`, for (3), that the curve closes for the first time at the parameter one; `changed_at_most_by_sign_iff`, for (5), that the part changes at most by its sign exactly when $2(p\theta_1+q\theta_2)$ is an integer.)*

*Proof.* (1) is the definition. (2) $g(p'\theta_1+q'\theta_2)$ is an integer $m$; write $m=k+gj$. A piece occurs since $p'$ and $q'$ have no common divisor. (3) Along $(q',-p')$ the value $p'\theta_1+q'\theta_2$ is constant, and at the parameter one both angles have advanced by integers. Two points of a piece differ by a solution of $p'\theta_1+q'\theta_2\in\mathbb Z$, which modulo $\mathbb Z^2$ lies on the line through zero in that direction. (5) is (2) for the labels $(2p,2q)$. ∎

For one turn the number of turns that are not told apart is $|n|$ (ATG.04.T04): there the divisor counts points. For two turns it counts closed curves.

**ATG.07.T02 (Theorem, a body with many labels; formal in part).** Let $S\subset\mathbb Z^r$ be the set of the labels of a body with finitely many parts, or with infinitely many whose sum converges in a norm that the turns keep. (1) A turn leaves the body unchanged exactly when it leaves unchanged every label of $\Lambda(S)$; two bodies with the same lattice are left unchanged by the same turns. (2) It leaves the body unchanged up to a common phase exactly when it leaves unchanged the differences of the labels of $S$. (3) The turn number $i$ alone, by $1/d$ of a circle, leaves the body unchanged exactly when $d$ divides the $i$-th entry of every label. (4) For $r=1$ the condition (1) for two labels is that for their greatest common divisor. (5) A composite of parts with the labels $n_1,\dots,n_k$ has the one label $n_1+\dots+n_k$. *(Formal: `unchanged_iff_lattice`, `same_lattice`, `up_to_phase_iff`, `named_return`, `one_turn_common_label`, `label_is_count`; `parts_of_distinct_labels_independent`, `sum_unchanged_iff_each_part`, for finitely many parts with different factors; `turnFactor`, `turnFactor_eq_one_iff`, `exists_turnFactor_ne`, the passage from factors to labels; `body_unchanged_iff_lattice`, `body_unchanged_up_to_phase_iff`, (1) and (2) for finitely many parts; `body_unchanged_iff_lattice_hasSum`, `body_unchanged_up_to_phase_iff_hasSum`, for a convergent sum of any number of parts in a space with an inner product that the turns keep. `composite_has_sum_of_labels`, (5) for several turns at once. By hand: infinitely many parts where the turns keep a norm only.)*

*Proof.* (1) Parts with different labels are linearly independent, so the body is unchanged exactly when each part is; for infinitely many parts the mean of the turned body over all $\theta$ with the factor $e^{-2\pi i\langle n,\theta\rangle}$ is the part of the label $n$, which gives the same. The $n$ with $\langle n,\theta\rangle\in\mathbb Z$ form a group; it contains $S$ exactly when it contains $\Lambda(S)$. (2) Subtract one label. (3) and (4) are computations. (5) The factors multiply. ∎

Part (4) is ATG.05.T01; so the lattice of a body is what the common label of a coherent state becomes when there are several turns. A sum of parts has the labels of all its parts, and a composite has the sum of the labels of its factors. So the charge of a composite, its label for the turn of the phase, is the net number of units of charge in it.

#### The equation of the labels

**ATG.07.T03 (Theorem, two labels or three; formal).** Let $J$ be the generator of a turn on a complex space, taken with respect to the angle in radians, a part of label $n$ satisfying $Jv=in\,v$. (1) If $J^2=-1$, every label solves $n^2=1$: the labels are among $1$ and $-1$, no part other than zero has the label zero, and every $v$ is the sum of one part of each. (2) If $J^3=-J$, every label solves $n^3=n$: the labels are among $-1,0,1$, and $v$ is the sum of the part $v+J^2v$ of label zero and of the parts $\frac12(-J^2v\mp iJv)$ of the labels $\pm1$; the part of label zero is cut out by a projection that annihilates the other two. (3) In three dimensions the turn about a direction $\hat k$, $J=\hat k\times$, is of the second kind, and $\hat k$ has the label zero. *(Formal: `labels_two`, `labels_three`, `label_of_full_turn`, `no_part_of_label_zero`, `part_label`, `two_parts`, `label_of_partial_turn`, `rest_label`, `sense_label`, `three_parts`, `rest_idem`, `rest_of_sense`, `cross_cube`, `along_label_zero`.)*

*Proof.* $J^2v=-n^2v$ and $J^3v=-in^3v$. The decompositions are verified by applying $J$. $\hat k\times(\hat k\times(\hat k\times v))=-\hat k\times v$. ∎

The hypotheses exclude higher windings: a turn can move every part and have the labels $\pm1$ and $\pm2$ together, and then $J^2\ne-1$. The equation gives the labels that are allowed; which of them occur depends on the system.

#### The primes two and three

**ATG.07.T04 (Theorem, the primes two and three as turns; formal).** (1) If $i^2=-1$ then $2=-i(1+i)^2$; if $\omega^2+\omega+1=0$ then $3=-\omega^2(1-\omega)^2$ and $\omega^3=1$. (2) $a^2+b^2=3$ and $a^2-ab+b^2=2$ have no integer solutions: three is not a norm from $\mathbb Z[i]$, and two is not a norm from $\mathbb Z[\omega]$. (3) There are integer changes of description of two cycles, of determinant one, of the orders $3$, $4$ and $6$; every such change of finite order has one of the orders $1,2,3,4,6$. (4) $n^3-n$ is divisible by $6$ and $(n-2)(n-1)n(n+1)(n+2)$ by $120$ for every integer $n$; the labels $-1,0,1$ are a complete set of residues modulo three. (5) An integer prime to $6$ has a square that is $1$ modulo $24$, and an integer modulo $6$ is fixed by its residues modulo two and modulo three. *(Formal: `two_from_quarter_turn`, `three_from_third_turn`, `third_turn_cube`, `three_whole_in_square`, `two_whole_in_triangle`, `orders_of_traces`, `cube_mod_three`, `six_dvd_cube_sub`, `five_consecutive`, `labels_residues`, `square_mod_24`, `six_classes`, `orders_are_least`, `finite_order_orders`; `three_changes_det_one`, for (3); `labels_complete_residues`, `labels_incongruent_mod_three`, for (4).)*

*Proof.* (1), (2), (4), (5) are computations. (3) A change $A$ of finite order has eigenvalues that are roots of unity with the integer sum $\operatorname{tr}A\in\{-2,-1,0,1,2\}$, and it is diagonalizable; with determinant one the five traces give the orders $2,3,4,6,1$. ∎

Each of the two primes is, up to a unit, the square of one element in the ring of its turn, and stays prime in the ring of the other: in the terms of chapter 2, the exponent of the prime is doubled in one ring and unchanged in the other. No other prime is the order of a change of two cycles.

#### The scale as a coordinate

**ATG.07.C01 (Conditional theorem, the turns of the scale model; under SC; formal).** Put $z=e^{-as}$. After a change of the units of time and place by one factor the joint form is, up to a constant factor,

$$
\frac{-dt^2+d\mathbf x^2+dz^2}{z^2} .
$$

(1) The fields

$$
T_{ts}=\tfrac12(1+t^2+\mathbf x^2+z^2)\partial_t+t(\mathbf x\cdot\nabla+z\partial_z),\qquad
T_{xs}=\tfrac12(1+t^2-\mathbf x^2-z^2)\partial_{x_1}+x_1(t\partial_t+\mathbf x\cdot\nabla+z\partial_z),
$$

and $T_x=x_2\partial_{x_3}-x_3\partial_{x_2}$ are motions of this form, and any two of them commute. (2) In the coordinates $U=(1-t^2+\mathbf x^2+z^2)/2z$, $T=t/z$, $X_i=x_i/z$, $V=(1+t^2-\mathbf x^2-z^2)/2z$ the model is a part of the quadric $U^2+T^2-\mathbf X^2-V^2=1$, and the three fields are the rotations of the planes $(U,T)$, $(X_1,V)$ and $(X_2,X_3)$. On the quadric they are turns: each is the identity after a full circle, and none is the identity before. *(Formal: `H_motion`, `K_motion`, `J_motion`, `hasDerivAt_H`, `hasDerivAt_K`, `HK_commute`, `HJ_commute`, `KJ_commute`, `quadric`, `H_turns`, `K_turns`, `J_turns`, `full_circle`, for the full and the half circle; `joint_form_in_scale_coordinate`, the joint form from SC; `hasDerivAt_remaining_components`; `U_V_unchanged_under_place_turn`; `planes_no_common_direction`; `rate_of_form_along_field`, `three_fields_are_motions`, the criterion for a motion with which the proof begins; `rotation_of_rates`, from the rates to the rotation by an angle; `rotation_moves_before_full_circle`, `turns_none_before_full_circle`, that none is the identity before the full circle, and that $T_{ts}$ moves every point of the model before it; `rates_are_derivatives_along_motion`, that the rates of `H_turns`, `K_turns`, `J_turns` are the derivatives of the six coordinates along a motion; `rotation_of_rates_on`, `time_scale_turn_is_rotation`, `place_scale_turn_is_rotation`, `place_turn_is_rotation`, that along a motion of each field its plane is turned by the angle of the parameter and the other four coordinates do not change, for the parameters for which the motion stays in the model; `six_coordinates_fix_point`, that the six coordinates fix the point, $1/z=U+V$.)*

*Proof.* The rate of change of the form along a field $\xi$ vanishes when $z\,\eta(v,D\xi\,v)=\xi^z\eta(v,v)$ for all $v$, with $\eta$ the form without the factor $z^{-2}$; for the three fields this is an identity of polynomials. In the six coordinates the rates of change are $\dot T=U$, $\dot U=-T$, and zero for the other four, and correspondingly for the other two. So along a motion, as long as it stays in the model, the plane is turned by the angle of the parameter. Along $T_{ts}$ the coordinate $V$ is constant and $U^2+T^2=1+\mathbf X^2+V^2>V^2$, so that $U+V=1/z$ would vanish within a full circle: a motion along $T_{ts}$ leaves the model before, and the full turn belongs to the quadric. ∎

*What the premise decides.* For the form $-e^{2as}dt^2+e^{2bs}d\mathbf x^2+ds^2$ the number of independent motions is $15$ for $a=b$, $11$ for $a=0\ne b$, $9$ for $b=0\ne a$, and $8$ for $a\ne b$ both different from zero; the turn $T_{ts}$ is present for $a=b\ne0$ and for $b=0\ne a$, the turn $T_{xs}$ for $a=b$ and for $a=0$ (by hand, from the equations of a motion; program Q08 counts the motions, for one pair $a$, $b$ of each kind, among fields with components of low degree). So a turn of time with scale exists only if the time changes with the scale, and then only if the place changes by the same factor or not at all. A turn of place with scale exists if the place changes by the same factor as the time, the case in which neither changes included, or if the time does not change.

#### The equations of chapter 7, with their domains and conditions

| Relation | Domain |
|---|---|
| $p\theta_1+q\theta_2\in\mathbb Z$: $\gcd(p,q)$ closed curves | labels $(p,q)\ne(0,0)$ |
| a body is unchanged $\Leftrightarrow$ its lattice is | any number of commuting turns |
| $n^2=1$; $n^3=n$ | $J^2=-1$; $J^3=-J$ |
| $2=-i(1+i)^2$; $3=-\omega^2(1-\omega)^2$ | commutative rings with $i$; with $\omega$ |
| $T_{ts}$, $T_{xs}$, $T_x$ commute | SC |

#### Conditions and open points of chapter 7

**Conditional results.** ATG.07.C01 on SC.

**Representability alone.** The model of ATG.07.C01 represents the scale by one coordinate; its quadric is a completion of the model and adds places and times that the model does not contain.

**Missing steps.** A reason within Paper I for SC. The relation of the open scale of this chapter to the closed scale direction of chapter 9 and to the step of the scale under which an order of a material repeats (chapter 10).

### A.8 The label lattice of free light

**Original forms used.** A0 (I.02.F01), through chapters 4 and 7.

**Results used.** ATG.04.T01, ATG.04.T04, ATG.04.T05, ATG.05.C01, ATG.07.D01, ATG.07.T01 to ATG.07.T03, ATG.07.C01.

**Premises of this chapter.**

- *(PL)* A body of free light is a complex field $\mathbf F$ with $i\,\partial_t\mathbf F=\nabla\times\mathbf F$ and $\nabla\cdot\mathbf F=0$ (ATG.04.T01, in units of time and length in which its rate is one), for which $\mathcal E$ and $\mathcal K$ are finite.
- *(PS)* The scale takes part in the law of light as a further direction equal to those of place. ATG.08.T01 holds in the directions of time, place and scale, and the field makes stationary a cost quadratic in $F$, with one weight for all faces without the time and one of the opposite sign for all faces with the time. Rates are those of the continuous limit, in units in which the two weights are equal in size. The places do not change along this scale; it is not the scale of ATG.07.C01 under SC.

PL and PS define two systems, light on the places and light on places and scales. They are used in different statements and never together.

**Notation.** On the places alone $T_{ts}$, $T_{xs}$, $T_x$ are the fields of ATG.07.C01 with $z=0$. They keep the equation of PL and are defined without SC. $(n,a,b)$: the labels of the parts of a body of light for them; a turn acts on a body by carrying it along, so that the displacement by $\tau$ gives $\mathbf F(t-\tau)$ and a part that changes as $e^{-in\tau}$ has the label $n$. $R$: the size to which $T_{ts}$ refers. $\mathcal E$: the energy, $\mathcal K=\int r^2u\,d^3x$ at the central time, with $u=\frac12|\mathbf F|^2$ the density of energy. The *reading* of a turn or motion of a body of one sense is $\frac12\int\mathbf F^*\cdot(\nabla\times)^{-1}G\mathbf F\,d^3x$, where $G\mathbf F$ is $i$ times the rate of change of $\mathbf F$ along it, the parameter of a turn being counted in radians; for the displacement in time $G=\nabla\times$, and the reading is $\mathcal E$. $N>0$: the amount, the size of the reading of the turn $\mathbf F\mapsto e^{i\chi}\mathbf F$ of such a body, for which $G=-1$. The action constant is one.

**Known results.** That the source-free equations keep their form under the transformations of the group with fifteen parameters is due to Cunningham (1910) and Bateman (1910). The eigenvalues $\pm n$, $n\ge2$, of the curl on the round sphere of three dimensions, each with the multiplicity $n^2-1$, are known; see Capoferri and Vassiliev (2023), Remark D.2, with references. The parts of free light as one irreducible system of the group with fifteen parameters are treated by Mack and Todorov (1969), and the construction of fields from the closed space by Lechtenfeld and Zhilin (2018) and by Lechtenfeld and Kumar (2020), who order them by the harmonics of the sphere. Fields with linked and knotted lines for every pair $(p,q)$, with their conserved ratios and the number of their core lines, were given by Kedia et al. (2013). What we did not find in the sources read: the labels as a lattice with its loss at the prime two, the linked pieces obtained from the turns that keep the body, and the part of label zero with the scale.

#### A law of differences of integers

**ATG.08.T01 (Theorem, the boundary of a boundary; formal).** Let the sites be the vectors of $\mathbb Z^d$, and let $A_j(x)$ be an integer on the link from $x$ in the direction $j$. Put $\Delta_if(x)=f(x+e_i)-f(x)$ and $F_{ij}=\Delta_iA_j-\Delta_jA_i$, the count round an elementary face. (1) $F_{ij}=-F_{ji}$, and for all $i,j,k$

$$
\Delta_iF_{jk}+\Delta_jF_{ki}+\Delta_kF_{ij}=0 .
$$

(2) $F$ is unchanged when $A_j$ is replaced by $A_j+\Delta_jl$ for any integers $l(x)$ on the sites. (3) For every antisymmetric $G_{ij}$, with real values, the source $J_j=\sum_i\Delta_iG_{ij}$ satisfies $\sum_j\Delta_jJ_j=0$. *(Formal: `face_antisymm`, `boundary_of_boundary`, `unchanged_by_labels`, `source_kept`, `count_of_faces`.)*

*Proof.* The differences commute, and each term occurs twice with opposite signs. ∎

These are identities of integers; they hold on the network $\mathbb Z^d$ of any number $d$ of directions, without a limit and without a unit. For the four directions of time and place the faces are $6=3+3$, the two triples that become the two fields, and (1) becomes the pair of equations without source. Let now $A$ have real values, and let the cost be $\frac12\sum_{i<j}w_{ij}F_{ij}^2-\sum_jA_jJ_j$ summed over the sites, the weights of the faces with the time having the opposite sign to the others. It is stationary on variation of $A$ when $G_{ij}=w_{ij}F_{ij}$ has the source $J$, up to a sign fixed by the order of the indices, with the differences taken backward, $f(x)-f(x-e_i)$, for which (3) holds with the same proof. This is the other pair (the variation by hand), and (3) is the conservation of charge; without the term in $J$ the source is zero. So of the two pairs one is an identity of counting and the other states what a source is. With the scale as a fifth direction there are $10=3+3+3+1$ faces.

#### The labels of a body of free light

**ATG.08.C01 (Conditional theorem, the labels of free light; under PL; formal in part).** (1) A body of free light is a sum, in general infinite, of parts with labels $(n,a,b)$; it converges in the reading $\frac12(\mathcal E+\mathcal K)$. One sense is the part of $\mathbf F$ on which $\nabla\times$ on the closed space is positive, the other that on which it is negative; the labels of the second are read on the complex conjugate of $\mathbf F$, and on $\mathbf F$ itself they have the opposite signs. For one sense the labels that occur are exactly those with

$$
n\ge2,\qquad n+a+b\ \text{even},\qquad |a+b|\le n,\qquad |a-b|\le n-2,
$$

and for the other sense those with $b$ replaced by $-b$. For both together: $n\ge2$, $n+a+b$ even, $|a|+|b|\le n$, and $|a|+|b|\le n-2$ if $ab=0$. (2) Each sense has $n^2-1$ independent parts of the label $n$. (3) On the closed space on which $T_{ts}$ is the displacement in time, the operation $\nabla\times$ falls into three parts, at the place number $j$ with the rates $2j+2$, $0$ and $-2j$; the part of rate zero consists of the gradients. It is stationary, and it is absent from a body without source. *(Formal: `three_rates`, `triples_plus`, `triples_iff`, `no_label_below_two`, `parity_of_triples`, `count_of_label`, for the arithmetic of the rates, of the triples and of the count; the passage to the closed space, the form of $\nabla\times$ on it and the decomposition of the vector fields by hand; checked by program Q08.)*

*Proof.* By the invariance of the equation, due to Cunningham (1910) and Bateman (1910), the flow of $T_{ts}$ is the displacement in time $\tau$ on the product of the line of times with the sphere of radius one, with the equation $i\partial_\tau\mathbf F=\nabla\times\mathbf F$ there; the integral of $|\mathbf F|^2$ over the sphere is $\mathcal E+\mathcal K$, so a body of PL is carried to a square-integrable field without divergence, and conversely. The sphere is the group of unit quaternions, with commuting actions from the left and from the right. In a frame invariant under one of them a vector field is a function with values in $\mathbb C^3$. The functions are the sum over $j=0,\frac12,1,\dots$ of the products of the representation $j$ of the one action with $j$ of the other, and in this frame $\nabla\times=2+2\,\mathbf L\cdot\mathbf S$, with $\mathbf L$ in the representation $j$ and $\mathbf S$ in the representation $1$. On the total $c\in\{j+1,j,j-1\}$ one has $2\,\mathbf L\cdot\mathbf S=c(c+1)-j(j+1)-2$, hence the values $2j+2$, $0$ (for $j\ge\frac12$) and $-2j$ (for $j\ge1$), for one orientation of the frame. The parts with the value $n=k+2$ are $(\frac k2+1,\frac k2)$, of dimension $(k+3)(k+1)=n^2-1$; those with the value $-n$ are $(\frac k2,\frac k2+1)$ and give, after complex conjugation, the other sense. $T_{xs}$ and $T_x$ are the sum and the difference of the turns of the two actions, so $a$ and $b$ are the sum and the difference of the two projections, $|a+b|/2\le\frac k2+1$ and $|a-b|/2\le\frac k2$. The parts with $c=j$ have the dimension of the gradients of the functions with the same $j$, and the curl of a gradient vanishes. ∎

The least label is two. The integers of a body of light belong to its turns; none of them is an amount of energy, and none is introduced by a separate rule.

**ATG.08.T02 (Theorem, the lattice of light; formal).** The triples of ATG.08.C01 generate exactly the triples of integers with $n+a+b$ even, a sublattice of index two in $\mathbb Z^3$. *(Formal: `lattice_index_two`, `parity_of_triples`, `triples_iff`, `occurring_triples_index_two`; the remark on one sense at the end of the proof by hand.)*

*Proof.* $(2,0,0)$, $(3,1,0)$, $(2,1,1)$ and $(2,1,-1)$ occur and generate every triple of even sum; every triple that occurs has an even sum. One sense alone is enough, since with $(3,0,1)$ in the place of $(2,1,-1)$ the group is the same. ∎

The *joint loss* of a lattice of finite index in $\mathbb Z^r$ at a prime is the logarithm of the part of the index that is a power of this prime; for $r=1$ it is that of ATG.04.T05.

By ATG.07.T02 the half circle of all three turns together leaves every body of free light unchanged. Free light has a joint loss $\log2$ at the prime two and none at any other prime: the counterpart, for three turns, of the even common label of a superconductor (ATG.05.C01). A particular body can have a smaller lattice and further losses.

**ATG.08.C02 (Conditional theorem, readings and least size; under PL; formal in part).** (1) A body of one sense with the amount $N$ and the labels $(n,a,b)$ for turns that refer to the size $R$ has the energy, the momentum along the direction of $T_{xs}$ and the angular momentum about that direction of the sizes

$$
\mathcal E=\frac{nN}R,\qquad |P|=\frac{|a|N}R,\qquad |L|=|b|N,\qquad \mathcal K=R^2\mathcal E .
$$

(2) Every body of one sense with the amount $N$ satisfies $\mathcal E\,\mathcal K\ge4N^2$, with equality exactly when, at the size $R=\sqrt{\mathcal K/\mathcal E}$, all its parts have $n=2$. *(Formal: `least_size`, from the bound for every $R$; `least_size_of_parts`, `least_size_of_parts_tsum`, the bound and the case of equality for finitely many and for any number of parts, from the reading as the sum of the labels times the amounts; the readings of the turns, and that the reading of a body is this sum, by hand; checked by program Q08.)*

*Proof.* *The form.* Let $\mathbf A=(\nabla\times)^{-1}\mathbf F$, so that $\partial_t\mathbf A=-i\mathbf F$, and let $A$ be the one-form with the spatial part $\mathbf A$ and no part along the time. The spatial part of $dA$ is $\mathbf F$ and its part along the time $-i\mathbf F$. The form $\frac12\int\mathbf F^*\cdot(\nabla\times)^{-1}\mathbf F\,d^3x=\frac12\int\mathbf A^*\cdot(\nabla\times\mathbf A)\,d^3x$ is half the integral of $\bar A\wedge dA$ over a slice of time. It contains no measure of distance, and $d(\bar A\wedge dA)=d\bar A\wedge dA=0$, because its two terms are $-i\mathbf F^*\cdot\mathbf F$ and $i\mathbf F^*\cdot\mathbf F$ up to a common factor. So it is the same on every slice, also on one that a motion has carried along, and the motions that keep the equation keep it. Hence parts with different labels have no common term in it, and readings and amounts add over the parts; for infinitely many parts by continuity, since $(\nabla\times)^{-1}$ on the closed space has at most the size $\frac12$. (1) On a body with one triple of labels $G$ is, for each of the three turns, the label up to a sign, so the reading is the label times the amount in size. A motion that is $f\,\partial_t$ at the central time has the reading $\int fu\,d^3x$. For $T_{ts}$ at the size $R$, $f=\frac12(R+r^2/R)$, and the reading is $\frac12(R\mathcal E+\mathcal K/R)$. For $M=R\,\partial_t-T_{ts}$, $f=\frac12(R-r^2/R)$, and the reading is $\frac12(R\mathcal E-\mathcal K/R)$. Here $[T_{ts},[T_{ts},M]]=-M$, so $M$ carries a part of the label $n$ into parts of the labels $n+1$ and $n-1$, and its reading vanishes in a body with a single $n$. So $R\mathcal E=\mathcal K/R=nN$. The motion $R\,\partial_{x_1}-T_{xs}$ satisfies the same relation with $T_{ts}$, so $|P|R=|a|N$; and $|L|=|b|N$ is the reading of $T_x$. (2) A general body is a sum of parts with $n\ge2$, so $\frac12(R\mathcal E+\mathcal K/R)\ge2N$ for every $R$; take $R^2=\mathcal K/\mathcal E$. ∎

For a body with one triple of labels energy is label over size: at one size the energies for one amount are the multiples $2,3,4,\dots$ of $N/R$. This integer is the label $n$. Whether the amount $N$ is itself counted in integers is a separate question, which this chapter does not answer.

**ATG.08.C03 (Conditional theorem, product bodies and linked pieces; under PL; formal in part).** (1) The labels of one sense with $n=a+b$ are those with $a\ge1$ and $b\ge1$. (2) They are the labels of the fields $\nabla\alpha^p\times\nabla\beta^q$ of Kedia et al. (2013), with $a=p$, $b=q$ up to orientation; for these the momentum, the angular momentum and the amount divided by the energy are $p/(p+q)$, $q/(p+q)$ and $1/(p+q)$ in size at $R=1$. (3) The turns of $T_{xs}$ and $T_x$ that keep such a body up to its sign form $2g$ closed curves, $g=\gcd(p,q)$, each winding $q/g$ and $p/g$ times; the core lines of one of its two fields are $2g$ orbits of this kind, and two of them are linked $pq/g^2$ times. *(Formal: `product_bodies`, `up_to_sign`, `pieces_two`; the identification of the fields and the linking number by hand; checked by program Q08.)*

*Proof.* (1) is arithmetic. (2) $\alpha$ and $\beta$ are the two coordinates on which the turns act by single phases, with the labels $(1,1,0)$ and $(1,0,1)$ up to orientation. By the condition of Bateman, which they satisfy, the two-form $d(\alpha^p)\wedge d(\beta^q)$, whose spatial part is the field named, belongs to a body of one sense. The turns act on forms in time and place together, and the differential commutes with them; a product adds labels (ATG.07.T02), so the labels are $(p+q,p,q)$. The ratios are ATG.08.C02. (3) The first part is ATG.07.T01. At the central time, where $|\alpha^p\beta^q|$ is largest, that is $|\alpha|^2:|\beta|^2=p:q$, put $\alpha=\cos\eta\,e^{i\xi}$, $\beta=\sin\eta\,e^{i\zeta}$ up to constant phases and orientation, so that $\tan^2\eta=q/p$ there. The two-form is $pq\,\alpha^p\beta^q\big[-i\,d\eta\wedge(\cot\eta\,d\xi+\tan\eta\,d\zeta)-d\xi\wedge d\zeta\big]$. Where $\alpha^p\beta^q$ is real, its imaginary part annihilates the direction $q\,\partial_\xi-p\,\partial_\zeta$, which is then that of the line of the imaginary part of the field; along it the phase $p\xi+q\zeta$ is constant, so the line is an orbit of these turns. Where $\alpha^p\beta^q$ is imaginary the same holds for the real part. In each case there are two values of the phase and $g$ curves for each. Two parallel closed curves on a torus, winding $q/g$ and $p/g$ times, are linked by the product of the two numbers. ∎

For $p=0$ or $q=0$ the field vanishes, in agreement with (1). The ratios and the number of core lines are those given by Kedia et al. (2013); here they follow from the labels. For $p=1$ or $q=1$ that paper states twice the linking number found here; the integral of Gauss gives $pq/g^2$ (program Q08). The equations of Maxwell admit every pair; the labels say what the pair counts.

#### The displacement in time

**ATG.08.T03 (Theorem, the displacement as a limit of turns; formal).** Let $T_R$ be the turn $T_{ts}$ at the size $R$, on the places. (1) $R\,T_R-R'\,T_{R'}=\frac12(R^2-R'^2)\,\partial_t$. (2) $\frac2R\,T_R$ differs from $\partial_t$ by a field whose component in time is $(t^2+r^2)/R^2$ and whose component along the place $\mathbf x$ is $2t\mathbf x/R^2$. *(Formal: `displacement_from_two_sizes`, for (1); `near_the_centre_components`, for the components in (2) with their signs, `near_the_centre`, for their absolute values; `displacement_limit`, for the limit $R\to\infty$ below.)*

*Proof.* $T_R=\frac12(R+(t^2+r^2)/R)\partial_t+\frac tR\,\mathbf x\cdot\nabla$. ∎

In a region small against $R$, and for times small against $R$, a body with the label $n$ is seen to change at the rate $2n/R$, twice its mean rate $n/R$. For $R\to\infty$ the field $\frac2RT_R$ goes over into the displacement in time, with a difference of the order $(t^2+r^2)/R^2$, and the possible values $2n/R$ become dense: a continuous frequency takes the place of the label. This concerns the transformations; how fast the readings of a given sequence of bodies converge depends on the sequence. The bodies themselves satisfy the equations of Maxwell exactly; what appears only in the limit is the description by a frequency. That description shows neither the labels, nor their parity, nor the pieces.

#### The two senses, the label zero and the scale

**ATG.08.T04 (Theorem, light and the odd kind; formal).** (1) The labels of a product of two parts of the odd kind, each with the label $1$ or $-1$ in half circles, are $2$, $0$ and $-2$, of which $0$ occurs twice and the others once. (2) The product is of the even kind. *(Formal: `square_labels`, `zero_label_twice`, `square_even`, `odd_kind_full_turn`, `square_full_turn`.)*

*Proof.* Enumeration, and $e^{i\pi m}=(-1)^m$. ∎

At one place the field $\mathbf F$ of light is the symmetric part of such a product and has the labels $2,0,-2$, each once; the remaining part of label zero is unchanged by all turnings of space and does not occur in $\mathbf F$. The two factors are equal where the two fields are perpendicular and of equal size; see Kedia et al. (2013). In the unit of $\mathbf F$ its two senses are the labels without loss of ATG.04.T04; in the unit of the odd kind they are $\pm2$ and lose $\log2$. ATG.05.C01 excludes odd coherent labels where a quantity of odd label changes the sign of a product on exchange. This premise is not made for light, so for the turn $\mathbf F\mapsto e^{i\chi}\mathbf F$ a body of light can have the common label one. That the sign on exchange goes with the odd kind of ATG.07.D01 is not used and not shown here.

**ATG.08.C04 (Conditional theorem, the part of label zero; (1) under the evolution of ATG.04.T01, (2) and (3) under PS; formal in part).** (1) For a body that advances with the wave vector $q\hat k$ in the places alone, the part of label zero for the turn about $\hat k$ has the rate zero, and with $\nabla\cdot\mathbf F=\rho$ it is $\rho\hat k/iq$, which changes only with $\rho$. (2) On places and scale, for an advance $q$ along $\hat k$ and $\kappa$ along the scale, three directions are across the advance; the third,

$$
\frac{\kappa\hat k-q\hat\sigma}{\sqrt{q^2+\kappa^2}} ,
$$

has the label zero for the turn about $\hat k$ and the share $\kappa^2/(q^2+\kappa^2)$ along the place. All three parts have the same rate $\sqrt{q^2+\kappa^2}$, and the part along the advance has the rate zero. (3) If the scale direction is closed with the length $L$, the third part has a component along the place only at rates of at least $2\pi/L$. *(Formal: `along_label_zero`, `third_direction`, `share_along_place`, `across_rate`, `along_rate`, `three_parts_same_rate`; `closed_scale_third_part`, for (3); the rates in the continuous limit by hand.)*

*Proof.* (1) $\nabla\times$ acts as $iqJ$ with $J=\hat k\times$, hence as $-qn$ on a part of the label $n$, and the divergence reads $iq\,\hat k\cdot\mathbf F=\rho$. (2) Choose the labels of the sites so that the component of $A$ along the time vanishes. Then the second rate of $A$ is minus $(P\cdot P)A-(P\cdot A)P$, $P=(q\hat k,\kappa)$, so that the squared rate is $P\cdot P$ across the advance; without source $P\cdot\dot A=0$, and the part along the advance is stationary. (3) A field that returns after the length $L$ has $\kappa\in2\pi\mathbb Z/L$, and for $\kappa=0$ the share is zero. ∎

In the places alone two of the three parts have a rate other than zero; these are the two senses. The third is there bound to a source, the boundary of an order. With the scale it advances as well. For $\kappa=0$ it advances with the rate $q$, lies along the scale and has no component along the place; such a component occurs only at rates of at least $2\pi/L$. No part of light of this kind has been reported. If the sources used excite it at every rate at which it exists, and a search that would have shown it at all rates up to $\omega_{\max}$ has not found it, then under PS $L\le2\pi/\omega_{\max}$, in units in which the rate of light is one.

#### The equations of chapter 8, with their domains and conditions

| Relation | Domain |
|---|---|
| $\Delta_iF_{jk}+\Delta_jF_{ki}+\Delta_kF_{ij}=0$ | integers on the links of $\mathbb Z^d$ |
| $n+a+b$ even, $n\ge2$ | free light on the places, PL |
| $\mathcal E=nN/R$; $\mathcal E\mathcal K\ge4N^2$ | one sense, PL; action constant one |
| $2g$ core lines, linked $pq/g^2$ times | the fields of Kedia et al. (2013) |
| rate $\sqrt{q^2+\kappa^2}$ for three parts | light on places and scales, PS |

#### Conditions and open points of chapter 8

**Conditional results.** ATG.08.C01 to ATG.08.C03 on PL; ATG.08.C04 on ATG.04.T01 in (1) and on PS in (2) and (3).

**Representability alone.** The triples represent a body by its labels for three turns; bodies with the same lattice can differ.

**Missing steps.** The relation of the two systems of PL and PS. A coupling between scales that would make some labels stable and others not: PL leaves all of them equal. The action between light and matter other than charge: chapter 10 gives what a material keeps of the labels of light; the response is not derived.

### A.9 Charge interactions across positions and scales

**Original forms used.** A0 (I.02.F01), through chapters 4 and 7.

**Results used.** ATG.04.T05, ATG.04.T06, ATG.04.C05, ATG.04.C09, ATG.05.D01, ATG.06.T03, ATG.07.T04, ATG.07.C01, ATG.08.T01, ATG.08.T04, ATG.08.C04.

**Premises of this chapter.**

- *(CO)* At every place there is a closed scale direction of $M$ steps, or of the length $L$. A charge order is a number $F_l$ on each link $l$ of this set of places and scales, with the energy $\sum_lF_l^2/2e_l$, $e_l>0$; its boundary is the density of the charge labels, and the order at rest is the one of least energy. A carrier of the label $n$ has the density $n\,w(\sigma)$ on the scales, $w\ge0$, $\sum_\sigma w(\sigma)=1$. A turn of the scale keeps the energy, and the density of the charge labels is a reading, unchanged by a turn.
- *(CS)* In addition to CO: the weights of the links along the scale do not depend on the place, those between places do not depend on the step, on the place or on the direction, for a scale of the length $L$ the weights along the scale lie between two positive numbers, and the places are the continuous space of three directions.
- *(ZL)* Labels are integers in a stated unit of charge (ATG.04.C05), and where a network is used the weights of its links are integers.
- *(OK)* A carrier of charge is of the odd kind for the turn of the scale, light is of the even kind (ATG.08.T04), the return of a system of parts is the product of the returns of the parts, and the return and the total charge are kept in a conversion. The charges $\frac23$, $-\frac13$, $-1$ and their opposites that occur are themselves additive charges.
- *(SL)* Carriers of spin one half at rest, at most one at a place, $P$ places on each sublattice, freely distributed, with the energy $-c\,W+uN^2/2$, $c,u>0$, where $W=|\sum_X\theta_X\mathbf S_X|^2$, $\mathbf S_X$ is the total spin on the sublattice $X$, and $\theta_X$ are the phases of a turn carried by every link: $1,-1$ for two sublattices, $1,\omega,\omega^2$ for three.

**Notation.** $F_l$ is the order whose boundary is the charge; it is the quantity $G$ of ATG.08.T01 and not the count $F_{ij}$ of a face. $\epsilon_4$: the weight of the links when it is one and the same in all directions; $\epsilon=L\epsilon_4$. $a$, $b$, $c$: net numbers of carriers with the charges $\frac23$, $-\frac13$, $-1$, not the labels of chapter 8; $m$: the number of parts of the odd kind without charge. $N_+$, $N_-$: the amounts of the two senses of light. $B$: a block, a set of places and scales; $N_B$ the charge label in it, $w_B\ge0$ its weight. $\mathsf K$: the matrix of a network. $d_S$: the greatest common divisor of the stable numbers of carriers, the *structural label*; it is not the common label of ATG.05.D01. $w(\varrho)$, $V(r)$: the weight of the balls and the law of distance; $\mu$: a decay; $\ell$: the factor of a change of size. In ATG.09.C06 only: $t$ the size of the element of the motion (elsewhere in the chapter an integer label of a network), $g$ the coupling, $n$ the density, $\lambda=gn$, $D$ the field, $r$ a ratio of amplitudes (elsewhere the distance), and $a$, $c$, $d$, $m$ the coefficients and the size of an order in part (4).

**Known results.** The representation of $1/r$ by balls of all centres and radii is known in the theory of the stability of matter, where it is ascribed to Fefferman and de la Llave (1986); its extension to radial functions, with the weight of $e^{-\mu r}/r$, is that of Hainzl and Seiringer (2002). That a term of the third degree in an order makes its onset sudden is the rule of Landau (1937). A model of the hadrons with three triplets of integral charge was given by Han and Nambu (1965); in it a third arises as a mean over three. The chapter takes from it no premise; the relation is discussed at ATG.09.T03.

#### The sign and the reach

**ATG.09.C01 (Conditional theorem, labels of the same sign repel; under CO, and under CS in (3); formal in part).** (1) One turn of the scale leaves every charge label unchanged; an order that changed its sign after one turn would have no charge at its boundary, and the order of least energy returns unchanged. (2) Let the set of links be finite, connected and open, that is, some link leads out of it, and let $\mathsf K$ be the matrix of the links. Two carriers with the labels $n_1$, $n_2$ and the densities $\rho_1$, $\rho_2$ of total one change the energy, when they are present together, by

$$
n_1n_2\;\rho_1\cdot\mathsf K^{-1}\rho_2,\qquad\rho_1\cdot\mathsf K^{-1}\rho_2>0
$$

at every distance and for all distributions over the scales. (3) Under CS exactly the constant mode along the closed scale is without stiffness. Its weight does not depend on the distribution $w$, and it alone contributes a part that falls as the inverse distance; the part of every other mode falls exponentially. For equal distributions the interaction falls with the distance at every distance. (4) Two densities of the same sign that deform a free structure of the same matrix, instead of being the boundary of an order, attract one another. *(Formal: `turn_of_label`, `odd_order_no_label`, `even_order_lowest`, `order_energy`, `interaction_of_labels`, `potential_pos`, `equal_labels_repel`, `even_mode_no_stiffness`, `modes_decreasing`, `far_only_the_label`, `free_variable_attracts`, `stiffness_of_open_links`, `potential_nonneg`, `links_quadratic_form`, `open_connected_links_positive`; `linksMatrix`, `links_matrix_row_sums`, `links_matrix_positive`, for $\mathsf K$ written with the weights of the links; `closed_links_kernel_constant`, `closed_scale_constant_mode`, that no other mode is without stiffness, for finitely many steps and for the length $L$. By hand: the exponential fall of each mode in space.)*

*Proof.* (1) A turn acts on the group $\mathbb Z$ of labels by $1$ or $-1$, and a charge is a reading. The mean of an order and its turned copy has the same boundary and not more energy. (2) With $\mathsf K\varphi=\rho$ the least energy is $\frac12\rho\cdot\mathsf K^{-1}\rho$, and the set is connected and has a link that leads out, so that $\mathsf K$ is positive definite; its entries off the diagonal are not positive, and it is irreducible; hence all entries of $\mathsf K^{-1}$ are positive. (3) The part of $\mathsf K$ that belongs to the links along the scale annihilates the function constant along the scale and, on a connected closed direction, no other mode; the constant mode of $n\,w$ is $n$. A mode with $\mu_p>0$ falls as $e^{-\mu_pr}/r$ in space, and the $\mu_p$ other than zero have a positive least value, for finitely many steps because there are finitely many, for the length $L$ by the bounds of the weights in CS. (4) The least of $\frac12h\cdot\mathsf Kh-\rho\cdot h$ is $-\frac12\rho\cdot\mathsf K^{-1}\rho$. ∎

The sign is thus not a property of the labels but of the relation of charge and order: boundary or deformation. The second case is ATG.06.T03. The structure of the odd kind has no constant mode, and its interaction falls exponentially with the distance.

#### The interaction as a sum of squares of integers

**ATG.09.T01 (Theorem, blocks and networks; formal).** (1) For any family of blocks with weights $w_B\ge0$, the energy $E=\frac12\sum_Bw_BN_B^2$ is not negative, and two charges $q$, $q'$ add to their separate energies $qq'$ times the weight of the blocks that contain both. (2) For an integer matrix $\mathsf K$ with $\det\mathsf K\ne0$ and integer labels $t$, $\det\mathsf K\cdot t^{\mathsf T}\mathsf K^{-1}t$ is an integer; every prime of the denominator of $t^{\mathsf T}\mathsf K^{-1}t$ divides $\det\mathsf K$. (3) The configurations modulo the moves $t\to t+\mathsf Kz$ form a finite group with $|\det\mathsf K|$ elements. (4) For every integer matrix $\mathsf K$, whatever its determinant: if its columns add to zero a move keeps the total label; if they add to even numbers it keeps the parity of the total. *(Formal: `block_energy_nonneg`, `two_charges`, `equal_cost_opposite_gain`, `pairing_integral`, `den_dvd_det`, `prime_of_den`, `order_of_group`, `total_kept`, `parity_kept`.)*

*Proof.* (1) $(N+N')^2-N^2-N'^2=2NN'$. (2) $\mathsf K^{-1}=\operatorname{adj}\mathsf K/\det\mathsf K$. (3) The index of $\mathsf K\mathbb Z^m$ in $\mathbb Z^m$. (4) Add the entries of $\mathsf Kz$. ∎

The energy $\frac12t^{\mathsf T}\mathsf K^{-1}t$ of a network has the form of ATG.04.T06, with the interaction of charges in the place of a conductance. Without outward links the first case of (4) is that of orders that return unchanged after a turn of the scale, the second that of orders that change their sign.

*Example.* Two places, three steps of the scale, all links and one outward link at each point of weight one: $\det\mathsf K=1728$ for the even kind and $2240$ for the odd kind, and the response of a unit to itself is $\frac{13}{36}$ in the even kind (program Q09). The prime three in $1728$ comes from the two places and occurs for every number of steps: the mode constant along the scale contributes the factor $3$, and the product of the other factors is an integer. It is not a sign of the three steps.

**ATG.09.T02 (Theorem, the cost of a shell; formal).** Let the charge $N$ pass a closed shell through $M$ channels with the readings $x_1,\dots,x_M$, $\sum x_j=N$. (1) $\sum_jx_j^2=N^2/M+\sum_j(x_j-N/M)^2$; the least cost is $N^2/M$, for the equal division. (2) If the readings are integers, $\sum_jx_j^2\ge|N|$ whatever $M$. *(Formal: `cost_split`, `equal_division_least`, `whole_channels`.)*

*Proof.* (1) Expand the squares. (2) $x^2\ge|x|$ for integers. ∎

In space the number of equal channels of a shell grows as the square of its radius, and the cost of the shells beyond $r$ adds to a multiple of $N^2/r$. This rests on the equal division. With integer channel readings the least cost of a shell is $|N|$ at every radius with at least $|N|$ channels, so that the cost, where one order reaches the least cost on all shells, grows in proportion to the distance, and to $|N|$ instead of $N^2$. ATG.09.T02 thus contains two laws of distance. The inverse distance requires that the total through a shell be an integer while the readings of its channels are not restricted to integers; by the formula for $\mathsf K^{-1}$ in the proof of ATG.09.T01 (2) the order of least energy of a finite network with integer weights and labels has rational readings.

**ATG.09.C02 (Conditional theorem, the distance as a reading; formal in part).** (1) Let the blocks be the balls of all centres in space and all radii $\varrho$, with the weight $d^3x\,d\varrho/\pi\varrho^5$. Then the part of $E$ that two charges at the distance $r$ add to their separate energies is exactly $qq'/r$, in the unit with $4\pi\epsilon=1$; only balls with $\varrho\ge r/2$ contribute. The separate energies of point charges are infinite for this weight. (2) Under CS with a continuous closed scale of the length $L$ and one weight $\epsilon_4$ in all directions, two carriers at the same scale have the interaction

$$
\frac{n_1n_2}{4\pi\epsilon\,r}\coth\frac{\pi r}L ,
$$

which is $n_1n_2/4\pi^2\epsilon_4r^2$ for $r\ll L$ and $n_1n_2/4\pi\epsilon r$ for $r\gg L$. At scales $\Delta$ apart the factor is $\sinh\frac{2\pi r}L\big/\big(\cosh\frac{2\pi r}L-\cos\frac{2\pi\Delta}L\big)$. Through a structure of the odd kind, for carriers at the same scale, it is $1/\sinh(\pi r/L)$. *(Formal: `inverse_distance`, `scales_that_act`, `even_labels_sum`, `odd_labels_sum`; the common volume of two balls, the response of one mode in space and the factor for different scales by hand.)*

*Proof.* (1) Two balls of the radius $\varrho$ whose centres are $r$ apart have the common volume $\frac\pi{12}(4\varrho+r)(2\varrho-r)^2$; divide by $\pi\varrho^5$ and integrate from $r/2$. (2) Sum $e^{-2\pi|m|r/L}$, and $e^{-|2m+1|\pi r/L}$, over the integers $m$. ∎

With other weights the same sum of squares gives other laws of distance: the sum of squares of integers is common to all of them, and the inverse distance belongs to this weight; ATG.09.T04 says which premise on the weight it corresponds to. In (2) the exponent changes from that of four directions to that of three where the scale direction closes.

**ATG.09.T04 (Theorem, the weight of the balls and the law of distance; formal in part).** Let the blocks be the balls of all centres with the weight $w(\varrho)\,d^3x\,d\varrho$, $w$ continuous for $\varrho>0$ with $\int_a^\infty\varrho^3\lvert w(\varrho)\rvert\,d\varrho$ finite for every $a>0$, and for $r>0$ let $V(r)$ be the term of $E$ that two unit charges at the distance $r$ add to their separate energies: the common volume of two balls, integrated with $w(\varrho)\,d\varrho$. (1) Weight and law determine one another: $w(\varrho)=-\frac4\pi\big(V''/r\big)'$ at $r=2\varrho$. The law $1/r$ has the weight $1/\pi\varrho^5$ and no other. (2) A weight with $w(\ell\varrho)=\ell^{-5}w(\varrho)$ for all $\ell>0$ is $w(1)\varrho^{-5}$: the inverse distance is the law for which this term takes the factor $\ell^{-1}$ when places and radii take the factor $\ell$. (3) The law $e^{-\mu r}/r$, $\mu\ge0$, has the weight $e^{-2\mu\varrho}\big(\mu^3\varrho^3+2\mu^2\varrho^2+2\mu\varrho+1\big)/\pi\varrho^5$, which is positive; hence the laws of ATG.09.C02 (2) for two carriers at the same scale, of the even and of the odd kind, are sums over balls with positive weights. (4) $\coth\frac x2=\coth x+1/\sinh x$: the factor of the even kind for a closed scale direction of the length $2L$ is the sum of the factors of the even and of the odd kind for the length $L$; at one and the same weight $\epsilon_4$ of the links the law on the length $2L$ is half the sum of the two laws on the length $L$. (5) The law for two carriers at opposite scales of the even kind, $\tanh(\pi r/L)/r$ up to a constant, is not convex in $r$; a sum over balls with weights that are not negative is convex, so this law is no such sum. *(Formal: `overlap_poly`, `overlap_deriv`, `overlap_deriv2`, `weight_of_inverse_distance`, `covariant_weight`, `kernel_deriv2`, `weight_of_mode`, `weight_positive`, `double_cover`, `opposite_not_convex`; `closed_scale_laws_as_sums`, the sums over the modes in (3); `double_length_law`, the factor of the length in (4); `common_volume_convex`, for the polynomial of the proof, `sum_over_blocks_convex`, `opposite_law_no_sum_over_blocks`, for $\tanh r/r$, and `opposite_law_unit_of_length`, for every length $L$, in (5); `common_volume_scaling`, `term_of_two_charges_scaling`, `inverse_factor_law`, the factors of the common volume and of the term and the law with this factor, in (2); `mode_weights_summable`, that the weights of the modes have a finite sum, and `mode_weights_add`, that they add to the weight of the sum in (3), provided each law $e^{-\mu r}/r$ is the sum over balls with its weight. By hand: in (1), that the polynomial is the common volume of two balls, the differentiation under the integral and the recovery of the law from the weight; in (3), the condition just named, which is this recovery. Programs Q14, Q15.)*

*Proof.* (1) The common volume of two balls of the radius $\varrho$ at the distance $r$ is $\frac\pi{12}(4\varrho+r)(2\varrho-r)^2$ for $r\le2\varrho$ and zero beyond; it and its first derivative in $r$ vanish at $r=2\varrho$, and its second derivative is $\frac\pi2r$ for $r<2\varrho$ and zero for $r>2\varrho$. So $V''(r)/r=\frac\pi2\int_{r/2}^\infty w(\varrho)\,d\varrho$, and a derivative in $r$ gives the formula. Conversely $V$ and $V'$ tend to zero far away, so that $V$ is recovered from $V''$ by two integrations from infinity. For $V=1/r$: $V''/r=2/r^4$. (2) Put $\varrho=1$ and then $\ell=\varrho$; the measure $d^3x\,d\varrho$ takes the factor $\ell^4$. (3) $V''/r=e^{-\mu r}(\mu^2/r^2+2\mu/r^3+2/r^4)$, and its derivative is $-e^{-\mu r}\big((\mu r)^3+4(\mu r)^2+8\mu r+8\big)/r^5$; the laws of ATG.09.C02 (2) are sums of such terms with positive coefficients, $\coth x=1+2\sum_{j\ge1}e^{-2jx}$ and $1/\sinh x=2\sum_{j\ge0}e^{-(2j+1)x}$ with $x=\pi r/L$. (4) The identity is that of the two sums; the weight $\epsilon=L\epsilon_4$ doubles with the length. (5) The common volume is convex in $r$, hence so is every sum with weights that are not negative; for $\tanh(r)/r$ the value at $\frac34$, $0.8469$, exceeds the mean $0.8145$ of the values at $\frac1{10}$ and $\frac75$. ∎

The relation (1) and the weight of (3) are known: (1) is the decomposition of Fefferman and de la Llave (1986) for $1/r$ in the extension to radial functions by Hainzl and Seiringer (2002), whose formula (16) is (1) with the diameter in the place of the radius and whose formula (27) is the weight of (3). What is used of it here is (2): the premise on the weight in ATG.09.C02 (1) is the statement that the term of two charges takes the inverse factor of a change of size, which gives $V=C/r$ and $w=C/\pi\varrho^5$, together with the coefficient $C=1$ for two unit charges; it is a premise on scaling and on a unit and is not derived. The application to the two laws of a closed scale direction in (3) to (5) is made here. For blocks of any one shape with the weight of (2) the law along every direction is a multiple of $1/r$; the factor in general depends on the direction (for a cube of side one and $w(1)=1$ it is $\frac12$ along an edge and $\frac{\sqrt3}4$ along the space diagonal); it does not when the shape is round or all its orientations are taken with equal weight (formal for one direction: `any_shape_inverse_distance`). No countable set of radii gives $1/r$, since $V''/r$ would then change by jumps only: with the radii $2^j$ and the weights $(\log2)\varrho^{-4}/\pi$ the law is $1/r$ times a factor periodic in $\log r$, with a relative first harmonic of $0.019$ (programs Q14, Q15).

*Three uses of the scale.* The radius of a block and the open scale of chapter 7 take the same factor under a change of size and are not distinguished by it. On the set of the balls the displacements, the turns and the changes of size keep every form $(\alpha\,d\varrho^2+\beta\,d\mathbf x^2)/\varrho^2$ and so leave the sign of the radius open; if the inversions are admitted as well, which carry the spheres that do not pass through the centre of the inversion into spheres and the balls that do not contain it into balls, the form is $(-d\varrho^2+d\mathbf x^2)/\varrho^2$ up to a factor, in which the radius has the sign opposite to that of place: this form is kept by the inversions (program Q14), and $d\varrho^2/\varrho^2$ is not, since the radius of the image depends on the centre. The label $N(\mathbf x,\varrho)$ in a ball satisfies the wave equation of this form, $N_{\varrho\varrho}-\frac2\varrho N_\varrho-\Delta N=0$, for every smooth density, by the derivative of the integral over the sphere and the divergence theorem (formal on each wave: `count_mode_deriv`, `count_mode_deriv2`, `count_wave`). The closed scale direction of this chapter is a second structure. Under SC (ATG.07.C01) a step of the scale by $L$ is a motion together with the changes of time and of place by the factor $e^{-aL}$ that SC gives them, and not alone (formal for the place: `step_motion`, `factor_not_periodic`); such a joint step fixes every place exactly when place takes no factor (`step_fixes_places_iff`), and a motion that keeps every place keeps every scale (`fibre_motion`, pointwise). So the open scale of SC, in which time and place take a factor, does not give by a quotient the closed direction at a fixed time and place that CO assumes. A continuous reading of the open scale that returns under the steps of two different primes is constant (formal: `two_returns_constant` for two steps with an irrational ratio, `log_steps_independent`, `log_ratio_of_primes_irrational`, that the ratio of the logarithms of two primes is irrational). For the far law of ATG.09.C01 (3) a finite total weight of the scale direction is what is used: on finitely many connected steps with positive weights, the responses at the wave number $k\ne0$ in space, added over the scales with the weights of the place links, are the label divided by $k^2$ for every distribution over the scales (formal: `weighted_response_exact`), and the mode that is constant over the scales gives the far coefficient one over the total weight.

#### Shares of a unit

**ATG.09.T03 (Theorem, a unit against its mean; formal).** Let integers $x_1,\dots,x_M$ stand at the $M$ steps of a closed scale direction, and let the relative reading of the step $i$ be $x_i-\frac1M\sum_jx_j$. (1) One unit at one step has the relative reading $\frac{M-1}M$ there and $-\frac1M$ at every other step: $\frac12,-\frac12$ for two steps, $\frac23,-\frac13,-\frac13$ for three. (2) The relative readings add to zero, are multiples of $\frac1M$, and are integers exactly when $M$ divides $\sum_jx_j$. (3) $a$ readings $\frac23$ and $b$ readings $-\frac13$, with negative numbers for the opposite ones, have an integer sum exactly when $3$ divides $a+b$. (4) The relative readings $x'$, $y'$ of two configurations with the totals $Q_x$, $Q_y$ satisfy $\sum_ix'_iy'_i=\sum_ix_iy_i-Q_xQ_y/M$. *(Formal: `unit_reading`, `two_scales`, `three_scales`, `readings_sum_zero`, `reading_multiple`, `readings_whole_iff`, `unit_product`, `contrast_pairing`, `whole_charge_iff`, `whole_charge_rat`.)*

*Proof.* Substitution; for (3), $2a-b\equiv-(a+b)$ modulo three. ∎

The two values $\frac23$ and $-\frac13$ are one integer unit compared with its mean over three steps, and (3) is the rule by which bodies of constituents with these charges have integer charge: such bodies carry labels divisible by three in the unit of a third, and where the label is not zero its loss at the prime three is at least $\log3$ (the remark after ATG.04.T05 gives the joint loss $\log3$ of all of them). The differences from the mean form a line for two steps and a plane for three; three is the least number of steps for which they admit a turn other than a change of sign. In the model of Han and Nambu (1965) the constituents themselves have integral charges and a third is a mean over three of them; here one constituent has an integral charge at one step and a third is its reading against the mean.

**ATG.09.C03 (Conditional theorem, the thirds are readings at short distance; under CS; formal in part).** Let a unit stand at one of $M$ steps, and let the charge read at a place and a step be the response of a test label that stands at this step alone, in units of the response of the constant mode at the same distance, which is the whole response at large distance. Its density is the mean $\frac1M(1,\dots,1)$ plus the relative readings of ATG.09.T03. The relative readings have no part in the constant mode, and their contribution falls exponentially with the distance. With growing distance the reading at every step tends to the charge one, which it has at distances large against the length of the scale direction up to this contribution. *(Formal: `readings_sum_zero`, `far_only_the_constant`; the response of one mode in space by hand; checked by program Q09.)*

*Proof.* The constant mode of the relative readings is their sum, which is zero; ATG.09.C01 (3). ∎

On a cubic lattice of places with three steps and equal links the reading at the step of the unit is $1.36$, $1.10$, $1.02$, $1.00$ of the response of the constant mode at the same distance, at the distances $1$, $2$, $3$, $4$ along an axis (program Q09). For three steps with equal links along the scale, so that the two modes that are not constant have one decay $\mu$, two configurations at the distance $r$ interact by ATG.09.T03 (4) as

$$
\frac1{4\pi r}\Big(\frac{Q_xQ_y}3+e^{-\mu r}\sum_ix'_iy'_i\Big)
$$

in the unit of one step: the totals are read from afar, and the thirds are the coefficients of the part of short reach. So, if the charges in thirds of the constituents of hadrons are of this kind, a third is read only at distances at which the steps of the scale are distinguished, and not far away. That the constituents are of this kind, and that a constituent of charge $\frac23$ or $-\frac13$ is such a coefficient, is a hypothesis; ATG.09.C04 below does not use it and takes the thirds as charges.

*One length in two systems.* The mode number $m$ of a closed scale direction of the length $L$ falls off in the static interaction of charges over the distance $\ell_m=L/2\pi m$ (ATG.09.C02). If the same scale direction takes part in the law of light in the sense of PS, the third part of light has a component along the place from the rate $\omega_m=2\pi m/L$ on (ATG.08.C04). Then $\omega_m\ell_m=1$, in units in which the rate of light is one: the distance below which the steps of a charge are distinguished, and the lower bound of the rates of the third part of light, which is not reached at a wave number in space other than zero, are one number read in two systems. This joins two premises that are otherwise independent, and it can fail.

#### The conversion of light into charge

**ATG.09.C04 (Conditional theorem, what light can be converted into; under OK; formal in part).** From light alone: (1) the total charge is zero and the number of parts of the odd kind is even; the least conversion into charge without neutral parts of the odd kind is into two carriers of opposite charge. (2) For carriers with the charges $\frac23$, $-\frac13$, $-1$ and their opposites, in the net numbers $a$, $b$, $c$, and $m$ neutral parts of the odd kind,

$$
a+b\equiv3(c+m)\pmod6,\qquad a\equiv m\pmod2 .
$$

(3) In particular $3$ divides the net number $a+b$ of constituents always, and $6$ divides it if there are no other parts of the odd kind. (4) An order of light without source, that is with the boundary zero at every place in the sense of CO, contributes zero to the count $N_B$ of every block, before a conversion and after it; charges that arise contribute their own labels. *(Formal: `pair_from_light`, `net_number_general`, `net_number_six`, `net_number_six_with_units`, `free_order_counts_nothing`; `parts_parity_of_net_number`, that the number of parts has the parity of the net number, for one kind of carriers; `conversion_of_light_counts`, (2) with the sum over the kinds; `least_conversion_into_charge`, for (1); `net_number_three_with_neutral`, `net_number_six_without_other_parts`, for (3). The total charge zero is a hypothesis, from premise OK.)*

*Proof.* (1) $k$ parts of the odd kind have together the sign $(-1)^k$. (2) $2a-b-3c=0$ gives $a+b=3(a-c)$, and $a+b+c+m=3a-2c+m$ is even, so $a\equiv m$ modulo two. (3) Reduce modulo three, and put $c=m=0$. (4) The boundary of an order without source is zero. ∎

| Label | How it is kept | Status |
|---|---|---|
| total charge | exactly | ATG.08.T01 (3), ATG.04.C09 |
| kind, even or odd | modulo two | premise OK |
| net number $a+b$ of constituents in thirds | modulo three | from the total charge, with or without carriers of whole units |
| net number $a+b$ of constituents in thirds | modulo six, with $3(c+m)$ | (2), from light alone |
| amounts $N_+$, $N_-$ and label $n$ of light | no rule follows from OK | — |

These are necessary conditions; whether a conversion occurs depends on the energy and the law of interaction between light and matter. Here the primes two and three act together: two comes from the return after a turn of the scale, three from the mean over three steps, and by ATG.07.T04 (5) the two residues are one residue modulo six. This does not give a unit of charge of one sixth.

#### Two sublattices and three

**ATG.09.C05 (Conditional theorem, stability and the parity of the number of carriers on two and on three sublattices; under SL; formal in part).** (1) One and the same half turn at every link of a closed path is consistent for four links and not for three; a third of a turn, taken in one direction, for three and not for four. (2) On two sublattices, for $N\le2P$, the largest $W$ is $N(N+4)/4$ for even $N$ and less by $\frac12$ than this expression for odd $N$. For $\frac12c<u\le\frac32c$ the even numbers are stable against $N\pm1$ and $N\pm2$ and the odd ones are not: $d_S=2$. (3) On three sublattices, for $5\le N\le P$, the largest $W$ is $N(N+2)/4$, with all carriers on one sublattice in the state of largest spin. Its second difference is $\frac12$ for $6\le N\le P-1$, whatever the parity of $N$: these numbers are all stable or all not. At $N=P$ it is negative for $P\ge5$, and the full sublattice is stable against $N\pm1$ for every $u>0$ (against $N\pm2$ not always: for $P=5$ the change of $W$ in steps of two is $\frac12$, and $u>c/8$ is needed; by enumeration). (4) With two sublattices full, $2P<N<3P$, the second difference is $0$ for even and $\frac32$ for odd numbers of carriers on the third: the stability depends on the parity again. *(Formal: `closed_path_half_turn`, `triangle_not_half_turn`, `square_not_third_turn`, `no_signs_on_triangle`, `signs_on_square`, `soft_mode_three`, `square_second_even`, `square_second_odd`, `window_square`, `square_steps_of_two`, `triangle_second`, `one_sublattice_bound`, `no_window_below_third`, `above_two_thirds_even`, `above_two_thirds_odd`; the largest value on two sublattices, the reduction of (3) to the bound, the case $N=P$ in (3), and (4) by hand; (3) and (4) by enumeration in program Q09.)*

*Proof.* (1) $(-1)^4=1\ne(-1)^3$ and $\omega^3=1\ne\omega^4$. (2) For two sublattices $W=2(\mathbf S_1^2+\mathbf S_2^2)-(\mathbf S_1+\mathbf S_2)^2$; the largest value has the spins $N_X/2$, numbers as equal as possible and the least total spin. A number $N$ is stable against $N\pm1$ when the second difference of the energy, $u-c$ times that of $W$, is positive; the latter is $-\frac12$ for even and $\frac32$ for odd $N$. In steps of two the second difference of $W$ is $2$ and that of $uN^2/2$ is $4u$. (3) $W=\frac32\sum_X\mathbf S_X^2-\frac12(\sum_X\mathbf S_X)^2$. Let $x\ge y,z$ be the spins of the sublattices, $s=x+y+z\le N/2$ and $J$ the total spin, $J\ge x-y-z$. If $x\ge s/2$, put $t=y+z$; then $W\le s^2+s+t(t+1-s)$, with $t\le s/2$. If $x\le s/2$, then $W\le\frac34s^2+\frac32s$. For $s>2$ both are at most $s^2+s$, with equality only for $t=0$; for $s\le2$ they are at most $6<\frac{35}4$. So $W\le\frac N2(\frac N2+1)$, reached on one sublattice only. For $N=P+1$, $P\ge5$, put $s_0=\frac{P+1}2\ge3$. No sublattice holds all carriers, so $x\le s_0-\frac12$. If $s=s_0$, then $t\ge\frac12$, and $t(t+1-s)$, convex in $t$, is at most $\frac34-\frac s2$ for $\frac12\le t\le\frac s2$, since $(s-1)(s-3)\ge0$; for the same reason the bound of the second case is at most $s^2+\frac s2+\frac34$. Otherwise $s$ is less than $s_0$ by a whole number, and $W$ is at most the larger of $s_0^2-s_0$ and $6$. So the largest $W$ is $s_0^2+\frac{s_0}2+\frac34$, reached for the numbers $P,1,0$ with the least total spin, and the second difference at $N=P$ is $\frac{4-P}4<0$. (4) The sum of the $\mathbf S_X^2$ is largest for the numbers $P,P,n$, by convexity, and these spins can be joined to the total spin $0$ for even $n$ and $\frac12$ for odd $n$; so $n$ carriers on the third add $\frac38n(n+2)$, less $\frac38$ for odd $n$. ∎

So the stability depends on the parity where the spins of the sublattices can cancel up to at most one half: on two sublattices, and on three when two are full; it does not for $6\le N\le P-1$, while the first of three is being filled. The number three appears as the number of equal structures, as the thirds of a turn, and in the densities one third and two thirds at which a sublattice is full; it has not appeared as $d_S$. The statement is for carriers at rest and does not concern the superconducting states of chapter 5; carriers in motion are treated next.

**ATG.09.C06 (Conditional theorem, carriers in motion on two and on three sublattices; under MV; formal in part).** *Premise MV.* The carriers of SL, no longer at rest, pass between neighbouring places of a finite periodic lattice whose periods keep the sublattices, each link between neighbours of the unbounded lattice contributing $-t$, $t>0$, to the element of the motion $T$ between the two places it joins after the identification by the periods: the square lattice with its two sublattices or the triangular lattice with its three. The coefficient $c$ of SL is $g$ divided by the number of places; the term in $u$ is fixed by the number of carriers and is left out. The number of places grows and the density $n$ of carriers tends to zero at fixed $\lambda=gn>0$, and the energy of a carrier is taken to be the least value of $\langle T\rangle-\lambda W$ over the states of one carrier, that is the normalized wave functions of one carrier (mixtures are not considered), where $W=\lvert\sum_X\theta_X\mathbf S_X\rvert^2$ is formed with the mean spins $\mathbf S_X$ of the carrier on the sublattices. That this is the limit of the system of many carriers is the premise; it is not derived (see the end of this section). By `field_form`, applied to each of the six real components, $-\lambda W$ is the least value over a complex vector $\mathbf h$ of the cost $\lvert\mathbf h\rvert^2/4\lambda$ together with the energy $-\mathbf h_X\cdot\mathbf S$ of the spin in the field $\mathbf h_X=\operatorname{Re}(\bar\theta_X\mathbf h)$ on the sublattice $X$; for $\mathbf h$ along one axis, $D=\lvert\mathbf h\rvert/2$.

(0) The least value is reached among the states with one spinor $\psi_X$ on each sublattice and a wave number, $\mathbf S_X=\frac12\psi_X^\dagger\boldsymbol\sigma\psi_X$, $\sum_X\lvert\psi_X\rvert^2=1$: no state of one carrier is lower. (1) On two sublattices the least energy is $-4t$, that of the state without order (equal spinors at the wave number zero, $W=0$), exactly for $\lambda\le8t$. For $\lambda>8t$ the least energy is $-\frac\lambda4-\frac{16t^2}\lambda$, with $W=\frac14-\frac{16t^2}{\lambda^2}$: the order grows from zero. (2) On three sublattices the least energy is $-6t$, that of the state without order, exactly for $\lambda\le16t$. Below $16t$ no state with $W>0$ has the least energy. At $\lambda=16t$ the states of least energy are exactly the states at the wave number zero whose spinors on the three sublattices are multiples of one spinor by amplitudes that are not negative and are equal, $W=0$, or in the ratios $2:1:1$ in some order, with the occupations $\frac23$, $\frac16$, $\frac16$ and $W=\frac1{16}$. Above $16t$ every state of least energy has $W\ge\frac1{16}$, and $W$ tends to $\frac1{16}$ as $\lambda$ falls to $16t$: the order sets in suddenly, with this size. Among the states at the wave number zero with spinors that are multiples of one spinor and with two equal amplitudes, the state without order stays a local minimum for $\lambda<18t$ and is none from $18t$ on. (3) Let the field be along one axis, with the pattern $V$ on the places, so that the levels of a carrier with the spin along the axis are those of $T+V$ and those of $T-V$ for the opposite spin. If an invertible operation on the places commutes with $T$ and reverses $V$, the levels are the same for both directions of the spin. On the square lattice a displacement by one place is such an operation for the pattern $(1,-1)$; on three sublattices there is none for the pattern $(1,-\frac12,-\frac12)$ of a size other than zero, where the sums of the cubes of the levels differ for the two directions. With both directions of the spin taken together the levels are the same for both directions of the field on every lattice, since a half turn of the spin reverses the field. (4) Let $z$ be a complex order with the turn label one. Among the polynomials of the third degree in $z$ and $\bar z$ one that is unchanged by a turn of the order $k\ge2$ exists exactly for $k=3$. Let the energy, minimized over the phase of the order, be $am^2-cm^3+dm^4$ in the size $m=\lvert z\rvert$, with $d>0$ and $c\ge0$. For $c>0$ the state $m=c/2d$ has the energy of the state without order at $a=c^2/4d$, and for larger $a$ the state without order alone is lowest: the order sets in suddenly. For $c=0$ the order begins at $a=0$ and grows from zero. *(Formal: `field_form`, `square_threshold`, `square_excess`, `square_excess_general`, `gain_eq`, `triangle_threshold`, `triangle_at_threshold`, `triangle_local`, `triangle_squares`, `triangle_excess_nonneg`, `large_pair`, `levels_in_pairs`, `trace_cube_odd`, `cube_sum_three`, `cubic_invariant_only_three`, `sudden_onset`, `no_order_above`, `gradual_without_cubic`, `quartic_form_threshold`; these are statements on real numbers and matrices. By hand: the reduction (0); the two identities of the spins; the bound on the motion; the least value at $c_{XY}=a_{XY}$; the zeros of the sum of squares; that, for multiples of one spinor, equality in the bound on the motion needs the wave number zero and a common phase; the limit of $W$ at $16t$; the reduction of the case of one large pair to `large_pair`, with the growth of the bound in $a_{12}$; the passage from $16t$ to other couplings; the growth from zero above $8t$; the loss of the local minimum at $18t$; in (3) the displacement by one place, the statement for both directions of the spin together, and that $\operatorname{tr}T^2V$ vanishes; in (4) the reduction of an invariant polynomial to its monomials, their labels, the invariant at $k=3$ and the case $c=0$; the closed form of the lowest level in a field and the coefficients of its expansion. Program Q15.)*

*Proof.* (0) Let $u_k$ be the parts of a state of one carrier that take the factor $e^{ik\cdot R}$ under the displacements $R$ that keep the sublattices, and $p_k$ their weights, $\sum_kp_k=1$. The motion commutes with these displacements, so $\langle T\rangle$ is the mean of its values in the parts with the weights $p_k$. The mean spin on a sublattice is a sum over the cells, in which the products of two different parts cancel; so $\sum_X\theta_X\mathbf S_X$ is the mean of its values in the parts as well, and since the square of the size of a vector is convex, $W$ is at most the mean of the values of $W$ in the parts. Hence $\langle T\rangle-\lambda W$ is at least the mean of its values in the normalized parts, each of which is a state with one spinor on each sublattice and a wave number. A state of least energy therefore consists of parts each of which has the least energy.

For such a state write $p_X=\lvert\psi_X\rvert^2$, $a_{XY}=\sqrt{p_Xp_Y}$ and $c_{XY}=\lvert\psi_X^\dagger\psi_Y\rvert\le a_{XY}$. From $\psi_X\psi_X^\dagger=\frac12p_X+\mathbf S_X\cdot\boldsymbol\sigma$ one has $\mathbf S_X^2=\frac14p_X^2$ and $\mathbf S_X\cdot\mathbf S_Y=\frac12c_{XY}^2-\frac14p_Xp_Y$. A place has four neighbours on the other sublattice of the square lattice and three on each other sublattice of the triangular lattice, so that at every wave number $\langle T\rangle\ge-8t\,c_{12}$, respectively $\langle T\rangle\ge-6t\sum_{X<Y}c_{XY}$; there is equality at the wave number zero when all products $\psi_X^\dagger\psi_Y$ are real and not negative, as for multiples of one spinor with amplitudes that are not negative. Conversely, when the spinors on the sublattices are multiples, none of them zero, of one spinor, equality requires that the two factors at the ends of every link, with the factors of the wave number, have the same phase; the lattice being connected, the phase is then the same at all places, and the wave number is zero. For spinors that are not such multiples no converse holds: two orthogonal spinors have no overlap, and the motion vanishes at every wave number.

(1) $W=\lvert\mathbf S_1-\mathbf S_2\rvert^2=\frac14-c_{12}^2$, so the energy exceeds $-4t$ by at least $4t-8tc-\lambda(\frac14-c^2)$, $c=c_{12}\le\frac12$; at $\lambda=8t$ this is $2t(1-2c)^2$, and it is not negative for $\lambda\le8t$. Every $c$ between $0$ and $\frac12$ is reached with equality by multiples of one spinor, and for $\lambda>8t$ the least value is at $c=4t/\lambda<\frac12$. In terms of the field the least value is that of $D^2/\lambda-\sqrt{16t^2+D^2}$ against $-4t$.

(2) $W=\frac14-\frac14\sum_{X<Y}a_{XY}^2-\frac12\sum_{X<Y}c_{XY}^2$, so at $\lambda=16t$ the energy exceeds $-6t$ by at least $t\,f$ with $f=2+\sum_{X<Y}\big(8c_{XY}^2-6c_{XY}+4a_{XY}^2\big)$, and $8c^2-6c$ falls for $c<\frac38$. If all $a_{XY}\le\frac38$, the least value is at $c_{XY}=a_{XY}$ alone, and with $x,y,z=\sqrt{p_X}$, $x^2+y^2+z^2=1$,
$$
f\ \ge\ (x-y)^2(x+y-3z)^2+(y-z)^2(y+z-3x)^2+(z-x)^2(z+x-3y)^2\ \ge0 ,
$$
which vanishes for amplitudes that are not negative only when they are equal or in the ratios $2:1:1$: three different amplitudes would need $x+y+z=0$. At most one $a_{XY}$ exceeds $\frac38$, because two such pairs share a sublattice and $p_X(p_Y+p_Z)\le\frac14<\frac9{32}$; let it be $a_{12}$, and $s=p_1+p_2\ge2a_{12}>\frac34$. Then $f\ge\frac78+4a_{12}^2+12s(1-s)-6\sqrt{(1-s)(s+2a_{12})}$, which at fixed $s$ grows with $a_{12}$, its derivative being $8a_{12}-6\sqrt{(1-s)/(s+2a_{12})}\ge3-\sqrt6>0$, and at $a_{12}=\frac38$ is positive, since $\big(\frac{23}{16}+12s(1-s)\big)^2>36(1-s)(s+\frac34)$ for $\frac34\le s\le1$. So $f\ge0$, and $f=0$ only for $c_{XY}=a_{XY}$, that is for multiples of one spinor, with sizes of the amplitudes that are equal or in the ratios $2:1:1$. The energy $-6t$ requires in addition equality in the bound on the motion, which $f=0$ does not give: the amplitudes $(2,-1,1)/\sqrt6$ on one spinor at the wave number zero have $f=0$ and the energy $0$. Since no occupation is zero at a zero of $f$, the equality needs the wave number zero and amplitudes of one phase; conversely these states have both equalities. By (0) a state of least energy has all its parts among them, and they all have the wave number zero. At another coupling the energy is that at $16t$ with $(16t-\lambda)W$ added. For $\lambda<16t$ a state with $W>0$ is therefore above $-6t$. For $\lambda=16t+\delta$, $\delta>0$, a state of least energy has at least the energy $-6t-\delta W$ and at most the energy $-6t-\frac\delta{16}$ of the state with the ratios $2:1:1$, so that $W\ge\frac1{16}$. The states of one carrier on the finite lattice form a compact set, so states of least energy for couplings that fall to $16t$ have limit points, which are states of least energy at $16t$ with $W\ge\frac1{16}$, hence $W=\frac1{16}$. For the multiples of one spinor at the wave number zero with the amplitudes $(r,1,1)/\sqrt{r^2+2}$, $r\ge0$, the energy exceeds that of the state without order by
$$
\frac{6t(r-1)^2}{r^2+2}-\frac\lambda4\Big(\frac{r^2-1}{r^2+2}\Big)^2=\frac{(r-1)^2}{4(r^2+2)^2}\Big(24t(r^2+2)-\lambda(r+1)^2\Big);
$$
at $16t$ the bracket is $8t(r-2)^2$, with the zero $r=2$, the occupations $\frac46,\frac16,\frac16$; at $r=1$ the bracket is $72t-4\lambda$, and at $18t$ it is $6t(r-1)(r-5)$.

(3) The characteristic polynomial of $T+V$ is carried into that of $T-V$ by the operation. On the finite lattice the traces of the cubes differ by $6\operatorname{tr}(T^2V)+2\operatorname{tr}V^3$, the first of which is zero, since $T^2$ has equal diagonal entries and the field adds to zero over the places; $1-\frac18-\frac18=\frac34$. (4) The monomials of the third degree have the labels $\pm1$ and $\pm3$, and at $k=3$ the real part of $z^3$ is unchanged; for $c,d>0$ the energy at $a=c^2/4d$ is $dm^2(m-c/2d)^2$; for $c=0$ and $a<0$ the least value is at $m^2=-a/2d$. ∎

So with motion the difference between two and three sublattices is in the first place that between a gradual and a sudden onset of the common order. The two onsets are proved by the comparison of all states in (1) and (2). Part (4) adds what the arithmetic allows: for an order with the turn label one, three is the only order of a turn that admits an invariant of the third degree, and in the energy of (4) such a term with a coefficient that is not zero makes the onset sudden. By (3) the terms of the third degree of the two directions of the spin are opposite and cancel when both are equally occupied; in the states of least energy at the onset all spins have one direction. That a term of the third degree makes the onset of an order sudden is the rule of Landau (1937), and that a turn of the order three admits such a term is known; it is used here to compare the two lattices. The form of (4) gives the kind of the onset, not the value of the threshold. For the field $D\ge0$ along one axis with the pattern $(-1,\frac12,\frac12)$, the lowest level and the cost exceed $-6t$ by
$$
\frac{D^2}\lambda+\frac12\Big(B-\frac D2-\sqrt{B^2-BD+\tfrac94D^2}\Big)=\Big(\frac1\lambda-\frac1{2B}\Big)D^2-\frac{D^3}{4B^2}+\frac{D^4}{8B^3}+\dots,\qquad B=9t ,
$$
and the form cut off at the fourth degree would give the threshold $8B/5=14.4t$ with $D=9t$ in the place of $16t$ with $D=4t$ (the last step formal: `quartic_form_threshold`; program Q15).

*The premise and the system of many carriers.* The following indicates a possible upper bound and is not a proof. On lattices that grow, suppose a state of the carriers that satisfies SL and fills levels of low energy in a field at which the value of MV is reached; for a field along one axis such a state may be sought as an antisymmetric product of different one-carrier states with one direction of the spin, in which no place holds two carriers; the mean of the square of $\sum_X\theta_X\mathbf S_X$ is at least the square of its mean, and if the levels filled lie within a multiple of $nt$ of the lowest, the value of MV plus a term of the order $nt$ bounds the energy of a carrier from above. This estimate is not carried out here for the system of many carriers, and a lower bound of the same value is not derived; it would need a bound on the square of the collective spin in states of many carriers that are not of this kind. One computation lies outside the premise and outside SL: for carriers that fill the lowest levels of the square lattice, two to a level, without the condition of SL that a place holds at most one carrier, the state without order becomes unstable to a small field at $\lambda=7.37t$ for $n=0.10$ and at $7.87t$ for $n=0.02$, which tends to the value $8t$ of (1) (program Q15). On cells of nine and of sixteen places a descent over all states of one carrier finds, to six figures at the couplings tried, the least energies of (1) and, up to $16t$, of (2), in agreement with (0); above $16t$ it finds the least value of the reduced function of the amplitudes $(r,1,1)$, which is not proved to be the least over all states. Whether a term that depends on the parity of the number of carriers remains in a large system with motion is not decided.

#### The equations of chapter 9, with their domains and conditions

| Relation | Domain |
|---|---|
| interaction $n_1n_2\,\rho_1\cdot\mathsf K^{-1}\rho_2$ | CO, a finite open connected set of links |
| $E=\frac12\sum_Bw_BN_B^2$ | integer labels, any blocks |
| least cost of a shell $N^2/M$ | channel readings not restricted to integers |
| $\frac{n_1n_2}{4\pi\epsilon r}\coth\frac{\pi r}L$ | CS, two carriers at the same scale |
| $\frac23,-\frac13,-\frac13$ | a unit on three steps against its mean |
| $a+b\equiv3(c+m)$ modulo six | from light alone, OK |
| $w(\varrho)=-\frac4\pi(V''/r)'$ at $r=2\varrho$ | balls of all centres, continuous weight with the sum convergent |
| onset at $8t$, gradual, and at $16t$, sudden | MV, the limit of small density, all states of one carrier |

#### Conditions and open points of chapter 9

**Conditional results.** ATG.09.C01 on CO, and on CS in (3); ATG.09.C03 on CS; ATG.09.C02 on the weight stated in (1) and on CS in (2); ATG.09.C04 on OK; ATG.09.C05 on SL; ATG.09.C06 on MV.

**Representability alone.** The sum of squares represents every law of distance that is a sum with non-negative weights over blocks containing both charges.

**Missing steps.** The weight of the blocks from the network. The number of steps of the scale direction. A reading that shows a third directly. The law of interaction between light and charge, beyond what is kept. A reason for the inverse factor of the energy under a change of size (ATG.09.T04 (2)); the equation of the count for carriers spread over the scales. Whether one length can satisfy the condition $\omega_m\ell_m=1$ together with what is known of light and of charge. Carriers in motion beyond the limit of small density; a proof of the upper bound and a lower bound of the same value, which together would derive premise MV from the system of many carriers; whether a term of the parity remains in a large system.

### A.10 Optical conversion in materials

**Original forms used.** A0 (I.02.F01), through chapters 4, 5 and 7.

**Results used.** ATG.02.T01, ATG.02.T03, ATG.02.X02, ATG.17.X03, ATG.03.T07, ATG.03.T09, ATG.04.T05, ATG.04.T06, ATG.05.D01, ATG.05.T05, ATG.05.C01, ATG.05.C02, ATG.05.C05, ATG.05.X01, ATG.07.D01, ATG.07.T02, ATG.07.T04, ATG.07.C01, ATG.08.C01, ATG.09.T01, ATG.09.T04, ATG.09.C04.

**Premises of this chapter.**

- *(R)* The light that leaves a material is a sum of composites of parts of the light that enters and of parts of the material (ATG.07.D01), and the law of interaction between light and material is unchanged by the turns named. The whole keeps every label; the material is in the same state before and after.
- *(CP)* For a pump, *coherent labels* are those of ATG.05.D01, under the premises S1 and S2 of chapter 5; the premise X of that chapter is not made for light. The returns of a pump and of a material are exactly the turns on which all their labels are trivial. The coherent state of what leaves is taken to be fixed by the state of what enters and by the material, so that a turn that leaves both unchanged leaves it unchanged; a choice among several possible outputs is not considered.
- *(MS)* A change of size by the factor $b>1$ carries the labels of displacement of the *order of the converting places* into themselves; the rates of the parts of light on neighbouring steps are $w_0b^n$, and $\log b$ is a length of the scale that belongs to the order, not necessarily the least. Where the step carries the labels onto themselves, as for a unit, the lattice of the labels is a reading that repeats across scales, the second of the four phenomena of the scale of Appendix A.3 (Scale); where it carries them into a part of themselves, as for a whole step on a lattice, every label remains a label under the steps upward, and some labels are the image of none. The places themselves may go into a part of the places, the strengths of the lines are not claimed to repeat, and in neither case is the scale coordinate closed. The premise concerns the order and not the advance of light in the substance of the layers: if the advance returned as well, $\kappa(bw)=b\,\kappa(w)$ for all rates of an interval, premise A would leave the linear term alone and every mismatch of ATG.10.C02 would be zero (formal for the cubic term at one rate: `no_cubic`). The orders of primes of Appendix A.10 (The orders of primes and the lattice of steps) are treated under A and TL without MS. MS is none of the premises on the scale of the earlier chapters: not SC of chapter 7 (the scale as a coordinate with which time and place change), not PS of chapter 8 (the scale as a further direction of the law of light), and not CO of chapter 9 (a closed scale direction at every place).
- *(A)* In the range of rates used, the advance of light in the material is $\kappa(w)=\sum_j\beta_jw^j$, a finite sum over positive odd $j$. Statements for all steps $n$ are for the range in which A holds.
- *(TL)* The conversion takes place in thin layers of equal form and equal weight at the places $x$ of the order of the material. The *strength* of a conversion with the mismatch $D$ is the size of the mean of $e^{-iDx}$ over the converting places, for an order without end the limit of this mean over the first places; it is a structural amplitude, equal to one at the mismatch zero. In the orders of primes the places are the whole numbers, and the label is written $q=D/2\pi$.

**Notation.** The turns used are that of the places and field vectors about the axis of the material, with the label $s$ for a part of light across the axis ($s=\pm1$, the *sense*, counted about the fixed axis) and the total label $j$ (sense plus winding of the pattern); and the displacement in time by the period $T$ of a periodic pump, which is a turn of the whole: a part has the *order* $h$ if the displacement by the time $u$ multiplies it by $e^{2\pi ihu/T}$. The turn of the common phase is not kept in a conversion; it is used in ATG.10.T08 only. $\mathsf L$: the group of the labels; $\mathsf M\subset\mathsf L$: the lattice of the material; $\mathsf G\subset\mathsf L$: the lattice of the coherent labels of a pump; $k$: the order of a material without a centre of inversion, the greatest number for which $1/k$ of a turn about the axis leaves it unchanged; $g$: a common label. $b$: a step of the scale, $b'$ its conjugate, $t$ its trace; $\kappa(w)$: the advance, the wave number of light in the material as a function of its rate (angular frequency) $w$, $\beta_j$ its coefficients; $c_0M$: the labels of displacement of an order, the wave numbers at which its lines can occur, $c_0$ a constant; $F$: a strength, the size of the structure amplitude; $\lvert q\rvert_p$: the size of $q$ at the prime $p$; $(n_2,n_3)$: the numbers of steps along the primes two and three; $l_4$, $l_6$: turn labels of two charged orders; $c$: the class of a defect. Where a letter has a second meaning, it is given at its place.

**Known results.** The rules $h\equiv\pm1$ modulo $k$ for light of one sense are those of Tang and Rabin (1971) and of Alon, Averbukh and Moiseyev (1998), and harmonics obeying them were observed in a crystal by Saito et al. (2017). The conversion of the sense of light into a winding by patterned half-wave layers is that of Marrucci, Manzo and Paparo (2006). The third harmonic in an arrangement of two blocks in the Fibonacci sequence was obtained by Zhu, Zhu and Ming (1997), and Lifshitz, Arie and Bahabad (2005) proposed a construction of orders that match several prescribed conversions together; tolerances of a matched conversion in a structure of finite length are treated by Fejer et al. (1992). The strength of a line of an order made by a section as a function of the conjugate is known. The amplitude $\frac23(-2)^{-r}e^{2\pi iq}$ of the period-doubling order at the label $q$ with the denominator $2^r$ was given by Baake and Grimm (2010). The coincidences of two turned lattices are treated by Pleasants, Baake and Roth (1996). Strungaru (2013) proved that for a Meyer set the lines above any positive threshold of intensity below the greatest form a Meyer set, and Lenz and Strungaru (2014) gave related criteria under conditions of relative density; both use positive definite measures. Fractional windings have precedents: halves, for the two winding numbers of a condensate of polaritons, in Rubo (2007), and thirds, for a field of a wave and its second harmonic of the opposite sense, in Pisanty et al. (2019), who observed them. Sets with equal counts of pairs on a cycle are treated by Jedrzejewski and Johnson (2013), who ascribe the first example to Patterson (1944); the pair used below is theirs. Which of the works named here were read in full, and which in their abstracts or through other works, is stated in the section "Role of AI" after the conclusion. The chapter applies known arithmetic and Fourier methods to conversions indexed by the steps of the scale; it claims no priority for the component identities.

#### Conservation of labels modulo the lattice of a material

Chapters 4 and 5 treat one turn: several kinds of matter tell the phases apart by the greatest common divisor of their labels (ATG.04.T05), and every line of a junction has an index divisible by the common labels of both states (ATG.05.C05). This section extends these statements to several turns and to a material. Of the three turns $T_{ts}$, $T_{xs}$, $T_x$ of a body of free light (ATG.08.C01, ATG.07.C01), with the labels $(n,a,b)$, only $T_x$ is used here as a turn of a material, whose axis is taken along the direction to which $T_{xs}$ and $T_x$ refer: the other two contain the scale, and no return of a material of a given size under them is assumed. The turn $T_x$ about the axis is a return by $1/k$ of a circle, so that the label $b$, which is the total label $j$ of this chapter, is kept modulo $k$. The order $h$ belongs to a turn that free light does not have, the period of a chosen pump; it is not the label $n$.

**ATG.10.D01 (Definition, the lattice of a material).** The *lattice of a material* $\mathsf M$ is the group generated by the labels of its parts (ATG.07.D01); by ATG.07.T02 (1) its labels are unchanged by every turn that leaves the material unchanged, and for $\mathsf L=\mathbb Z^r$, with one coordinate for each turn, it consists of exactly these labels (formal: `lattice_eq_labels_unchanged_by_returns`); for another $\mathsf L$ this holds where $\mathsf L$ is locally compact, all its characters are turns, and $\mathsf M$ is closed in $\mathsf L$ (by hand). A conversion of parts with the total label $x$ into parts with the total label $y$ is *permitted* when $x-y\in\mathsf M$. For a material of the order $k$ and the turn about its axis, $\mathsf M=k\mathbb Z$.

**ATG.10.T01 (Theorem, conversions and the quotient; formal).** (1) A conversion is permitted exactly when the two totals have the same class in $\mathsf L/\mathsf M$. (2) Permitted conversions can be reversed, joined one after another, added, and repeated. (3) For one turn and $\mathsf M=mn\mathbb Z$ with $m$, $n$ without common factor, a conversion is permitted exactly when it is permitted modulo $m$ and modulo $n$; for the order six, modulo two and modulo three. *(Formal: `allowed_iff_quotient`, `allowed_symm`, `allowed_trans`, `allowed_add`, `allowed_nsmul`, `prime_by_prime`, `prime_by_prime_six`.)*

*Proof.* (1) and (2) are the properties of a subgroup; (3) is the Chinese remainder theorem. ∎

Under R every conversion that occurs is permitted, by ATG.07.T02 (5) and (1). The converse does not hold: a permitted conversion may have the strength zero, and the labels say nothing about strengths. Permission is thus a necessary condition throughout this section.

**ATG.10.T02 (Theorem, the rules of the crystal orders; formal in part).** Let the labels (order, turn) of the light that enters along the axis of a material at rest of the order $k$, with the lattice $\{0\}\times k\mathbb Z$, be generated by $(1,\sigma)$, and let a part with the label $(h,\sigma')$ leave, neither with a winding of its pattern. (1) It is permitted exactly when $k\mid h\sigma-\sigma'$. (2) Hence the orders permitted are those with $h\equiv\pm1$ modulo $k$: the odd ones for $k=2$ and $k=4$, those not divisible by three for $k=3$, those divisible neither by two nor by three for $k=6$, the last being the rule at the prime two together with the rule at the prime three. For $k=3$ the second order is permitted with the opposite sense only, and the third order is not permitted. (3) For $k\in\{2,3,4,6\}$ every class prime to $k$ is $1$ or $-1$; for $k=5$ this fails. *(Formal: `two_coordinates`, `rule_two`, `rule_three`, `rule_four`, `rule_six`, `second_harmonic_three_fold`, `third_harmonic_three_fold`, `sense_four`, `sense_six`, `crystal_orders_units`, `five_has_other_units`, `least_order_is_label`.)*

*Proof.* The light that enters has the labels in $\mathbb Z(1,\sigma)$, the material $(0,k\mathbb Z)$; (1) is ATG.10.T01 (1) in these two coordinates, the rest is arithmetic. ∎

By ATG.07.T04 (3) a material whose displacements across the axis form a lattice of full rank has $k\in\{1,2,3,4,6\}$: only the primes two and three occur. Made structures, orders without period and defects are not so restricted (ATG.10.T03). If the material has a centre of inversion and the parts that enter and leave change their sign under the inversion, composites of even order are excluded as well; for a three-fold material this gives the rule of the order six.

**ATG.10.C01 (Conditional theorem, a coherent pump in a material; under R and CP; formal).** Let the coherent labels of the light that enters form the lattice $\mathsf G$. (1) The coherent labels of what leaves lie in $\mathsf G+\mathsf M$, formed in $\mathsf L=\mathbb Z^r$ with one coordinate for each turn; a turn leaves pump and material together unchanged exactly when it leaves each unchanged. (2) Let the material be at rest, with the lattice $\mathsf M=\{0\}\times k\mathbb Z$ of ATG.10.T02 in the coordinates (order, turn), and let the pump have the common label $g\ge1$ for the turn of the period and one sense: $\mathsf G=\mathbb Z(g,g)$, and $\mathsf G+\mathsf M=\{(h,s):g\mid h,\ k\mid s-h\}$, of index $gk$. A part with a mean field across the axis and without winding, that is with the turn label $\pm1$, is permitted at the order $h$ exactly when $g\mid h$ and $h\equiv\pm1$ modulo $k$, and positive orders of this kind exist exactly when $g$ and $k$ have no common factor. (3) For light of pairs ($g=2$) no such part is permitted at any order in a material of even order; in a three-fold material the orders $6r+2$ and $6r+4$ are permitted, with alternating sense. (4) For $k\in\{2,3,4,6\}$ and $g$ prime to $k$ the least positive order permitted in (2) is $g$ itself. *(Formal: `outputs_of_pump`, `kept_by_both`, `pump_or_comb_lattice`, `mean_field_iff`, `mean_field_other_sense`, `pairs_even_order`, `three_fold_orders`, `least_order_is_label`; `positive_order_exists_iff`, `pump_material_lattice_index`, for (2); `least_order_permitted`, for (4); `labels_trivial_on_common_returns`, for (1), that the labels trivial on all common returns are those of $\mathsf G+\mathsf M$; `coherent_labels_of_output`, (1) from CP; `state_unchanged_iff_coherent_labels`, for finite sums of quantities with a label, that a turn leaves a state unchanged exactly when every coherent label is trivial on it.)*

*Proof.* (1): by CP a turn that leaves the pump and the material unchanged leaves the coherent state of what leaves unchanged, so every coherent label of what leaves is trivial on these turns. The turns that leave the pump unchanged are those on which all of $\mathsf G$ is trivial, and likewise for $\mathsf M$; in $\mathbb Z^r$ the labels trivial on all common returns are those of $\mathsf G+\mathsf M$, since the characters of the quotient by $\mathsf G+\mathsf M$ separate its elements. By R and ATG.07.T02 (5) such a label is a sum of labels of parts of the light that enters and of a label of $\mathsf M$. (2): $(h,\pm1)=a(g,g)+a'(0,k)$ gives $h=ag$ and $\pm1-h=a'k$; the existence of $h$ is Bézout's relation, and a solution is made positive by adding a multiple of $k$ to $a$. (3) and (4) follow, (4) by ATG.10.T02 (3). ∎

The statement in one coordinate would give $g\mathbb Z+k\mathbb Z$, which for $g=2$, $k=3$ restricts nothing; the two labels belong to different turns, and the lattice in two coordinates has the index six. For $k\in\{2,3,4,6\}$ and a common label prime to $k$, the least order at which a mean field is permitted is the common label itself; to infer the label from the first line observed requires in addition that this order be excited and detected. For a common label that shares a prime with $k$ no such order is permitted; the absence of a line does not by itself show a shared prime, since a permitted line can have the strength zero. The case $g=1$ is the known rule. An observation against (3), under R and CP, would be a mean field without winding at a harmonic of light of pairs in a four-fold or six-fold crystal.

**ATG.10.T03 (Theorem, a pattern with a defect; formal).** Let a pattern consist of equal patches of the order $k$ about a centre, with all other properties of the patches unchanged by the turns about the centre, and let the orientation of the patch at the radius $r$ and the angle $\phi$ be $\alpha_0(r)+c\phi/k$ modulo $1/k$, in turns, $c$ an integer. (1) A turn of the whole by $d$ about the centre changes the orientation at every place by $d(k-c)/k$ and is a return exactly when $d(k-c)$ is an integer: for $c\ne k$ the pattern has the order $\lvert k-c\rvert$ about the centre, and for $c=k$ every turn is a return. (2) Under R, light with labels generated by $(1,j)$, $j$ the total label, gives at the order $h$ only total labels $j'\equiv hj$ modulo $\lvert k-c\rvert$; for $c=k$, $j'=hj$. *(Formal: `defect_turn`, the change of the orientation; `defect_returns`, the returns and the order; `defect_total_labels`, for (2).)*

*Proof.* The patch at the angle $\phi-d$ has the orientation $\alpha_0+\frac ck(\phi-d)$; turned by $d$ it stands at $\phi$ with the orientation $\alpha_0+\frac ck(\phi-d)+d$, which agrees with $\alpha_0+\frac ck\phi$ modulo $\frac1k$ exactly when $d(k-c)$ is an integer. (2) is ATG.10.T01 with $\mathsf M=(k-c)\mathbb Z$. ∎

The profile of the orientation is a premise: the number of turns of the orientation round the centre does not by itself fix the returns of a pattern. In this profile a six-fold patch with $c=1$ or $c=-1$ gives the order five or seven: primes other than two and three occur at defects. For the half-wave patches, $k=2$, the sense is reversed by the patch and the winding changes by $\pm c$, so that the total label changes by $\pm(2-c)$, in agreement with (2); this is the conversion of Marrucci, Manzo and Paparo (2006).

**ATG.10.T04 (Theorem, combined operations; formal).** In each case the lattice named is that of the labels unchanged by the operation named; the lattice of a material with this return is contained in it, and is equal to it when the operation generates all returns of the material for the turns considered. (1) $1/k$ of a turn together with $j/k$ of the period along the axis: in the labels (turn, wave number in units of the period) the lattice is $\{(m,Q):k\mid m+jQ\}$, generated by $(k,0)$ and $(-j,1)$; it is the image of the lattice of the plain axis under $(m',Q')\mapsto(m'-jQ',Q')$. (2) $1/k$ of a turn together with the reflection in the plane across the axis, a part with $z$ factors along the axis being multiplied by $(-1)^z$ under the reflection: for $k$ even the turn label is $0$ modulo $k$ for $z$ even and $k/2$ modulo $k$ for $z$ odd; for $k$ odd, $z$ is even and the turn label is $0$ modulo $k$. (3) A pump of a part of the rate $p$ and the sense $+1$ and a part of the rate $p'$ and the sense $-1$, $p$, $p'$ positive integers in a common unit: the lattice generated by $(p,1)$ and $(p',-1)$ in the labels (order, turn) is $\{(h,s):p+p'\mid h-ps\}$, and its sum with the lattice of a material of the order $k$ is $\{(h,s):\gcd(p+p',pk)\mid h-ps\}$. *(Formal: `screw_lattice`, `screw_is_shear`, `rotoreflection_even`, `rotoreflection_odd`, `bicircular_lattice`, `bicircular_in_material`, `bicircular_cases`; `lattice_of_operation`, the containment and the equality, for an operation that is a turn in $\mathbb Z^r$; `operation_characters`, that the operations are such turns, $(1/k,j/k)$ in (1) and $(1/k,1/2)$ in (2), and leave unchanged exactly the labels of the lattices named; the first, with $p+p'$ for $k$ and $-p$ for $j$, is the shift in time joined with a turn of (3).)*

*Proof.* The labels unchanged by the operation are those on which its character is trivial: $e^{2\pi i(m+jQ)/k}$ in (1), $e^{2\pi i(2m+kz)/2k}$ in (2); the generators and the sums are computed directly. ∎

The cases (1) and (3), and a comb with the labels (order, mode number) in a ring without structure, are one arithmetic structure, a sublattice $\{(x,y):K\mid x+jy\}$ of $\mathbb Z^2$ with cyclic quotient; the case (2) has this form for even $k$. A reflection in a plane that contains the axis exchanges the labels $s$ and $-s$: under R, for a material that has this mirror among its returns, it relates the amplitudes of a conversion and of its mirror image, and for an input unchanged by the mirror the part of the output that changes its sign under the mirror vanishes.

**ATG.10.T05 (Theorem, the multiple of a body; formal).** (1) Let $h\ge1$. The differences of the labels of the composites of $h$ parts of a body, a part being allowed several times and every sum of $h$ labels being counted, whether or not the product is zero, generate exactly the lattice generated by the differences of the labels of the body: the lattice of the differences is not changed by the multiple. If all labels of the body are congruent to $s_0$ modulo $d$, those of the composites are congruent to $hs_0$. A body with the labels $2$ and $4$ has composites of two parts with the labels $4,6,8$, whose differences generate $2\mathbb Z$. (2) On the classes modulo $k$ the composite of $h$ equal parts is the map $x\mapsto hx$; it is a bijection exactly when $h$ is prime to $k$. *(Formal: `differences_of_multiple`, `multiple_of_body`, `composite_differences_example`, `harmonic_map_bijective_iff`.)*

*Proof.* (1): a difference of two sums of $h$ labels is a sum of differences of labels. Conversely, for labels $x$, $y$, $x_0$ of the body the composites with the labels $x+(h-1)x_0$ and $y+(h-1)x_0$ have the difference $x-y$. (2) is the invertibility of $h$ modulo $k$. ∎

So the labels possible for the $h$-th multiple of a comb of lines $n_0+g\mathbb Z$ are $hn_0+g\mathbb Z$, with the same distance of the lines; where products vanish or cancel, lines can be missing and the distance seen can be larger. Where $h$ shares a prime with $k$, inputs that the material distinguished are sent to one class.

#### The step of the scale as a conversion

**ATG.10.C02 (Conditional theorem, a cascade along the scale; under MS and A; formal).** Let the step satisfy $b^2=tb+1$ with an integer $t\ge1$. (1) The rates of three neighbouring steps satisfy $w_n+t\,w_{n+1}=w_{n+2}$: the equation of the step is a conversion of $t+1$ parts into one, matched in the rates at every step. (2) The mismatch of this conversion in the advance, from the term $\beta_jw^j$ with $j$ odd, is $(L_j-t)\,\beta_jw_0^j\,b^{\,jn+j}$, where $L_j=b^j+(-1/b)^j$ is an integer: for the cubic term $(t^3+2t)\,\beta_3w_0^3\,b^{3n+3}$, that is $3\,b^{3n+3}$ times the constant for the golden step $t=1$ and $12\,b^{3n+3}$ for the silver step $t=2$; for the fifth power and the golden step, $10\,b^{5n+5}$. The linear term gives no mismatch. (3) If the labels of displacement $c_0M$ of the order are closed under multiplication by $b$ and contain the constants $\beta_jw_0^j$, the mismatch of every step, upward and downward, is a label, since $1/b=b-t$: one condition for each term of the advance matches all steps. The condition is sufficient. (4) A group of labels of finite rank, other than zero, that is closed under multiplication by $b$ has a rank of at least the degree of $b$. *(Formal: `rates_matched`, `cube_integer`, `cubic_mismatch`, `mismatch_is_label`, `closed_under_inverse`, `golden_integer`, `silver_integer`, `golden_fifth`, `cubic_general`; `stepInteger`, `step_integer_powers`, `odd_power_mismatch`, for (2) with every odd power and every step, upward and downward; `mismatch_is_label_every_step`, for (3); `closed_labels_rank`, for (4), that the labels $x,bx,\dots,b^{d-1}x$ are independent.)*

*Proof.* (1): multiply $b^2=tb+1$ by $w_0b^n$. (2): the mismatch is $\beta_jw_0^jb^{jn}(b^{2j}-tb^j-1)$, and $b^{2j}=L_jb^j-(-1)^j$ because $b^j$ and $(-1/b)^j$ are the roots of $X^2-L_jX+(-1)^j$; $L_j$ is an integer by $L_0=2$, $L_1=t$, $L_{j+2}=tL_{j+1}+L_j$. (3): by induction on the power of $b$, and $x/b=bx-tx$. (4): for a label $x\ne0$ the labels $x,bx,\dots,b^{d-1}x$ are independent over the rational numbers, $d$ the degree of $b$. ∎

More generally, for a step with $b^2=tb-d$, $t$ and $d$ integers, read as the conversion with the numbers of parts $1$, $t$ and $d$, the mismatch from the term $\beta_jw^j$ is $\beta_jw_0^jb^{jn}\big[(L_j-t)b^j-(d^j-d)\big]$ with $L_j=b^j+(d/b)^j$ (by the same proof; formal for $j=3$). For $d\in\{-1,0,1\}$ the second term vanishes for every odd $j$ and the mismatch is the constant $\beta_jw_0^j$ times an integer times a power of the step: these are the steps above, the whole steps $b=t$, for which a lattice of rank one suffices for the steps upward when the constants of the terms are whole multiples of one label, and the units of norm one. For other $d$ and odd $j>1$ the second term remains. For $b=2+\sqrt2$, $d=2$, the cubic mismatch is $36b^3-6$ times $\beta_3w_0^3b^{3n}$: a label, but not an integer times a power of the step (it is $\frac{21}2b^4$). The doubling and the tripling of the rate are the steps of the whole factors two and three; the addition of two neighbouring rates is the step of the golden factor. An order whose labels are closed under a step of the degree two has the rank two at least and no period; for whole steps an order with a period suffices under the condition named. For a single term without the demand of closure a smaller rank can suffice.

**ATG.10.C03 (Conditional theorem, the strength along a cascade; under MS, A and TL; formal in part).** Let $b$ be a step of ATG.10.C02, which is a unit of the degree two with the conjugate $b'=-1/b$; let the advance have the linear and the cubic term only, with $\beta_3w_0^3=c_0m$, $m\ne0$ in $M\subset\mathbb Q(b)$, $M$ closed under $b$; and let the order be made by a section with an interval as window, so that the strength at the label $c_0y$ is $\lvert\sin z/z\rvert$, $z$ a fixed multiple, other than zero, of the conjugate $y'$ of $y$, with the value one at $z=0$. (1) The label of the step $n$ is $c_0(t^3+2t)\,m\,b^{3n+3}$, and the conjugate of the label divided by $c_0$ is $(t^3+2t)\,m'\,b'^{\,3n+3}$. (2) As $n\to\infty$ the strength tends to one, its difference from one being of the order $\lvert b'\rvert^{6n}$; as $n\to-\infty$ the strength tends to zero, being at most a multiple of $\lvert b\rvert^{3n}$. (3) More generally, let the labels of the steps be $c_0yb^{3n}$, $y\ne0$, in the module, contained in a number field, of an order made by a section whose window is bounded, not negative, and of positive measure, the strength being the size of the transform of the window at the conjugates of the label over its measure. If all conjugates of the step, under the embeddings of the field other than the given one, are smaller than one in size, the strength tends to one; if one of these is larger than one, it tends to zero. The step need not be a unit. (4) If the constant has the relative error $e\ne0$ and the order has the length $\ell$, the error of the phase over the length, $\lvert e\,D_0\rvert b^{3n}\ell$, stays within a chosen bound $\eta$ for $\max(0,1+\lfloor\log(\eta/(\lvert e\,D_0\rvert\ell))/(3\log b)\rfloor)$ steps from $n=0$, $D_0$ the mismatch of the step zero. *(Formal: `conjugate_step`, `conjugate_small`; `strength_along_cascade`, for (2), the limit upward with the bound $z^2/4$ and the bound $1/\lvert z\rvert$ downward; `steps_within_bound`, for (4); `conjugate_of_label`, for (1); `strength_downward_tendsto_zero`, the limit downward; `window_strength_limits`, for (3), with real conjugates of the step; `window_strength_limits_complex_conjugates`, for (3), with real and complex conjugates; `window_strength_limits_number_field`, the same for $y\ne0$ and a step in a field with its embeddings. By hand: in (2), that the difference from one is not of a smaller order than $\lvert b'\rvert^{6n}$; that the strength of an order made by a section is the transform of its window. Program Q11.)*

*Proof.* (1) is ATG.10.C02 (2) under the conjugation. (2): $\sin z/z=1-z^2/6+\dots$ near zero and is at most $1/\lvert z\rvert$ in size, and $\lvert b'\rvert=1/b$. (3): the conjugates of $y\ne0$ are not zero, and the transform of the window is continuous with the value of the measure at zero, and vanishes far out. (4): the label of the step $n$ is displaced by $e\,D_0b^{3n}$. ∎

Computed strengths at the steps $0,1,2,\dots$, for the constant $\beta_3w_0^3=c_0$ and the windows of ATG.10.C04 (program Q11; the limiting values agree with samples of 20000 places to the figures given): golden step $0.62$, $0.976$, $0.9987$; silver step $0.73$, $0.9985$, $1.0000$; the step $2+\sqrt2$ of norm two, in the silver order, $0.48$, $0.975$, $0.9990$, $1.0000$; the step $3+\sqrt2$ with the conjugate $1.586$: $0.62$, $0.021$, $0.017$, $0.010$. The last case is a control of the second limit of (3): the labels of the silver order are carried into a part of themselves by this step, of the index seven, but its conjugate is larger than one; the closure of the labels alone does not make the strength tend to one, and the places are not carried into places. For the steps of (1) the strength tends to one along the steps upward, rising from the step at which the conjugate has come within the first zero of $\sin z/z$, and tends to zero downward, and the reason is that the norm of a unit has the size one (ATG.02.T03): the absolute value of the label itself, at the given infinite place of the field, grows by $b^3$ a step, so its conjugate falls by the same factor. For a step that is not a unit the two factors are not reciprocal. A conjugate of the size one prevents the convergence to one. The strength is a property of the order named; a label in the module does not by itself fix it, the strength can vanish at single labels, and the bound of (2) downward is on an envelope. The limit of the sample is taken before the limit along the steps.

**ATG.10.C04 (Conditional theorem, two lines cannot be both close and strong; under TL; formal in part).** For the order with equal weights at the ends of the lengths $\tau$ and $1$ in the Fibonacci sequence, $\tau^2=\tau+1$, let two different lines have the strengths $F_1$, $F_2$, neither zero, and the distance $\delta$, in units of one over the short length. Then

$$
\frac1{F_1}+\frac1{F_2}\ \ge\ \frac{2\pi^2\tau}{5}\cdot\frac N\delta ,
$$

where $\delta=2\pi\lvert y_1-y_2\rvert/H$ in the notation of the proof and $N=\lvert(y_1-y_2)(y_1'-y_2')\rvert\ge1$ is the size of the norm of the difference of the two labels, an integer whose logarithm is the sum of its losses at the primes (ATG.02.T01). For the order made by a section with an interval as window in the module of the labels $\mu+\nu\sqrt2$, with the lengths $1+\sqrt2$ and $1$ and $(H,W)=(2\sqrt2,\sqrt2)$ in the notation of the proof, the constant is $\pi^2\sqrt2/4$; the two lengths alone do not fix the order, and a periodic arrangement of them does not satisfy the bound. For each value of $N$ that occurs the constant cannot be improved: the infimum of the ratio of the two sides over all pairs with this $N$ is one. *(Formal: `golden_norm_ne_zero`, `golden_norm_ge_one`, `silver_norm_ge_one`; `two_lines_bound`, the inequality with the two constants, for lines at labels other than zero; `two_lines_bound_with_label_zero`, the inequality with a line at the label zero included; `golden_two_lines_infimum`, `silver_two_lines_infimum`, the infimum. By hand: that the strengths of the two orders are $\lvert\sin z/z\rvert$, and the remark on a periodic arrangement of the two lengths. Program Q13.)*

*Proof.* Let the labels be $2\pi y/H$ and the strength $\lvert\sin z/z\rvert$ with $z=\pi Wy'/H$: $(H,W)=(\sqrt5,\tau)$ for the first order, with $y=\mu+\nu\tau$, and $(2\sqrt2,\sqrt2)$ for the second, with $y=\mu+\nu\sqrt2$, $\mu$, $\nu$ integers. Then $1/F\ge\lvert z\rvert$, so $\lvert y'\rvert\le H/(\pi WF)$. For the difference $y=y_1-y_2\ne0$ the norm $yy'$ is $\mu^2+\mu\nu-\nu^2$, respectively $\mu^2-2\nu^2$, an integer other than zero, of the size $N$; hence $N\le\lvert y_1-y_2\rvert(\lvert y_1'\rvert+\lvert y_2'\rvert)$, which is the claim with the constant $2\pi^2W/H^2$. For the infimum, take $y_0$ of the norm $N$ and $y_n=y_0u^{-n}$, $u$ the unit $\tau$ or $1+\sqrt2$: $y_n\to0$, its conjugate grows, and the size of the norm stays; since $\tau y'-\tau'y=\mu\sqrt5$, respectively $y'+y=2\mu$, $z(y_n)$ comes as close as wished to a whole multiple of $\pi$, so that $\lvert\sin z(x+y_n)\rvert$ tends to $\lvert\sin z(x)\rvert$; the conjugates of the labels are dense, so $x$ can be chosen with $\lvert\sin z(x)\rvert$ as close to one as wished, and the ratio for the pair $x$, $x+y_n$ tends to $1/\lvert\sin z(x)\rvert$. ∎

In a sample of all pairs of 140 lines of the golden order and of 111 lines of the silver order the least ratio of the two sides is above one for every $N$: over all values of $N$ that occur it is $1.0008$ in the golden and $1.0003$ in the silver order, and for the nine least values of $N$ it lies between about $1.0008$ and $1.26$; for some larger $N$ the sample holds no pair close to the bound, the greatest of the least ratios being $2.005$ and $4.138$ (program Q13). At a fixed $F_1$ the inequality bounds the strength of a second line: if $CN/\delta>1/F_1$, then $F_2\le(CN/\delta-1/F_1)^{-1}$, $C$ the constant. That lines above a given intensity keep a least distance is known for Meyer sets from Strungaru (2013), with related criteria by Lenz and Strungaru (2014); what is derived here is a bound for pairs with its constant and the factor $N$, for two interval windows. ATG.10.C03 and ATG.10.C04 are two uses of one fact: a label has an absolute value at the given infinite place, which the order must supply, and a conjugate, which fixes the strength, and their product is the size of the norm. In ATG.10.C03 it is constant along the steps of a unit; for the labels of ATG.10.C04 other than zero it is at least one.

#### The orders of primes and the lattice of steps

**ATG.10.C05 (Conditional theorem, the order of a prime; under TL; formal in part).** Let $P$ be a finite set of primes. In the *order of the prime* $p$ the whole place $x\ge0$ converts unless the exponent of $p$ in $x+1$ is odd; in the order of $P$ a place converts if it does so for each $p$ in $P$. (1) The share of the converting places is $p/(p+1)$, and for $P$ the product of the shares. (2) The strength is zero for a label $q$ that is not a fraction with a denominator made of the primes of $P$, and for such fractions

$$
F(q)=\prod_{p\in P}\frac1{\max(1,\lvert q\rvert_p)}=\frac1{\text{denominator of }q}.
$$

*(Formal: `geometric_sum`, `amplitude_odd`, `amplitude_even`, `share`; program Q12.)*

*Proof.* The places of one prime that do not convert are the classes $x\equiv ip^j-1$ modulo $p^{j+1}$, $i=1,\dots,p-1$, $j$ odd, with the mean $p^{-(j+1)}$ per place each. If the classes with $j$ beyond a bound $J$ are left out, the order has a period, and the mean of what is left out is at most $\sum_{p\in P}p^{-J}$ for every label; so the means converge as $J$ grows, uniformly in the label, although the orders themselves do not. An order with a period dividing $\prod p^{J+1}$ has the mean zero at every label that is not a fraction with such a denominator, which gives the first part of (2). For one prime and $q=m/p^s$, $p\nmid m$, $s\ge1$, the mean of $e^{-2\pi iqx}$ over a class is zero unless $j+1\ge s$; the classes with $j\ge s$ give $e^{2\pi iq}p^{-(j+1)}$ each, and those with $j=s-1$ together $-e^{2\pi iq}p^{-s}$, the sum of the roots of unity other than one. For $s$ odd the total is $\frac p{p+1}p^{-s}e^{2\pi iq}$ and for $s$ even its negative; the converting places give the negative of this, since the mean over all places vanishes, and the division by the share gives $p^{-s}$. For several primes write $q$, modulo one, as the sum of fractions $q_p$ with denominators $p^{s_p}$; by the Chinese remainder theorem the mean of the product with $e^{-2\pi iqx}$ is the product of the means of the single orders at the labels $q_p$. ∎

The labels of the order of the prime two are the ring $\mathbb Z[1/2]$ of ATG.02.X02 (2), whose additive group is not finitely generated. For $p=2$ this is the period-doubling order with the layers at the places of one letter, and the law is that of Baake and Grimm (2010), which has the sign as well. Among the labels with a strength other than zero the strength depends on the sizes at the primes of the order only; a denominator with any other prime gives the strength zero. The place of a prime takes here the part that the conjugate has in ATG.10.C03.

**ATG.10.C06 (Conditional theorem, the lattice of steps; under A and TL; formal in part).** Let the advance have the linear and the cubic term only, let the rates be $w_02^{n_2}3^{n_3}$, let the material be the order of the primes two and three, and let $\beta_3w_0^3/2\pi$ be a label of this order other than zero. (1) From the rate at $(n_2,n_3)$ the mismatch of the doubling is $6\,\beta_3w_0^3\,8^{n_2}27^{n_3}$, that of the tripling $24\,\beta_3w_0^3\,8^{n_2}27^{n_3}$, and that of the sum of the rates $w$ and $2w$ is $18\,\beta_3w^3$; summed with the numbers of the parts that enter each conversion, the mismatch between two rates does not depend on the path. (2) A step along the prime $p$ of one conversion multiplies its strength by $p^{\min(3,v)}$, $p^v$ the power of $p$ in the denominator of the label, and leaves the factors of the other prime. (3) For the two different primes $p$, $r$ of the order, $F(q)\,F(p^3r^3q)=F(p^3q)\,F(r^3q)$. (4) With numbers of steps of both signs the rates come arbitrarily close to one another, and the limiting strength of one conversion, as a function on this set of rates, is continuous at none of its points, while on the lattice of the numbers of steps it follows (2). *(Formal: `doubling_label`, `tripling_label`, `sum_label`, `mismatch_path_independent`, `never_meet`; `step_labels_both_signs`, `mismatch_along_path`, for (1) with steps of both signs and general paths; `strengths_on_lattice_of_steps`, for (3), and for (2) where $\lvert q\rvert_p\ge1$; `strength_step_every_label`, (2) for every label; `rates_close_strengths_not`, for (4), that near every rate there are rates with a strength as small as wished; `rate_determines_steps`, `strength_function_exists`, that the strength is a function of the rate; `strength_continuous_at_no_rate`, that this function is continuous at none of its points. By hand: that the strength is the product of ATG.10.C05 (2), which is formal in part. Program Q12.)*

*Proof.* (1) is computed; along a path of multiplications by $r_i$ the sum $\sum_i(\prod_{i'>i}r_{i'})[\kappa(w_i)-r_i\kappa(w_{i-1})]$ is $\kappa(w_{\rm end})$ less the product of the $r_i$ times $\kappa(w_{\rm start})$. (2) and (3) follow from ATG.10.C05 (2). (4): different numbers of steps give different rates, so the strength is a function of the rate; for $u,v\to\infty$ with $u\log2-v\log3\to0$ the rate $w\,2^u3^{-v}$ tends to $w$ while the power of three in the denominator of its label grows without bound, so the strength tends to zero. ∎

For the constant $\beta_3w_0^3/2\pi=1/(2^53^7)$ the doublings from the rates $2^8$ and $3^5$, in units of $w_0$, which differ by five per cent, have the strengths $1/729$ and $1/16$. For the orders treated here the steps along the scale form a group, generated by primes or by a unit; steps in one direction only form no group. On the whole scale a continuous reading that is not constant returns exactly under no step or under the multiples of one, and a continuous reading unchanged by the steps of two primes is constant (ATG.09.T04, remark; formal: `two_returns_constant`); the reading of (4) lives on the lattice of the numbers of steps. The relation (3) is a test that can fail; a factor common to the four readings cancels in it. For a sample of finite length every reading is continuous in the rate, and (4) is for the limit. The general statements behind these remarks are in chapter 3: two steps of the scale have a common return exactly when the ratio of their lengths is rational, and otherwise returns as close as wished but none exact (ATG.03.T07 (3)); here the lengths are $\log2$ and $\log3$; and a monotone reading with a period in the scale is constant (ATG.03.T09). Here the rate fixes the two numbers of steps, but nearby rates need not have nearby strengths. That a reading at a prime need not be continuous in the real size was met in ATG.17.X03, for the gap of a tensor near the identity; (4) is the same structure for the strength of a conversion.

#### Collective states and networks

**ATG.10.T06 (Theorem, windings of a coherent body and the locked comb; formal).** (1) Let a coherent body of light have the lattice of labels $\Lambda\subseteq\mathbb Z^2$ of finite index, in the coordinates (order, turn). The turns that leave $\Lambda$ in place form the dual lattice, and their classes modulo whole turns, the class zero included, form a group of the order of $\mathbb Z^2/\Lambda$: these are the windings that the labels permit round a closed line. (2) Both senses, $(1,1)$ and $(1,-1)$: the index is two. A wave with its second harmonic of the opposite sense, $(1,1)$ and $(2,-1)$: the index is three and $\Lambda=\{(a,a'):3\mid a-a'\}$. One sense with a coherent part of the turn label zero, $(1,1)$ and $(1,0)$: the index is one. (3) Let a comb travel round a ring whose structure returns after $1/k$ of a turn, with parts at the labels (order, mode number) $(ga,\,n_0+ga+ka')$, $a$, $a'$ integers, or at some of them. A reading that is a product of a part with the conjugate of another has orders in $g\mathbb Z$ at one place, and orders in $\operatorname{lcm}(g,k)\mathbb Z$ when it is summed round the ring. *(Formal: `index_both_senses`, `index_wave_and_harmonic`, `lattice_wave_and_harmonic`, `index_with_label_zero`, `two_senses_lattice`, `pump_or_comb_lattice`, `comb_total_rate`; `windings_count`, for (1), with $\Lambda$ given by a basis; `finite_index_lattice_has_basis`, that every lattice of finite index has one, and the count for it; `comb_reading_summed_round_ring`, for (3), the reading at one place and summed round the ring.)*

*Proof.* (1): the dual lattice contains $\mathbb Z^2$ with the index of $\Lambda$. (2): determinants. (3): the differences of the labels are $(g\,\Delta a,\ g\,\Delta a+k\,\Delta a')$, the offset $n_0$ cancelling; the sum round the ring keeps the mode number zero, for which $g\,\Delta a$ is a multiple of $k$. ∎

The count of (1) is of the windings that the labels permit; whether a state with such a winding persists is not derived. It is the statement for two turns of the condition on a closed line of ATG.05.C02. Halves and thirds have the optical precedents named under *Known results*; (2) states them for the lattices named, and the halves are not permitted when a part of the turn label zero is coherent as well. For a reading that is linear in the parts the offset does not cancel: the mean round the ring keeps the orders $h\in g\mathbb Z$ with $h\equiv-n_0$ modulo $k$.

**ATG.10.T07 (Theorem, a network of conversions; formal).** Let a resonator have lines at the rates $j\Omega/(2m+1)$, $j=1,\dots,m$, $m\ge1$, and a pump at $\Omega$, with the conversions $1+j\to j+1$ for $1\le j<m$ and pump $\to1+m+m$, written as the rows of an integer matrix $C$. (1) The amounts on the lines, integers, are kept as a class modulo the lattice of the rows, a cyclic group of the order $\lvert\det C\rvert=2m+1$, with the class $\sum_jjx_j$ modulo $2m+1$. (2) If the amplitudes are fixed and the phases $\varphi$ of the lines settle at a minimum of $-\sum_i\gamma_i\cos(C\varphi)_i$ with $\gamma_i>0$, fixed phases of the conversions being taken into the phases of the lines, the stable states are $2m+1$ in number and are carried into one another by the displacements of the phases that leave every $(C\varphi)_i$ unchanged modulo a whole turn. *(Formal: `network_class_every_m`, with the rows `networkRows`, the class and the order of the group in (1) for every $m$; `network_two_lines`, `network_three_lines`, `network_two_lines_class`, for two and three lines; `networkMatrix`, `networkMatrix_rows`, `network_det_every_m`, that $\lvert\det C\rvert=2m+1$ for every $m$; `stable_states_of_network`, `network_stable_states`, for (2), that the minima are the phases with $C\varphi\in2\pi\mathbb Z^m$, which form a group, and that modulo whole turns they are $2m+1$ in number.)*

*Proof.* (1): modulo the rows $e_{j+1}=e_1+e_j$, hence $e_j=je_1$, and the last row gives $(2m+1)e_1=0$; since $\sum_jjx_j$ modulo $2m+1$ vanishes on every row and takes every value, the group is cyclic of the order $2m+1$, which by ATG.09.T01 (3) is $\lvert\det C\rvert$; in the terms of ATG.04.T06 it is the greatest multiplicity of a return of the coupled cycles, reached for a coupling that generates the group. (2): a stationary point has $C^{\mathsf T}$ applied to the vector of the $\gamma_i\sin(C\varphi)_i$ equal to zero, so all sines vanish; the second variation is $C^{\mathsf T}\operatorname{diag}(\gamma_i\cos(C\varphi)_i)\,C$, positive exactly when all cosines are one, that is for the phases with $C\varphi\in2\pi\mathbb Z^m$, of which there are $\lvert\det C\rvert$ modulo whole turns. ∎

Relative to a known class, one gain or loss of a unit on one line changes the class by $\pm j$ modulo $2m+1$, which gives the sign and the line; two events whose classes do not add to zero cannot be distinguished from one in this way, nor two whose classes add to zero from none.

**ATG.10.T08 (Theorem, the phase of a pulse; formal).** Let a pulse with the turn label $j\ne0$ meet a material of the order $k$, and let a reading be unchanged by the returns of the material. Then the reading is unchanged when the common phase of the pulse is displaced by a multiple of $\gcd(j,k)/k$ of a turn. *(Formal: `phase_classes`; `pulse_phase_displacement`, the statement, with the displacement of the phase as a turn.)*

*Proof.* A displacement of the phase by $u$ acts on the pulse as the turn about the axis by $u/j$; this is a return for $u/j\in\frac1k\mathbb Z$, and the phases $jn/k$ modulo one are the multiples of $\gcd(j,k)/k$. ∎

This is a period of the reading in the phase, not necessarily the least.

**ATG.10.T09 (Theorem, two charged coherent orders; formal).** Let a layer of the order $k$ carry two charged coherent orders with the charges four and six, in units of the carrier, and the turn labels $l_4$ and $l_6$. The combinations of the two orders with integer numbers of both signs and without charge have, together with the material, exactly the turn labels that are multiples of $\gcd(k,3l_4-2l_6)$; and $3l_4-2l_6$ is unchanged when the labels are replaced by $l_4+4a$ and $l_6+6a$, $a$ an integer. *(Formal: `neutral_labels`, `neutral_label_fixed`.)*

*Proof.* A combination of $x$ times the first order and $y$ times the second has no charge when $4x+6y=0$, which gives $(x,y)$ a multiple of $(3,-2)$; the rest is Bézout's relation. ∎

Light contributes zero to every charge (ATG.09.C04 (4), under the premise OK of chapter 9) and is permitted to exchange with combinations without charge only: its labels are kept modulo $\gcd(k,3l_4-2l_6)$. One order alone adds no label without charge, so that the labels of light do not show its turn label; what it does to strengths is not decided by the labels. The charges four and six are the labels of ATG.05.X01; under S1 and S2 the common label of a state in which both are coherent divides two (ATG.05.T05), and for carriers under premise X of chapter 5 it is two (ATG.05.C01); the label $3l_4-2l_6$ is unchanged when the difference of the two orders, with the charge two and the turn label $l_6-l_4$, is taken with them. The statement thus gives a reading by light for the question of ATG.05.X01, beside the lines of a junction of ATG.05.C05.

#### Remarks and two proposed tests

*Two equal lattices turned against each other.* For the triangular and the square lattice of displacements, the turns that bring the lattice into partial coincidence with itself have as index a whole number all of whose prime factors are $1$ modulo $3$, respectively $1$ modulo $4$; the general case is treated by Pleasants, Baake and Roth (1996). The turn is the quotient of an element of the ring of the lattice by its conjugate, reduced to coprime terms; primes that stay prime or that are squares of a prime of the ring agree with their conjugates and cancel, so that only the primes that split remain, and the index is the norm of what remains (by hand). The norm $a^2-aa'+a'^2$ is never $2$ modulo $3$ and $a^2+a'^2$ never $3$ modulo $4$ (formal: `triangular_norm_mod_three`, `square_norm_mod_four`, `triangular_norms`). The first angles for the triangular lattice are $21.79^\circ$, $27.80^\circ$, $13.17^\circ$ for the indices $7$, $13$, $19$. At an index $\Sigma$ the common lattice has the index $\Sigma$ in each, and the labels of displacement of the pair fall into classes modulo a group of the order $\Sigma$. A layer with a three-fold point symmetry and another lattice, or with a decoration, is not covered.

*One order, two readings (proposed test).* Let a three-fold converting layer have three equal sectors, let the links between neighbouring sectors carry one order $\Psi$, the charge of a sector being the difference of its two links and the converted light read at a sector being $c_1\Psi$, with coefficients that are the same in all preparations. In the part that turns by a third, the charge is $(1-\omega)\Psi$, $\omega=e^{2\pi i/3}$, with $(1-\omega)(1-\omega^2)=3$ (formal: `boundary_factor`, `one_order_two_readings`), and for two preparations of one device, with the readings $q_1$, $q_2$ of the charge and $B_1$, $B_2$ of the light, $q_1B_2-q_2B_1=0$. A determinant that differs from zero beyond the uncertainty rejects this model of one order with fixed coefficients; a determinant zero does not by itself single out one order. The test reads the field as an order and the charge as its boundary on one device.

*Shares over the scale (proposed test).* Under premise CO of chapter 9, over eight steps of a closed scale direction, let a unit be shared equally over the places of $S=\{0,1,3,4\}$ or of $S=\{0,1,2,5\}$, and let $X_j=\sum_{x\in S}e^{-2\pi ijx/8}$. Both have the same number of pairs at every distance (formal: `equal_pair_readings_eight`), so no reading that is fixed by the numbers of pairs at each distance (ATG.09.T01) distinguishes them. The quantity $X_1^2\overline{X_2}$ does not depend on the origin of the scale and is $-4$ for the first and $+4$ for the second ($\mp\frac1{16}$ for a unit in all; by hand); its size is the same for both, so that a reading must keep the phase. That such pairs of sets exist is known, and up to displacement and reflection this pair is the only one for eight steps (Jedrzejewski and Johnson 2013); the use for shares over the scale is proposed, and it needs a response that connects a conversion, in which two parts of the step label one give a part of the label two, with this quantity.

#### The equations of chapter 10, with their domains and conditions

| Relation | Domain |
|---|---|
| permitted: $x-y\in\mathsf M$ | necessary under R; says nothing about strengths |
| $k\mid h\sigma-\sigma'$ | one sense along the axis, no winding, no centre of inversion |
| mean field: $g\mid h$, $h\equiv\pm1$ modulo $k$ | R, CP; labels (order, turn), no winding |
| order $\lvert k-c\rvert$ of a pattern with a defect | orientation $\alpha_0(r)+c\phi/k$, $c\ne k$ |
| mismatch $(L_j-t)\,\beta_jw_0^j\,b^{jn+j}$ | MS, A, $b^2=tb+1$, $j$ odd |
| strength $1-O(\lvert b'\rvert^{6n})$ | MS, TL, linear and cubic advance, interval window |
| $1/F_1+1/F_2\ge CN/\delta$ | TL, the golden and the silver order, strengths other than zero |
| $F(q)=1/\text{denominator}$ | TL, the order of a finite set of primes, $q$ in its module |
| $F(q)F(p^3r^3q)=F(p^3q)F(r^3q)$ | TL, linear and cubic advance, $p\ne r$ |

#### Conditions and open points of chapter 10

**Conditional results.** ATG.10.C01 on R and CP; ATG.10.C02 on MS and A; ATG.10.C03 on MS, A and TL; ATG.10.C04 and ATG.10.C05 on TL; ATG.10.C06 on A and TL. The statements on what light does in ATG.10.T02, ATG.10.T03 (2) and after ATG.10.T09 use R.

**Representability alone.** The labels permit conversions and say nothing about their strengths; the strengths of Appendix A.10 (The step of the scale as a conversion) and Appendix A.10 (The orders of primes and the lattice of steps) are structural amplitudes of equal thin layers in idealized orders, not yields.

**Missing steps.** The response of a material and the growth of the converted light along a cascade. An advance that is not a finite sum of odd powers, further terms of the advance in ATG.10.C03 and ATG.10.C06, and layers that fill the length. Steps of the degree three and more, and a step that has a conjugate and a prime together. Returns that do not commute with the turn, beyond what is said after ATG.10.T02 and ATG.10.T04. A made structure with the rule of layers of ATG.10.C05 for a prime other than two or for two primes. Whether a natural material has an order whose labels are carried into themselves by a step of the scale. Sufficiency in ATG.10.C01: a response that produces each permitted order. Light together with sound, and a material ordered in time.

### A.11 Invariant means under transformations

**Results used.** I.17.T04.

**Choices introduced in this chapter.** (i) A non-empty set $X$ and a family $\mathcal R$ of self-maps, called here designated actions; no inverse, angle or period is assumed. (ii) From ATG.11.T02 on, the bounded real functions on $X$ as the observations, and positive linear functionals as the means.

**Notation.** $\sim$ is the least equivalence relation with $x\sim Rx$ for $R\in\mathcal R$; $q$ the quotient map. $B=\mathrm{span}\{f-f\circ R\}$ is the space of differences.

**Known results.** The existence of invariant means by the Hahn–Banach theorem is classical, see von Neumann (1929) and Day (1957); the theorem of extension is in Rudin (1991).

#### Aggregates without topology

**ATG.11.T01 (Theorem, invariant aggregates factor through the quotient; formal).** For a map $F$ of $X$ into any set: $F(Rx)=F(x)$ for all $R\in\mathcal R$ and all $x$ exactly when $F=\bar F\circ q$ for a unique map $\bar F$ on $X/{\sim}$. If $\sim$ has one class, every invariant map is constant. *(Formal: `invariant_iff_factors`, `invariant_constant_of_one_class`.)*

*Proof.* Equality of the values of $F$ passes along the generating pairs, hence along the equivalence they generate; so $\bar F([x])=F(x)$ is well defined. Conversely $q(Rx)=q(x)$. ∎

For maps without inverses the quotient is by the generated equivalence, not by what is reached forwards. The statement selects no numerical aggregate.

#### The criterion for an invariant mean

**ATG.11.T02 (Theorem, the criterion; formal).** On the bounded real functions of $X$ a linear functional $M$ with $M(1)=1$, $M(f)\ge0$ for $f\ge0$ and $M(f\circ R)=M(f)$ for every $R\in\mathcal R$ exists exactly when no element $b$ of $B$ satisfies $\inf_Xb>0$. *(Formal: `invariant_mean_exists`, `invariant_mean_excludes`; the analytic core `functional_below_sublinear_vanishing`, `mean_of_no_positive_difference`, `no_mean_of_positive_difference`.)*

*Proof.* Necessity: $M$ vanishes on $B$, and $b\ge\varepsilon>0$ would give $M(b)\ge\varepsilon$. Sufficiency: $B=-B$, so the hypothesis gives $\sup b\ge0$ for every $b\in B$. The supremum is sublinear; the zero functional on $B$ lies below it, and by the Hahn–Banach theorem it extends to a linear $M$ with $M\le\sup$ everywhere. Then $M(1)\le1$ and $M(-1)\le-1$ give $M(1)=1$; for $f\ge0$, $M(-f)\le\sup(-f)\le0$; and $M$ vanishes on $B$, which is the invariance. ∎

**ATG.11.T03 (Theorem, one generator; formal).** For one self-map $R$, with or without an inverse, an invariant mean exists. *(Formal: `invariant_mean_one_generator`, `one_generator_no_positive_difference`.)*

*Proof.* The differences $g-g\circ R$ already form a subspace. If $g-g\circ R\ge\varepsilon>0$, then $g(x)-g(R^nx)\ge n\varepsilon$ for all $n$, which contradicts the boundedness of $g$. ∎

**ATG.11.X01 (Counterexample, two generators without a common mean; formal).** Two maps that send every point to two different points $a\ne b$ admit no functional on the real functions of $X$ with $M(c)=c$ on constants that is unchanged by both: it would give $M(f)=f(a)$ and $M(f)=f(b)$; the same holds for a normalized linear functional on the bounded functions, with the indicator of $a$. The mean of ATG.11.T03 need not be countably additive: for the translation of the integers all points have equal mass, and no countably additive probability on the integers gives all points the same mass. *(Formal: `no_mean_two_collapsing_maps`, `no_mean_two_collapsing_maps_bounded`, `no_translation_invariant_probability`, `no_invariant_probability_on_integers`.)*

#### Averaging does not keep products

**ATG.11.T04 (Theorem, the limits of averaging; restates I.17.T04 in its last part; formal).** (1) On pairs of non-negative reals with the operations by components, the swap-invariant normalized mean $M(x,y)=(x+y)/2$ has $M(u^2)=1/2\ne1/4=M(u)^2$ for $u=(1,0)$; more strongly, an additive normalized invariant evaluation gives both complementary idempotents the value $1/2$, while a multiplicative one allows only $0$ and $1$: this model has no invariant character. (2) For the uniform mean over a circle, $M((1+\cos\theta)^2)=3/2\ne1=M(1+\cos\theta)^2$. (3) For finitely many values with positive weights of total one, the mean of the square equals the square of the mean exactly when the values are equal; an average of characters therefore keeps products exactly when, for each argument, the characters agree on the support. *(Formal: `swap_average_not_multiplicative`, `no_invariant_character`, `circle_average_not_multiplicative`, `average_multiplicative_iff_constant`; `average_of_characters_multiplicative_iff`, for the average of characters.)*

This is why a direct average over the designated actions does not produce the evaluations of chapter 12.

#### The equations of chapter 11, with their domains and conditions

| Relation | Domain |
|---|---|
| $F=\bar F\circ q$ | any set, any family of self-maps |
| an invariant mean exists $\iff$ no $b\in B$ with $\inf b>0$ | bounded real functions |
| $M(\varphi^2)=M(\varphi)^2\iff\varphi$ constant on the support | weights of total one |

#### Conditions and open points of chapter 11

**Conditional results.** None.

**Representability alone.** An invariant mean, where it exists, is one positive linear functional; it is not unique in general and need not preserve products.

**Missing steps.** Countable additivity is obtained, for example, on a compact space with continuous actions by the theorem of Riesz, for the restriction of the mean to the continuous functions; it is not derived here. The actions and a mean do not give the laws of chapter 12 for products.

### A.12 Additive values of tensor products

**Results used.** I.01.D05, I.03.T02; chapter 4 of Paper III for the choice of the tensor composition in the quantum branch.

**Choices introduced in this chapter.** (i) C1. (ii) The readings kept: every multilinear reading (the full tensor space) or a family of them (a quotient). (iii) A real evaluation that is monotone under restriction. The weight $W$ of a set of sites is not determined in this chapter.

**Notation.** $T\oplus U$ is the block sum: the summands are labelled by one index, the same at every site. $T\otimes U$ is the product of independent composition. $(\bigotimes_xf_x)T$ is a restriction. $\mathrm{soft}_w(a_j)=w\log\sum_je^{a_j/w}$. $h(t)=-\sum_it_i\log t_i$. Logarithms are natural in this chapter.

**Known results.** The universal property of the tensor product (ATG.12.K01) is standard, see Lang (2002). The additive monotone solutions of the functional equation of Cauchy are classical. The soft maximum with its variational form is the variational principle of Gibbs, see Jaynes (1957). The argument by types of repeated blocks follows Section A8 of OpenAI (2026b), and the method of types is that of Csiszár and Körner (2011).

#### The tensor space and local maps

**ATG.12.D01 (Definition, the objects of C1).** For finitely many sites $x\in S$ with spaces $V_x$: the *tensor space* $V=\bigotimes_xV_x$; a *restriction* $(\bigotimes_xf_x)T$ by local linear maps; the *block sum* of tensors $T_j$, formed with inclusions $\iota_{xj}$ and readouts $\pi_{xi}$ at every site with $\pi_{xi}\iota_{xj}=\delta_{ij}$ and $\sum_j\iota_{xj}\pi_{xj}=1$, by inserting $T_j$ with the same $j$ at every site and adding. A *placed tensor* is a tensor whose sites are points of a space; its *legs* are its factors at the sites. A *shared label* of $d$ values on a set $I$ of sites is $D_I(d)=\sum_{j\le d}\bigotimes_{x\in I}e_j$; for $d=2$ it is a *shared bit*, and a shared label on two sites is a *wire*. A tensor is *integral* when its coefficients are algebraic integers.

**ATG.12.K01 (Known result, universality).** Every bilinear map of $V\times W$ factors uniquely through $V\otimes W$, the free vector space on the pairs modulo the relations of linearity in each argument. Consequently, if every scalar multilinear reading factors uniquely through a linear representation that is spanned by the images of a multilinear map of pure combinations, that representation is the tensor space; keeping fewer readings allows a smaller quotient.

A label that is readable at one site only does not give the block sum: the projection at every site must recover $T_j$. C1 thus joins the locality of I.03.T02, the multilinearity of the realization and labels readable at every site.

**ATG.12.T01 (Theorem, descent of a local map to a quotient of readings; formal).** Let $\mathcal F$ be the family of linear readings kept and $N=\bigcap_{f\in\mathcal F}\ker f$ the differences that no reading sees, with $q:V\to V/N$. A linear map $U$ has a map $\bar U$ with $qU=\bar Uq$ exactly when $U(N)\subseteq N$, and $\bar U$ is then unique. If all local linear maps are available, a non-zero subspace of a fixed format that all of them keep is the whole space, so that a non-zero quotient compatible with every local map is faithful. *(Formal: `descends_iff`; `descends_iff_between_formats`, for a map between two formats; `invariant_under_local_maps`, for the last part, with tensors given by their coefficients in bases at the sites; `coefficients_of_restriction`, that these coefficients and the matrices of the local maps represent the tensor space with its restrictions.)*

*Proof of the last part.* Take a non-zero coefficient of a non-zero element; local matrix units send exactly that coefficient to any vector of the product basis. ∎

This is the form in state space of the third strength of I.01.D05, used again in chapter 17.

#### Evaluations

An *evaluation* $\varphi$ is non-negative, has $\varphi(0)=0$, $\varphi(1)=1$, is additive on block sums and multiplicative on products, and does not increase under restriction. It is required on supports of at least two sites. At one site any two non-zero tensors are restrictions of each other, so that no function has all these properties there; the geometric functional $H$ is zero on every non-zero tensor at one site, and the law of block sums is there the maximum, the case of width zero. Whether an evaluation exists on a given class of tensors is a question of feasibility: with one unknown $z_T\ge0$ for each class of tensors modulo mutual restriction, an evaluation is a real solution of $z_0=0$, $z_1=1$, $z_{T\oplus U}=z_T+z_U$, $z_{T\otimes U}=z_Tz_U$ with $z_{T'}\le z_T$ for every restriction $T'$ of $T$. This reformulation does not establish existence; the existence on the plane is cited in chapter 13.

**ATG.12.T02 (Theorem, two sites: the rank; formal).** At two sites tensors are matrices, and the rank is an evaluation; it is the only one. *(Formal: `rank_restriction_le`, `rank_identity`, `rank_identity_block`, `rank_normal_form`, over the rational numbers; `rank_block_sum`, `rank_kronecker_product`, for square matrices; `rank_block_sum_rectangular`, `rank_kronecker_product_rectangular`, for matrices of any shape over any field; `mutual_restriction_with_identity`, `rank_eq_of_mutual_restriction`, the normal form over any field; `rank_only_evaluation`, the uniqueness; `rank_restriction_le_any_field`, that the rank does not increase under restriction, for matrices of any shape over any field; `rank_unit_and_zero_any_field`, the rank of the unit and of a zero matrix. Program Q01.)*

*Proof.* Invertible row and column operations are restrictions in both directions and bring a matrix to an identity block of size $r$ with zeros, which inclusions and projections remove. The identity block is a block sum of $r$ units, so $\varphi=r$. The rank adds on block sums, multiplies under the Kronecker product and does not increase under multiplication from the left and the right. ∎

#### The logarithmic law

**ATG.12.T03 (Theorem, the logarithmic law; formal).** An additive non-decreasing function of the reals is $g(x)=g(1)x$; no continuity is assumed. A non-decreasing function on the positive reals with $g(xy)=g(x)+g(y)$ is $g(x)=w\log x$ with $w=g(e)\ge0$. *(Formal: `additive_monotone_linear`, `log_law`.)*

Hence $H=w\log\varphi$ is the additive monotone scale of an evaluation: $H(T\otimes U)=H(T)+H(U)$ and

$$
H\Big(\bigoplus_jT_j\Big)=w\log\sum_je^{H(T_j)/w}=\mathrm{soft}_w\big(H(T_j)\big).
$$

The second relation is the *law of block sums*. Up to $w$ the scale is the only one: let $g$ be non-decreasing on the values of $\varphi$ with $g(xy)=g(x)+g(y)$. These values contain every positive integer $d$, the value of a block sum of $d$ units, and with two values their product. On the integers $g(d)=w\log d$ by ATG.12.T05. For another value $x>0$ and each $n\ge1$ there is an integer $k\ge1$ with $k\le x^n<k+1$ if $x\ge1$, and with $1\le kx^n<2$ if $x<1$; by monotonicity $|g(x)-w\log x|\le\frac{w\log2}n$, hence $g(x)=w\log x$ (by hand).

**ATG.12.T04 (Theorem, the soft maximum; formal).** For $w>0$ and $m$ terms: (1) $\max_ja_j\le\mathrm{soft}_w(a_j)\le\max_ja_j+w\log m$; (2) $\lambda\,\mathrm{soft}_{w/\lambda}(a_j)=\mathrm{soft}_w(\lambda a_j)$ for $\lambda>0$ (and for $\lambda<0$ with the formula read at a negative width); (3) for weights $t_i\ge0$ of total one, $\sum_it_ia_i+w\,h(t)\le\mathrm{soft}_w(a_j)$, with equality at $t_i=e^{a_i/w}/\sum_je^{a_j/w}$. *(Formal: `soft_ge_max`, `soft_le_max_add`, `soft_scale`, `soft_variational`, `soft_variational_eq`.)*

By (1) the soft maximum tends to the maximum as the width tends to zero. This limit makes the law at width zero compatible with the others; it does not derive the valuations of chapter 2 from evaluations of positive width.

**ATG.12.T05 (Theorem, shared labels; formal).** Let $f(d)$ be the value of a shared label of $d$ values on a fixed support. If $f$ is non-decreasing and $f(de)=f(d)+f(e)$ for all positive integers, then $f(d)=w\log d$ with $w=f(2)/\log2\ge0$. *(Formal: `nat_log_law`.)*

*Proof.* For each $n$ let $k$ be the integer with $2^k\le d^n<2^{k+1}$. Then $kf(2)\le nf(d)\le(k+1)f(2)$ and $k\log2\le n\log d\le(k+1)\log2$, so $|f(d)-w\log d|\le f(2)/n$ for every $n$. ∎

The hypotheses hold for shared labels: $D_S(d)\otimes D_S(e)\cong D_S(de)$, and a label projects onto a smaller alphabet. *(Formal, for the coefficients on at least one site: `sharedLabel_eq`, `sharedLabel_product`, `sharedLabel_projection`; that the value of an evaluation has therefore the two properties of $f$, and the values displayed below, by hand.)* On its own support $I$ the label $D_I(d)$ is a block sum of $d$ units. If, in addition, trivial factors at further sites leave $H$ unchanged, then with $W(I)$ for the constant $w$ of the support,

$$
H(D_I(d))=W(I)\log d,\qquad H\Big(\bigotimes_\nu D_{I_\nu}(d_\nu)\Big)=\sum_\nu W(I_\nu)\log d_\nu .
$$

#### The law of block sums without assuming it

**ATG.12.T06 (Theorem, the law of block sums from repetition and grouping; the argument is that of OpenAI (2026b), Section A8; formal in part).** Let $P$ add on independent products, be unchanged by local permutations, relabellings and padding by zeros, and not increase under block projections; let the value of an ordinary sum of $k$ terms exceed the largest value of a term by at most $C\log k$. Then for non-zero $T_i$

$$
P\Big(\bigoplus_{i=1}^mT_i\Big)=\max_{t_i\ge0,\ \sum t_i=1}\Big\{\sum_it_iP(T_i)+w\,h(t)\Big\}=\mathrm{soft}_w\big(P(T_i)\big),
$$

with the $w$ of ATG.12.T05; for $w=0$ the soft maximum is read as the maximum. *(Formal: `nat_log_law`, `soft_variational`, `soft_variational_eq`, for the constant and for the value of the maximum; the grouping is by hand, Appendix M.1. Program Q01.)*

*Proof.* Group $T^{\otimes n}$ by the numbers $\nu_i$ of occurrences of each block. The common labels of the blocks allow the words of one type to be reordered locally, so that each group is equivalent to $D_S(n!/\prod_i\nu_i!)\otimes\bigotimes_iT_i^{\otimes\nu_i}$. There are at most $(n+1)^m$ types, so that $\max_\nu P(B_\nu)\le nP(T)\le\max_\nu P(B_\nu)+o(n)$, the lower bound by projection. With $t_i=\nu_i/n$ the logarithm of the multinomial coefficient is $n\,h(t)+O(m\log(n+1))$, uniformly (Appendix M.1), and the frequencies become dense. The value of the maximum is ATG.12.T04 (3). ∎

So a weak control of the cost of grouping gives the exact law of addition; the additivity on independent products and the existence of an evaluation remain premises. Independent repetition is what turns a restriction on one copy into an asymptotic cost.

#### The equations of chapter 12, with their domains and conditions

| Relation | Domain |
|---|---|
| $H(T\otimes U)=H(T)+H(U)$ | an evaluation, $H=w\log\varphi$ |
| $H(\bigoplus_jT_j)=\mathrm{soft}_w(H(T_j))$ | the same; or the hypotheses of ATG.12.T06 |
| $H(D_I(d))=W(I)\log d$ | shared labels on their support |
| $\varphi=\mathrm{rank}$ | two sites |

#### Conditions and open points of chapter 12

**Conditional results.** None in this chapter; the existence of evaluations on many sites is cited in chapter 13.

**Representability alone.** The tensor space represents independent composition under C1. Commuting local operations alone do not give it.

**Missing steps.** The weights $W(I)$ and the compatibility of the evaluations across placements are not determined here.

### A.13 Planar weight and convex perimeter

**Results used.** ATG.11.T02; ATG.12.T05.

**Choices introduced in this chapter.** (i) Directions $\Omega$ with actions on positions and directions and readings $\ell_\omega$ with $\ell_{R\omega}(Rx)=\ell_\omega(x)$. (ii) The range of the readings as the directional width. (iii) From ATG.13.T01 on: the Euclidean plane, C2.

**Notation.** $b_S(\omega)=\max_{x\in S}\ell_\omega(x)-\min_{x\in S}\ell_\omega(x)$; $W_c(S)=c\,M(b_S)$; $d_{ij}$ a symmetric array of distances with zero diagonal; $B_{ij}=\tfrac12(d_{i0}^2+d_{j0}^2-d_{ij}^2)$.

**Known results.** Cauchy's formula for the mean width of a convex body is classical, see Schneider (2014). The criterion of ATG.13.T02 is that of Schoenberg (1935) and of Young and Householder (1938). The existence of a compatible spectrum on the plane is ATG.13.K01.

#### A weight from directional widths

**ATG.13.D01 (Definition, the candidate weight).** For a non-empty finite set $S$ of sites, invertible actions, readings that are bounded in the direction and an invariant mean $M$ of ATG.11.T02 on bounded functions of the directions, $W_c(S)=c\,M(b_S)$ with $c>0$.

Since $b_{RS}(R\omega)=b_S(\omega)$, $W_c(RS)=W_c(S)$; a single site has weight zero; the weight does not decrease under inclusion. *(Formal: `dirWidth_bounded`, `dirWidth_image`, `candidate_weight_consequences`, for a mean that keeps the order, vanishes on zero and is unchanged by the action.)* The readings and the range are choices: the symmetry also allows the diameter. On the unit equilateral triangle the mean width, with the coefficient $c=\pi/2$ of ATG.13.T01, gives $3/2$ and the diameter gives $1$ (by hand; program Q01).

#### The plane

**ATG.13.T01 (Theorem, the planar coefficient and the half-perimeter; formal in part).** In the Euclidean plane with $\ell_n(x)=n\cdot x$ for unit vectors $n=(\cos\theta,\sin\theta)$: the rotation-invariant mean on continuous functions of the direction is unique; a segment of length $d$ has mean width $2d/\pi$, so that the weight of a segment is its length exactly for $c=\pi/2$; and then

$$
W(S)=\tfrac14\int_0^{2\pi}b_S(n)\,d\theta=\tfrac12\,\mathrm{per}(\mathrm{conv}\,S),
$$

a segment counted twice in the perimeter and a single site as zero. *(Formal: `segment_width_integral`, the integral of $|\cos\theta|$ over a turn, which gives the mean width and the weight of a segment. Program Q01.)*

*Proof.* Averaging a continuous function over $N$ equally spaced rotations converges uniformly to the normalized integral and keeps any invariant mean, which gives uniqueness. The width of a segment in the direction at angle $\theta$ to it is $d|\cos\theta|$, with mean $2d/\pi$. The total variation of the projection of the boundary of a convex polygon is twice its width and is the sum of the projected lengths of its edges; an edge of length $d$ contributes $\int_0^{2\pi}d|\cos\theta|\,d\theta=4d$. ∎

This determines the coefficient. It does not give the evaluations.

**ATG.13.K01 (Known result, a compatible spectrum on the plane).** OpenAI (2026a), Theorem 1.1 (first part), from its Proposition 3.1, Theorem 4.2 and Theorem 5.8: there are compatible spectral functionals $H$ on complex tensors placed at the non-empty finite sets of points of the Euclidean plane, with $H(D_I(d))=\Delta(I)\log d$ (the form of ATG.12.T05), where $\Delta(I)$ is the half-perimeter of ATG.13.T01; on a support of width zero $H$ is zero on every non-zero tensor. By the same theorem, on a support $S$ with $\Delta(S)>0$ each $H$ has the form $\Delta(S)\log\varphi_S$ with an evaluation $\varphi_S$ in the sense of chapter 12, so that $H$ adds on products, does not increase under restriction and obeys the law of block sums with the width $\Delta(S)$. *Compatible* means that adjoining or deleting trivial factors at further points leaves $H$ unchanged; a choice of such functionals on all finite sets is a *planar spectral system*. The scope note of the formal library in the repository of the source says that its verified statements do not cover the general tensor bounds of this work; it is not verified here.

In the source, the existence for all finite sets at once follows from a spectral plane, the scalar extension and the normalization by compactness: for finitely many sets one extension on their union restricts to each by padding; the values of ordinary characters on non-zero tensors lie between one and the rank, a product of compact intervals; compatibility is closed. The formulas of chapter 12 alone do not give this existence.

#### Planar realization of pairwise distances

**ATG.13.T02 (Theorem, the criterion of planar realization; formal).** Let $d_{ij}\ge0$ be symmetric with zero diagonal on the sites $0,\dots,m$. (1) If the sites are points of a Euclidean space with these distances, then $B_{ij}=(x_i-x_0)\cdot(x_j-x_0)$. (2) If vectors $y_1,\dots,y_m$ have $y_i\cdot y_j=B_{ij}$, then with $y_0=0$ they have the distances $d_{ij}$. (3) Hence an exact realization in the plane exists exactly when $B$ is positive semidefinite of rank at most two. *(Formal: `gram_of_points`, `distances_of_gram`, for (1) and (2); `planar_gram_iff`, the factorization $B=XX^{\mathsf T}$, and `planar_realization_iff`, for (3).)*

The plane is thus a condition that can fail. The square here is that of the Euclidean distance; it is not the square of A1. Under $d\mapsto rd$, $B\mapsto r^2B$ and $W\mapsto rW$; a rotation or reflection $Q$ leaves $B$ unchanged, so the pair readings do not fix orientation or handedness.

**ATG.13.X01 (Example, three and four sites at mutual distance one; formal).** Three sites: $B$ has the diagonal $1$ and the other entries $1/2$, eigenvalues $3/2$ and $1/2$: planar. Four sites: eigenvalues $2,1/2,1/2$, rank three: no placement in a space of dimension at most two keeps the distances. *(Formal: `no_four_unit_points`, `independent_of_unit_gram`, `three_unit_points_gram`; `unit_distance_array_eigenvalues`, the eigenvalues and the rank; `unit_distance_array_posSemidef`, `three_unit_sites_planar`, that three sites are planar, by ATG.13.T02 (3). Program Q01.)*

#### The equations of chapter 13, with their domains and conditions

| Relation | Domain |
|---|---|
| $W(S)=\tfrac12\mathrm{per}(\mathrm{conv}\,S)$ | the Euclidean plane, $c=\pi/2$ |
| $B_{ij}=\tfrac12(d_{i0}^2+d_{j0}^2-d_{ij}^2)$ positive semidefinite of rank $\le2$ | exact planar realization |
| $H(D_I(d))=\Delta(I)\log d$ | cited: C2 |

#### Conditions and open points of chapter 13

**Conditional results.** Everything that uses evaluations on many sites of the plane is conditional on ATG.13.K01.

**Representability alone.** A table of distances that fails the criterion can still be drawn in a plane, without the claim that the drawing keeps the distances.

**Missing steps.** The symmetry under rotations selects neither the dimension nor the width; the plane and the half-perimeter are a specialization.

### A.14 Prime losses bounded by the height of a tensor

**Results used.** ATG.12.T04, ATG.12.T06, ATG.02.X03, ATG.02.T05 (in ATG.14.K03).

**Choices introduced in this chapter.** C3 with a totally imaginary number field $K$; at the finite places the largest absolute value of a coefficient and at the infinite places the Euclidean norm, both written $F_v(T)$; the weights $n_v$; the height at infinity $h_\infty(T)=\frac1{[K:\mathbb Q]}\sum_{\sigma}\log\|\sigma T\|_F$.

**Notation.** In the logarithmic estimates of chapters 14 and 15 the zero tensor has $H=\mathcal P=-\infty$ and $\log0=-\infty$, $e^{-\infty}=0$; zero summands may be omitted, and no difference of two infinite values is formed. $H$ is the geometric functional: the homogeneous minimal modular spectral functional of OpenAI (2026b), Lemma A.5. From the source it is used that $H$ adds on products, is non-negative on non-zero tensors, and that an ordinary sum of $M$ terms has $H$ at most the largest $H$ of a term plus $W(S)\log M$. $c_v(U)=H(U)+\log F_v(U)$. Logarithms are natural.

**Known results.** ATG.14.K01, ATG.14.K02 and ATG.14.K03 state the cited theorems. The lemma on subadditive sequences is that of Fekete (1923); the separation of convex sets is standard, see Rudin (1991).

#### The obstruction

**ATG.14.K01 (Known result, the height estimate).** OpenAI (2026b), Lemma A.6, with its Definition A.2, Lemmas A.3 to A.5, A.7, A.8 and Corollary A.9. Let $T\ne0$ be a placed tensor over $K$ and $\Sigma$ a finite set of places that contains the infinite places and those above two and outside which $T$ is integral. If $\delta>0$ and $\sum_{v\in\Sigma}n_va_v<0$, then for all large $m$ there are no decompositions

$$
T^{\otimes m}=E_v+Z_v,\qquad H(Z_v)\le m(H(T)-\delta),\qquad\log F_v(E_v)\le ma_v\qquad(v\in\Sigma)
\tag{H}
$$

at all $v\in\Sigma$ together. The scope note of the formal library in the repository of the source says that its verified statements do not cover the adelic comparison of this work; it is not verified here.

The proof in the source makes the error small at all places by a unit (the theorem of the units and the finiteness of the class group, beyond the product formula), separates the two savings by a comparison of blocks on a square of the plane, and joins the local simulations by a lifting with random rounding and the Chinese remainder theorem. Geometry of spectra, number theory and properties of local maps are all used; the two principles and the product formula do not supply this mechanism. The steps are restated in Appendix C.1, as a guide and not as a result of this paper.

#### Local envelopes

For a finite placement $S$ put $w=W(S)+1$ and

$$
r_v(T)=\inf_{T=\sum_iU_i}w\log\sum_ie^{c_v(U_i)/w},\qquad p_v(T)=\lim_{m\to\infty}\frac{r_v(T^{\otimes m})}m .
$$

**ATG.14.T01 (Theorem, the envelope, for the cited functional $H$ with the three properties named in the Notation; the construction and the argument are those of OpenAI (2026b), Section A7; formal in part).** $r_v$ is subadditive on products, $\log F_v(T)\le r_v(T)\le c_v(T)$, and the limit $p_v$ exists, with the same bounds and $p_v(T^{\otimes m})=mp_v(T)$. Moreover $T^{\otimes m}$ has decompositions into $e^{o(m)}$ terms each of cost at most $mp_v(T)+o(m)$. *(Formal: `envelope_limit`, the existence of the limit of a subadditive sequence; the rest by hand, Appendix M.2.)*

*Proof.* The product of two decompositions is a decomposition, and the soft maximum of the costs of the products is the sum of the two soft maxima, which gives subadditivity; the triangle inequality, $H\ge0$ on non-zero tensors and $w\ge1$ give the bounds; Fekete's lemma gives the limit. For the short decompositions raise a nearly optimal decomposition of one power to higher powers and group the words by type as in ATG.12.T06: in a type of $M$ terms of equal cost the addition raises $H$ by at most $W(S)\log M$ and the logarithm of the norm by at most $\log M$, and the number of types is polynomial. ∎

**ATG.14.C01 (Conditional theorem, the first global inequality, on ATG.14.K01; the argument is that of OpenAI (2026b), Section A8; formal in part).** For every non-zero $T$ over $K$: $\sum_vn_v\big(p_v(T)-H(T)\big)\ge0$.

*(Formal: `exists_margin`, the choice of the margin; the grouping, the contradiction with (H) and the passage to all places by hand.)*

*Proof.* Suppose the sum over an admissible finite $\Sigma$ is negative, and choose $\delta>0$ so small that it stays negative when $3\delta$ is added to each term. In a short decomposition at $v$ collect the terms with $H(U_i)<m(H(T)-2\delta)$ into $Z_v$ and the others into $E_v$. Since the logarithm of the number of terms is $o(m)$, $H(Z_v)\le m(H(T)-2\delta)+o(m)$ and $\log F_v(E_v)\le m(p_v(T)-H(T)+2\delta)+o(m)$. With $a_v=p_v(T)-H(T)+3\delta$ this contradicts (H). So the sum over every admissible finite $\Sigma$ is non-negative. At a place outside $\Sigma$ the tensor is integral, so that $p_v(T)\le c_v(T)\le H(T)$ and the term is non-positive: the sums over growing sets $\Sigma$ decrease to the sum over all places, which is therefore non-negative. ∎

#### Additive evaluations and shared bits

**ATG.14.K02 (Known result, two lemmas on the envelope).** OpenAI (2026b), Lemma A.10: on every finite set of points $p_v$ is the pointwise maximum of a compact family $C_v$ of admissible local functionals, each additive on products. Lemma A.11: if $T\ne0$ contains $k$ shared bits as factors, then at scale one

$$
\sum_vn_v\big(p_v(T)-H(T)\big)\ge\tfrac12k\log2 .
\tag{B}
$$

The factor one half comes from the squared norms at infinity: random flips of a bit halve the expected squared norm at each check.

#### The exact criterion for common laws

**ATG.14.T02 (Theorem, the criterion for common probability laws; the argument of sufficiency is that of the simultaneous selection of OpenAI (2026b), Section A8, after OpenAI (2026a), Corollary 8.4; formal in part).** Fix a finite set $\Sigma$ of places containing the infinite ones, finitely many non-zero tests $T_i$ on one common finite set of points, and targets $b_i$. Suppose that at each place $C_v$ is a non-empty compact space of evaluations $P$, that $P\mapsto P(T_i)$ is continuous on $C_v$ for each test, that the evaluations and $H$ add on independent products, and that $p_v$ is the maximum over $C_v$ (for the envelope of ATG.14.T01 this last property is ATG.14.K02). Probability laws $\mu_v$ on $C_v$, the same for all $i$, with $\sum_{\Sigma}n_v\mathbb E_{\mu_v}[P(T_i)-H(T_i)]\ge b_i$ for every $i$ exist exactly when, for all non-negative integers $m_i$,

$$
\sum_{v\in\Sigma}n_v\Big[p_v\Big(\bigotimes_iT_i^{\otimes m_i}\Big)-\sum_im_iH(T_i)\Big]\ge\sum_im_ib_i .
\tag{C}
$$

*(Formal: `common_laws_iff`, the criterion for the vectors of expected values: for compact convex sets of such vectors, one vector at each place meets all targets exactly when, in every non-negative direction, some choice meets the weighted target; `common_point_of_support`, the step of separation. The passage from laws to these vectors, and from integer multiplicities to real directions, is by hand. Program Q02.)*

*Proof.* Necessity: the evaluations add on products, and a maximum is at least an expectation. Sufficiency: the vectors of expected values minus targets that are attainable form a compact convex set $\mathcal K$ of finite dimension, since each local law gives a point of the convex hull of the vectors of its evaluations. Its support function in a direction $m$ of non-negative integers is the left side of (C) minus the right, because each place may take its maximum separately on the same mixed product and the maximum is $p_v$ by hypothesis. By homogeneity, density and continuity it is non-negative in every non-negative real direction. If $\mathcal K$ missed the non-negative orthant, a strict separation would give a non-negative direction with negative support function. ∎

*The route of the source to (A) of Appendix A.14 (The inequality of a number field).* The rest of this subsection applies the cited lemmas (ATG.14.K02) and ATG.12.T06 to the cited functionals; it describes how the source reaches (A) and is not a result of this paper. The sets $\Sigma$ are those that contain the infinite places and outside which every test is integral. With $b_i=k_i\log2/2$, (B) applied to the mixed products gives (C) on such a set, the places left out contributing non-positive terms. Passing to the union of the finitely many sets of places adds only non-positive terms, so that each constraint for the union implies the one for its own set. The finite intersection property in the compact product of the spaces of laws then gives one family of laws for all tests. No invariant probability is assumed beforehand: the laws are produced by the criterion. Feasibility on all mixed products is equivalent to the feasibility of all the targets under common laws; feasibility of each test alone is not enough. For one shared bit the norm is one at the finite places and $\sqrt2$ at infinity, so the upper bounds meet the lower bound $\log2/2$ exactly; every difference between the two sides has expectation zero, and the evaluations are forced on the support. ATG.12.T06 then gives the parameter of block sums $W(S)$ at the finite places and $W(S)+\lambda/2$ at infinity at scale $\lambda$.

#### The inequality of a number field

**ATG.14.C02 (Conditional theorem, from the comparison to the bound of the finite losses, on (A), which ATG.14.K03 gives; formal).** Suppose a geometric value $H(T)$ and expected local values $\mathbb EP_v(T)$ satisfy

$$
P_v(T)\le H(T)+\log F_v(T)\ \text{ at every place},\qquad\sum_vn_v\big(\mathbb EP_v(T)-H(T)\big)\ge0 .
\tag{A}
$$

Then for a non-zero tensor of algebraic integers

$$
0\le\sum_{v\nmid\infty}n_v\big(H-\mathbb EP_v\big)\le\sum_{v\mid\infty}n_v\big(\mathbb EP_v-H\big)\le h_\infty(T).
$$

*(Formal: `local_bound_at_integral_place`; `expected_local_bound`, the expectation of the first part of (A); `finite_loss_bound`, for finitely many finite places; `finite_loss_bound_all_places`, for all finite places, with (A) as hypothesis.)*

*Proof.* At the finite places $F_v(T)\le1$, so $P_v\le H$. Separate the finite from the infinite terms of the second part of (A). The sum over all finite places is the supremum of its partial sums, which are sums of non-negative terms. ∎

Without the second part of (A) the separate upper bounds give no bound on the sum of the finite losses.

**ATG.14.K03 (Known result, all algebraic numbers and every scale).** OpenAI (2026b), Theorem A.1, gives for one number field, at every scale $\lambda>0$, the two inequalities (A) with $\lambda\log F_v(T)$ in the place of $\log F_v(T)$; (A) is the case of scale one. OpenAI (2026c), Theorem 1.3: there are one geometric tensor functional $H$ over $\overline{\mathbb Q}$ and, for each prime $p$, one probability law on pairs of a place above $p$ and a local functional at scale one, such that for every non-zero integral placed tensor and every $\lambda>0$

$$
P_\lambda(T)\le H(T),\qquad\sum_p\mathbb E_{\lambda,p}\big[H(T)-P_\lambda(T)\big]\le\lambda h_\infty(T),
$$

with $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$. A *sample* is one such pair of a place and a local functional. By Definition 1.2 of the same work a tensor functional adds on products, combines block sums on $S$ by $\mathrm{soft}_{W(S)}$, so that a shared label of $d$ values on $S$ has the value $W(S)\log d$, and has on a scalar minus the value of its valuation: the geometric functional uses the trivial valuation and a local one $-\lambda\log|\cdot|_v$, so that $H(cT)=H(T)$ and $P_{v,\lambda}(cT)=P_{v,\lambda}(T)+\lambda\log|c|_v$ for a non-zero scalar $c$ (the *rule of scalars*). Corollary 2.2 of the same work: for a fixed non-zero integral tensor and a fixed sample the loss $L(\lambda)=H-P_\lambda$ is concave and non-decreasing, and $L(\lambda)/\lambda$ is non-increasing; the initial slope $D_T=\lim_{\lambda\downarrow0}L(\lambda)/\lambda$ lies in $[0,+\infty]$, is finite almost surely at each prime, and $\sum_p\mathbb E_{1,p}\,D_T\le h_\infty(T)$ for the laws at scale one. As the scale tends to zero the loss of a sample with a finite slope vanishes, hence almost surely. Different tensors can differ in this slope, and positive integers are determined by it (ATG.02.X03); it does not distinguish all tensors: $\mathrm{diag}(1,4)$ and $\mathrm{diag}(2,2)$, with their two indices one unit apart, have the slope $\log2$ at the prime two and zero at the others, with losses $\log\frac85$ and $\log2$ at the scale one (by hand, from the formula of ATG.02.T05). The scope notes of the formal library in the repository of the sources say that its verified statements do not cover these results. Neither is verified here; the route of their proofs is restated in Appendix C.2.

**ATG.14.T03 (Theorem, block sums under the change of scale; formal).** $\lambda\,\mathrm{soft}_{w/\lambda}(a_j)=\mathrm{soft}_w(\lambda a_j)$ (ATG.12.T04 (2)): the rule $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ keeps the law of block sums. *(Formal: `soft_scale`, the identity; `block_sum_law_under_scale`, the rule, for a law of $P_1$ whose width is divided by $\lambda$ when the places are, $W(\mathbf x/\lambda)=W(\mathbf x)/\lambda$.)*

#### The equations of chapter 14, with their domains and conditions

| Relation | Kind | Domain |
|---|---|---|
| (H) | cited | one totally imaginary number field, scale one |
| $\sum_vn_v(p_v(T)-H(T))\ge0$ | conditional on (H) | the same |
| (B) | cited | tensors with shared bits |
| (C) $\iff$ common laws | proved, with the envelope lemma cited | finitely many tests |
| the bound by $h_\infty$ | conditional on (A) | tensors of algebraic integers |
| the bound by $\lambda h_\infty$ for all $\lambda>0$ | cited | non-zero integral placed tensors over $\overline{\mathbb Q}$ |

#### Conditions and open points of chapter 14

**Conditional results.** ATG.14.C01 on ATG.14.K01; ATG.14.C02 on (A).

**Representability alone.** The arithmetic laws at the primes are objects of the cited theory; they are not a directional mean and not a law of a physical ensemble.

**Missing steps.** The proofs of ATG.14.K01 to ATG.14.K03 are those of the sources. This paper does not verify them.

### A.15 Stability under errors of norm and divisibility

**Results used.** ATG.12.T03, ATG.12.T04, ATG.13.K01.

**Choices introduced in this chapter.** C2. Logarithms are binary in this chapter. $\mathcal P$ is the pointwise supremum of the logarithmic values of the compatible planar spectral systems of ATG.13.K01.

**Notation.** $Y$ a product of shared labels on $S$; $Y=Z+G+L$ with the entries of $Z$ in $2^{-b}\mathbb Z$ and those of $G$ in $2^q\mathbb Z$, $b\ge0$ and $q\ge1$ integers; $D_Y$ the number of entries of $Y$; $\alpha=\log_2(1+3\|L\|_F/\|Y\|_F)$, $\beta=b/(b+q)$, $\alpha+\beta<1$; $h_2(p)=-\sum_ip_i\log_2p_i$; $\Delta(S)$ the half-perimeter; $d=\mathcal P(Y)-\mathcal P(Z)$; $K_A=\max(0,\mathcal P(A)-\mathcal P(Y))$. $p_L$, $p_G$ are fractions of occurrences of the two errors and $p_Z=1-p_L-p_G$ that of the main term.

**Known results.** ATG.15.K01.

**ATG.15.K01 (Known result, the inequality (D)).** OpenAI (2026a), Sections 7 and 8, with its Lemma 7.1 (boundary flux), Lemma 8.2 (testing an upper bound by wires) and Theorem 8.1: with $\theta=1-\alpha-\beta$,

$$
\theta d\le\alpha K_L+\beta K_G+\Delta(S)\,h_2(\theta,\alpha,\beta).
\tag{D}
$$

The proof in the source tiles a box with copies of the tensor joined by checks of parity, computes the flux of the ideal boundary, removes the terms with many occurrences of $L$ by signed permutations and those with many occurrences of $G$ by their divisibility, and compares the cost of what remains with the flux. The two estimates explain $\alpha$ and $\beta$. Directional averaging alone gives no control of a precision modulo a power of two. The steps are restated in Appendix C.3.

**ATG.15.T01 (Theorem, the monotonicity used in the reduction; formal).** For $p_L,p_G>0$ with $p_Z=1-p_L-p_G>0$, and by continuity for $p_L,p_G\ge0$, the function $h_2(p)/p_Z$ does not decrease in $p_L$ or in $p_G$:

$$
\frac{\partial}{\partial p_L}\frac{h_2(p)}{p_Z}=\frac{-(1-p_G)\log_2p_L-p_G\log_2p_G}{p_Z^2}\ge0 .
$$

Hence, if (D) fails strictly at $(\alpha,\beta)$, it fails by a uniform margin for all $p_L\le\ell$, $p_G\le u$ with $\ell>\alpha$, $u>\beta$ close enough: divide (D) by $p_Z$; since $K_L,K_G\ge0$, each term on the right does not decrease in the two fractions. *(Formal: `entropy_ratio_deriv`, `entropy_ratio_deriv_nonneg`, `entropy_ratio_monotone`, the last with the boundary included; `margin_for_D`, the uniform margin for (D), these in natural logarithms; `entropyBits_eq`, that the base two changes $h_2$ by a constant positive factor only; `margin_for_D_base_two`, the uniform margin for (D) with $h_2$ to the base two.)*

*Proof.* $\partial_{p_L}h_2=\log_2p_Z-\log_2p_L$; then $p_Z\,\partial_{p_L}h_2+h_2=-(p_Z+p_L)\log_2p_L-p_G\log_2p_G$. Both terms are non-negative. ∎

**ATG.15.C01 (Conditional theorem, the two-error estimate, on (D); formal in part).** If (D) holds and the two correction terms satisfy $K_L,K_G\le\mathrm{diam}(S)\log_2D_Y$, as they do in the source, then

$$
(1-\alpha-\beta)\big(\mathcal P(Y)-\mathcal P(Z)\big)\le(\alpha+\beta)\,\mathrm{diam}(S)\log_2D_Y+\Delta(S)\log_23 .
$$

*(Formal: `two_error_from_D`, `entropy_le_log_card`.)*

*Proof.* The bound of $K_L$ and $K_G$ is that of the source: moving all legs to one point of $S$ costs at most $\mathrm{diam}(S)\log_2D_Y$, and non-zero tensors at one point have the value zero. The entropy of three classes is at most $\log_23$. ∎

This is equation (1.1) of OpenAI (2026a).

**ATG.15.C02 (Conditional theorem, the consequence for powers; it is the corollary on the lower bound per copy of OpenAI (2026a), with the same proof; formal in part).** Let $Y$ be fixed and $Z_n$ approximate $Y^{\otimes n}$ with $\alpha_n\to0$ and $\beta_n\to0$. If the estimate of ATG.15.C01 holds for every $n$, then for every $\varepsilon>0$, $\mathcal P(Z_n)/n\ge\mathcal P(Y)-\varepsilon$ for all large $n$. If $Z_n$ is an ordinary sum of $m_n=2^{o(n)}$ restrictions of products of wires, one of them costs at least $n\mathcal P(Y)-o(n)$. *(Formal: `asymptotic_lower_bound`; `additive_on_powers`, the value of a power for a value that adds on products. That $\mathcal P$ and $\log_2D$ so add, and the last sentence, by hand.)*

*Proof.* $\log_2D_{Y^{\otimes n}}=n\log_2D_Y$ and $\mathcal P(Y^{\otimes n})=n\mathcal P(Y)$; divide by $n$. For the last part, the sum is a restriction of the block sum of its terms, whose value, for each compatible functional before the supremum is taken, is at most the largest cost plus $\Delta(S)\log_2m_n$ by the law of block sums of chapter 12 (after ATG.12.T03) and ATG.12.T04 (1). ∎

#### The equations of chapter 15, with their domains and conditions

| Relation | Kind | Domain |
|---|---|---|
| (D) | cited | products of shared labels in the plane, $\alpha+\beta<1$ |
| the two-error estimate | conditional on (D) | the same |
| $\liminf_n\mathcal P(Z_n)/n\ge\mathcal P(Y)$ | conditional on the estimate | both error fractions tending to zero |

#### Conditions and open points of chapter 15

**Conditional results.** ATG.15.C01 and ATG.15.C02, on ATG.15.K01.

**Representability alone.** The cost bounded here is that of the approximation class of the cited work: sums of restrictions of products of wires.

**Missing steps.** The proof of (D) is that of the source and is not verified here.

### A.16 Planar and arithmetic bounds for each copy of a tensor

**Results used.** Chapters 1 and 2 and 11 to 15 for the theorem; the tables also assemble chapters 3 to 10 and 17.

**Choices introduced in this chapter.** None.

**Known results.** Those of ATG.12.K01, ATG.13.K01, ATG.02.K01, ATG.14.K01, ATG.14.K02, ATG.14.K03 and ATG.15.K01.

**ATG.16.C01 (Conditional theorem, realization and transfer; formal in part).** (1) *Realization.* For every tensor $T$ admitted by C1 there is a joint realization of A0 and A1, with A1 for the source $K=T^2$, whose term of index $n$ is the $n$-th tensor power of $T$, regrouped by site. (2) *Planar part, under C2, on ATG.13.K01 and ATG.15.K01, and with the bounds of $K_L$ and $K_G$ assumed in ATG.15.C01, for every power.* For $T=Y$ a product of shared labels with supports $I_\nu$ and alphabets $d_\nu$, and approximants $Z_n$ as in ATG.15.C02,

$$
\mathcal P(\rho_n(G_n))=n\sum_\nu\Delta(I_\nu)\log_2d_\nu,\qquad\liminf_{n\to\infty}\frac{\mathcal P(Z_n)}n\ge\sum_\nu\Delta(I_\nu)\log_2d_\nu .
$$

(3) *Arithmetic part, under C3 and on ATG.14.K03, for $T$ non-zero and integral.* With $U_n=\rho_n(G_n)$: $H(U_n)=nH(T)$, $P_\lambda(U_n)=nP_\lambda(T)$, $h_\infty(U_n)=nh_\infty(T)$, and

$$
0\le\frac1n\sum_p\mathbb E_{\lambda,p}\big[H(U_n)-P_\lambda(U_n)\big]\le\lambda h_\infty(T)
$$

with the same laws for all $T$, all $n\ge1$ and all $\lambda>0$. *(Formal: `powers_of_agreement`, `regroup_power`, `nat_log_law`, `two_error_from_D`, `asymptotic_lower_bound`, `additive_on_powers`; `regroup_keeps_coefficients`, `regroup_keeps_sizes`, that the regrouping keeps the sizes of the coefficients; `euclidean_norm_tensor_power`, `euclidean_norm_tensor_product`, that the Euclidean norm multiplies at each embedding; `coefficients_of_tensor_power`, that the coefficients are those of the tensor of $n$ copies; `regroupTensor`, `regroupTensor_coefficients`, `regroupTensor_power`, the regrouping by sites as a linear isomorphism of the tensor spaces (ATG.01.T04); the cited theorems are conditions. By hand: that $\mathcal P$ and $\log_2D$ add on the powers of $Y$ (ATG.15.C02).)*

*Proof.* (1) ATG.01.T02 and ATG.01.T04. The regrouping permutes the basis, so divisibility, largest absolute value and Euclidean norm of the coefficients are unchanged. (2) ATG.13.K01 gives the evaluations; ATG.12.T05 the value of each shared label from its support and alphabet; ATG.15.C01 and ATG.15.C02 the estimate and its limit. (3) The first two equalities are the additivity on products; the third is the multiplicativity of the Euclidean norm under tensor products at each embedding; the inequality is ATG.14.K03 for $U_n$, divided by $n$. ∎

**The quantifiers.** Taking $n=1$ returns the comparison for an arbitrary admissible $T$, because ATG.01.T02 constructs a realization for each $T$. One realization covers only the terms it generates. The theorem therefore does not say that one solution of the two principles satisfies the comparison for all tensors, and it does not say that every system of the theory has these structures. This is the first of the two directions of "Statements, verification and the role of AI"; the second, from a physical system to an encoding, is the subject of chapter 17.

**What is not among the premises.** No premise of the main theorem imposes a relation between two extreme labels, $0G=\infty G$ (see ATG.03.X01), a physical periodicity, a group of rotations, an invariant probability given beforehand or a particular formula of aggregation. The two-error inequality and the adelic comparison are not consequences of the two principles: they enter parts (2) and (3) as cited theorems, and part (1) does not use them. The analysis of means in chapter 11 is an independent test; it is not an assumption of existence in the proof.

**ATG.16.P01 (Proposition, the kind of every part; a table assembled from the statements it cites).**

<!-- caption: The kind of every part of the paper -->

| Part | Proved here | Cited | Conditional |
|---|---|---|---|
| the main theorem | ATG.16.C01, part (1) | ATG.13.K01, ATG.15.K01, ATG.14.K03 | ATG.16.C01, parts (2) and (3) |
| the powers from the two principles | ATG.01.T01 to ATG.01.T05 | — | — |
| invariant aggregates and means | ATG.11.T01 to ATG.11.T04 | — | — |
| tensor space, descent, evaluations at two sites | ATG.12.T01, ATG.12.T02 | ATG.12.K01 | — |
| logarithmic law, soft maximum and its change of scale, shared labels | ATG.12.T03 to ATG.12.T05, ATG.14.T03 | — | — |
| block sums from grouping | ATG.12.T06 (the argument of the cited work) | — | — |
| the planar coefficient; planar realization of distances | ATG.13.T01, ATG.13.T02 | — | — |
| evaluations on all finite sets of the plane | — | ATG.13.K01 | — |
| balance of scalars, finiteness test, aggregation of coefficients | ATG.02.T01, ATG.02.T02, ATG.02.T04 | — | — |
| product formula of a number field | ATG.02.T03 | ATG.02.K01 | — |
| integer matrices | ATG.02.T05 (the proof; the inequality is in the cited work) | — | — |
| no simultaneous lowering of the cost | — | ATG.14.K01 | — |
| local envelopes; the first global inequality | ATG.14.T01 (for the cited functional; the argument of the cited work) | ATG.14.K01 | ATG.14.C01 (the argument of the cited work) |
| common probability laws | ATG.14.T02 (its hypothesis on the envelope is ATG.14.K02; the argument of sufficiency is that of the cited work) | ATG.14.K02 | — |
| bound of the finite losses | — | ATG.14.K03 | ATG.14.C02 |
| the two-error estimate and its limit | ATG.15.T01 | ATG.15.K01 | ATG.15.C01, ATG.15.C02 |
| transfer to a physical system; the gap | ATG.17.T01, ATG.17.T02 (the sign of the gap on ATG.14.K03) | ATG.14.K03 | — |
| recurrence, monotone quantities, the level curve, returns that differ | ATG.03.T01 to ATG.03.T03, ATG.03.T06, ATG.03.T07, ATG.03.T09 to ATG.03.T11 | — | — |
| scale | — | ATG.14.K03 | ATG.03.C02, ATG.03.C03 |
| stores, mass and energy, entropy, the two-channel model | — | — | ATG.03.C01, ATG.03.C04 to ATG.03.C07 |
| the unobserved part of a cycle | — | ATG.13.K01, ATG.14.K03 | ATG.03.C08 |
| electromagnetism, loops, charge, several cycles | ATG.04.T01 to ATG.04.T06 | — | ATG.04.C01 to ATG.04.C09 |
| superconductivity | ATG.05.T01, ATG.05.T02, ATG.05.T03, ATG.05.T04, ATG.05.T05 (on S1 and S2) | — | ATG.05.C01 to ATG.05.C05 |
| formation and temperature | ATG.06.T01 (on E and K), ATG.06.T02, ATG.06.T03 (on DF), ATG.06.T04 (on LM and E) | — | ATG.06.C01 to ATG.06.C04 |
| turns, labels and the scale | ATG.07.T01 to ATG.07.T04 | — | ATG.07.C01 |
| light | ATG.08.T01 to ATG.08.T04 | — | ATG.08.C01 to ATG.08.C04 |
| charge and conversion | ATG.09.T01 to ATG.09.T04 | — | ATG.09.C01 to ATG.09.C06 |
| light in materials | ATG.10.T01 to ATG.10.T09 | — | ATG.10.C01 to ATG.10.C06 |
| examples and counterexamples | ATG.01.X01, ATG.01.X02, ATG.11.X01, ATG.13.X01, ATG.02.X01 to ATG.02.X03, ATG.17.X01 to ATG.17.X03, ATG.03.X01 to ATG.03.X03, ATG.05.X01 | — | — |

Definitions (class D) and the assembled tables and lists (class P) are not listed.

**ATG.16.P02 (Proposition, what each layer gives and what it needs; a table assembled from the statements it cites).**

<!-- caption: What each layer of structure gives and what it needs -->

| Layer | What is proved from it | What it needs |
|---|---|---|
| actions | invariant aggregates factor through the quotient (ATG.11.T01) | a set with designated self-maps; for a numerical aggregate, a rule of aggregation compatible with them |
| averaging | the exact criterion for an invariant mean (ATG.11.T02); it does not in general keep products (ATG.11.T04) | bounded real observations, positivity, linearity |
| tensors | the laws of sums, products and restrictions (ATG.12.T03 to ATG.12.T06) | condition C1 and an evaluation, or the hypotheses of ATG.12.T06 on the value; for an evaluation on many sites, ATG.13.K01 |
| geometry | mean width, half-perimeter, value of a shared label (ATG.13.T01, ATG.12.T05) | directional readings and the specialization to the plane |
| arithmetic | the balance of scalars, integer matrices (ATG.02.T01, ATG.02.T05) | the product formula and local norms (ATG.02.T03); for tensors on more than two sites, the cited comparison and compactness (ATG.14.K01 to ATG.14.K03) |

**What carries the argument.** In the cited proofs, and in the statements of chapters 12 and 14 that are proved here, three ingredients do the work: independent composition that can be repeated, local operations that are restricted, and global constraints that are feasible together. Independent repetition turns a restriction on one copy into an asymptotic cost (ATG.12.T06, ATG.14.T01). Feasibility in every non-negative mixed direction of finitely many tests is equivalent to the feasibility of all the targets under common laws (ATG.14.T02); feasibility of each test alone is not enough. Rotations alone supply a symmetry of directions; averaging over them does not in general keep products (ATG.11.T04), and neither step is obtained from them here. The proof of ATG.16.C01 uses these steps only through the cited theorems.

**What the two principles supply and what they do not.** They supply an exact realization of a common action, of repeated generation and of the compatibility of two steps. If $RX\ne X$ and $F(RX)=F(X)$, then with a common object $G$ and $c(X,G)=F(X)$ one has an instance of A0; conversely one pair of equal outcomes gives no full action, no invariant mean, no tensor product and no valuation. The claim that the two principles force one arithmetic geometry is excluded by ATG.01.X01, ATG.11.T04 and ATG.02.X01. The geometric and the arithmetic bounds rest on the theory of spectra and of heights of the cited works.

#### The equations of chapter 16, with their domains and conditions

| Relation | Domain |
|---|---|
| $G_n=T^{\otimes n}$, regrouped by site to $\rho_n(G_n)$ | C1 |
| the lower limit of $\mathcal P(Z_n)/n$ | C1, C2, the cited planar theorems |
| the bound by $\lambda h_\infty(T)$ per copy | C1, C3, the cited comparison |

#### Conditions and open points of chapter 16

**Conditional results.** Parts (2) and (3) of ATG.16.C01.

**Representability alone.** The theorem concerns a family of realizations that can be constructed. It is not a statement about every realization.

**Missing steps.** No uniqueness of this foundation and no weakest system of conditions is claimed; the necessity statements and counterexamples of chapters 1, 2, 11 and 13 concern the steps they name.

### A.17 Physical readings kept by a tensor encoding

**Results used.** I.01.D05, I.11.T01, IV.02.T01, IV.02.T08, ATG.12.T01, ATG.12.T06, ATG.13.T02, ATG.02.T03, ATG.02.T05, ATG.14.K03, ATG.15.K01, ATG.15.C02.

**Choices introduced in this chapter.** A state space $\mathcal X$, operations $\Phi$, readings $O$, an encoding $E$ into placed tensors, a representation $U$ of the operation and a decoding $D$ of the reading. These are fixed for each system and are not given by the theory.

**Notation.** $L_{v,T}(\lambda)=H(T)-P_{v,\lambda}(T)$ the loss; $\Gamma_v(T)=H(T)+\lambda\log F_v(T)-P_{v,\lambda}(T)$ the local gap.

**Known results.** The Schmidt decomposition of a state of two systems is standard, see Nielsen and Chuang (2010).

#### The condition of transfer

**ATG.17.T01 (Theorem, transfer; restates IV.02.T01; formal).** If $O=D\circ E$ and $E\circ\Phi=U\circ E$ on the domain tested, a set of states that $\Phi$ maps into itself, then $O(\Phi^nx)=D(U^nE(x))$ for all $n$. *(Formal: `transfer_iterate`; in Paper IV `readings_agree_of_compatible`, `readings_agree_iterate`.)*

This is the criterion for maps of Paper IV with the encoding as the map. Its converse holds when the readings separate the states of the description into which $E$ maps (IV.02.T08). One encoding has to serve on the whole domain tested; this is the second of the two directions of "Statements, verification and the role of AI", and it is not supplied by the construction of chapter 1, which is made for each tensor separately.

If $E$ is not injective this recovers only the part that is read. Agreement in one test, equivalence on a class of preparations and equivalence after every later operation are of increasing strength (I.01.D05); the last needs the operations to keep what cannot be told apart, which is ATG.12.T01 in state space.

**ATG.17.X01 (Example, one agreement is not a conservation; formal).** For a detector that reads only the total $O(E_1,E_2)=E_1+E_2$, the exchange of the two channels and the identity are two distinct actions whose outcomes agree in this reading: an instance of A0. A detector of $E_1$ alone tells them apart on unequal contents. If the next operation attenuates the first channel only, even the later totals differ. *(Formal: `detector_of_total`.)* A conservation needs a specified evolution and boundary and a proof along the whole trajectory.

#### Three meanings

**ATG.17.D01 (Definition, possible physical interpretations of the mathematical objects).**

<!-- caption: Possible physical interpretations of the mathematical objects -->

| Mathematical object | Possible physical interpretation | What must be checked |
|---|---|---|
| a linear restriction at a site | an operation on a detector or a subsystem | that it can be carried out; selection of outcomes; communication |
| a finite place above $p$ | a sensitivity of the encoded coefficients to divisibility | whether the apparatus fixes a basis, units and a lattice |
| the aggregation $\sum_vn_v$ | a regrouping of the data of one multiplication by multiplicity | the weights are not frequencies in time |
| a geometric dilation $r$ | a proportional change of the separations of detectors | whether the distances of ATG.13.T02 scale together |
| the arithmetic scale $\lambda$ | the weight of the size of coefficients against the placement | a calibration from the experimental control to $\lambda$ |
| the scale coordinate $s$ of the theory | the scale state of a structure | the independence of its response (I.11.T01) |

The two counts of ATG.02.T03 are two readings of one operation; the logarithms at the finite and the infinite places cancel because the multiplication of the lattice and the embedded multiplication are the same map. This zero is an identity of arithmetic. A balance of energy needs in addition a reading of energy with a unit, a convention of sign and observable terms of transfer; the vanishing of the sum fixes neither a vacuum energy nor a direction of flow.

**Shared information, entropy and error.** On the unit equilateral triangle a bit shared at two points has the value one and, shared at all three, $3/2$, in binary logarithms. For $n$ independent bits, each shared at all three points, ATG.15.C02 gives, on ATG.15.K01, a cost of at least $3n/2-o(n)$ in its class of approximation; these values are by hand. A reading as a physical cost needs actual channels charged by length times bits; the value has no conversion to an energy, a time of transit or a number of particles. The entropy of ATG.12.T06 counts arrangements of equal multiplicities, and that of chapter 15 the placements of a main term and two kinds of error; both are defined without a reservoir, a temperature or a direction of time, and the common formula does not turn a cost of labelling into heat.

#### What is a reading of a ray

**ATG.17.T02 (Theorem, the loss is not a reading of a ray, the gap is unchanged by scalars; with the rule of scalars of ATG.14.K03; formal in part).** If $T$ represents a ray, then $T$ and $mT$, for a non-zero integer $m$, represent the same state, and $L_{v,mT}(\lambda)-L_{v,T}(\lambda)=-\lambda\log|m|_v$. The gap satisfies $\Gamma_v(cT)=\Gamma_v(T)$ for every non-zero scalar $c$ of the field. For the local functionals of one number field (OpenAI (2026b), Theorem A.1, cited in ATG.14.K03), $\Gamma_v\ge0$. *(Formal: `loss_of_multiple`, `gap_scalar_invariant`.)*

*Proof.* $P_{v,\lambda}(cT)=P_{v,\lambda}(T)+\lambda\log|c|_v$, $H(cT)=H(T)$ and $F_v(cT)=|c|_vF_v(T)$; the bound is the local inequality $P_{v,\lambda}(T)\le H(T)+\lambda\log F_v(T)$ of that theorem, which it states at every scale; at scale one it is the first part of (A) of chapter 14. ∎

**ATG.17.X02 (Example, the gap depends on the basis; formal).** Let

$$
Q=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix},
$$

a rational orthogonal matrix. The states of $I_2$ and of $5Q$ have the same Schmidt coefficients. The invariant factors of $5Q$ are $1$ and $25$ (the local values are those of ATG.02.T05), and the largest absolute value at five of its entries is one. At unit separation

$$
\Gamma_5(I_2)=0,\qquad\Gamma_5(5Q)=\log\frac{2}{1+5^{-2\lambda}}>0 .
$$

*(Formal: `example_same_schmidt`, that $Q^{\mathsf T}Q=I_2$, so that the two states have the same reduced state; `invariant_factors_two_rows`, `invariant_factors_of_example`, the greatest common divisor of the entries and the invariant factors in every Smith normal form; `gap_from_exponents`, the value of the gap; `gap_example_pos`, the sign; `loss_of_diag_one_two`, the value zero for $I_2$. Program Q02.)* If such changes of basis keep the physical meaning, the gap is not an intrinsic measure of entanglement. If an instrument fixes an integral counting basis by calibration, the gap describes an arithmetic distinction relative to the apparatus. The two readings have different tests.

**ATG.17.X03 (Example, the gap along a sequence of rational rotations that tends to the identity; formal).** For $n=5k+2$, $k\ge1$, let
$$
M_n=\begin{pmatrix}n^2-1&-2n\\2n&n^2-1\end{pmatrix},\qquad Q_n=\frac{M_n}{n^2+1},\qquad Q_n^{\mathsf T}Q_n=I_2 .
$$
The entries of $Q_n-I_2$ are at most $2/n$ in absolute value, so that $Q_n\to I_2$. Five divides $n^2+1$ and does not divide $2n$, and $\det M_n=(n^2+1)^2$: the invariant factors of $M_n$ have the exponents $0$ and $2r_n$ at five, with $r_n=\mathrm{ord}_5(n^2+1)\ge1$. At unit separation, by ATG.17.T02 and ATG.02.T05,
$$
\Gamma_5(Q_n)=\Gamma_5(M_n)=\log\frac{2}{1+5^{-2r_n\lambda}}\ \ge\ \log\frac{2}{1+5^{-2\lambda}}>0=\Gamma_5(I_2).
$$
*(Formal: `rotation_family_identity`, `rotation_family_five`, `rotation_family_five_not`, `rotation_family_near`, `gap_family_lower`, `gap_example_pos`; `rotation_family_exponents`, the determinant and the exponents, for the greatest common divisor of the entries and the quotient of the determinant by it; `invariant_factors_two_rows`, `rotation_family_invariant_factors`, that these are the invariant factors in every Smith normal form; `gap_from_exponents`, the value of the gap; `gap_scalar_invariant`, for $Q_n$ against $M_n$; `loss_of_diag_one_two`, the value zero for $I_2$. Program Q02.)*

The gap at the prime five is therefore not a continuous function of the real amplitudes at the identity: it is a function of the lattice of the coefficients, which the distance of the amplitudes does not determine. If the amplitudes are known only within a tolerance, every neighbourhood of $I_2$ contains representatives whose gap differs from that of $I_2$ by at least the bound above, and an estimate of the gap from such data has an error of at least half that bound at one of them. A record of the integral preparation, or a finite set of admitted representatives, is a further datum, to be specified with the apparatus (ATG.17.D01).

#### The equations of chapter 17, with their domains and conditions

| Relation | Domain |
|---|---|
| $O(\Phi^nx)=D(U^nE(x))$ | the tested domain, with $O=DE$, $E\Phi=UE$ |
| $\Gamma_v(cT)=\Gamma_v(T)$ | non-zero scalars of the field |

#### Conditions and open points of chapter 17

**Conditional results.** The bound $\Gamma_v\ge0$ is the first part of (A), cited.

**Representability alone.** An encoding that satisfies the two conditions of ATG.17.T01 represents the readings and operations tested. Nothing follows for readings that it does not decode.

**Missing steps.** No encoding of a physical system is constructed in this paper; the model of chapter 3 specifies its encodings one by one.


## Appendix B: what is established, what is conditional and what is open

This appendix records, for the whole paper, what has been established, on what each result rests, and what is not shown.

### What has been established

**A realization.** The first principle of Abstract Physics, on sequences with the shift and a left multiplication, fixes a sequence whose first term is one as the powers of one element, and the second principle holds on it as the two-step relation (ATG.01.T02). Under independent composition the terms are the tensor powers of one tensor, regrouped by site (ATG.01.T04).

**Exact criteria proved here.** An invariant mean exists exactly when no element of the linear span of the differences is bounded below by a positive number (ATG.11.T02). An additive monotone scale of an evaluation is a multiple of the logarithm, block sums aggregate by the soft maximum, and a weak control of the cost of grouping forces that law (ATG.12.T03 to ATG.12.T06). Distances are planar exactly when one array is positive semidefinite of rank at most two (ATG.13.T02). The losses of a scalar at the primes add to the scale times its logarithm, and this fixes the coefficients; finitely many coefficients satisfy the finiteness condition of C3 exactly when they are integral (ATG.02.T01, ATG.02.T02). Integer matrices satisfy the comparison directly (ATG.02.T05). Given targets are met by common probability laws exactly when one inequality holds on all mixed products (ATG.14.T02; the argument of sufficiency is that of the cited work, stated here as an equivalence with a formal core).

**What is cited.** The existence of spectral functionals on the plane, the two-error inequality, the obstruction to a simultaneous lowering of the cost, the additive local functionals, the contribution of shared bits and the simultaneous adelic comparison are theorems of the three cited works (ATG.13.K01, ATG.15.K01, ATG.14.K01, ATG.14.K02, ATG.14.K03).

**What is conditional.** On these, the realization satisfies the planar lower bound per copy and the arithmetic bound per copy (ATG.16.C01); the loss of a fixed tensor that repeats under a dilation is constant (ATG.03.C02, from ATG.03.T09). The statements on stores of energy, on mass and energy, on entropy and on the two-channel model hold in the models and under the calibrations they name (ATG.03.C01, ATG.03.C04, ATG.03.C05, ATG.03.C06, ATG.03.C07).

**What carries the argument.** Independent repetition turns a restriction on one copy into an asymptotic cost, and feasibility on all mixed products is the feasibility of all the targets under common laws; averaging over a symmetry of directions does not in general keep products (ATG.12.T06, ATG.14.T02, ATG.11.T04; chapter 16).

**Cycles.** A return has several levels, each with its own test (ATG.03.T01, ATG.03.P01). A system can have constant total energy, a periodic local energy, a shorter period of its local entropy and no period of a loss that is not constant along an increasing scale; these four facts are compatible (ATG.03.C06, ATG.03.C02). A reading that returns while another has increased shows that the state has not returned (ATG.03.T10); the level curve is homeomorphic to a circle while its image under the two distance readings is an interval (ATG.03.T11); and the gap at a prime is not determined by the distance of real amplitudes (ATG.17.X03). If repeated cycles have integral records and the equivalence named, an unobserved part must take up every loss that the records do not balance, so that, when each cycle leaves a fixed loss that is not zero, a bounded hidden part bounds the number of cycles (ATG.03.C08).

**Electromagnetism and charge.** The source-free field, where its rate is not zero, is a rotation, and this follows from named conditions, the transversality of the two fields among them and the curl not (ATG.04.C01). What a loop keeps is one angle; its readings as an interference and as a shift of levels return with every whole turn, and its reading as a stored angular momentum keeps the whole turns (ATG.04.C04). The equations with sources follow when the work of the sources is given and the two divergence relations hold at one time (ATG.04.C09). Charges connected by comparisons have a common unit exactly when their denominators are bounded, which is no condition for finitely many kinds (ATG.04.C08). If the phase of all matter returns together, charges are integer multiples of one unit, and the integers are the labels (ATG.04.C05); the labels $1$ and $-1$ are the two without loss at any prime (ATG.04.T04), several kinds of matter distinguish all phases exactly when at every prime one of the labels different from zero has no loss (ATG.04.T05), and a flux period reads the sum of the losses (ATG.04.C06).

**Superconductivity.** One integer, the common label, decides which phases leave a coherent state unchanged and, under the conditions on the loop, restricts the enclosed flux to the multiples of one period (ATG.05.T01, ATG.05.C02), and, for states with the property S2, the coherent labels are all its multiples (ATG.05.T05). For electrons, under S2 and X, it is even (ATG.05.C01). Where coherence is only lost no loss decreases, so that a change from the label four to the label six is not such a loss (ATG.05.T02, ATG.05.X01). A relation between transition temperature, stiffness and flux period of a film does not contain the label and can be tested (ATG.05.C03). Every line seen in a junction has an index divisible by the common label, so that it divides the greatest common divisor of the indices seen; for electrons this fixes it when the divisor is two (ATG.05.C05).

**Formation and temperature.** The stiffness is bounded by the density of the carriers over their inertia, for any interaction that does not contain the field (ATG.06.T01); so for a layer of carriers with a fixed inertia and the label $g$ formed from its correlations, under the premises of ATG.06.C01, $k_BT_c\le E_F/2g^2$, and tight composites become coherent at a temperature that falls as $g^{-(1+2/d)}$ (ATG.06.C02). In the collective model order forms exactly when attraction times response exceeds one (ATG.06.T02). In a lattice model with binding and motion the temperature has an upper bound that falls to zero at strong attraction (ATG.06.C04). For the label two there are two grounds: exchange excludes odd labels (ATG.05.C01), and where carriers are bound at one place with one orbital state there is room for two (ATG.06.T03).

**Turns, labels and the scale.** For several commuting turns the integer of a system becomes a lattice of labels; it fixes the turns that leave a body unchanged (ATG.07.T02), and for a part with two labels that are not both zero these are as many closed curves as their greatest common divisor (ATG.07.T01). Under one premise on the scale the model of Paper I has three commuting motions, two of which contain the scale; they are turns on the quadric of which the model is a part (ATG.07.C01).

**Light.** One pair of the electromagnetic equations is an identity of integers on the network $\mathbb Z^d$ of any number of directions, and the other states what a source is (ATG.08.T01). Under the premise PL a body of free light is a sum of parts with three integer labels; the least label of the turn that joins time and scale is two, and all labels that are possible generate together a lattice of index two (ATG.08.C01, ATG.08.T02). For a body of one sense with one triple of labels the ratios of the conserved readings are ratios of labels (ATG.08.C02), and the linked fields known from the literature are the bodies whose labels add in the extreme way (ATG.08.C03). Of three parts of the field two advance in the places alone; if the scale takes part in the law, the third advances as well (ATG.08.C04).

**Charge and conversion.** A sum over blocks of the squares of the enclosed integer charges is an energy that is not negative, and the energy of a network with integer weights is rational (ATG.09.T01); with balls of all radii and a stated weight, which is not derived, the term of two unit charges is the inverse distance (ATG.09.C02). The sign of the interaction follows from the premise that a charge is the boundary of an order (ATG.09.C01). Two thirds and minus one third are the readings of one unit on three steps against its mean, and they are readings at short distance (ATG.09.T03, ATG.09.C03). From light alone the net number of constituents with charges in thirds is divisible by three, and by six if no other parts of the odd kind arise (ATG.09.C04). The weight of the balls and the law of distance determine one another, and the inverse distance is the law for which the term of two charges takes the inverse factor of a change of size (ATG.09.T04). Under a stated premise on the motion, in the limit of small density, the common order of carriers on two sublattices grows from zero, and on three it sets in suddenly, by a comparison of all states of one carrier; for a complex order with the turn label one a term of the third degree is possible only for a turn of the order three, and in the energy considered such a term with a coefficient that is not zero makes the onset sudden (ATG.09.C06).

**Light in materials.** A material keeps of a label of light its class modulo the lattice of the material (ATG.10.T01), which gives necessary conditions for conversions: the rules of the crystal orders, the criterion for a mean field from a pump with a common label (ATG.10.C01), and the order of a pattern with a defect of a stated profile (ATG.10.T03). For the steps of the scale with $b^2=tb+1$ the equation of the step is a conversion whose mismatch, for each odd term of the advance, is the constant of the term times an integer times a power of the step (ATG.10.C02); in the orders treated the structural strength of the matched conversion is read at the conjugates of the label (ATG.10.C03, ATG.10.C04) or at the primes of the order (ATG.10.C05, ATG.10.C06). The statements are on labels and structural amplitudes; yields are not derived.

**The scale in chapters 7 to 10.** Four premises on the scale are used, each introduced in its own chapter, and they are not the same.

<!-- caption: The premises on the scale in chapters 7 to 10 -->

| Premise | Chapter | What the scale is there | Results that use it, with the other premises of their statements |
|---|---|---|---|
| SC | 7 | a coordinate with which time and place change by one factor | three commuting turns, two of which contain the scale (ATG.07.C01) |
| PS | 8 | a further direction of the law of light, along which the places do not change | the third part of light advances (ATG.08.C04) |
| CO, CS | 9 | a closed direction of finitely many steps, or of a length, at every place | the sign and the reach of the interaction (ATG.09.C01), the law of two carriers at the same scale (ATG.09.C02), and that the shares of a unit are readings at short distance (ATG.09.C03) |
| MS | 10 | the step under which the labels of an order of converting places are carried onto themselves or into a part of themselves; the scale coordinate is not closed by it | cascades of conversions and their strengths (ATG.10.C02, ATG.10.C03) |

The radius of a block and the open scale of SC take the same factor under a change of size; the open scale of SC, in which time and place take a factor, does not give by a quotient the closed direction at a fixed time and place of CO (ATG.09.T04, remark). PS and CO are joined by one relation that can fail (the remark after ATG.09.C03). Where the step of MS carries the labels of the order onto themselves, the lattice of the labels is a reading that repeats across scales, the second of the four phenomena of Appendix A.3 (Scale); the strengths are not claimed to repeat.

### What is not shown

- That the two principles force tensors, a plane, a number field or the comparison theorems. They do not (ATG.01.X01, ATG.11.T04, ATG.13.X01, ATG.02.X01, ATG.02.X02).
- That two extreme labels determine one continuous geometry. The combinations admitted, the subdivision of the edges and the completion determine the circle of ATG.03.X01.
- The cited theorems. Their proofs are those of the sources; this paper does not verify them, and Appendix C restates their route only as a guide. The repository of the sources has a formal library; its scope notes say that the verified statements do not cover the general tensor bounds, the adelic comparison, or the main result of the third work, which are the results cited here.
- A unique or weakest system of conditions for the results of chapters 14 and 15.
- That every physical system has a compatible arithmetic encoding; an encoding of any particular physical system as a placed tensor; and any law of cycles. A physical prediction needs a mechanism of change and readings that can tell that mechanism from others.
- The response of a material to light, the yield of a conversion and the growth of the converted light along a cascade; that any natural material has a step of the scale. The statements of chapter 10 concern labels and structural amplitudes.
- A test by observation of the general tensor statements. The flux period of a superconducting ring is a reading of the loss of an integer under premise Z; it does not test the comparison for tensors.
- Why all kinds of matter are connected by comparisons, the size of the unit of charge, and why the proton has the label $1$.
- The interaction and the levels of any given material, and so the value of its transition temperature; the mechanism in the materials with high transition temperature.
- That the scale takes part in the law of light, or that the constituents of the hadrons are units on three steps of the scale: both are hypotheses of chapters 8 and 9. That the labels of an order of converting places are carried into themselves by a step of the scale: this is the premise MS of chapter 10, and no closed scale coordinate follows from it. Why the weight of the blocks should be the one that gives the inverse distance. The limit of many carriers in motion that premise MV of chapter 9 assumes.

### Open questions

- A reason for the premises on the scale of chapters 7 to 10 and for their relation beyond what the table of the premises on the scale states: in particular for the inverse factor of the term of two charges under a change of size (ATG.09.T04), and whether an order whose labels are carried into themselves by a step (chapter 10) can be related to the closed scale direction of chapter 9.
- Whether a material, natural or made, has a step of the scale for which a cascade of conversions is matched at every step (ATG.10.C02), and whether the relation of four readings of ATG.10.C06 holds in it.
- A statement of the bounds of chapter 6 in which the temperature of thermodynamics does not enter.
- Whether a body of light with a part of label zero exists, and above which rate.
- Whether premises N, W, HC and X follow from the two principles with a condition on matter.
- Whether period, frequency and stiffness of one film with a flux period of $h/4e$ give one common label.
- Which systems of the theory satisfy C1 with a reading compatible with local maps and block sums, beyond the free construction.
- Whether a condition weaker than finite generation of the additive group admits a local and global comparison of another kind.
- Whether the scale state of the theory and the arithmetic scale can be calibrated to one another in a model with dynamics.
- Whether the readings of orientation, internal phase, exchange of energy and response to scale of a family of systems come from one action; ATG.03.C07 gives a relation that a channel withheld from calibration can test.


## Appendix C: the proofs of the cited theorems, restated

This appendix restates, largely in the notation of this paper (powers are written without the tensor sign, and symbols not defined here are those of the sources), how the cited works prove the three results on which chapters 14 and 15 rest: the height estimate (ATG.14.K01), the passage to all algebraic numbers and all scales (ATG.14.K03), and the inequality (D) (ATG.15.K01). It is a guide to the mechanisms. Nothing in it is a result of this paper, nothing in it is verified here, and no statement of the paper depends on it: the statements depend on the cited theorems themselves. The sources are the authority for every step.

### C.1 The height estimate (H)

The source is OpenAI (2026b), Sections A3 to A6. Suppose that the decompositions forbidden by (H) exist for arbitrarily large $m$.

**Step 1: the error is made small at all places together.** A bound on the displacement of points allows the positions to be approximated by rational ones at a cost of $m$ times an arbitrarily small constant; a positive gap is kept, and the points are dilated to integral ones. With
$$
2\eta=-\frac{\sum_\Sigma n_va_v}{\sum_\Sigma n_v}>0
$$
the vector $(-m(a_v+2\eta))_v$ has weighted sum zero. The theorem of the units for the $\Sigma$-units gives one unit $u$ whose logarithmic sizes approximate this vector up to a bounded error. The full rank needed here is more than the product formula: the units of Dirichlet span the lattice of the infinite places, and the finiteness of the class group makes a power of each chosen prime ideal principal, which gives the finite directions. All decompositions are multiplied by $u$; geometric values and integrality outside $\Sigma$ are kept. Writing $T_*$ for the scaled left side,
$$
\log F_v(E_v)\le-\eta m,\qquad\log F_v(Z_v)\le Cm,
$$
$$
H(E_v)\le H(T_*)+W(S)\log2,\qquad H(Z_v)\le H(T_*)-m\delta .
$$
For a rational $0<\gamma<\eta/(2(C+\eta))$, in products of the decompositions the terms with a fraction of factors $Z$ at most $\gamma$ have a mean logarithmic norm at most $-\eta m/2$, and those with a fraction at least $\gamma$ have a mean geometric cost at most $H(T_*)+W(S)\log2-\gamma m\delta$.

**Step 2: the two savings are separated.** A blocked comparison $X\preceq Y$ (Definition A.2) asks that, for every integral accuracy, every rate and every bounded partition of seeds, $X^n$ be approximated for large $n$ by few integral block restrictions of $Y^n$, up to errors that are divisible by a high power of two and small at every infinite place. The chosen modular spectral functional is monotone for this order. About $J^2$ copies of $T_*$, scaled by $1/J$, are placed in a unit square, with shared labels along the two directions that fix the positions; here the planar spectrum enters. Lemmas A.7, A.8 and Corollary A.9 give boundary tensors $C_*$, $D_*$, $Y_*$ and an integer $m_0$, independent of $J$, with
$$
H(Y_*)<H(D_*),\qquad D_*^J\preceq R_J=G_J^{m_0}C_*^J,\qquad R_J^n=\mathcal F_v+\mathcal C_v,\quad F_v(\mathcal F_v)\le e^{-10J^2n}.
$$
The terms of low fraction form $\mathcal F_v$. After the hidden positions are contracted, the blocks of the terms of high fraction admit a simulation from $Y_*^{Jn}$ at an arbitrarily small positive rate. The exponents of the error of low fraction grow with the area, while the accuracy needed on the boundary grows with the length.

**Step 3: the local simulations are joined into one global test.** Maps at an infinite place can enlarge $\mathcal F_v$, so it cannot simply be discarded. In a finite extension one lift of each infinite place approximates the original maps; at the other lifts a centred random rounding in an integral basis controls the squared norms. The order of the choices is: the block maps and a fraction of error, then an exponent of approximation, then the degree of the extension, then the length of the chunks. A union bound gives one lift for all places. The trace of the lifted output to the field, $U$, satisfies $U=V_v+O_v(e^{-10J^2n})$ at the chosen finite places and $U=P+A_v+O_v(2^{-hn})$ at the infinite ones, with $V_v$ and $A_v$ simulated from the high fraction. The Chinese remainder theorem approximates all finite coefficients of the $V_v$ by one $V$, keeping integrality elsewhere; a simultaneous rounding treats the infinite places. The rule of batching then gives $D_*\preceq Y_*$, against $H(Y_*)<H(D_*)$.

*What this uses.* The square, the comparison of blocks and the estimates of lifting are technical results of the source. The two principles and the product formula supply none of them.

### C.2 From one number field to all algebraic numbers and all scales

The source is OpenAI (2026b), Sections A7 to A9, together with the proof of Theorem 1.3 of OpenAI (2026c).

**Additive evaluations (Lemma A.10).** The multiplicities of mixed products are taken as variables. Homogeneity on powers allows rational multiplicities; subadditivity on products gives convexity; the extraction of a non-zero coordinate $a$ gives $\log|a|_v\le p(x+[A])-p(x)\le p_v(A)$, a Lipschitz bound in finite dimension. At interior points of differentiability the substitution of products gives the additivity of the coordinates of the gradient, and the grouping of $(A+B)^n$ by binomial counts gives the bound of an ordinary sum for them. Compactness serves all finitely many requirements.

**Shared bits (Lemma A.11).** $M$ copies are arranged in a large box with local checks of parity. A formula for the rank of cuts in a direction keeps the geometric value $MH(T)$. Integral checks do not raise the cost at the finite places. At infinity random signs remove the cross terms and random flips of a bit halve the expected squared norm at each interior check; there are $o(M)$ checks on the boundary. Markov's inequality and a union bound over the subexponentially many terms of the short decompositions give a saving of the logarithmic norm of at least $k\log2/2-o(1)$ per copy.

**All algebraic numbers (the proof of Theorem 1.3).** The algebraic numbers are exhausted by an increasing sequence of totally imaginary fields. At each level the values of a functional lie in compact intervals and the conditions are closed, so the space of admissible data is compact and, by countably many evaluations at rational placements, metrizable. (1) The geometric functionals are restricted to each level and a diagonal subsequence is taken. (2) At each prime the law of the pair of a place and a functional is put on the first coordinates, and a diagonal subsequence is taken over the primes. (3) The compatibility of two levels holds eventually with probability one and is closed, so the support of the limit consists of coherent families; the tower formula for local degrees keeps the weights. (4) For each integral tensor and each $\varepsilon>0$ the late laws are concentrated on the closed set $P(T)\le H(T)+\varepsilon$, hence so is the limit; this is done on one support for all tensors. (5) The inequality passes to the limit for finite sets of primes by bounded continuous evaluations, and then to all primes because the losses are non-negative.

**Every scale.** With one law per prime, $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ keeps products and integral restrictions, and block sums by ATG.14.T03; the result at scale one for the rescaled positions, multiplied by $\lambda$, is the result at scale $\lambda$, by the homogeneity of degree one of $H$.

### C.3 The inequality (D)

The source is OpenAI (2026a), Sections 7 and 8. Write $w_*$ for the value of $Y$ enlarged by the probes of the next paragraph, and $d=\mathcal P(Y)-\mathcal P(Z)$. If $Z=0$, every non-zero entry of $Y$ differs from $G$ by at least one, against $\alpha<1$; the case $d\le0$ is immediate. Suppose (D) fails strictly; by ATG.15.T01 it fails by a margin $\eta>0$ for all fractions $p_L\le\ell$, $p_G\le u$ with $\ell>\alpha$, $u>\beta$ close.

**Probes.** Lemma 8.2 adjoins common probe wires $P$ for $Z$, $L$, $G$ and probes $P_0$ for the binary selector, such that at every non-expanding image the values are within $\delta$ of the bounds. The probes are added to both sides and cancel in the end.

**The box.** With a formal lattice on the positions, one tile is put at each centre of a box of side $R$, with ports at the neighbouring centres divided by $R$; for every shared label the symbols at its ports are required to add to zero modulo the size of its alphabet, and missing ports become external legs. This is repeated $t=R^3$ times. For a direction that separates the points of each label, a sweep in decreasing projection shows that the other inputs determine the port of largest projection: the ideal boundary has entries $0,\pm1$ and its support projects bijectively onto the incoming words. The count of the projections gives the flux $Nw_*$ with $N=tR^{r-1}$, and Lemma 7.1 forces every uniform spectral upper bound of an approximation of the boundary, within the errors allowed, to be at least the flux minus $o(N)$.

**The two errors.** With $\epsilon=\|L\|_F/\|Y\|_F$, expand $Y=(Y-L)+L$. Independent signed permutations make the expected Gram matrix of the input a multiple of the identity at each step, and the part with more than $\ell n$ occurrences of $L$ is bounded by $2^{A/2}[(1+3\epsilon)2^{-\ell}]^n$ with $A=O(N)$ input bits: this is the origin of $\alpha$. Then expand $Y-L=Z+G$: terms with more than $un$ copies of $G$ have a binary valuation at least $n(uq-(1-u)b)>0$: this is the origin of $\beta$.

**The count.** The $t$ copies at each centre are grouped by the three counts; a multinomial coefficient is at most $2^{th_2(p)}$. The cost per tile of a pattern of counts is at most $w_*-p_Zd+p_LK_L+p_GK_G+\Delta(S)h_2(p)+3\delta\le w_*-3\eta/4$. Moving the external legs to a fixed mesh and transmitting the pattern along a spanning tree cost $o(N)$ and $\eta N/4$ at most. The upper bound then falls short of the flux by at least $\eta N/4-o(N)$, against Lemma 7.1.


## Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I. The proof assistant is Lean 4, see de Moura and Ullrich (2021), with the library Mathlib of The mathlib Community (2020).

### L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 79 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 55 |
| L0 | not formalized | 0 |
| NA | outside formal proof: definitions, cited results, tables | 20 |

Of 154 statements, six restate a statement of Paper I and one a statement of Paper IV. Every statement with something to prove has a formal part. An entry is marked L3 only when the declarations it cites, with the definitions they use, state the claim with its hypotheses.

**Cited theorems are hypotheses, not axioms.** The seven statements of class K are not formal here. Where a theorem of this paper rests on one of them, the formal statement has the property used as a hypothesis: `finite_loss_bound` assumes the two parts of the comparison; `common_laws_iff` assumes compact convex sets of vectors of expected values; `two_error_from_D` assumes the inequality (D) and the two bounds of the correction terms; `scale_period_constant` assumes monotonicity and the period, `scale_period_zero` also the bound of the loss; `asymptotic_lower_bound` assumes the estimate for every power. No declaration of this paper states a cited theorem as proved.

### L.2 Principal formal statements

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| ATG.01.T02 | the first principle on sequences fixes the powers | `shift_ne_leftMul`, `powers_of_agreement`, `agreement_iff_powers`, `two_step`, `two_step_even_odd` | any monoid; the two actions differ in a monoid with zero and $1\ne0$ |
| ATG.01.T04 | the power in regrouped indices; restriction commutes with repetition | `regroup_power`, `restrict_power` | coefficients on finite index sets, any commutative semiring |
| ATG.11.T02 | the criterion for an invariant mean | `invariant_mean_exists`, `invariant_mean_excludes` | bounded real functions on any non-empty set, written as bounded continuous functions for the discrete topology; any family of self-maps |
| ATG.12.T03 | the logarithmic law | `additive_monotone_linear`, `log_law` | real functions; monotone, no continuity assumed |
| ATG.12.T04 | the soft maximum | `soft_ge_max`, `soft_le_max_add`, `soft_scale`, `soft_variational`, `soft_variational_eq` | finitely many real terms, positive width |
| ATG.12.T05 | the value of shared labels | `nat_log_law`, `sharedLabel_product`, `sharedLabel_projection` | functions on the positive integers; the coefficients of shared labels on at least one site |
| ATG.13.T02 | distances and inner products; the criterion for the plane | `gram_of_points`, `distances_of_gram`, `planar_realization_iff` | any real inner product space; for the last, any finite number of sites in the plane |
| ATG.02.T01 | the balance of scalars | `scalar_balance`, `scalar_characterization` | positive integers |
| ATG.02.T02 | the finiteness test | `finitely_generated_iff_integral` | commutative rings, finitely many elements |
| ATG.02.T05 | integer matrices | `local_loss_bound`, `matrix_comparison_diagonal` | positive invariant factors; a finite set of primes that contains their prime factors |
| ATG.14.T02 | the criterion for common laws, for vectors of expected values | `common_laws_iff`, `common_point_of_support` | finitely many places; compact convex sets of finite dimension; real non-negative directions |
| ATG.14.C02 | the bound of the finite losses | `finite_loss_bound`, `finite_loss_bound_all_places` | finitely many places with non-negative weights; for the second, any family of finite places with a convergent sum |
| ATG.15.C01, ATG.15.C02 | the two-error estimate and its limit | `two_error_from_D`, `entropy_le_log_card`, `asymptotic_lower_bound` | real numbers and sequences |
| ATG.03.T02 | no cycle under strict increase | `monotone_cycle_constant`, `no_cycle_of_strict_increase` | any self-map of any set |
| ATG.03.T03 | the root of the level function | `level_root_existsUnique` | every distance $D>0$ and every $v$ between $-D$ and $D$; among $u\ge D$ |
| ATG.03.T07 | stationary current; area of a loop; common periods; near returns | `ring_stationary`, `ring_current`, `hysteresis_area`, `common_period_iff_rational`, `near_returns` | real parameters |
| ATG.03.T09 | a monotone function with a multiplicative period | `scale_period_constant`, `scale_period_zero` | real functions of the positive scale |
| ATG.03.C05 | the production of entropy and the Gibbs weights | `zero_production_iff_gibbs`, `production_is_entropy_rate_minus_heat` | finitely many levels, positive rates and weights |
| ATG.03.C06 | the three least periods of the model | `occupation_least_period`, `entropy_least_period`, `vector_least_period` | every shorter positive shift fails |
| ATG.04.C01 | from turning and reflection to the source-free equations | `source_free_from_rotation` | complex matrices at one pair of opposite wave vectors; one turning with sine not zero |
| ATG.04.T02 | open chains and loops | `open_chain_equivalent`, `loop_equivalent_iff` | real couplings, any number of links |
| ATG.04.C05, ATG.04.T04 | the unit of charge; the two labels | `full_turn_iff_integer_label`, `label_no_loss_iff`, `label_faithful_iff`, `phases_acting_trivially_int` | real charges, unit not zero; all non-zero integers |
| ATG.04.T05 | several kinds of matter | `jointly_faithful_iff` | any finite family of integers |
| ATG.03.C08 | the hidden part of a cycle | `separate_scales`, `hidden_part_bound` | finite sets of primes; the properties of the losses as hypotheses |
| ATG.04.C08 | a unit of charge from comparisons | `charge_rational_along_chain`, `unit_iff_bounded_denominators`, `largest_unit`, `unit_of_finite_network` | chains of any length; any set of rational ratios; finitely many kinds |
| ATG.04.C09 | the sources from the work | `drives_from_work`, `residual_rate_zero` | any real inner product space |
| ATG.04.C06 | the flux period and the losses | `flux_period_loss` | the relation between the periods and the losses; the periods themselves by hand |
| ATG.04.T06 | returns of several cycles | `return_multiplicity_dvd`, `returns_at_once_iff`, `denominator_of_form_dvd` | integer matrices of any finite size |
| ATG.05.T01 | the common label | `state_unchanged_iff`, `state_unchanged_iff_common_label`, `residual_phases_common_label` | finite sums of quantities with a label and their limits, a continuous linear functional and continuous turnings; any set of labels |
| ATG.05.T05 | the coherent labels are all multiples | `coherent_labels_multiples_of_common`, `coherent_in_first_iff_dvd`, `labels_of_both` | a complete normed algebra over the complex numbers with an adjoint, and turnings that respect products and adjoints, keep the norm and depend continuously on the phase; S2 as a hypothesis |
| ATG.05.C01 | no odd label is coherent | `no_odd_label_coherent`, `exchange_odd_not_coherent`, `loss_at_two` | a complete normed algebra over the complex numbers with turnings as for ATG.05.T05; S2 and X as hypotheses on the copies at places that recede |
| ATG.05.T02, ATG.05.T03 | the order of the states; the number of stages | `losses_grow`, `number_of_stages` | any sets of labels; common labels not zero |
| ATG.05.C05 | the lines of a junction | `line_divisible`, `lines_divisible_gcd`, `certified_label` | any function on the circle with a non-zero coefficient at the index |
| ATG.05.C03 | the relation for films | `film_relation`, `vortex_energy_entropy`, `film_relation_log_form` | the algebra; the energy of a vortex as an integral over the radius |
| ATG.06.T01 | the bound of the stiffness | `stiffness_bound` | any set of states with an energy, an entropy and a least free energy |
| ATG.06.T02 | the condition for formation | `formation_iff`, `temperature_unique`, `temperature_bound` | any finite set of levels with weights that are not negative |
| ATG.06.T04, ATG.06.C04 | binding hinders motion | `motion_bound`, `strong_attraction_bound` | real numbers that satisfy the two inequalities; every positive temperature |
| ATG.06.T03 | full places | `binding`, `full_place_lowest`, `full_place_attained`, `single_carriers_lowest` | any finite set of places and any capacity |
| ATG.07.T02 | the lattice of a body | `unchanged_iff_lattice`, `up_to_phase_iff`, `body_unchanged_iff_lattice`, `body_unchanged_iff_lattice_hasSum` | any finite number of turns and any set of labels; a body of finitely many parts, or a convergent sum of parts where the turns keep an inner product |
| ATG.07.T04 | the orders of the changes of two cycles | `orders_are_least`, `finite_order_orders` | integer matrices of size two; determinant one for the second |
| ATG.07.C01 | the turns of the scale model | `H_motion`, `K_motion`, `quadric`, `H_turns`, `K_turns` | every point with $z\ne0$ and every displacement |
| ATG.08.T01 | the boundary of a boundary | `boundary_of_boundary`, `source_kept` | any number of directions; integers, and real numbers for the source |
| ATG.08.C01, ATG.08.T02 | the labels of light | `triples_iff`, `lattice_index_two`, `occurring_triples_index_two` | all integers |
| ATG.09.C01 | labels of the same sign repel | `links_matrix_positive`, `equal_labels_repel`, `closed_links_kernel_constant`, `closed_scale_constant_mode` | any finite set of points; a scale direction of finitely many steps, or of a length |
| ATG.09.T01 | blocks and networks | `equal_cost_opposite_gain`, `prime_of_den`, `order_of_group` | any finite family of blocks; any integer matrix with a determinant other than zero |
| ATG.09.T03 | a unit against its mean | `unit_reading`, `readings_whole_iff` | any number of steps |
| ATG.09.C04 | the conversion of light | `conversion_of_light_counts`, `net_number_six`, `net_number_six_with_units` | any numbers of parts of the three kinds; all integers |
| ATG.09.T04 | the weight of the balls | `weight_of_inverse_distance`, `covariant_weight`, `weight_positive`, `double_cover` | every positive radius and every decay that is not negative |
| ATG.09.C06 | the thresholds of carriers in motion | `square_threshold`, `triangle_threshold`, `triangle_at_threshold`, `triangle_excess_nonneg`, `large_pair` | the two reduced functions and the real inequalities of the comparison of all states at the thresholds, every positive size of the element of the motion |
| ATG.10.T01 | conversions and the quotient | `allowed_iff_quotient`, `prime_by_prime` | any group of labels and any subgroup |
| ATG.10.T02 | the rules of the crystal orders | `two_coordinates`, `rule_six`, `crystal_orders_units` | all integers; the orders below forty |
| ATG.10.T04 | combined operations | `screw_lattice`, `rotoreflection_odd`, `bicircular_in_material` | all integers |
| ATG.10.T05 | the multiple of a body | `differences_of_multiple`, `composite_differences_example`, `harmonic_map_bijective_iff` | any set of integer labels; any order |
| ATG.10.C01 | a mean field from a pump with a common label | `mean_field_iff`, `outputs_of_pump` | all integers; any two lattices |
| ATG.10.C02 | the mismatch of a cascade | `odd_power_mismatch`, `mismatch_is_label_every_step`, `closed_labels_rank` | every step with $b^2=tb+1$, $t$ an integer, every odd power, every integer $n$ |
| ATG.10.C05 | the order of a prime | `amplitude_odd`, `amplitude_even` | every real $x>1$ in the place of the prime |
| ATG.10.T09 | light and two charged orders | `neutral_labels` | all integers |

The table names the principal declarations; the lemmas named in each statement are in the map of formal statements.

### L.3 Theorem map

The table of statements and the map of formal statements are in the Supplemental Material.

### L.4 Assumptions and trust

No axiom is added; the only axioms that occur are the three of Lean's standard library with Mathlib (`propext`, `Classical.choice`, `Quot.sound`); the sources contain no `sorry`. This is tested for every cited declaration by `checks/check_lean_axioms.py`. The product formula of a number field (`number_field_product_formula`) is the theorem of Mathlib under another name.

### L.5 Reproduction

Lean `leanprover/lean4:v4.37.0-rc1` with Mathlib `v4.37.0-rc1`; `lake build` in the folder `lean/`, with the network unavailable, on the pinned packages. The declarations new in this paper are in the library `ArithmeticTensor` (47 modules), with instances in `ArithmeticTensorTest`; those of the restated statements are in `AbstractPhysics` and `PhaseOne`.

### L.6 Results and limits

- **Not formal (L0):** none.
- **The largest gaps of the statements marked L2:** the grouping by types (ATG.12.T06, Appendix M.1); the formula of the mean width for a convex polygon (ATG.13.T01); the passage from laws to vectors of expected values and from integer multiplicities to real directions (ATG.14.T02); the short decompositions (ATG.14.T01, Appendix M.2); the reduction to the Smith normal form and Hadamard's inequality (ATG.02.T05); the continuity of the root of the level function (ATG.03.T03); the passage from the wave vectors to the fields in space (ATG.04.C01); the passage to the closed space and the decomposition of the vector fields (ATG.08.C01); the response of one mode in space (ATG.09.C01, ATG.09.C02); the common volume of two balls and the recovery of the law from the weight (ATG.09.T04); the reduction to states with one spinor on each sublattice, the identities of the spins, the bound on the motion, the states for which the sum of squares vanishes and the reduction of the case of one large pair (ATG.09.C06); the means over the classes and the product over the primes (ATG.10.C05); the passage from finite sets of places to all places (ATG.14.C01).
- **Not attempted:** a formal statement of any theorem of the cited works.


## Appendix M: mathematics

This appendix gives the steps by hand that the chapters refer to, and the numbers of the paper with the way each is recomputed.

### M.1 The grouping by types (ATG.12.T06)

Let $T=\bigoplus_{i=1}^mT_i$ with all $T_i\ne0$. The power $T^{\otimes n}$ is the block sum, over the words $i_1\dots i_n$, of the products $T_{i_1}\otimes\dots\otimes T_{i_n}$. Two words with the same numbers $\nu_i$ of occurrences differ by a permutation of the copies; since every block carries its label at every site, the permutation is a local relabelling at each site, under which $P$ is unchanged. The words of the type $\nu$ therefore form $n!/\prod_i\nu_i!$ blocks that are each equivalent to $\bigotimes_iT_i^{\otimes\nu_i}$ and are labelled by a common index, that is, the product $B_\nu=D_S(n!/\prod_i\nu_i!)\otimes\bigotimes_iT_i^{\otimes\nu_i}$.

*Lower bound.* The projection onto the blocks of one type does not increase $P$: $P(B_\nu)\le nP(T)$.

*Upper bound.* The block sum over the types is, after padding by zeros, an ordinary sum of at most $(n+1)^m$ terms, so it costs at most $C\,m\log(n+1)=o(n)$ more than its largest term.

*The value of a type.* By additivity and ATG.12.T05, $P(B_\nu)=w\log\frac{n!}{\prod_i\nu_i!}+\sum_i\nu_iP(T_i)$. For $t_i=\nu_i/n$,
$$
\Big|\frac1n\log\frac{n!}{\prod_i\nu_i!}-h(t)\Big|\le\frac{m\log(n+1)}n ,
$$
because $\frac{1}{(n+1)^m}e^{nh(t)}\le\frac{n!}{\prod_i\nu_i!}\le e^{nh(t)}$: the upper bound is the multinomial theorem applied to $1=(\sum_it_i)^n$, and the lower bound holds because the type $\nu$ is a most probable type among the at most $(n+1)^m$ types under the law $t$. The frequencies $\nu/n$ are dense in the simplex and $t\mapsto\sum_it_iP(T_i)+w\,h(t)$ is continuous, so dividing by $n$ and letting $n$ grow gives the maximum over the simplex, which is $\mathrm{soft}_w(P(T_i))$ by ATG.12.T04 (3). For $w=0$ the maximum is the largest term.

### M.2 The envelope (ATG.14.T01)

*Subadditivity.* If $T=\sum_iU_i$ and $T'=\sum_jU'_j$, then $T\otimes T'=\sum_{i,j}U_i\otimes U'_j$ with $c_v(U_i\otimes U'_j)=c_v(U_i)+c_v(U'_j)$, since $H$ adds and $F_v$ multiplies on products; the soft maximum of the costs of the products is the sum of the two soft maxima. Taking infima, $r_v(T\otimes T')\le r_v(T)+r_v(T')$.

*Bounds.* The decomposition into one term gives $r_v(T)\le c_v(T)$. For any decomposition, $F_v(T)\le\sum_iF_v(U_i)$ (at a finite place even the maximum), $H(U_i)\ge0$ and $w\ge1$ give $\log F_v(T)\le\log\sum_ie^{\log F_v(U_i)}\le w\log\sum_ie^{c_v(U_i)/w}$; the last step uses $\sum_ix_i\le(\sum_ix_i^{1/w})^w$ for $x_i\ge0$ and $w\ge1$.

*The limit.* The sequence $m\mapsto r_v(T^{\otimes m})$ is subadditive and bounded below by $m\log F_v(T)$; Fekete's lemma gives the limit of $r_v(T^{\otimes m})/m$, which is $p_v(T)$ and equals the infimum.

*Short decompositions.* Fix $\varepsilon>0$ and a decomposition of $T^{\otimes k}$ into $N$ terms with soft maximum at most $k(p_v(T)+\varepsilon)$. Its $j$-th power is a decomposition of $T^{\otimes kj}$ into the $N^j$ products of its terms. Group them by type, at most $(j+1)^N$ types; add the terms of one type. A type with $M$ terms of the same cost $c$ has, after the addition, $H\le c_H+W(S)\log M$ and $\log F_v\le c_F+\log M$, so its cost is at most $c+w\log M$, which is the contribution of the type to the soft maximum of the $j$-th power. Hence each of the at most $(j+1)^N$ terms costs at most $kj(p_v(T)+\varepsilon)$. Remainders of the exponent modulo $k$ are filled by copies of $T$. Zero terms are left out. For $\varepsilon=1/r$ choose thresholds $m_1<m_2<\dots$ such that for $m\ge m_r$ the logarithm of the number of types and the cost of the remainder, both divided by $m$, are below $1/r$, and use the decomposition of index $r$ for $m_r\le m<m_{r+1}$: this gives $e^{o(m)}$ terms of cost at most $mp_v(T)+o(m)$.

### M.3 The numbers of the paper

| Number | Statement | How it is recomputed |
|---|---|---|
| $3/2$ against $1$ on the unit triangle | ATG.13.D01, ATG.13.T01 | numerical integral of the directional width; the diameter from the three distances (Q01) |
| $2\log2$ against $\log2$ | ATG.02.X01 | the Lean statement `changed_normalization` |
| $1,2,4,8$ | ATG.01.X02 | exact Kronecker products (Q01) |
| eigenvalues $3/2,1/2$ and $2,1/2,1/2$ | ATG.13.X01 | Jacobi rotations on the arrays (Q01) |
| determinant $2$, $e=2$, $f=1$ for $1+i$ | ATG.02.T03 | exact arithmetic (Q02) |
| $\log(4/3)<\tfrac12\log5$ for $\mathrm{diag}(1,2)$ | ATG.02.T05 | from the invariant factors (Q02) |
| invariant factors $1,25$ of $5Q$ | ATG.17.X02 | the Smith normal form by exact row and column operations (Q02) |
| $u\approx1.15791748$, $\lvert y\rvert\approx0.29187878$ | ATG.03.T03 | bisection of the level function, 200 steps (Q03) |
| $200$ J, $1/3$ J/K | ATG.03.C05 | exact; the Lean statement `two_reservoir_example` and Q03 |
| $\log\frac{2}{1+5^{-2\lambda}}$ | ATG.17.X02 | from the invariant factors (Q02) |
| $\log\frac{2}{1+2^{-\lambda}}$ and its slope | ATG.03.C06 | from the exponents of the prime two in the diagonal entries (Q03) |
| periods $\pi/(2\omega)$, $\pi/\omega$, $2\pi/\omega$, and the table of five angles | ATG.03.C06 | the periods at 60 times and the table at its five angles, from the closed form of the state (Q03); minimality in Lean |
| $49/32$, $40/32$, $\log\frac{49}{40}$ | ATG.03.C08 | exact sums (Q06) |
| the four matrices: first returns $1,3,5,4$ and $\sigma h/e^2=1,\ 1/3,\ 2/5,\ 1/2$ | ATG.04.C07 | exact arithmetic (Q04) |
| common label $2$ of the labels $4$ and $6$; least common multiple $12$ | ATG.05.X01, ATG.05.T05 | exact (Q05); the first also the Lean statement `four_then_six` |
| $0.218$, $0.069$, $0.035$ of $T_F$; $E_F/8$, $E_F/32$, $E_F/72$ | ATG.06.C01, ATG.06.C02 | from the formulas and $\zeta(3/2)$ (Q07) |
| $0.10$ eV and $8.6\times10^{13}$ per cm$^2$ at $300$\ K | ATG.06.C03 | from the constants (Q07) |
| $h/2e=2.068\times10^{-15}$ Wb, $3h/e^2=77\,438.4\ \Omega$ | Appendix O | from $h$ and $e$ (O04) |
| $716.8^\circ$ against $720^\circ$ and $360^\circ$: $0.8$ and $94$ standard errors | Appendix O | from the measured value (O03) |
| $15$, $11$, $9$, $8$ motions of the scale model | ATG.07.C01 | a count of local motions among fields with polynomial components of low degree (Q08) |
| $n^2-1$ parts of the label $n$; linking $pq/g^2$ | ATG.08.C01, ATG.08.C03 | exact, on the closed space; the integral of Gauss (Q08) |
| $1728$, $2240$, $\frac{13}{36}$; readings $1.36$, $1.10$, $1.02$, $1.00$ | ATG.09.T01, ATG.09.C03 | exact determinants and response; a cubic lattice with three steps (Q09) |
| weight $1/\pi\varrho^5$; first harmonic $0.019$ for the radii $2^j$ | ATG.09.T04 | the Lean statement `weight_of_inverse_distance`; numerical sums (Q14, Q15) |
| thresholds $8t$, $16t$, $18t$; $14.4t$ of the form of the fourth degree; $7.37t$ and $7.87t$ at the densities $0.10$ and $0.02$ | ATG.09.C06 | the Lean statements `square_threshold`, `triangle_threshold`, `triangle_local` (below $18t$; at $18t$ by factoring the bracket), `quartic_form_threshold` (from the coefficients, which are by hand and are compared in Q15 with the closed form of the level, itself by hand); searches over the field and over all states on small cells, and the instability on the square lattice at finite density, outside premise MV (Q15) |
| the integers $3$, $12$, $10$ of a cascade; determinants $-5$, $7$ | ATG.10.C02, ATG.10.T07 | the Lean statements `golden_integer`, `silver_integer`, `golden_fifth`, `network_two_lines`, `network_three_lines`; Q11 |
| strengths $0.62$, $0.976$, $0.9987$ and the three further rows | ATG.10.C03 | means over 20000 places, with exact labels for the large ones (Q11) |
| constants $2\pi^2\tau/5=6.39$ and $\pi^2\sqrt2/4=3.49$; ratios from $1.0008$ (golden) and $1.0003$ (silver) | ATG.10.C04 | all pairs of 140 and of 111 lines (Q13) |
| strengths $1/729$ and $1/16$; one over the denominator at thirteen labels | ATG.10.C05, ATG.10.C06 | means over 69984 places (Q12) |
| angles $21.79^\circ$, $27.80^\circ$, $13.17^\circ$ and $36.87^\circ$, $22.62^\circ$, $28.07^\circ$ | chapter 10, remark on turned lattices | from the elements of the norms $7$, $13$, $19$ and $5$, $13$, $17$ (Q13) |

### M.4 Further proofs of statements with a formal part

The other steps by hand are in the chapters, at the statements concerned.

*On ATG.12.T01, last part.* Let $N'\ne0$ be a subspace of $V=\bigotimes_xV_x$ kept by every $\bigotimes_xf_x$. Take $v\in N'$ with a non-zero coefficient at the basis vector $\bigotimes_xe_{j_x}$. The local maps $f_x=e_{k_x}e_{j_x}^{*}$ send $v$ to that coefficient times $\bigotimes_xe_{k_x}$, for any choice of the $k_x$. So $N'$ contains every vector of the product basis. (Formal, for tensors given by their coefficients: `invariant_under_local_maps`; that the coefficients represent the tensor space: `coefficients_of_restriction`.)

*On ATG.13.T02 (3).* A real symmetric positive semidefinite matrix $B$ of rank $r$ has a factorization $B=XX^{\mathsf T}$ with $X$ of $r$ columns (from its eigenvalues and eigenvectors); conversely $XX^{\mathsf T}$ is positive semidefinite of rank at most the number of columns. With (1) and (2) of the statement this is the criterion for the plane, $r\le2$.

*On ATG.03.C06, the least periods* (formal: `occupation_least_period`, `entropy_least_period`, `vector_least_period`). If $\cos^2(\theta+\tau)=\cos^2\theta$ for all $\theta$ with $0<\tau<\pi$, then at $\theta=0$, $\sin\tau=0$, which is impossible. If the entropy repeats with $0<\tau<\pi/2$, then at $\theta=0$ the entropy of the occupation $\cos^2\tau\in(0,1)$ would be zero, while it is positive there. If $\cos(\theta+\tau)=\cos\theta$ for all $\theta$ with $0<\tau<2\pi$, then $\cos\tau=1$, which is impossible.

*On ATG.03.C06, the entropy of the reduced state.* The state is $\cos\theta\,|1\rangle|0\rangle-i\sin\theta\,|0\rangle|1\rangle$, already in the form of a Schmidt decomposition; the reduced state of each channel is diagonal with the entries $p=\cos^2\theta$ and $1-p$. (Formal: `two_channel_reduced_states`.)


## Appendix O: comparison with observations

For some statements of chapters 3 to 10 classical measurements exist. The computed values use the constants of the international system of units.

<!-- caption: Statements of chapters 3 to 10 and measurements -->
| Observation | Statement | Computed | Measured | Result |
|---|---|---|---|---|
| period of the neutron wave in the angle of turning in a magnetic field | ATG.03.T06 (2) | $720^\circ$ | $716.8^\circ\pm3.8^\circ$; Rauch et al. (1978) | agrees; $360^\circ$ is excluded by $94$ standard errors |
| relative phase of electrons that pass a magnet shielded by a superconductor | ATG.04.C03, with a flux in multiples of $h/2e$ | $0$ or $\pi$ | $\pi$ observed; Tonomura et al. (1986) | agrees |
| flux held in a superconducting cylinder | ATG.04.C06, ATG.05.C02 with $g=2$ | multiples of $2.068\times10^{-15}$ Wb | $h/2e$ within about $20$ per cent; Deaver and Fairbank (1961) | agrees; $h/e$ is excluded |
| change of the angular momentum of electric and magnetic fields in a capacitor, varied slowly | ATG.04.T03 | the integral of the fields | within about $20$ per cent; Graham and Lahoz (1980) | agrees |
| difference of the charges of proton and electron | ATG.04.C05 (3), with the unit $e$ or $e/3$ | $0$ | at most about $10^{-21}e$, if charge is conserved in the decay of the neutron; Bressi et al. (2011) | agrees |
| ratio of the transition temperature of a layer to $T_F$, in Li$_x$ZrNCl at low density of carriers | ATG.06.C01 with $g=2$ | at most $0.125$, with $E_F=\pi\hbar^2n/m$ | about $0.06$, from the published $0.12$, whose $T_F$ counts two valleys and is half of the one used here; Nakagawa et al. (2021) | compatible; half of the upper bound |
| plateau of the Hall resistance at the filling one third | ATG.04.C07 with $K=(3)$ | $3h/e^2=77\,438.4\ \Omega$ | plateau at $3h/e^2$; Tsui et al. (1982) | agrees |
| senses of light | ATG.08.C04 (1) | two that advance | two polarizations; no third has been reported | agrees with (1); under PS, and if the sources excite the third part and the search would have shown it, it bounds the length of a closed scale direction from above |
| charge of the particles that light produces | ATG.09.C04 (1) | total charge zero, an even number of parts of the odd kind; the least conversion without neutral parts of the odd kind is a pair of opposite charge | tracks of positive and negative electrons that arise together in showers; Blackett and Occhialini (1933) | agrees; a nucleus that is present keeps its charge |
| charge of isolated bodies | ATG.09.C03, with the hypothesis named there | an integer number of units is read far away | no isolated charge in thirds of $e$ has been established | compatible; the hypothesis is not tested by it |
| orders of the harmonics of light of one sense in a three-fold crystal | ATG.10.T02 | the orders $3m\pm1$ with alternating sense, none divisible by three | observed in a crystal of gallium selenide; Saito et al. (2017) | agrees; for six-fold layers the orders $6m\pm1$ are calculated and no measurement has been confirmed here |

In the line of the table on the plateau of the Hall resistance, the conversion of the conductance of ATG.04.C07 into a resistance holds where the conductance along the current is negligible. The first line shows on a physical system that the return of a reading, here of every reading of the neutron alone, is not the return of the state in a comparison that keeps the phase (ATG.03.T01, ATG.03.T06). In the third line the ratio of the measured flux period to $h/e$ reads the loss of the label two at the prime two, provided that neighbouring multiples occur (ATG.05.C02). The comparison is secondary to the theory. The values $g=2$ and $K=(3)$ are taken from the experiment and are not predicted; that $g$ is even is derived (ATG.05.C01). Established quantum theory gives the same values for every line but the fifth, on which it is silent without a further condition such as a closed group of phases or the cancellation of anomalies. No observation is known to us that tests the general statements on tensors. The programs are O03 and O04; an example of the integral of the fourth line is in Q04 (Appendix R).


## Appendix R: computations

The programs Q01 to Q15 use no measurement; O03 and O04 compare computed values with the published ones of Appendix O. The computations check mathematical statements and the numbers listed in Appendix M.3: they are exact where the statement is exact, and in floating point with a stated tolerance otherwise. The programs use the Python standard library only. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (Q01: `q01_…`). A program may also check a statement at which it is not named. Assertions that only confirm a definition, an algebraic identity or a constructed case are counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

### R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| Q01 (realization, evaluations, planar geometry) | 1, 12, 13 | the terms of the realization at two sites and the two-step relation for random matrices; the three laws of the rank on 200 random pairs; the value per copy of the type nearest to the maximizing frequencies against the soft maximum; the directional integral against the half-perimeter for a segment, a triangle and random sets; the arrays of three and of four points; rank and positivity of the array for random planar points and its behaviour under dilation |
| Q02 (scalars, integer matrices, the gap) | 2, 14, 17 | the balance of every integer below 3000; determinants and indices for Gaussian integers; a ring that is not finitely generated; the element $1+i$; the example $\mathrm{diag}(1,2)$; the Smith normal form and the chain of inequalities for 300 random integer matrices at three scales; the invariant factors of the example of the gap; 40 members of the family of rational rotations that tends to the identity; the freedom of a ray; the criterion for common laws for two tests |
| Q03 (cycles, the level curve, the two-channel model) | 3 | the boundary of the cycle of two pairs and its cancellation; the root and the height of the level curve, its monotonicity and its end points, and the equality at 39 points; a steady circulation; the example of a cycle between two reservoirs; the ring of three states; the area of 20 loops; near returns for an irrational ratio; the solution of the model, its three periods, the table, the current; the loss of the two encodings under the two protocols; two controls for the obstruction of the scale |
| Q04 (electromagnetism, labels, returns) | 4 | the number of free coefficients of an evolution that is covariant under turning and reflection, by exact linear algebra, for one polar and one axial vector and for two polar ones; the angular momentum of a static field by quadrature; the levels of a ring of sites with random couplings of a given sum; the labels from $-39$ to $39$ and 400 sets of labels at the primes; the four matrices of the table and 1907 random matrices with their first returns |
| Q05 (common labels) | 5 | the turnings that leave 300 random states unchanged; the sign on exchange for one and for two quantities of odd label; 3000 losses of coherence; the longest sequences of labels up to 240; the energy of the least vortex by summation and the relation for films |
| Q06 (junctions, hidden parts, conversions, sources) | 3, 4, 5 | the lines of 200 random responses with the symmetry of two common labels; the example with three alternatives at 60 scales, and the bound for 200 random pairs of records; 300 random networks of comparisons with their units; the free evolution on all vectors by exact linear algebra |
| Q07 (formation and temperature) | 6 | the condition for formation against a direct search for the minimum for 400 sets of levels; the free energy and the order of the collective model by an exact count of the states of up to 120 levels; the temperature at weak attraction; the constant for composites in three dimensions; the bound of the stiffness for two attracting carriers on a ring; the inequalities of ATG.06.T04 for four carriers on four places at 25 pairs of attraction and temperature, by all levels; the numbers for a layer |
| Q08 (turns, labels and light) | 7, 8 | the three parts of the curl on the closed space and their numbers, exactly, for five place numbers; the momentum, the angular momentum and the $r^2$ reading over the energy for five pairs of labels; the linking of two cores for six pairs, and that the core curves are lines of the one or the other part of the field for four; the triples of labels up to $n=10$; the number of motions of the scale model in five cases, among fields with components of the second degree in time and place |
| Q09 (charge and conversion) | 9 | the determinants and the response of a network of two places and three steps; the readings of a unit on three steps on a cubic lattice; the rule for the conversion of light over all sets of up to three parts of each of seven sorts; the largest $W$ on two and on three sublattices up to 18 carriers, and its second differences for three sublattices of 5, 6 and 8 places |
| Q10 (light in materials) | 10 | the lattices and rules of ATG.10.T01 to ATG.10.T05 by enumeration, the lattices of the screw axes among them; a plane oscillator with a term of the order $k$ driven by one or two rotating fields, in 18 cases: every component outside the sum of the lattices below $4\times10^{-13}$; the reflection of stacks of layers in geometric progression as a periodic function of the logarithm of the rate; the lattices of a comb in a ring |
| Q11 (cascades along the scale) | 10 | the integers of the cascade for three traces and three powers; the strengths along the cascade in the golden and the silver order, for the step $2+\sqrt2$ and for the step $3+\sqrt2$ with exact labels; the strength against the formula in the conjugate; the loss of the steps under an error of the constant |
| Q12 (orders of primes) | 10 | the period-doubling order as the order of the prime two; share and strength for the primes two and three and for both together at thirteen labels; the lattice of steps at seven points; the two paths to six times the rate; the relation of four readings |
| Q13 (close lines, turned lattices) | 10 | the angles of the first coincidences of the triangular and the square lattice; the bound of ATG.10.C04 over all pairs of 140 lines of the golden and 111 lines of the silver order: the least ratio of the two sides for the nine least values of the norm, and the least and the greatest of these ratios over all values |
| Q14 (scales and blocks) | 9 | the weight of the balls for the inverse distance and the inversion formula on a second law; blocks of another shape; the equation of the count; an order on an open scale with a smallest scale, and a closed scale with unequal weights; radii restricted to the powers of a prime; three near laws side by side; the inversions on the set of the spheres; half-spaces of place and scale |
| Q15 (kernels and carriers in motion) | 9 | the laws of a closed scale direction of both kinds from positive weights of balls at two distances, the integral over the radii cut at 2000 and its remainder added; the first harmonic for the radii $2^j$; the energy of a carrier on three sublattices by a search over all components of the field from 60 random starts at four couplings, against the reduced function; a descent over all states of one carrier on cells of 9 and of 16 places, a test of part (0); outside premise MV and SL, the instability on the square lattice at two small densities; the lowest level in a field against its expansion to the fourth degree, and the threshold $14.4t$ of that form |
| O03 (observations) | App. O | the return of a two-component vector after two turns, and the measured period |
| O04 (observations) | App. O | the flux periods, the relative phase for a shielded flux, the neutrality of matter, the plateau at one third |

### R.2 Reproduction

The programs are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.

### R.3 What is not here

Apart from the measured values quoted in Appendix O and the experiment discussed at ATG.05.X01 the paper contains no data.


## Table of statements

This table lists every numbered statement of the paper, with its class, its evidence and its state of formal verification: L3, the whole claim is formal; L2, a part is formal, and the rest is named in the row; L0, not formalized; NA, outside formal proof (an original form, a definition, an input, a cited result, an open question).

Formal state of the 154 statements: L2: 55, L3: 79, NA: 20.
An entry is marked L3 only when the declarations cited state the claim with its hypotheses (Appendix L of the paper, section L.1).

| Identifier | Class | Claim | Evidence | Formal state | Chapter |
|---|---|---|---|---|---|
| ATG.01.X01 | Counterexample | both principles hold and no evaluation that adds on products is non-zero | `idempotent_solutions`, `additive_evaluation_vanishes` | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.T01 | Theorem | the second-order relation of a product realization (restates I.02.T02) | I.02.T02; `bridge`, `bridge_source`, `second_derivative_of_first_order`, `bridge_converse`, `bridge_converse_not_equal` | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.D01 | Definition | the realization by shift and left multiplication on sequences | a definition | NA | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.T02 | Theorem | agreement of shift and left multiplication on a sequence that starts at one fixes the powers; the two-step relation | `shift_ne_leftMul`, `powers_of_agreement`, `agreement_iff_powers`, `two_step`, `two_step_even_odd` | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.T03 | Theorem | the two-step relation with two initial values returns the powers; without the second value the odd terms are free | `two_step_converse`, `two_step_needs_second_value` | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.T04 | Theorem | the term of index $n$ regroups to the $n$-th power at every site; local restriction commutes with repetition | `tensorPow_succ`, `regroup`, `regroup_power`, `restrict_power`, `regroup_keeps_coefficients`, `regroup_keeps_sizes`, `coefficients_of_tensor_power`, `coefficients_of_restriction`, `regroupTensor`, `regroupTensor_coefficients`, `regroupTensor_pure`, `regroupTensor_unique`, `regroupTensor_power`, `regroupTensor_restriction` | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.T05 | Theorem | the stepwise test for an existing realization | `stepwise_test_iff`, `stepwise_test` | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.01.X02 | Example | two sites: identities of size 1, 2, 4, 8; the rank does not see diag(1, 2) | `identity_kronecker`, `rank_identity`, `rank_identity_block`, `diagonal_power_rank`, `loss_of_diag_one_two`; program Q01 | L3 | [Powers generated by a shift](#1-powers-generated-by-a-shift) |
| ATG.02.T01 | Theorem | the losses at the primes add to the scale times the logarithm, and coefficients with this property are the logarithms of the primes | `scalar_balance`, `scalar_characterization` | L3 | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.X03 | Example | the losses of the positive integers have one zero as the scale tends to zero and different slopes, which determine the integer | `losses_common_zero`, `slopes_determine`, `same_zero_different_slopes`; ATG.02.T01 | L3 | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.X01 | Counterexample | with the absolute value at one prime squared the balance fails | `changed_normalization`, `squared_absolute_value_at_two` | L2: that the two sides differ and that the changed absolute value is multiplicative and non-archimedean with the same local ring are formal; that directions, rotations and the multiplicative laws are unchanged is by hand | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.T02 | Theorem | the ring generated by finitely many elements is a finitely generated module exactly when they are integral | `finitely_generated_iff_integral` | L3 | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.K01 | Known result | rings of integers are Dedekind domains; units and class group | Neukirch (1999) | NA | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.T03 | Theorem | the product formula of a number field, by two counts of one quotient | ATG.02.K01; `number_field_product_formula`; program Q02 | L2: the formula is the formal statement of the library, in the form of a product; the passage from the normalization of the library to the weights $n_v$ and the derivation by the two counts, which uses ATG.02.K01, are by hand | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.X02 | Example | rational functions carry a local action, a weighted mean, a scale action and a loss that is not zero, with no rational prime of positive loss; a ring whose additive group has rank one and is not finitely generated | `dyadic_not_finitely_generated`, `dyadic_not_generated_by_finite`, `dyadic_rank_one`, `rational_functions_no_prime_of_positive_depth`, `rational_functions_four_structures`; program Q02 | L2: part (2) is formal: any two elements satisfy a relation with integer coefficients that are not both zero, so that the rank is at most one (it is not zero, since the group is not), and a finite list of fractions with powers of two in the denominator has a common denominator and does not generate the next one; of (1) it is formal that in $\mathbb Q(t)$, with the order of vanishing at $t=0$, every non-zero rational integer is a unit of depth zero, and that the four structures exist there in these readings: the shift and the left multiplications on sequences, which agree from the start one exactly on the powers; the depth, which adds on products and is on a sum at least the smaller depth; the least depth of finitely many coefficients, which bounds the depth of a common denominator as in ATG.02.T04; and the loss $\lambda$ times the depth, which adds on products and vanishes on non-zero rational integers; by hand: the local action on one member of a family, the weighted mean with positive rational weights, the substitutions $t\mapsto rt$ as a scale action that keeps the depth, with the integral weights on spaces of finitely many monomials, that the two principles hold with $X=1/2$, and that $1/2$ is not an algebraic integer (from (2) and ATG.02.T02) | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.T04 | Theorem | the least common denominator has the size of the largest coefficient; unitary invariance gives the Euclidean norm | `denominator_size`, `least_denominator_size`, `unitary_invariant_size` | L3 | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.02.T05 | Theorem | the comparison inequality for integer matrices (stated in OpenAI (2026c)) | `mean_log_le_log_mean`, `local_loss_bound`, `matrix_comparison_diagonal`, `local_loss_nonneg`; program Q02 | L2: the lower bound and the two upper bounds in the invariant factors are formal; by hand: the reduction to the Smith normal form, by which the local values are those of the invariant factors, and the last inequality, which needs Hadamard's inequality | [Prime exponents and logarithmic loss](#2-prime-exponents-and-logarithmic-loss) |
| ATG.03.T01 | Theorem | the criteria for the return of a reading and of a state | `reading_iterate_of_descent`, `return_repeats_of_descent`, `state_return_of_injective`, `distribution_returns`, `cyclic_permutation_keeps_uniform` | L2: parts (2), (3) and (4), with the example of a cyclic permutation, are formal; part (1) is the definition of the equivalence and has no formal statement of its own | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T02 | Theorem | a quantity that does not decrease is constant on a closed orbit; one that increases strictly admits none | `monotone_cycle_constant`, `no_cycle_of_strict_increase` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.X01 | Example | from two discrete pairs to a circle: the cycle of the bipartite graph, its cancellation in a common reading, the two completions | `bipartite_cycle_boundary`, `bipartite_cycle_cancels`; program Q03 | L2: the boundary of the chain and its cancellation are formal; the count of independent cycles is by program and the two completions are by hand | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T03 | Theorem | the level curve of the equality of two block sums is a closed curve that is not a circle | `two_pow_sum_le_three`, `level_at_D_nonpos`, `level_at_D_neg`, `level_strictMono`, `level_pos_far`, `level_root_existsUnique`, `level_at_D_eq_zero_iff`; program Q03 | L2: the sign at the least value with its case of equality, the strict increase, and the existence and uniqueness of the root are formal; the equation of the curve, from the cited evaluations, the limit, the continuity of the root, the two arcs and the homeomorphism are by hand, and the numbers by program | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C04 | Conditional theorem | for stores with directed flows the internal flows cancel in the rate of the total energy; circulation and exchange | `internal_flows_cancel`, `steady_circulation`, `periodic_exchange_no_net_transfer`, `no_net_power_when_stores_return`, `closed_substance_cycle`, `rate_of_total_energy`; program Q03 | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C01 | Conditional theorem | mass and rest energy in a cycle on the square-root branch (restates I.08.C01) | I.08.C01; `inertia_at_rest`, `rest_energy_with_reference`, `rest_energy_change`, `sqrt_branch_mass`, `mass_difference_from_readings` | L2: the inertia and the rest energy of the branch, those of I.08.C01 (`inertia_at_rest`, `sqrt_branch_mass`, `rest_energy_with_reference`), the relation $\Delta m=\Delta E_{\rm rest}/c^2$ for fixed $c$ and $C$ (`mass_difference_from_readings`) and the change between two branches (`rest_energy_change`) are formal; by hand: the accounting of the cycle | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.X02 | Counterexample | a periodic rest energy with constant inertia (restates I.08.X02) | I.08.X02; `rest_level_carries_no_mass`, `periodic_level_constant_inertia` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C05 | Conditional theorem | the entropy exported in a cycle; an exactly periodic distribution under detailed balance is the equilibrium (restates I.13.C01) | I.13.C01; `two_reservoir_example`, `entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `zero_production_iff_gibbs`, `production_is_entropy_rate_minus_heat`, `rate_zero_of_periodic`, `periodic_distribution_is_gibbs`, `detailed_balance_log_form`, `exported_entropy_of_cycle`, `periodic_distribution_positive`, `periodic_distribution_is_equilibrium`; program Q03 | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T09 | Theorem | a non-decreasing function that repeats under a dilation is constant, and zero under a bound by a multiple of the scale | `scale_period_constant`, `scale_period_zero` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C02 | Conditional theorem | the loss of a fixed tensor at a fixed sample has no period under dilation unless it is constant | ATG.14.K03; ATG.03.T09; `scale_period_constant`, `scale_period_zero` | L2: the conclusion is ATG.03.T09, formal; its hypotheses for the loss are those of the cited comparison | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C03 | Conditional theorem | the change of the loss between two scales (restates I.21.C02) | I.21.C02; `pointwise_scale_change`, `mean_scale_change` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T06 | Theorem | return of a density matrix, of a ray and of a vector; transport round a rectangle | `density_matrix_phase`, `interference_probability`, `two_component_turn`, `commutator_trivial_iff` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T07 | Theorem | a stationary current, the area of a loop, common periods | `ring_stationary`, `ring_current`, `ring_relative_entropy`, `path_asymmetry_nonneg`, `hysteresis_area`, `common_period_iff_rational`, `near_returns`, `near_common_returns`; program Q03 | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C06 | Conditional theorem | the two-channel model: one solution, three periods, and an encoding whose loss increases with the scale | `two_channel_components`, `two_channel_first_order`, `energy_current`, `occupation_quarter_turn`, `occupation_half_turn`, `binary_entropy_symm`, `entropy_quarter_period`, `occupation_least_period`, `entropy_least_period`, `vector_least_period`, `vector_full_turn`, `loss_two_strictMono`, `loss_two_bounds`, `ray_least_period`, `loss_of_diag_one_two`, `ray_no_earlier_return`, `twoChannelState`, `two_channel_reduced_states`, `two_channel_joint_state_pure`, `differentiation_ne_multiplication`; program Q03 | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.P01 | Proposition | five tests of a physical recurrence | the statements of the list | NA | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T10 | Theorem | if one reading returns and a second has increased the state has not returned and the second is not a function of the first; with the second non-decreasing the state returns at no positive step | `returning_reading_not_state`, `no_return_after_increase` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.T11 | Theorem | the quotient of the level curve by the two distance readings is an interval; distances and signed area determine the point | `position_from_distances`, `signed_area` | L2: the recovery of the point is formal; the homeomorphism of the quotient is by hand | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.X03 | Example | four loci of one form of equality: empty, a point, a line, a circle | `locus_examples` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C07 | Conditional theorem | imbalance and current of the two-channel model lie on the unit circle and determine the phase; a third channel with a fixed offset and the bound of the residual of measured values | `imbalance_and_current`, `shared_phase_identity`, `shared_phase_residual`, `energy_current`, `phase_from_imbalance_and_current` | L3 | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.03.C08 | Conditional theorem | a hidden part of repeated cycles must take up the losses that the records do not balance, with a separate scale at every prime | ATG.13.K01; ATG.14.K03; `separate_scales`, `hidden_part_bound`, `hidden_part_planar_bound`, `two_diagonal_tensors_example`, `balance_of_additive_value`, `hidden_part_bound_of_additive`, `diagonal_example_small_and_large_scale`, `loss_of_diagonal_tensor`, `loss_of_three_terms`; program Q06 | L2: formal are the balance $L(U)+nL(A)=L(V)+nL(B)$ for values that add on products and agree on the two sides, the two inequalities for the losses, from this additivity, the signs and the bounds, and the planar inequality; of the example of two diagonal tensors the formula of the loss, from the law of block sums and the values of the evaluations on the single terms, the exponents, the difference of the sums at every scale, the difference of the losses at $\lambda=w$, the slopes at small scale and the limits at large scale; by hand: in the example, the sign of the difference of the losses at every scale, from that of the sums, and the bound on the number of runs, the case of one prime of the inequality; the numbers of the example also by program; that the evaluations have the properties used is cited | [Recurrence of states and of observations](#3-recurrence-of-states-and-of-observations) |
| ATG.04.T01 | Theorem | the two source-free evolution equations are one relation for a complex field; the rate and the curl agree on it | II.06.C01; `one_rotation_two_fields`, `wave_equation_one_wave_vector` | L2: the equivalence at a point is formal, and so is the wave equation for a field of one wave vector; the wave equation for a general field (derivatives in space exchanged with the derivative in time) by hand | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C01 | Conditional theorem | from turning, reflection, reality, a conserved form and the first degree in the scale to the source-free equations | `source_free_from_rotation`, `rate_of_first_degree` | L2: the evolution at each wave vector and the first degree are formal; that the operators at two wave vectors are related by the turnings, and the passage to the fields in space, by hand | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C02 | Conditional theorem | the electric and the magnetic energy of a standing wave have half the period of the field and a constant sum | ATG.03.C06; `occupation_half_turn`, `occupation_least_period`, `vector_least_period`, `standing_wave_energies`, `standing_wave_energies_between_nodal_planes`, `nodal_planes_iff` | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.T02 | Theorem | couplings on an open chain are all equivalent, on a loop exactly when their sums agree, for phases up to whole turns | `open_chain_equivalent`, `loop_equivalent_iff`, `loop_equivalent_mod_iff` | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C03 | Conditional theorem | interference, levels of a ring and flux in a closed ring, in a region without field round a flux | ATG.03.T06; `interference_probability`, `ring_wave`, `ring_levels_shift`; program Q04 | L2: the probability, the momentum on the ring and the period are formal; the reduction of the wave to the ring and part (3) by hand | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.T03 | Theorem | the angular momentum of a static field with an axis is the integral of the charge times the flux function | `axial_momentum_density`; program Q04 | L2: the identity of the densities at a point is formal; the integration by parts by hand; an example by program | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C04 | Conditional theorem | the angular momentum of a charged ring and the stored angular momentum have a constant sum; one angle in three readings | `momentum_and_flux_conserved` | L2: the conservation from the torque is formal; the torque and the reading of the field by hand | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C05 | Conditional theorem | when the phase of matter is a cycle, charges are integer multiples of a unit, and a total smaller than the unit is zero | `full_turn_iff_integer_label`, `common_period_iff_rational`, `neutral_of_lt_unit` | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.T04 | Theorem | the labels without loss at any prime, those that distinguish all phases and those of which every integer is a multiple are $1$ and $-1$ | ATG.02.T01; `label_no_loss_iff`, `label_faithful_iff`, `label_generates_iff`, `phases_acting_trivially`, `scalar_balance`, `exchange_of_extremes`, `phases_acting_trivially_int` | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.T05 | Theorem | several kinds of matter distinguish all phases exactly when at every prime one of the labels different from zero has no loss | `trivial_on_all_iff`, `jointly_faithful_iff`, `phases_not_told_apart`, `exponent_of_gcd_of_labels`, `log_gcd_of_labels` | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C08 | Conditional theorem | charges connected by comparisons are rational multiples of one, and have a common unit exactly when the denominators are bounded | I.02.F01; `equal_phases_equal_charges`, `loop_product_one`, `unit_iff_bounded_denominators`, `unit_of_finite_network`, `halving_chain_no_unit`, `charge_rational_along_chain`, `largest_unit`, `exponent_of_denominator`, `log_of_common_denominator`, `neutral_matter_common_unit`; program Q06 | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C09 | Conditional theorem | the evolution equations with sources from the free law and the work of the sources; the divergence laws are preserved | ATG.04.C01; `drives_from_work`, `residual_rate_zero`; program Q06 | L2: the terms of the sources and the preserved quantity are formal; the free part on all vectors by hand | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C06 | Conditional theorem | the flux period of a carrier reads the sum of the arithmetic losses of its label | ATG.04.C03; `flux_period_loss`; program Q04 | L2: the relation between the periods and the losses is formal; the periods by hand | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.T06 | Theorem | the first return of several coupled cycles divides the determinant; every coupling returns at once exactly for determinant $1$ or $-1$ | `returns_after_det`, `return_multiplicity_dvd`, `returns_at_once_iff`, `denominator_of_form_dvd`, `prime_of_den`, `returns_after_abs_det`, `counts_integers_at_abs_det`; program Q04 | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.C07 | Conditional theorem | the conductance of a plane system is a rational multiple of $e^2/h$ whose denominator has only primes of the determinant | ATG.04.T06; `plateau_conductance`, `prime_of_den`, `charge_carried_after_periods`, `conductance_of_counts`, `plateau_conductance_real`; program Q04 | L3 | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.04.P01 | Proposition | four phenomena: what follows and what remains open | the statements of the list | NA | [Electromagnetic evolution, charge and flux](#4-electromagnetic-evolution-charge-and-flux) |
| ATG.05.D01 | Definition | coherent labels and the common label of a state | the generator exists by `common_label` | NA | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.T01 | Theorem | one integer decides which phases leave a state unchanged and which fluxes close all phases | `residual_phases_iff`, `common_label`, `residual_phases_common_label`, `residual_phases_iff_of_dense`, `state_unchanged_iff`, `state_unchanged_iff_common_label` | L3 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.T05 | Theorem | where distant quantities are independent the coherent labels are all multiples of the common label; those of both of two states are the multiples of the least common multiple | `product_coherent`, `coherent_labels_all_multiples`, `labels_of_both`, `labelPart_integrand_continuous`, `labelPart_hasLabel`, `labelPart_of_hasLabel`, `labelPart_sub`, `labelPart_norm_le`, `labelPart_mem`, `label_limit_of_local`, `coherent_label_has_local`, `star_hasLabel`, `coherent_in_first_iff_dvd`, `labelled_sums_union_closed_invariant`, `mul_hasLabel`, `one_hasLabel`, `coherent_labels_multiples_of_common` | L3 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.C01 | Conditional theorem | with the sign under exchange no odd label is coherent: the common label is even and the loss at the prime two is at least $\log2$ | `exchange_odd_not_coherent`, `common_label_even`, `loss_at_two`, `label_limit_of_local`, `label_mean_zero_of_local`, `labelled_sums_union_closed_invariant`, `no_odd_label_coherent` | L3 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.T02 | Theorem | where coherence is only lost the common label is multiplied and no loss at a prime decreases | `losses_grow` | L3 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.X01 | Example | from the label four to six the loss at two decreases; four and six together have the label two | `four_then_six`; program Q05 | L2: the arithmetic is formal; the application to the ring by hand | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.T03 | Theorem | the number of successive changes of the common label is bounded by the number of prime factors gained | `number_of_stages`; program Q05 | L3 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.C02 | Conditional theorem | flux period and frequency under a voltage read the common label, and their product is the voltage | `residual_phases_common_label`, `three_readings` | L2: the condition on the flux and the algebra are formal; the closing of the phases and the rate by hand | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.C03 | Conditional theorem | temperature, stiffness and flux period of a film obey a relation without the label | `film_relation`, `vortex_energy_entropy`, `film_relation_log_form`; program Q05 | L2: the algebra, that $\vartheta$ grows round a vortex by a multiple of $2\pi/g$ where $g\vartheta$ is single-valued, the energy as an integral over the radius, the logarithm of the number of places and the logarithmic form are formal; by hand: that $g\vartheta$ is single-valued in a state with the common label $g$, that the least multiple is the one that occurs, the passage from the integral over the area to that over the radius, and the comparison of energy and entropy in the free energy; that the relation holds for the stiffness as changed by bound pairs of vortices is cited | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.C05 | Conditional theorem | every line seen in a junction has an index divisible by the common label; it divides the greatest common divisor of the indices seen, which fixes it for electrons when this divisor is two | ATG.05.T01; `line_divisible`, `certified_label`, `labels_of_both`, `lines_divisible_gcd`; program Q06 | L2: the divisibility for each line, that $g$ divides the greatest common divisor of the indices of any lines, and the case of two lines with the greatest common divisor two are formal, for a response that is unchanged by $1/g$ of a turn; that the response is so, from premise J and ATG.05.T01, is by hand; that $g$ is even for electrons is ATG.05.C01 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.C04 | Conditional theorem | in coherent matter field and current are confined to a layer, and flux and current on a loop add to an integer | II.06.C01, II.07.C01; `field_in_coherent_matter`, `flux_and_circulation` | L2: for a mode of the static field, and the algebra of the loop, formal; the current of the wave by hand | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.T04 | Theorem | the number of turns of the phase on a ring of links is constant while the differences vary continuously | `winding_constant` | L3 | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.05.P01 | Proposition | what is explained and what is not | the statements of the list | NA | [Coherent charge and superconducting flux](#5-coherent-charge-and-superconducting-flux) |
| ATG.06.T01 | Theorem | the stiffness is at most the density of the carriers divided by their inertia, whatever the interaction | III.08.T01; `stiffness_bound`; program Q07 | L2: the bound for the second difference of the free energy is formal; the kinetic energy of the trial state by hand | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.C01 | Conditional theorem | for a layer with the label $g$ of ATG.05.C03, $k_BT_c$ is at most $E_F/2g^2$ | ATG.05.C03; ATG.06.T01; `film_temperature_bound`, `layer_ceiling_log_form` | L2: both forms are formal, from the relation for films and the bound of the stiffness as hypotheses; that these hold under the premises is ATG.05.C03 and ATG.06.T01, which are formal in part | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.C02 | Conditional theorem | the temperature of coherence of tight composites goes as $g$ to the power $-(1+2/d)$ | III.08.C01; `composite_temperature`, `composite_temperature_log_form`, `composite_temperature_period_form`; program Q07 | L2: the power from the two rules of units, the logarithmic form and the form with the periods, by $P_g/P_1=1/g$, are formal; the constant in three dimensions, which needs the number of particles above the lowest level of a Bose gas, by hand | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.T02 | Theorem | in the collective model order forms exactly when attraction times response exceeds one; uniqueness and bounds of the temperature | `formation_iff`, `response_strictMono`, `temperature_unique`, `temperature_bound`, `forms_with_zero_level`, `no_formation_below`, `temperature_eq_of_levels_at_zero`; program Q07 | L3 | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.C03 | Conditional theorem | for a layer with the label two, $k_BT_c$ is at most a quarter of the attraction and at most an eighth of $E_F$ | ATG.06.C01; ATG.06.T02; `temperature_bound`, `film_temperature_bound` | L2: both bounds are formal; that both apply is premise P | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.T03 | Theorem | carriers attract one another through a shared deformation, and full places lie lowest | `deformation_minimum`, `binding`, `full_place_lowest`, `full_place_attained`, `single_carriers_lowest` | L3 | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.T04 | Theorem | in the lattice model the energy of motion is at most a number times $z^2t^2/w$, up to a term from thermally broken pairs | III.08.T01; `motion_bound`, `choose_pair_le`; program Q07 | L2: the conclusion from the two inequalities and the comparison of binomial numbers are formal; the two inequalities by hand | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.C04 | Conditional theorem | on the square lattice $k_BT_c$ is at most $14z^2t^2/w$ and at most $0.32t$ | ATG.05.C03; ATG.06.T04; `strong_attraction_bound`, `strong_attraction_second_bound` | L2: the first bound from ATG.06.T04 and the relation for films is formal, and so is the second from the same relation and the two bounds $J\le\kappa/2$ and $\kappa\le16t/\pi^2$; these two bounds, from the lattice model, are by hand | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.06.P01 | Proposition | what is explained and what is not | the statements of the list | NA | [Film stiffness and the onset of coherence](#6-film-stiffness-and-the-onset-of-coherence) |
| ATG.07.D01 | Definition | turn, label, body, lattice of a body, even and odd kind | the definitions | NA | [Rotation labels and scale coordinates](#7-rotation-labels-and-scale-coordinates) |
| ATG.07.T01 | Theorem | the turns that keep a part with the labels $(p,q)$ form $\gcd(p,q)$ closed curves | ATG.04.T04; `pieces_two`, `piece_unique`, `piece_nonempty`, `piece_direction`, `piece_closes`, `pieces_prime_by_prime`, `up_to_sign`, `turnFactor_eq_one_iff`, `piece_connected`, `exponent_of_gcd_of_labels`, `piece_closes_first_at_one`, `changed_at_most_by_sign_iff` | L3 | [Rotation labels and scale coordinates](#7-rotation-labels-and-scale-coordinates) |
| ATG.07.T02 | Theorem | the turns that keep a body are fixed by the lattice of its labels; up to a phase, by the differences | ATG.05.T01; `unchanged_iff_lattice`, `same_lattice`, `up_to_phase_iff`, `named_return`, `one_turn_common_label`, `label_is_count`, `parts_of_distinct_labels_independent`, `sum_unchanged_iff_each_part`, `turnFactor`, `turnFactor_eq_one_iff`, `exists_turnFactor_ne`, `body_unchanged_iff_lattice`, `body_unchanged_up_to_phase_iff`, `body_unchanged_iff_lattice_hasSum`, `body_unchanged_up_to_phase_iff_hasSum`, `composite_has_sum_of_labels` | L2: the statements on the labels are formal, (5) also for several turns at once, and so are (1) and (2) for a body of finitely many parts with different labels, and for a convergent sum of any number of parts in a space with an inner product that the turns keep; by hand: bodies of infinitely many parts where the turns keep a norm only | [Rotation labels and scale coordinates](#7-rotation-labels-and-scale-coordinates) |
| ATG.07.T03 | Theorem | the labels of a turn solve $n^2=1$ or $n^3=n$; decomposition into two parts or three | ATG.03.T06; `labels_two`, `labels_three`, `label_of_full_turn`, `no_part_of_label_zero`, `part_label`, `two_parts`, `label_of_partial_turn`, `rest_label`, `sense_label`, `three_parts`, `rest_idem`, `rest_of_sense`, `cross_cube`, `along_label_zero` | L3 | [Rotation labels and scale coordinates](#7-rotation-labels-and-scale-coordinates) |
| ATG.07.T04 | Theorem | the primes two and three as squares in the rings of their turns, the orders of changes of two cycles, divisibility | `two_from_quarter_turn`, `three_from_third_turn`, `third_turn_cube`, `three_whole_in_square`, `two_whole_in_triangle`, `orders_of_traces`, `cube_mod_three`, `six_dvd_cube_sub`, `five_consecutive`, `labels_residues`, `square_mod_24`, `six_classes`, `orders_are_least`, `finite_order_orders`, `three_changes_det_one`, `labels_complete_residues`, `labels_incongruent_mod_three` | L3 | [Rotation labels and scale coordinates](#7-rotation-labels-and-scale-coordinates) |
| ATG.07.C01 | Conditional theorem | the scale model has three commuting turns, which are rotations of three planes of a quadric | I.11.T03; `H_motion`, `K_motion`, `J_motion`, `hasDerivAt_H`, `hasDerivAt_K`, `HK_commute`, `HJ_commute`, `KJ_commute`, `quadric`, `H_turns`, `K_turns`, `J_turns`, `full_circle`, `joint_form_in_scale_coordinate`, `hasDerivAt_remaining_components`, `U_V_unchanged_under_place_turn`, `planes_no_common_direction`, `rate_of_form_along_field`, `three_fields_are_motions`, `rotation_of_rates`, `rotation_moves_before_full_circle`, `turns_none_before_full_circle`, `rates_are_derivatives_along_motion`, `rotation_of_rates_on`, `time_scale_turn_is_rotation`, `place_scale_turn_is_rotation`, `place_turn_is_rotation`, `six_coordinates_fix_point`; program Q08 | L3: the joint form in the coordinate $z$ from SC, the derivatives of all components, the criterion for a motion and that the three fields satisfy it, the commutation, the equation of the quadric, the rates of the six coordinates under the three fields and that these are their derivatives along a motion, that along a motion of each field its plane is turned by the angle of the parameter and the other four coordinates do not change, for the parameters for which the motion stays in the model, that the three planes have no common direction, and that such a rotation returns after the full circle and is not the identity before, and that the six coordinates fix the point, $1/z=U+V$, so that the model is a part of the quadric, are formal; premise SC | [Rotation labels and scale coordinates](#7-rotation-labels-and-scale-coordinates) |
| ATG.08.T01 | Theorem | differences of integers on a network: the sum of the faces round a cell is zero; the source is kept | ATG.04.T01; `face_antisymm`, `boundary_of_boundary`, `unchanged_by_labels`, `source_kept`, `count_of_faces` | L3 | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.C01 | Conditional theorem | the triples of labels of free light, the number of parts of each label, the stationary part | ATG.07.C01; `three_rates`, `triples_plus`, `triples_iff`, `no_label_below_two`, `parity_of_triples`, `count_of_label`; program Q08 | L2: the values of the rates on the three parts, the condition on the triples and the arithmetic of the count are formal; the passage to the closed space, the form of $\nabla\times$ on it and the decomposition of the fields, with the dimensions of the parts, by hand; premise PL | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.T02 | Theorem | the triples of free light generate a lattice of index two | ATG.08.C01; `lattice_index_two`, `parity_of_triples`, `triples_iff`, `occurring_triples_index_two` | L3 | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.C02 | Conditional theorem | the energy is label times amount over size; energy times size reading is at least $4N^2$ | ATG.08.C01; `least_size`, `least_size_of_parts`, `least_size_of_parts_tsum`; program Q08 | L2: the bound in (2) from the reading at every $R$ is formal, and for a body of any number of parts also from $n\ge2$ with the case of equality; the readings of the turns in (1), and that the reading of a body is the sum of the labels times the amounts, by hand; premise PL | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.C03 | Conditional theorem | the labels of the linked fields; $2g$ core lines, linked $pq/g^2$ times | ATG.07.T01; ATG.08.C02; `product_bodies`, `up_to_sign`, `pieces_two`; program Q08 | L2: the labels, the pieces and the doubling are formal; the identification with the fields and the linking number by hand | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.T03 | Theorem | the displacement in time from two turns of different size, and as the limit of large size | ATG.07.C01; `displacement_from_two_sizes`, `near_the_centre`, `displacement_limit`, `near_the_centre_components` | L3 | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.T04 | Theorem | a product of two parts of the odd kind has the labels $2,0,0,-2$ and is of the even kind | ATG.05.C01; `square_labels`, `zero_label_twice`, `square_even`, `odd_kind_full_turn`, `square_full_turn` | L3 | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.08.C04 | Conditional theorem | the part of label zero is stationary in the places alone and advances with the scale | ATG.04.T01; ATG.08.T01; `along_label_zero`, `third_direction`, `share_along_place`, `across_rate`, `along_rate`, `three_parts_same_rate`, `closed_scale_third_part` | L2: the direction, its share, the equal squared rates and the bound for a closed scale in (3) are formal; the rates in the continuous limit by hand; premise PS | [The label lattice of free light](#8-the-label-lattice-of-free-light) |
| ATG.09.C01 | Conditional theorem | charge labels of the same sign repel; only the constant mode of the scale reaches far | II.06.C01; ATG.04.C09; ATG.06.T03; `turn_of_label`, `odd_order_no_label`, `even_order_lowest`, `order_energy`, `interaction_of_labels`, `potential_pos`, `equal_labels_repel`, `even_mode_no_stiffness`, `modes_decreasing`, `far_only_the_label`, `free_variable_attracts`, `stiffness_of_open_links`, `potential_nonneg`, `links_quadratic_form`, `open_connected_links_positive`, `closed_links_kernel_constant`, `linksMatrix`, `links_matrix_row_sums`, `links_matrix_positive`, `closed_scale_constant_mode` | L2: the return, the energy, the sign, the sums of the rows of the matrix of the links, that the matrix of connected open links is positive, the part of the constant mode and, for a scale direction of finitely many steps and for one of the length $L$, that no other mode is without stiffness are formal; the fall of each mode in space by hand; premises CO, CS | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.T01 | Theorem | the energy as a sum of squares of integers over blocks; rational energies and the finite group of a network | ATG.04.T06; `block_energy_nonneg`, `two_charges`, `equal_cost_opposite_gain`, `pairing_integral`, `den_dvd_det`, `prime_of_den`, `order_of_group`, `total_kept`, `parity_kept`; program Q09 | L3 | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.T02 | Theorem | the least cost of a shell of $M$ channels is $N^2/M$, and at least the charge itself for integer channels | `cost_split`, `equal_division_least`, `whole_channels` | L3 | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.C02 | Conditional theorem | the inverse distance from balls of all radii; the law for a closed scale direction | ATG.09.T01; ATG.09.C01; `inverse_distance`, `scales_that_act`, `even_labels_sum`, `odd_labels_sum` | L2: the integral over the radii and the sums over the modes are formal; the common volume of two balls, the response of one mode in space and the factor for carriers at different scales by hand | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.T03 | Theorem | one unit against its mean over $M$ steps; two thirds and minus one third for three; the pairing of two configurations | ATG.04.T05; `unit_reading`, `two_scales`, `three_scales`, `readings_sum_zero`, `reading_multiple`, `readings_whole_iff`, `unit_product`, `contrast_pairing`, `whole_charge_iff`, `whole_charge_rat` | L3 | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.C03 | Conditional theorem | the relative readings of a unit fall off with the distance; far away every step reads the whole unit | ATG.09.C01; ATG.09.T03; `readings_sum_zero`, `far_only_the_constant`; program Q09 | L2: that the relative readings have no constant mode and that only this mode stays, with a bound for the rest, is formal; the response of one mode in space by hand; premise CS | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.C04 | Conditional theorem | from light alone the net number of constituents in thirds is three times the number of the other parts of the odd kind, modulo six | ATG.08.T04; `pair_from_light`, `net_number_general`, `net_number_six`, `net_number_six_with_units`, `free_order_counts_nothing`, `parts_parity_of_net_number`, `conversion_of_light_counts`, `least_conversion_into_charge`, `net_number_three_with_neutral`, `net_number_six_without_other_parts`; program Q09 | L2: the parity and the least conversion in (1), part (2) with the sum over the three kinds of carriers, part (3), with neutral parts present and without other parts, and part (4) are formal; by hand: the first clause of (1), that the total charge of what comes from light is zero, which premise OK gives and which enters the formal statements as a hypothesis | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.C05 | Conditional theorem | the stability depends on the parity of the number of carriers on two sublattices; on three it does not for $6\le N\le P-1$, on the first sublattice, and does when two are full | `closed_path_half_turn`, `triangle_not_half_turn`, `square_not_third_turn`, `no_signs_on_triangle`, `signs_on_square`, `soft_mode_three`, `square_second_even`, `square_second_odd`, `window_square`, `square_steps_of_two`, `triangle_second`, `one_sublattice_bound`, `no_window_below_third`, `above_two_thirds_even`, `above_two_thirds_odd`; program Q09 | L2: the consistency round a path, the second differences, the bound for three sublattices and the windows are formal; the largest value on two sublattices, the reduction of (3) to the bound, the full sublattice $N=P$ in (3), and part (4) by hand, (3) and (4) also by enumeration; premise SL | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.T04 | Theorem | for balls of all centres with a radial weight, the weight and the law of distance determine one another; the inverse distance as the law with the inverse factor of a change of size; the laws of a closed scale direction for carriers at the same scale as sums over balls with positive weights | ATG.09.C02; `overlap_poly`, `overlap_deriv`, `overlap_deriv2`, `weight_of_inverse_distance`, `covariant_weight`, `any_shape_inverse_distance`, `kernel_deriv2`, `weight_of_mode`, `weight_positive`, `double_cover`, `opposite_not_convex`, `count_mode_deriv`, `count_mode_deriv2`, `count_wave`, `step_motion`, `factor_not_periodic`, `step_fixes_places_iff`, `fibre_motion`, `two_returns_constant`, `log_steps_independent`, `weighted_response_exact`, `closed_scale_laws_as_sums`, `double_length_law`, `log_ratio_of_primes_irrational`, `sum_over_blocks_convex`, `common_volume_convex`, `opposite_law_no_sum_over_blocks`, `opposite_law_unit_of_length`, `common_volume_scaling`, `term_of_two_charges_scaling`, `inverse_factor_law`, `mode_weights_add`, `mode_weights_summable`; programs Q14, Q15 | L2: the derivatives that give the weights, the weight from the change of size, the positivity, the laws of a closed scale direction as sums over the modes, the identity of the two factors with the factor of the length are formal, and so are, for (2), that the common volume of two balls in space takes the factor $\ell^3$, that the term takes the factor $\ell^{-1}$, and that a law of the distance with this factor is a multiple of $1/r$; for (3), that the weights of the modes have a finite sum at every radius and that the weight of the sum of the laws is this sum, provided each law $e^{-\mu r}/r$ is the sum over balls with its weight; and for (5), that the polynomial of the common volume, continued by zero, is convex, that a sum of convex terms with weights that are not negative is convex, and that $\tanh(\pi r/L)/r$ is no such sum, for every length $L$; by hand: in (1), that the polynomial is the common volume of two balls (the volume of a lens in space), the differentiation under the integral and the recovery of the law from the weight; in (3), from this recovery, that each law $e^{-\mu r}/r$ is the sum over balls with its weight; in the remark, the irrational ratio of the steps of two primes is formal, and the factors of the cube, the forms kept by the inversions, the equation of the count for a smooth density and the far limit are by hand | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.09.C06 | Conditional theorem | carriers in motion at small density, all states of one carrier: on two sublattices the common order begins at $\lambda=8t$ and grows from zero, on three it sets in suddenly at $16t$; an invariant of the third degree in a complex order is possible only for the order three | SL, MV; `field_form`, `square_threshold`, `square_excess`, `square_excess_general`, `gain_eq`, `triangle_threshold`, `triangle_at_threshold`, `triangle_local`, `triangle_squares`, `triangle_excess_nonneg`, `large_pair`, `levels_in_pairs`, `trace_cube_odd`, `cube_sum_three`, `cubic_invariant_only_three`, `sudden_onset`, `no_order_above`, `gradual_without_cubic`, `quartic_form_threshold`; program Q15 | L2: the formal statements are on real numbers and matrices: the thresholds of the two reduced functions, the square and the sum of squares of the comparison of all states, the inequality of the case of one large pair, the levels under an operation that reverses the field, the cubes, and the statements on the term of the third degree; by hand: the reduction to states with one spinor on each sublattice, the two identities of the spins, the bound on the motion, the least value at equal overlaps, the zeros of the sum of squares, that equality in the bound on the motion needs the wave number zero and a common phase, the reduction to the inequality of one large pair with the growth of the bound, the passage from $16t$ to other couplings and the limit of the order at $16t$, the growth from zero above $8t$, the loss of the local minimum at $18t$, in (3) the displacement by one place, both directions of the spin together and the vanishing of $\operatorname{tr}T^2V$, in (4) the reduction of an invariant polynomial to its monomials, the labels of the monomials, the invariant at the order three and the case without a term of the third degree, the closed form of the lowest level in a field and the coefficients of its expansion; premise MV | [Charge interactions across positions and scales](#9-charge-interactions-across-positions-and-scales) |
| ATG.10.D01 | Definition | the lattice of a material, permitted conversions | the definitions; ATG.07.D01; ATG.07.T02; `lattice_eq_labels_unchanged_by_returns`, that a lattice in $\mathbb Z^r$ consists of exactly the labels unchanged by the returns of the material; for another group of labels, where the lattice is closed, by hand | NA | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T01 | Theorem | a conversion is permitted exactly when the totals agree modulo the lattice of the material; composition; prime by prime | ATG.07.T02; `allowed_iff_quotient`, `allowed_symm`, `allowed_trans`, `allowed_add`, `allowed_nsmul`, `prime_by_prime`, `prime_by_prime_six` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T02 | Theorem | the rules of the orders two, three, four and six for light of one sense without winding; the classes prime to these orders are one and minus one | ATG.10.T01; ATG.07.T04; `two_coordinates`, `rule_two`, `rule_three`, `rule_four`, `rule_six`, `second_harmonic_three_fold`, `third_harmonic_three_fold`, `sense_four`, `sense_six`, `crystal_orders_units`, `five_has_other_units`, `least_order_is_label`; program Q10 | L2: the congruence in the two coordinates, the rules and the classes are formal; that the parts have the labels named is by hand | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.C01 | Conditional theorem | the coherent labels that leave a material lie in the sum of the lattices of pump and material; a mean field without winding from a pump of the common label $g$ is permitted at some positive order exactly when $g$ is prime to the order of the material | ATG.05.D01; ATG.07.T02; ATG.10.T02; `outputs_of_pump`, `kept_by_both`, `pump_or_comb_lattice`, `mean_field_iff`, `mean_field_other_sense`, `pairs_even_order`, `least_order_is_label`, `three_fold_orders`, `positive_order_exists_iff`, `pump_material_lattice_index`, `least_order_permitted`, `labels_trivial_on_common_returns`, `state_unchanged_iff_coherent_labels`, `coherent_labels_of_output`; program Q10 | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T03 | Theorem | a pattern of patches of the order $k$ whose orientation grows in proportion to the angle, with the class $c$, has the order $\lvert k-c\rvert$ | ATG.10.T01; `defect_turn`, `defect_returns`, `defect_total_labels` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T04 | Theorem | the lattices of the labels unchanged by a turn joined with a shift in place, with a reflection, and with a shift in time; they contain the lattice of a material with that return | `screw_lattice`, `screw_is_shear`, `rotoreflection_even`, `rotoreflection_odd`, `bicircular_lattice`, `bicircular_in_material`, `bicircular_cases`, `lattice_of_operation`, `operation_characters`; program Q10 | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T05 | Theorem | the sums of $h$ labels of a body keep the lattice of the differences; the map of the classes is a bijection exactly for a multiple prime to the order | `differences_of_multiple`, `multiple_of_body`, `harmonic_map_bijective_iff`, `composite_differences_example` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.C02 | Conditional theorem | for a step with $b^2=tb+1$ the equation of the step is a conversion matched in the rates; its mismatch from each odd term of the advance is an integer times a power of the step; one condition for each term | `rates_matched`, `cube_integer`, `cubic_mismatch`, `mismatch_is_label`, `closed_under_inverse`, `golden_integer`, `silver_integer`, `golden_fifth`, `cubic_general`, `stepInteger`, `step_integer_powers`, `odd_power_mismatch`, `mismatch_is_label_every_step`, `closed_labels_rank`; program Q11 | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.C03 | Conditional theorem | along a cascade the strength tends to one when the conjugates of the step are smaller than one and to zero when one is larger; the number of steps within a bound of the phase | ATG.10.C02; `conjugate_step`, `conjugate_small`, `strength_along_cascade`, `steps_within_bound`, `conjugate_of_label`, `strength_downward_tendsto_zero`, `window_strength_limits`, `window_strength_limits_complex_conjugates`, `window_strength_limits_number_field`; program Q11 | L2: the conjugate of the step and the size of its powers, the conjugate of the label in (1), the bound $z^2/4$ for the difference of the strength from one, its limit upward, the bound $1/\lvert z\rvert$ and the limit zero downward, the count in (4), and (3) are formal, (3) for real and complex conjugates of the step, with the strength as the transform of the window, and for a label $y\ne0$ and a step in any field with finitely many real and complex embeddings; by hand: in (2), that the difference from one is not of a smaller order than $\lvert b'\rvert^{6n}$ (the bound from above is formal), and that the strength of an order made by a section is the transform of its window, $\lvert\sin z/z\rvert$ for an interval (a theorem on the density of such orders); the strengths by program; premises MS, A, TL | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.C04 | Conditional theorem | two lines of the golden or the silver order with strengths other than zero: the sum of the inverse strengths is at least a constant times the norm of the difference over the distance, and the constant is the best for each norm | ATG.02.T01; `golden_norm_ne_zero`, `golden_norm_ge_one`, `silver_norm_ge_one`, `two_lines_bound`, `two_lines_bound_with_label_zero`, `golden_two_lines_infimum`, `silver_two_lines_infimum`; program Q13 | L2: that the norm of a label other than zero is at least one is formal for the golden and the silver ring, and so are the inequality with its two constants, a line at the label zero, with the strength one, included, and, for both orders and every value of the norm that occurs, that the infimum of the ratio is one; by hand: that the strengths of the two orders are $\lvert\sin z/z\rvert$ (a theorem on the density of orders made by a section), and that the two lengths alone do not fix the order, a periodic arrangement of them not satisfying the bound; a sample of pairs by program; premise TL | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.C05 | Conditional theorem | the order of a finite set of primes: share of the converting places, and the strength one over the denominator of the label | `geometric_sum`, `amplitude_odd`, `amplitude_even`, `share`; program Q12 | L2: the sums of the series are formal; the means of the classes, the passage to the limit and the product over the primes by hand; premise TL | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.C06 | Conditional theorem | the lattice of the steps by doubling and tripling under a linear and cubic advance: labels of the mismatches, the change of the strength at each step, the relation of four readings, no continuity in the rate | ATG.10.C05; `doubling_label`, `tripling_label`, `sum_label`, `mismatch_path_independent`, `never_meet`, `mismatch_along_path`, `step_labels_both_signs`, `strengths_on_lattice_of_steps`, `strength_step_every_label`, `rates_close_strengths_not`, `rate_determines_steps`, `strength_function_exists`, `strength_continuous_at_no_rate`; program Q12 | L2: with the strength as the product of ATG.10.C05 (2), the labels in (1) for steps of both signs, that along any path the sum depends on the two ends only, the change of the strength in (2) for every label, the relation (3), and (4) are formal: that different numbers of steps, of both signs, give different rates, so that the strength is a function of the rate, that the rates come arbitrarily close, and that this function on the set of rates is continuous at none of its points; by hand: that the strength of the order is this product, which is ATG.10.C05 (2), formal in part; premises A, TL | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T06 | Theorem | the windings that the labels of a coherent body of light permit are counted by the index of its lattice; the orders of a product reading of a comb in a ring | ATG.05.C02; ATG.10.T01; `index_both_senses`, `index_wave_and_harmonic`, `lattice_wave_and_harmonic`, `index_with_label_zero`, `two_senses_lattice`, `pump_or_comb_lattice`, `comb_total_rate`, `windings_count`, `finite_index_lattice_has_basis`, `comb_reading_summed_round_ring` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T07 | Theorem | a network of conversions among $m$ lines keeps a class modulo $2m+1$; under a stated law of the phases it has as many stable states | ATG.09.T01; `network_two_lines`, `network_three_lines`, `network_two_lines_class`, `networkRows`, `network_class_every_m`, `networkMatrix`, `networkMatrix_rows`, `network_det_every_m`, `stable_states_of_network`, `network_stable_states` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T08 | Theorem | a reading unchanged by the returns of a material of the order $k$ is unchanged by displacements of the phase of a pulse of the turn label $j\ne0$ by multiples of $\gcd(j,k)/k$ | `phase_classes`, `pulse_phase_displacement` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.10.T09 | Theorem | the combinations without charge of two orders of the charges four and six have the turn labels that are multiples of $\gcd(k,3l_4-2l_6)$ | ATG.09.C04; `neutral_labels`, `neutral_label_fixed` | L3 | [Optical conversion in materials](#10-optical-conversion-in-materials) |
| ATG.11.T01 | Theorem | a map is invariant exactly when it factors, uniquely, through the quotient by the generated equivalence | `invariant_iff_factors`, `invariant_constant_of_one_class` | L3 | [Invariant means under transformations](#11-invariant-means-under-transformations) |
| ATG.11.T02 | Theorem | an invariant mean on bounded functions exists exactly when no difference is bounded below by a positive number | `invariant_mean_exists`, `invariant_mean_excludes`, `functional_below_sublinear_vanishing`, `mean_of_no_positive_difference`, `no_mean_of_positive_difference` | L3 | [Invariant means under transformations](#11-invariant-means-under-transformations) |
| ATG.11.T03 | Theorem | one self-map always admits an invariant mean | `invariant_mean_one_generator`, `one_generator_no_positive_difference` | L3 | [Invariant means under transformations](#11-invariant-means-under-transformations) |
| ATG.11.X01 | Counterexample | two collapsing maps admit no common mean; the mean of one map need not be countably additive | `no_mean_two_collapsing_maps`, `no_mean_two_collapsing_maps_bounded`, `no_translation_invariant_probability`, `no_invariant_probability_on_integers` | L3 | [Invariant means under transformations](#11-invariant-means-under-transformations) |
| ATG.11.T04 | Theorem | averaging does not keep products; it does exactly when the averaged quantity does not vary (restates I.17.T04) | I.17.T04; `swap_average_not_multiplicative`, `circle_average_not_multiplicative`, `average_multiplicative_iff_constant`, `no_invariant_character`, `average_of_characters_multiplicative_iff` | L3 | [Invariant means under transformations](#11-invariant-means-under-transformations) |
| ATG.12.D01 | Definition | the tensor space, restrictions and block sums of condition C1 | a definition | NA | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.K01 | Known result | the universal property of the tensor product | Lang (2002) | NA | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.T01 | Theorem | a linear map descends to a quotient of readings exactly when it keeps the subspace the readings do not see; with all local maps a non-zero compatible quotient is faithful | `descends_iff`, `descends_iff_between_formats`, `invariant_under_local_maps`, `coefficients_of_restriction` | L3 | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.T02 | Theorem | at two sites the rank is the only evaluation | `rank_restriction_le`, `rank_identity`, `rank_identity_block`, `rank_normal_form`, `rank_block_sum`, `rank_kronecker_product`, `rank_eq_of_mutual_restriction`, `rank_block_sum_rectangular`, `rank_kronecker_product_rectangular`, `mutual_restriction_with_identity`, `rank_only_evaluation`, `rank_restriction_le_any_field`, `rank_unit_and_zero_any_field`; program Q01 | L3: formal for matrices of any shape over any field are that the rank adds on block sums, multiplies under the Kronecker product and does not increase under restriction, that a matrix and the identity block of the size of its rank are restrictions of each other, that matrices which are restrictions of each other have the same rank, and the uniqueness, for real functions on the matrices of all shapes, and that the unit has the rank one and a zero matrix the rank zero | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.T03 | Theorem | an additive monotone function is linear; a monotone function turning products into sums is a multiple of the logarithm | `additive_monotone_linear`, `log_law` | L3 | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.T04 | Theorem | the soft maximum: its bounds, its rule under a change of scale, its variational form with equality | `soft_ge_max`, `soft_le_max_add`, `soft_scale`, `soft_variational`, `soft_variational_eq` | L3 | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.T05 | Theorem | a value of a shared label of $d$ values that does not decrease in $d$ and adds when the numbers of values multiply is a multiple of $\log d$ | `nat_log_law`, `sharedLabel_eq`, `sharedLabel_product`, `sharedLabel_projection` | L3 | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.12.T06 | Theorem | the law of block sums from repetition and grouping | `nat_log_law`, `soft_variational`, `soft_variational_eq`; program Q01 | L2: the constant and the value of the maximum are formal; the grouping by types and the estimate of the multinomial coefficient are by hand | [Additive values of tensor products](#12-additive-values-of-tensor-products) |
| ATG.13.D01 | Definition | the candidate weight from an invariant mean of directional widths | a definition; the consequences stated with it: `dirWidth_bounded`, `dirWidth_image`, `candidate_weight_consequences`; the two values on the triangle by hand and by program Q01 | NA | [Planar weight and convex perimeter](#13-planar-weight-and-convex-perimeter) |
| ATG.13.T01 | Theorem | in the plane the coefficient is $\pi/2$ and the weight is half the perimeter of the convex hull | `segment_width_integral`; program Q01 | L2: the integral that gives the weight of a segment is formal; the uniqueness of the invariant mean and the formula for a convex polygon are by hand | [Planar weight and convex perimeter](#13-planar-weight-and-convex-perimeter) |
| ATG.13.K01 | Known result | compatible spectral functionals on the plane with the value of shared labels | OpenAI (2026a), Theorems 1.1, 4.2, 5.8, Proposition 3.1 | NA | [Planar weight and convex perimeter](#13-planar-weight-and-convex-perimeter) |
| ATG.13.T02 | Theorem | distances are realized in the plane exactly when the array $B$ is positive semidefinite of rank at most two | `gram_of_points`, `distances_of_gram`, `planar_gram_iff`, `planar_realization_iff` | L3 | [Planar weight and convex perimeter](#13-planar-weight-and-convex-perimeter) |
| ATG.13.X01 | Example | three sites at mutual distance one are planar, four are not | `no_four_unit_points`, `independent_of_unit_gram`, `three_unit_points_gram`, `unit_distance_array_eigenvalues`, `unit_distance_array_posSemidef`, `three_unit_sites_planar`; program Q01 | L3 | [Planar weight and convex perimeter](#13-planar-weight-and-convex-perimeter) |
| ATG.14.K01 | Known result | the height estimate: no simultaneous lowering of the cost at all places of a finite set | OpenAI (2026b), Lemma A.6 | NA | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.T01 | Theorem | the local envelope of the cited functional: subadditivity, bounds, limit, short decompositions | `envelope_limit` | L2: the existence of the limit of a subadditive sequence is formal; the subadditivity, the bounds and the short decompositions are by hand, from three properties of the cited functional | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.C01 | Conditional theorem | the weighted sum of the envelopes minus the geometric value is non-negative | ATG.14.K01; `exists_margin` | L2: the choice of the margin is formal; the grouping of a short decomposition, the contradiction with the cited estimate and the passage from the finite sets of places to all places are by hand | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.K02 | Known result | the envelope is the maximum of additive local functionals; the contribution of shared bits | OpenAI (2026b), Lemmas A.10, A.11 | NA | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.T02 | Theorem | common probability laws exist exactly when the inequality holds on all mixed products | `common_laws_iff`, `common_point_of_support`; program Q02 | L2: the criterion is formal for compact convex sets of vectors of expected values and real non-negative directions; that the laws give such sets, that the support function is the local maximum on the mixed product, and the passage from integer multiplicities to real directions are by hand | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.C02 | Conditional theorem | from the local bound and the global inequality: the finite losses are non-negative and bounded by the height at infinity | `finite_loss_bound`, `local_bound_at_integral_place`, `expected_local_bound`, `finite_loss_bound_all_places` | L3 | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.K03 | Known result | the adelic comparison for one number field, for all algebraic numbers and for every scale; the loss as a function of the scale | OpenAI (2026b), Theorem A.1; OpenAI (2026c), Theorem 1.3, Corollary 2.2; the slopes and losses of the two diagonal matrices by hand, from the formula of ATG.02.T05 | NA | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.14.T03 | Theorem | the rule of the scale keeps the law of block sums, for a width of first degree in the places | `soft_scale`, `block_sum_law_under_scale` | L3 | [Prime losses bounded by the height of a tensor](#14-prime-losses-bounded-by-the-height-of-a-tensor) |
| ATG.15.K01 | Known result | the inequality (D) for a product of shared labels with a norm error and a divisibility error | OpenAI (2026a), Lemmas 7.1, 8.2, Theorem 8.1 | NA | [Stability under errors of norm and divisibility](#15-stability-under-errors-of-norm-and-divisibility) |
| ATG.15.T01 | Theorem | the entropy over the main fraction does not decrease in the two error fractions | `entropy_ratio_deriv`, `entropy_ratio_deriv_nonneg`, `entropy_ratio_monotone`, `margin_for_D`, `entropyBits_eq`, `margin_for_D_base_two` | L3 | [Stability under errors of norm and divisibility](#15-stability-under-errors-of-norm-and-divisibility) |
| ATG.15.C01 | Conditional theorem | from (D) and the bounds of the two correction terms: the two-error estimate | `two_error_from_D`, `entropy_le_log_card` | L2: the inequality is formal from (D), the two bounds and the bound of the entropy; the two bounds are those of the cited work | [Stability under errors of norm and divisibility](#15-stability-under-errors-of-norm-and-divisibility) |
| ATG.15.C02 | Conditional theorem | for powers with both error fractions tending to zero the value per copy is not lowered (a corollary of OpenAI (2026a)) | `asymptotic_lower_bound`, `additive_on_powers` | L2: the limit is formal from the estimate, and so is the value of a power for any value that adds on products; that $\mathcal P$ and $\log_2D$ add on the powers of $Y$ and the last sentence on sums of products of wires, by ATG.12.T04, are by hand | [Stability under errors of norm and divisibility](#15-stability-under-errors-of-norm-and-divisibility) |
| ATG.16.C01 | Conditional theorem | a joint realization of the two principles gives the powers of any admitted tensor; under C2 and C3 with the cited theorems the planar limit and the arithmetic bound hold for it | ATG.01.T02, ATG.01.T04, ATG.12.T05, ATG.13.K01, ATG.14.K03, ATG.15.C01, ATG.15.C02; `powers_of_agreement`, `regroup_power`, `nat_log_law`, `two_error_from_D`, `asymptotic_lower_bound`, `additive_on_powers`, `regroup_keeps_coefficients`, `regroup_keeps_sizes`, `euclidean_norm_tensor_power`, `euclidean_norm_tensor_product`, `coefficients_of_tensor_power`, `regroupTensor`, `regroupTensor_coefficients`, `regroupTensor_power` | L2: the parts named are formal, with the value of a power for a reading that adds on products, that the coefficients are those of the tensor of $n$ copies in the tensor space, the regrouping by sites as a linear isomorphism of the tensor spaces with the coefficients of the regrouped power (ATG.01.T04), that the regrouping of the indices keeps divisibility, largest absolute value and Euclidean norm of the coefficients, and that the Euclidean norm multiplies under tensor products at each embedding; the cited theorems enter as conditions; by hand: that $\mathcal P$ and $\log_2D$ add on the powers of $Y$ (ATG.15.C02), which rests on the cited evaluations | [Planar and arithmetic bounds for each copy of a tensor](#16-planar-and-arithmetic-bounds-for-each-copy-of-a-tensor) |
| ATG.16.P01 | Proposition | the kind of every part: proved here, cited, conditional | the statements of the table | NA | [Planar and arithmetic bounds for each copy of a tensor](#16-planar-and-arithmetic-bounds-for-each-copy-of-a-tensor) |
| ATG.16.P02 | Proposition | what each layer of structure gives and what it needs | the statements of the table | NA | [Planar and arithmetic bounds for each copy of a tensor](#16-planar-and-arithmetic-bounds-for-each-copy-of-a-tensor) |
| ATG.17.T01 | Theorem | a reading that is the decoding of an encoding that intertwines the operation is the decoding of the represented steps (restates IV.02.T01) | IV.02.T01; `transfer_iterate`, `readings_agree_of_compatible`, `readings_agree_iterate` | L3 | [Physical readings kept by a tensor encoding](#17-physical-readings-kept-by-a-tensor-encoding) |
| ATG.17.X01 | Example | a detector of a total: one agreement of outcomes is not a conservation | `detector_of_total` | L3 | [Physical readings kept by a tensor encoding](#17-physical-readings-kept-by-a-tensor-encoding) |
| ATG.17.D01 | Definition | the possible physical interpretations of restriction, place, aggregation and the three scales | a definition; the values for shared information stated after it by hand, from ATG.13.T01 and ATG.15.C02 | NA | [Physical readings kept by a tensor encoding](#17-physical-readings-kept-by-a-tensor-encoding) |
| ATG.17.T02 | Theorem | the loss changes with the representative of a ray; the local gap is unchanged by scalars | `loss_of_multiple`, `gap_scalar_invariant` | L2: the two identities are formal from the rule of scalars; the rule of scalars and the non-negativity of the gap are those of the cited comparison | [Physical readings kept by a tensor encoding](#17-physical-readings-kept-by-a-tensor-encoding) |
| ATG.17.X02 | Example | a rational change of basis changes the gap at the prime five | `gap_example_pos`, `invariant_factors_two_rows`, `invariant_factors_of_example`, `gap_from_exponents`, `loss_of_diag_one_two`, `example_same_schmidt`; program Q02 | L3 | [Physical readings kept by a tensor encoding](#17-physical-readings-kept-by-a-tensor-encoding) |
| ATG.17.X03 | Example | along a sequence of rational rotations that tends to the identity the gap at five stays above a fixed positive bound | `rotation_family_identity`, `rotation_family_five`, `rotation_family_five_not`, `rotation_family_near`, `gap_family_lower`, `gap_example_pos`, `rotation_family_exponents`, `gap_scalar_invariant`, `invariant_factors_two_rows`, `rotation_family_invariant_factors`, `gap_from_exponents`, `loss_of_diag_one_two`; program Q02 | L3 | [Physical readings kept by a tensor encoding](#17-physical-readings-kept-by-a-tensor-encoding) |


## Map of formal statements

For every statement of the paper that names a formal declaration: the module and the full name of each declaration. Where a short name is declared more than once, every declaration is listed. The names of modules are those of the source files of the formal package; the first part of a name (`AbstractPhysics`, `ArithmeticTensor`, `SDGT`, `SDGTEM`, `SDGTQM`, `SDGTS`, `SDGTG`, `Entities`, `PhaseOne`) is the name of a library of that package and has no further meaning. A name that is broken at the end of a line continues on the next line without a space. 

| Statement | Declaration | Module |
|---|---|---|
| ATG.01.X01 | `ArithmeticTensor.idempotent_solutions` | `ArithmeticTensor.ProductRealization` |
| ATG.01.X01 | `ArithmeticTensor.additive_evaluation_vanishes` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T01 | `AbstractPhysics.AbstractStructure.CoreForms.bridge` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| ATG.01.T01 | `AbstractPhysics.AbstractStructure.CoreForms.bridge_source` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| ATG.01.T01 | `AbstractPhysics.AbstractStructure.CoreForms.second_derivative_of_first_order` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| ATG.01.T01 | `ArithmeticTensor.Coverage.bridge_converse` | `ArithmeticTensor.Coverage` |
| ATG.01.T01 | `ArithmeticTensor.Coverage.bridge_converse_not_equal` | `ArithmeticTensor.Coverage` |
| ATG.01.T02 | `ArithmeticTensor.shift_ne_leftMul` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T02 | `ArithmeticTensor.powers_of_agreement` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T02 | `ArithmeticTensor.agreement_iff_powers` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T02 | `ArithmeticTensor.two_step` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T02 | `ArithmeticTensor.two_step_even_odd` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T03 | `ArithmeticTensor.two_step_converse` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T03 | `ArithmeticTensor.two_step_needs_second_value` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T04 | `ArithmeticTensor.tensorPow_succ` | `ArithmeticTensor.Completions` |
| ATG.01.T04 | `ArithmeticTensor.regroup` | `ArithmeticTensor.Completions` |
| ATG.01.T04 | `ArithmeticTensor.regroup_power` | `ArithmeticTensor.Completions` |
| ATG.01.T04 | `ArithmeticTensor.restrict_power` | `ArithmeticTensor.Completions` |
| ATG.01.T04 | `ArithmeticTensor.CoverageCompletion.regroup_keeps_coefficients` | `ArithmeticTensor.CoverageCompletion` |
| ATG.01.T04 | `ArithmeticTensor.CoverageCompletion.regroup_keeps_sizes` | `ArithmeticTensor.CoverageCompletion` |
| ATG.01.T04 | `ArithmeticTensor.CoverageRemainder.coefficients_of_tensor_power` | `ArithmeticTensor.CoverageRemainder` |
| ATG.01.T04 | `ArithmeticTensor.CoverageRemainder.coefficients_of_restriction` | `ArithmeticTensor.CoverageRemainder` |
| ATG.01.T04 | `ArithmeticTensor.CoverageClosing.regroupTensor` | `ArithmeticTensor.CoverageClosing` |
| ATG.01.T04 | `ArithmeticTensor.CoverageClosing.regroupTensor_coefficients` | `ArithmeticTensor.CoverageClosing` |
| ATG.01.T04 | `ArithmeticTensor.CoverageClosing.regroupTensor_pure` | `ArithmeticTensor.CoverageClosing` |
| ATG.01.T04 | `ArithmeticTensor.CoverageClosing.regroupTensor_unique` | `ArithmeticTensor.CoverageClosing` |
| ATG.01.T04 | `ArithmeticTensor.CoverageClosing.regroupTensor_power` | `ArithmeticTensor.CoverageClosing` |
| ATG.01.T04 | `ArithmeticTensor.CoverageClosing.regroupTensor_restriction` | `ArithmeticTensor.CoverageClosing` |
| ATG.01.T05 | `ArithmeticTensor.stepwise_test_iff` | `ArithmeticTensor.ProductRealization` |
| ATG.01.T05 | `ArithmeticTensor.stepwise_test` | `ArithmeticTensor.ProductRealization` |
| ATG.01.X02 | `ArithmeticTensor.identity_kronecker` | `ArithmeticTensor.Supplements` |
| ATG.01.X02 | `ArithmeticTensor.rank_identity` | `ArithmeticTensor.Completions` |
| ATG.01.X02 | `ArithmeticTensor.rank_identity_block` | `ArithmeticTensor.Completions` |
| ATG.01.X02 | `ArithmeticTensor.CoverageCompletion.diagonal_power_rank` | `ArithmeticTensor.CoverageCompletion` |
| ATG.01.X02 | `ArithmeticTensor.CoverageCompletion.loss_of_diag_one_two` | `ArithmeticTensor.CoverageCompletion` |
| ATG.02.T01 | `ArithmeticTensor.scalar_balance` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.T01 | `ArithmeticTensor.scalar_characterization` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.X03 | `ArithmeticTensor.losses_common_zero` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.X03 | `ArithmeticTensor.slopes_determine` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.X03 | `ArithmeticTensor.same_zero_different_slopes` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.X01 | `ArithmeticTensor.changed_normalization` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.X01 | `ArithmeticTensor.CoverageFurther.squared_absolute_value_at_two` | `ArithmeticTensor.CoverageFurther` |
| ATG.02.T02 | `ArithmeticTensor.finitely_generated_iff_integral` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.T03 | `ArithmeticTensor.number_field_product_formula` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.X02 | `ArithmeticTensor.dyadic_not_finitely_generated` | `ArithmeticTensor.Completions` |
| ATG.02.X02 | `ArithmeticTensor.Coverage.dyadic_not_generated_by_finite` | `ArithmeticTensor.Coverage` |
| ATG.02.X02 | `ArithmeticTensor.CoverageFurther.dyadic_rank_one` | `ArithmeticTensor.CoverageFurther` |
| ATG.02.X02 | `ArithmeticTensor.CoverageRemainder.rational_functions_no_prime_of_positive_depth` | `ArithmeticTensor.CoverageRemainder` |
| ATG.02.X02 | `ArithmeticTensor.CoverageClosing.rational_functions_four_structures` | `ArithmeticTensor.CoverageClosing` |
| ATG.02.T04 | `ArithmeticTensor.denominator_size` | `ArithmeticTensor.Supplements` |
| ATG.02.T04 | `ArithmeticTensor.Coverage.least_denominator_size` | `ArithmeticTensor.Coverage` |
| ATG.02.T04 | `ArithmeticTensor.CoverageFurther.unitary_invariant_size` | `ArithmeticTensor.CoverageFurther` |
| ATG.02.T05 | `ArithmeticTensor.mean_log_le_log_mean` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.T05 | `ArithmeticTensor.local_loss_bound` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.T05 | `ArithmeticTensor.matrix_comparison_diagonal` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.02.T05 | `ArithmeticTensor.CoverageCompletion.local_loss_nonneg` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.T01 | `ArithmeticTensor.reading_iterate_of_descent` | `ArithmeticTensor.Cycles` |
| ATG.03.T01 | `ArithmeticTensor.return_repeats_of_descent` | `ArithmeticTensor.Cycles` |
| ATG.03.T01 | `ArithmeticTensor.state_return_of_injective` | `ArithmeticTensor.Cycles` |
| ATG.03.T01 | `ArithmeticTensor.Coverage.distribution_returns` | `ArithmeticTensor.Coverage` |
| ATG.03.T01 | `ArithmeticTensor.CoverageFurther.cyclic_permutation_keeps_uniform` | `ArithmeticTensor.CoverageFurther` |
| ATG.03.T02 | `ArithmeticTensor.monotone_cycle_constant` | `ArithmeticTensor.Cycles` |
| ATG.03.T02 | `ArithmeticTensor.no_cycle_of_strict_increase` | `ArithmeticTensor.Cycles` |
| ATG.03.X01 | `ArithmeticTensor.bipartite_cycle_boundary` | `ArithmeticTensor.Supplements` |
| ATG.03.X01 | `ArithmeticTensor.bipartite_cycle_cancels` | `ArithmeticTensor.Supplements` |
| ATG.03.T03 | `ArithmeticTensor.two_pow_sum_le_three` | `ArithmeticTensor.LevelCurve` |
| ATG.03.T03 | `ArithmeticTensor.level_at_D_nonpos` | `ArithmeticTensor.LevelCurve` |
| ATG.03.T03 | `ArithmeticTensor.level_at_D_neg` | `ArithmeticTensor.Supplements` |
| ATG.03.T03 | `ArithmeticTensor.level_strictMono` | `ArithmeticTensor.LevelCurve` |
| ATG.03.T03 | `ArithmeticTensor.level_pos_far` | `ArithmeticTensor.Supplements` |
| ATG.03.T03 | `ArithmeticTensor.level_root_existsUnique` | `ArithmeticTensor.Supplements` |
| ATG.03.T03 | `ArithmeticTensor.Coverage.level_at_D_eq_zero_iff` | `ArithmeticTensor.Coverage` |
| ATG.03.C04 | `ArithmeticTensor.internal_flows_cancel` | `ArithmeticTensor.Cycles` |
| ATG.03.C04 | `ArithmeticTensor.CoverageCompletion.steady_circulation` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C04 | `ArithmeticTensor.CoverageRemainder.periodic_exchange_no_net_transfer` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C04 | `ArithmeticTensor.CoverageRemainder.no_net_power_when_stores_return` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C04 | `ArithmeticTensor.CoverageRemainder.closed_substance_cycle` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C04 | `ArithmeticTensor.CoverageClosing.rate_of_total_energy` | `ArithmeticTensor.CoverageClosing` |
| ATG.03.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| ATG.03.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_energy_with_reference` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| ATG.03.C01 | `ArithmeticTensor.rest_energy_change` | `ArithmeticTensor.Transfer` |
| ATG.03.C01 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_branch_mass` | `PhaseOne.CoverageCorrespondencesFurther` |
| ATG.03.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_from_readings` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| ATG.03.X02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_level_carries_no_mass` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| ATG.03.X02 | `ArithmeticTensor.CoverageCompletion.periodic_level_constant_inertia` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C05 | `ArithmeticTensor.two_reservoir_example` | `ArithmeticTensor.Cycles` |
| ATG.03.C05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| ATG.03.C05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_eq_zero_iff` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| ATG.03.C05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_ratio` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| ATG.03.C05 | `ArithmeticTensor.Coverage.zero_production_iff_gibbs` | `ArithmeticTensor.Coverage` |
| ATG.03.C05 | `ArithmeticTensor.Coverage.production_is_entropy_rate_minus_heat` | `ArithmeticTensor.Coverage` |
| ATG.03.C05 | `ArithmeticTensor.CoverageFurther.rate_zero_of_periodic` | `ArithmeticTensor.CoverageFurther` |
| ATG.03.C05 | `ArithmeticTensor.CoverageFurther.periodic_distribution_is_gibbs` | `ArithmeticTensor.CoverageFurther` |
| ATG.03.C05 | `PhaseOne.CoverageClassicalFurther.detailed_balance_log_form` | `PhaseOne.CoverageClassicalFurther` |
| ATG.03.C05 | `ArithmeticTensor.CoverageCompletion.exported_entropy_of_cycle` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C05 | `ArithmeticTensor.CoverageCompletion.periodic_distribution_positive` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C05 | `ArithmeticTensor.CoverageCompletion.periodic_distribution_is_equilibrium` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.T09 | `ArithmeticTensor.scale_period_constant` | `ArithmeticTensor.Cycles` |
| ATG.03.T09 | `ArithmeticTensor.scale_period_zero` | `ArithmeticTensor.Cycles` |
| ATG.03.C02 | `ArithmeticTensor.scale_period_constant` | `ArithmeticTensor.Cycles` |
| ATG.03.C02 | `ArithmeticTensor.scale_period_zero` | `ArithmeticTensor.Cycles` |
| ATG.03.C03 | `PhaseOne.pointwise_scale_change` | `PhaseOne.DenseScales` |
| ATG.03.C03 | `PhaseOne.mean_scale_change` | `PhaseOne.DenseScales` |
| ATG.03.T06 | `ArithmeticTensor.density_matrix_phase` | `ArithmeticTensor.Supplements` |
| ATG.03.T06 | `ArithmeticTensor.interference_probability` | `ArithmeticTensor.Supplements` |
| ATG.03.T06 | `ArithmeticTensor.two_component_turn` | `ArithmeticTensor.Cycles` |
| ATG.03.T06 | `ArithmeticTensor.commutator_trivial_iff` | `ArithmeticTensor.Cycles` |
| ATG.03.T07 | `ArithmeticTensor.ring_stationary` | `ArithmeticTensor.Supplements` |
| ATG.03.T07 | `ArithmeticTensor.ring_current` | `ArithmeticTensor.Supplements` |
| ATG.03.T07 | `ArithmeticTensor.ring_relative_entropy` | `ArithmeticTensor.Supplements` |
| ATG.03.T07 | `ArithmeticTensor.path_asymmetry_nonneg` | `ArithmeticTensor.Cycles` |
| ATG.03.T07 | `ArithmeticTensor.hysteresis_area` | `ArithmeticTensor.Cycles` |
| ATG.03.T07 | `ArithmeticTensor.common_period_iff_rational` | `ArithmeticTensor.Cycles` |
| ATG.03.T07 | `ArithmeticTensor.near_returns` | `ArithmeticTensor.Supplements` |
| ATG.03.T07 | `ArithmeticTensor.near_common_returns` | `ArithmeticTensor.Supplements` |
| ATG.03.C06 | `ArithmeticTensor.two_channel_components` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.two_channel_first_order` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.energy_current` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.occupation_quarter_turn` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.occupation_half_turn` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.binary_entropy_symm` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.entropy_quarter_period` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.occupation_least_period` | `ArithmeticTensor.Supplements` |
| ATG.03.C06 | `ArithmeticTensor.entropy_least_period` | `ArithmeticTensor.Supplements` |
| ATG.03.C06 | `ArithmeticTensor.vector_least_period` | `ArithmeticTensor.Supplements` |
| ATG.03.C06 | `ArithmeticTensor.vector_full_turn` | `ArithmeticTensor.Supplements` |
| ATG.03.C06 | `ArithmeticTensor.loss_two_strictMono` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.loss_two_bounds` | `ArithmeticTensor.Transfer` |
| ATG.03.C06 | `ArithmeticTensor.CoverageCompletion.ray_least_period` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C06 | `ArithmeticTensor.CoverageCompletion.loss_of_diag_one_two` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C06 | `ArithmeticTensor.CoverageRemainder.ray_no_earlier_return` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C06 | `ArithmeticTensor.CoverageRemainder.twoChannelState` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C06 | `ArithmeticTensor.CoverageRemainder.two_channel_reduced_states` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C06 | `ArithmeticTensor.CoverageRemainder.two_channel_joint_state_pure` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C06 | `ArithmeticTensor.CoverageClosing.differentiation_ne_multiplication` | `ArithmeticTensor.CoverageClosing` |
| ATG.03.T10 | `ArithmeticTensor.returning_reading_not_state` | `ArithmeticTensor.Observation` |
| ATG.03.T10 | `ArithmeticTensor.no_return_after_increase` | `ArithmeticTensor.Observation` |
| ATG.03.T11 | `ArithmeticTensor.position_from_distances` | `ArithmeticTensor.Observation` |
| ATG.03.T11 | `ArithmeticTensor.signed_area` | `ArithmeticTensor.Observation` |
| ATG.03.X03 | `ArithmeticTensor.locus_examples` | `ArithmeticTensor.Observation` |
| ATG.03.C07 | `ArithmeticTensor.imbalance_and_current` | `ArithmeticTensor.Observation` |
| ATG.03.C07 | `ArithmeticTensor.shared_phase_identity` | `ArithmeticTensor.Observation` |
| ATG.03.C07 | `ArithmeticTensor.shared_phase_residual` | `ArithmeticTensor.Observation` |
| ATG.03.C07 | `ArithmeticTensor.energy_current` | `ArithmeticTensor.Transfer` |
| ATG.03.C07 | `ArithmeticTensor.CoverageCompletion.phase_from_imbalance_and_current` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C08 | `ArithmeticTensor.FurtherDerivations.separate_scales` | `ArithmeticTensor.FurtherDerivations` |
| ATG.03.C08 | `ArithmeticTensor.FurtherDerivations.hidden_part_bound` | `ArithmeticTensor.FurtherDerivations` |
| ATG.03.C08 | `ArithmeticTensor.CoverageCompletion.hidden_part_planar_bound` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C08 | `ArithmeticTensor.CoverageCompletion.two_diagonal_tensors_example` | `ArithmeticTensor.CoverageCompletion` |
| ATG.03.C08 | `ArithmeticTensor.CoverageRemainder.balance_of_additive_value` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C08 | `ArithmeticTensor.CoverageRemainder.hidden_part_bound_of_additive` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C08 | `ArithmeticTensor.CoverageRemainder.diagonal_example_small_and_large_scale` | `ArithmeticTensor.CoverageRemainder` |
| ATG.03.C08 | `ArithmeticTensor.CoverageClosing.loss_of_diagonal_tensor` | `ArithmeticTensor.CoverageClosing` |
| ATG.03.C08 | `ArithmeticTensor.CoverageClosing.loss_of_three_terms` | `ArithmeticTensor.CoverageClosing` |
| ATG.04.T01 | `ArithmeticTensor.Electromagnetism.one_rotation_two_fields` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T01 | `ArithmeticTensor.CoverageCompletion.wave_equation_one_wave_vector` | `ArithmeticTensor.CoverageCompletion` |
| ATG.04.C01 | `ArithmeticTensor.Electromagnetism.source_free_from_rotation` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C01 | `ArithmeticTensor.Electromagnetism.rate_of_first_degree` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C02 | `ArithmeticTensor.occupation_half_turn` | `ArithmeticTensor.Transfer` |
| ATG.04.C02 | `ArithmeticTensor.occupation_least_period` | `ArithmeticTensor.Supplements` |
| ATG.04.C02 | `ArithmeticTensor.vector_least_period` | `ArithmeticTensor.Supplements` |
| ATG.04.C02 | `ArithmeticTensor.CoverageCompletion.standing_wave_energies` | `ArithmeticTensor.CoverageCompletion` |
| ATG.04.C02 | `ArithmeticTensor.CoverageRemainder.standing_wave_energies_between_nodal_planes` | `ArithmeticTensor.CoverageRemainder` |
| ATG.04.C02 | `ArithmeticTensor.CoverageClosing.nodal_planes_iff` | `ArithmeticTensor.CoverageClosing` |
| ATG.04.T02 | `ArithmeticTensor.Electromagnetism.open_chain_equivalent` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T02 | `ArithmeticTensor.Electromagnetism.loop_equivalent_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T02 | `ArithmeticTensor.Electromagnetism.loop_equivalent_mod_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C03 | `ArithmeticTensor.interference_probability` | `ArithmeticTensor.Supplements` |
| ATG.04.C03 | `ArithmeticTensor.Electromagnetism.ring_wave` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C03 | `ArithmeticTensor.Electromagnetism.ring_levels_shift` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T03 | `ArithmeticTensor.Electromagnetism.axial_momentum_density` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C04 | `ArithmeticTensor.Electromagnetism.momentum_and_flux_conserved` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C05 | `ArithmeticTensor.Electromagnetism.full_turn_iff_integer_label` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C05 | `ArithmeticTensor.common_period_iff_rational` | `ArithmeticTensor.Cycles` |
| ATG.04.C05 | `ArithmeticTensor.Electromagnetism.neutral_of_lt_unit` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T04 | `ArithmeticTensor.Electromagnetism.label_no_loss_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T04 | `ArithmeticTensor.Electromagnetism.label_faithful_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T04 | `ArithmeticTensor.Electromagnetism.label_generates_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T04 | `ArithmeticTensor.Electromagnetism.phases_acting_trivially` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T04 | `ArithmeticTensor.scalar_balance` | `ArithmeticTensor.ScalarArithmetic` |
| ATG.04.T04 | `ArithmeticTensor.Electromagnetism.exchange_of_extremes` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T04 | `ArithmeticTensor.Coverage.phases_acting_trivially_int` | `ArithmeticTensor.Coverage` |
| ATG.04.T05 | `ArithmeticTensor.Electromagnetism.trivial_on_all_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T05 | `ArithmeticTensor.Electromagnetism.jointly_faithful_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T05 | `ArithmeticTensor.Coverage.phases_not_told_apart` | `ArithmeticTensor.Coverage` |
| ATG.04.T05 | `ArithmeticTensor.CoverageFurther.exponent_of_gcd_of_labels` | `ArithmeticTensor.CoverageFurther` |
| ATG.04.T05 | `ArithmeticTensor.CoverageFurther.log_gcd_of_labels` | `ArithmeticTensor.CoverageFurther` |
| ATG.04.C08 | `ArithmeticTensor.FurtherDerivations.equal_phases_equal_charges` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C08 | `ArithmeticTensor.FurtherDerivations.loop_product_one` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C08 | `ArithmeticTensor.FurtherDerivations.unit_iff_bounded_denominators` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C08 | `ArithmeticTensor.FurtherDerivations.unit_of_finite_network` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C08 | `ArithmeticTensor.FurtherDerivations.halving_chain_no_unit` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C08 | `ArithmeticTensor.Coverage.charge_rational_along_chain` | `ArithmeticTensor.Coverage` |
| ATG.04.C08 | `ArithmeticTensor.Coverage.largest_unit` | `ArithmeticTensor.Coverage` |
| ATG.04.C08 | `ArithmeticTensor.CoverageFurther.exponent_of_denominator` | `ArithmeticTensor.CoverageFurther` |
| ATG.04.C08 | `ArithmeticTensor.CoverageFurther.log_of_common_denominator` | `ArithmeticTensor.CoverageFurther` |
| ATG.04.C08 | `ArithmeticTensor.CoverageCompletion.neutral_matter_common_unit` | `ArithmeticTensor.CoverageCompletion` |
| ATG.04.C09 | `ArithmeticTensor.FurtherDerivations.drives_from_work` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C09 | `ArithmeticTensor.FurtherDerivations.residual_rate_zero` | `ArithmeticTensor.FurtherDerivations` |
| ATG.04.C06 | `ArithmeticTensor.Electromagnetism.flux_period_loss` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T06 | `ArithmeticTensor.Electromagnetism.returns_after_det` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T06 | `ArithmeticTensor.Electromagnetism.return_multiplicity_dvd` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T06 | `ArithmeticTensor.Electromagnetism.returns_at_once_iff` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.T06 | `ArithmeticTensor.Coverage.denominator_of_form_dvd` | `ArithmeticTensor.Coverage` |
| ATG.04.T06 | `ArithmeticTensor.ChargeArithmetic.prime_of_den` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.04.T06 | `ArithmeticTensor.CoverageFurther.returns_after_abs_det` | `ArithmeticTensor.CoverageFurther` |
| ATG.04.T06 | `ArithmeticTensor.CoverageFurther.counts_integers_at_abs_det` | `ArithmeticTensor.CoverageFurther` |
| ATG.04.C07 | `ArithmeticTensor.Electromagnetism.plateau_conductance` | `ArithmeticTensor.Electromagnetism` |
| ATG.04.C07 | `ArithmeticTensor.ChargeArithmetic.prime_of_den` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.04.C07 | `ArithmeticTensor.CoverageCompletion.charge_carried_after_periods` | `ArithmeticTensor.CoverageCompletion` |
| ATG.04.C07 | `ArithmeticTensor.CoverageRemainder.conductance_of_counts` | `ArithmeticTensor.CoverageRemainder` |
| ATG.04.C07 | `ArithmeticTensor.CoverageRemainder.plateau_conductance_real` | `ArithmeticTensor.CoverageRemainder` |
| ATG.05.D01 | `ArithmeticTensor.CoherentLabels.common_label` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T01 | `ArithmeticTensor.CoherentLabels.residual_phases_iff` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T01 | `ArithmeticTensor.CoherentLabels.common_label` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T01 | `ArithmeticTensor.CoherentLabels.residual_phases_common_label` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T01 | `ArithmeticTensor.Coverage.residual_phases_iff_of_dense` | `ArithmeticTensor.Coverage` |
| ATG.05.T01 | `ArithmeticTensor.CoverageFurther.state_unchanged_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.T01 | `ArithmeticTensor.CoverageFurther.state_unchanged_iff_common_label` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.T05 | `ArithmeticTensor.CoherentLabels.product_coherent` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T05 | `ArithmeticTensor.CoherentLabels.coherent_labels_all_multiples` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T05 | `ArithmeticTensor.CoherentLabels.labels_of_both` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.labelPart_integrand_continuous` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.labelPart_hasLabel` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.labelPart_of_hasLabel` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.labelPart_sub` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.labelPart_norm_le` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.labelPart_mem` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.label_limit_of_local` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.coherent_label_has_local` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.star_hasLabel` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.Coverage.coherent_in_first_iff_dvd` | `ArithmeticTensor.Coverage` |
| ATG.05.T05 | `ArithmeticTensor.CoverageFurther.labelled_sums_union_closed_invariant` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.T05 | `ArithmeticTensor.CoverageFurther.mul_hasLabel` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.T05 | `ArithmeticTensor.CoverageFurther.one_hasLabel` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.T05 | `ArithmeticTensor.CoverageFurther.coherent_labels_multiples_of_common` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.C01 | `ArithmeticTensor.CoherentLabels.exchange_odd_not_coherent` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C01 | `ArithmeticTensor.CoherentLabels.common_label_even` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C01 | `ArithmeticTensor.CoherentLabels.loss_at_two` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C01 | `ArithmeticTensor.Coverage.label_limit_of_local` | `ArithmeticTensor.Coverage` |
| ATG.05.C01 | `ArithmeticTensor.Coverage.label_mean_zero_of_local` | `ArithmeticTensor.Coverage` |
| ATG.05.C01 | `ArithmeticTensor.CoverageFurther.labelled_sums_union_closed_invariant` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.C01 | `ArithmeticTensor.CoverageFurther.no_odd_label_coherent` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.T02 | `ArithmeticTensor.CoherentLabels.losses_grow` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.X01 | `ArithmeticTensor.CoherentLabels.four_then_six` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T03 | `ArithmeticTensor.CoherentLabels.number_of_stages` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C02 | `ArithmeticTensor.CoherentLabels.residual_phases_common_label` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C02 | `ArithmeticTensor.CoherentLabels.three_readings` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C03 | `ArithmeticTensor.CoherentLabels.film_relation` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C03 | `ArithmeticTensor.CoverageFurther.vortex_energy_entropy` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.C03 | `ArithmeticTensor.CoverageFurther.film_relation_log_form` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.C05 | `ArithmeticTensor.FurtherDerivations.line_divisible` | `ArithmeticTensor.FurtherDerivations` |
| ATG.05.C05 | `ArithmeticTensor.FurtherDerivations.certified_label` | `ArithmeticTensor.FurtherDerivations` |
| ATG.05.C05 | `ArithmeticTensor.CoherentLabels.labels_of_both` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C05 | `ArithmeticTensor.CoverageFurther.lines_divisible_gcd` | `ArithmeticTensor.CoverageFurther` |
| ATG.05.C04 | `ArithmeticTensor.CoherentLabels.field_in_coherent_matter` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.C04 | `ArithmeticTensor.CoherentLabels.flux_and_circulation` | `ArithmeticTensor.CoherentLabels` |
| ATG.05.T04 | `ArithmeticTensor.CoherentLabels.winding_constant` | `ArithmeticTensor.CoherentLabels` |
| ATG.06.T01 | `ArithmeticTensor.Formation.stiffness_bound` | `ArithmeticTensor.Formation` |
| ATG.06.C01 | `ArithmeticTensor.Formation.film_temperature_bound` | `ArithmeticTensor.Formation` |
| ATG.06.C01 | `ArithmeticTensor.CoverageFurther.layer_ceiling_log_form` | `ArithmeticTensor.CoverageFurther` |
| ATG.06.C02 | `ArithmeticTensor.Formation.composite_temperature` | `ArithmeticTensor.Formation` |
| ATG.06.C02 | `ArithmeticTensor.CoverageFurther.composite_temperature_log_form` | `ArithmeticTensor.CoverageFurther` |
| ATG.06.C02 | `ArithmeticTensor.CoverageCompletion.composite_temperature_period_form` | `ArithmeticTensor.CoverageCompletion` |
| ATG.06.T02 | `ArithmeticTensor.Formation.formation_iff` | `ArithmeticTensor.Formation` |
| ATG.06.T02 | `ArithmeticTensor.Formation.response_strictMono` | `ArithmeticTensor.Formation` |
| ATG.06.T02 | `ArithmeticTensor.Formation.temperature_unique` | `ArithmeticTensor.Formation` |
| ATG.06.T02 | `ArithmeticTensor.Formation.temperature_bound` | `ArithmeticTensor.Formation` |
| ATG.06.T02 | `ArithmeticTensor.Formation.forms_with_zero_level` | `ArithmeticTensor.Formation` |
| ATG.06.T02 | `ArithmeticTensor.Formation.no_formation_below` | `ArithmeticTensor.Formation` |
| ATG.06.T02 | `ArithmeticTensor.CoverageCompletion.temperature_eq_of_levels_at_zero` | `ArithmeticTensor.CoverageCompletion` |
| ATG.06.C03 | `ArithmeticTensor.Formation.temperature_bound` | `ArithmeticTensor.Formation` |
| ATG.06.C03 | `ArithmeticTensor.Formation.film_temperature_bound` | `ArithmeticTensor.Formation` |
| ATG.06.T03 | `ArithmeticTensor.Formation.deformation_minimum` | `ArithmeticTensor.Formation` |
| ATG.06.T03 | `ArithmeticTensor.Formation.binding` | `ArithmeticTensor.Formation` |
| ATG.06.T03 | `ArithmeticTensor.Formation.full_place_lowest` | `ArithmeticTensor.Formation` |
| ATG.06.T03 | `ArithmeticTensor.Coverage.full_place_attained` | `ArithmeticTensor.Coverage` |
| ATG.06.T03 | `ArithmeticTensor.Coverage.single_carriers_lowest` | `ArithmeticTensor.Coverage` |
| ATG.06.T04 | `ArithmeticTensor.Formation.motion_bound` | `ArithmeticTensor.Formation` |
| ATG.06.T04 | `ArithmeticTensor.Formation.choose_pair_le` | `ArithmeticTensor.Formation` |
| ATG.06.C04 | `ArithmeticTensor.Formation.strong_attraction_bound` | `ArithmeticTensor.Formation` |
| ATG.06.C04 | `ArithmeticTensor.CoverageCompletion.strong_attraction_second_bound` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.T01 | `ArithmeticTensor.TurnLabels.pieces_two` | `ArithmeticTensor.TurnLabels` |
| ATG.07.T01 | `ArithmeticTensor.LightSenses.piece_unique` | `ArithmeticTensor.LightSenses` |
| ATG.07.T01 | `ArithmeticTensor.TurnLabels.piece_nonempty` | `ArithmeticTensor.TurnLabels` |
| ATG.07.T01 | `ArithmeticTensor.TurnLabels.piece_direction` | `ArithmeticTensor.TurnLabels` |
| ATG.07.T01 | `ArithmeticTensor.TurnLabels.piece_closes` | `ArithmeticTensor.TurnLabels` |
| ATG.07.T01 | `ArithmeticTensor.TurnLabels.pieces_prime_by_prime` | `ArithmeticTensor.TurnLabels` |
| ATG.07.T01 | `ArithmeticTensor.TurnLabels.up_to_sign` | `ArithmeticTensor.TurnLabels` |
| ATG.07.T01 | `ArithmeticTensor.CoverageFurther.turnFactor_eq_one_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T01 | `ArithmeticTensor.CoverageFurther.piece_connected` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T01 | `ArithmeticTensor.CoverageFurther.exponent_of_gcd_of_labels` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T01 | `ArithmeticTensor.CoverageCompletion.piece_closes_first_at_one` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.T01 | `ArithmeticTensor.CoverageCompletion.changed_at_most_by_sign_iff` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.T02 | `ArithmeticTensor.ManyLabels.unchanged_iff_lattice` | `ArithmeticTensor.ManyLabels` |
| ATG.07.T02 | `ArithmeticTensor.ManyLabels.same_lattice` | `ArithmeticTensor.ManyLabels` |
| ATG.07.T02 | `ArithmeticTensor.ManyLabels.up_to_phase_iff` | `ArithmeticTensor.ManyLabels` |
| ATG.07.T02 | `ArithmeticTensor.ManyLabels.named_return` | `ArithmeticTensor.ManyLabels` |
| ATG.07.T02 | `ArithmeticTensor.ManyLabels.one_turn_common_label` | `ArithmeticTensor.ManyLabels` |
| ATG.07.T02 | `ArithmeticTensor.ManyLabels.label_is_count` | `ArithmeticTensor.ManyLabels` |
| ATG.07.T02 | `ArithmeticTensor.Coverage.parts_of_distinct_labels_independent` | `ArithmeticTensor.Coverage` |
| ATG.07.T02 | `ArithmeticTensor.Coverage.sum_unchanged_iff_each_part` | `ArithmeticTensor.Coverage` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.turnFactor` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.turnFactor_eq_one_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.exists_turnFactor_ne` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.body_unchanged_iff_lattice` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.body_unchanged_up_to_phase_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.body_unchanged_iff_lattice_hasSum` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageFurther.body_unchanged_up_to_phase_iff_hasSum` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T02 | `ArithmeticTensor.CoverageCompletion.composite_has_sum_of_labels` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.labels_two` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.labels_three` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.label_of_full_turn` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.no_part_of_label_zero` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.part_label` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.two_parts` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.label_of_partial_turn` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.rest_label` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.sense_label` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.three_parts` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.rest_idem` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.rest_of_sense` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.cross_cube` | `ArithmeticTensor.LightSenses` |
| ATG.07.T03 | `ArithmeticTensor.LightSenses.along_label_zero` | `ArithmeticTensor.LightSenses` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.two_from_quarter_turn` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.three_from_third_turn` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.third_turn_cube` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.three_whole_in_square` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.two_whole_in_triangle` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.LightSenses.orders_of_traces` | `ArithmeticTensor.LightSenses` |
| ATG.07.T04 | `ArithmeticTensor.LightSenses.cube_mod_three` | `ArithmeticTensor.LightSenses` |
| ATG.07.T04 | `ArithmeticTensor.LightSenses.six_dvd_cube_sub` | `ArithmeticTensor.LightSenses` |
| ATG.07.T04 | `ArithmeticTensor.LightSenses.five_consecutive` | `ArithmeticTensor.LightSenses` |
| ATG.07.T04 | `ArithmeticTensor.LightSenses.labels_residues` | `ArithmeticTensor.LightSenses` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.square_mod_24` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.PrimesTwoThree.six_classes` | `ArithmeticTensor.PrimesTwoThree` |
| ATG.07.T04 | `ArithmeticTensor.Coverage.orders_are_least` | `ArithmeticTensor.Coverage` |
| ATG.07.T04 | `ArithmeticTensor.Coverage.finite_order_orders` | `ArithmeticTensor.Coverage` |
| ATG.07.T04 | `ArithmeticTensor.CoverageFurther.three_changes_det_one` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T04 | `ArithmeticTensor.CoverageFurther.labels_complete_residues` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.T04 | `ArithmeticTensor.CoverageFurther.labels_incongruent_mod_three` | `ArithmeticTensor.CoverageFurther` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.H_motion` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.K_motion` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.J_motion` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.hasDerivAt_H` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.hasDerivAt_K` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.HK_commute` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.HJ_commute` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.KJ_commute` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.quadric` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.H_turns` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.K_turns` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.J_turns` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.ScaleModel.full_circle` | `ArithmeticTensor.ScaleModel` |
| ATG.07.C01 | `ArithmeticTensor.CoverageCompletion.joint_form_in_scale_coordinate` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.C01 | `ArithmeticTensor.CoverageCompletion.hasDerivAt_remaining_components` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.C01 | `ArithmeticTensor.CoverageCompletion.U_V_unchanged_under_place_turn` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.C01 | `ArithmeticTensor.CoverageCompletion.planes_no_common_direction` | `ArithmeticTensor.CoverageCompletion` |
| ATG.07.C01 | `ArithmeticTensor.CoverageRemainder.rate_of_form_along_field` | `ArithmeticTensor.CoverageRemainder` |
| ATG.07.C01 | `ArithmeticTensor.CoverageRemainder.three_fields_are_motions` | `ArithmeticTensor.CoverageRemainder` |
| ATG.07.C01 | `ArithmeticTensor.CoverageRemainder.rotation_of_rates` | `ArithmeticTensor.CoverageRemainder` |
| ATG.07.C01 | `ArithmeticTensor.CoverageRemainder.rotation_moves_before_full_circle` | `ArithmeticTensor.CoverageRemainder` |
| ATG.07.C01 | `ArithmeticTensor.CoverageRemainder.turns_none_before_full_circle` | `ArithmeticTensor.CoverageRemainder` |
| ATG.07.C01 | `ArithmeticTensor.CoverageClosing.rates_are_derivatives_along_motion` | `ArithmeticTensor.CoverageClosing` |
| ATG.07.C01 | `ArithmeticTensor.CoverageClosing.rotation_of_rates_on` | `ArithmeticTensor.CoverageClosing` |
| ATG.07.C01 | `ArithmeticTensor.CoverageClosing.time_scale_turn_is_rotation` | `ArithmeticTensor.CoverageClosing` |
| ATG.07.C01 | `ArithmeticTensor.CoverageClosing.place_scale_turn_is_rotation` | `ArithmeticTensor.CoverageClosing` |
| ATG.07.C01 | `ArithmeticTensor.CoverageClosing.place_turn_is_rotation` | `ArithmeticTensor.CoverageClosing` |
| ATG.07.C01 | `ArithmeticTensor.CoverageClosing.six_coordinates_fix_point` | `ArithmeticTensor.CoverageClosing` |
| ATG.08.T01 | `ArithmeticTensor.DifferenceLaw.face_antisymm` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.T01 | `ArithmeticTensor.DifferenceLaw.boundary_of_boundary` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.T01 | `ArithmeticTensor.DifferenceLaw.unchanged_by_labels` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.T01 | `ArithmeticTensor.DifferenceLaw.source_kept` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.T01 | `ArithmeticTensor.DifferenceLaw.count_of_faces` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.C01 | `ArithmeticTensor.LightLabels.three_rates` | `ArithmeticTensor.LightLabels` |
| ATG.08.C01 | `ArithmeticTensor.LightLabels.triples_plus` | `ArithmeticTensor.LightLabels` |
| ATG.08.C01 | `ArithmeticTensor.LightLabels.triples_iff` | `ArithmeticTensor.LightLabels` |
| ATG.08.C01 | `ArithmeticTensor.LightLabels.no_label_below_two` | `ArithmeticTensor.LightLabels` |
| ATG.08.C01 | `ArithmeticTensor.LightLabels.parity_of_triples` | `ArithmeticTensor.LightLabels` |
| ATG.08.C01 | `ArithmeticTensor.LightLabels.count_of_label` | `ArithmeticTensor.LightLabels` |
| ATG.08.T02 | `ArithmeticTensor.LightLabels.lattice_index_two` | `ArithmeticTensor.LightLabels` |
| ATG.08.T02 | `ArithmeticTensor.LightLabels.parity_of_triples` | `ArithmeticTensor.LightLabels` |
| ATG.08.T02 | `ArithmeticTensor.LightLabels.triples_iff` | `ArithmeticTensor.LightLabels` |
| ATG.08.T02 | `ArithmeticTensor.Coverage.occurring_triples_index_two` | `ArithmeticTensor.Coverage` |
| ATG.08.C02 | `ArithmeticTensor.LightLabels.least_size` | `ArithmeticTensor.LightLabels` |
| ATG.08.C02 | `ArithmeticTensor.Coverage.least_size_of_parts` | `ArithmeticTensor.Coverage` |
| ATG.08.C02 | `ArithmeticTensor.CoverageFurther.least_size_of_parts_tsum` | `ArithmeticTensor.CoverageFurther` |
| ATG.08.C03 | `ArithmeticTensor.LightLabels.product_bodies` | `ArithmeticTensor.LightLabels` |
| ATG.08.C03 | `ArithmeticTensor.TurnLabels.up_to_sign` | `ArithmeticTensor.TurnLabels` |
| ATG.08.C03 | `ArithmeticTensor.TurnLabels.pieces_two` | `ArithmeticTensor.TurnLabels` |
| ATG.08.T03 | `ArithmeticTensor.LightLabels.displacement_from_two_sizes` | `ArithmeticTensor.LightLabels` |
| ATG.08.T03 | `ArithmeticTensor.LightLabels.near_the_centre` | `ArithmeticTensor.LightLabels` |
| ATG.08.T03 | `ArithmeticTensor.CoverageFurther.displacement_limit` | `ArithmeticTensor.CoverageFurther` |
| ATG.08.T03 | `ArithmeticTensor.CoverageCompletion.near_the_centre_components` | `ArithmeticTensor.CoverageCompletion` |
| ATG.08.T04 | `ArithmeticTensor.LightSenses.square_labels` | `ArithmeticTensor.LightSenses` |
| ATG.08.T04 | `ArithmeticTensor.LightSenses.zero_label_twice` | `ArithmeticTensor.LightSenses` |
| ATG.08.T04 | `ArithmeticTensor.LightSenses.square_even` | `ArithmeticTensor.LightSenses` |
| ATG.08.T04 | `ArithmeticTensor.LightSenses.odd_kind_full_turn` | `ArithmeticTensor.LightSenses` |
| ATG.08.T04 | `ArithmeticTensor.LightSenses.square_full_turn` | `ArithmeticTensor.LightSenses` |
| ATG.08.C04 | `ArithmeticTensor.LightSenses.along_label_zero` | `ArithmeticTensor.LightSenses` |
| ATG.08.C04 | `ArithmeticTensor.LightSenses.third_direction` | `ArithmeticTensor.LightSenses` |
| ATG.08.C04 | `ArithmeticTensor.LightSenses.share_along_place` | `ArithmeticTensor.LightSenses` |
| ATG.08.C04 | `ArithmeticTensor.DifferenceLaw.across_rate` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.C04 | `ArithmeticTensor.DifferenceLaw.along_rate` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.C04 | `ArithmeticTensor.DifferenceLaw.three_parts_same_rate` | `ArithmeticTensor.DifferenceLaw` |
| ATG.08.C04 | `ArithmeticTensor.CoverageCompletion.closed_scale_third_part` | `ArithmeticTensor.CoverageCompletion` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.turn_of_label` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.odd_order_no_label` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.even_order_lowest` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.order_energy` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.interaction_of_labels` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.potential_pos` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.equal_labels_repel` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.even_mode_no_stiffness` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.modes_decreasing` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.far_only_the_label` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.free_variable_attracts` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.stiffness_of_open_links` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.ChargeAcrossScales.potential_nonneg` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C01 | `ArithmeticTensor.Coverage.links_quadratic_form` | `ArithmeticTensor.Coverage` |
| ATG.09.C01 | `ArithmeticTensor.Coverage.open_connected_links_positive` | `ArithmeticTensor.Coverage` |
| ATG.09.C01 | `ArithmeticTensor.Coverage.closed_links_kernel_constant` | `ArithmeticTensor.Coverage` |
| ATG.09.C01 | `ArithmeticTensor.CoverageFurther.linksMatrix` | `ArithmeticTensor.CoverageFurther` |
| ATG.09.C01 | `ArithmeticTensor.CoverageFurther.links_matrix_row_sums` | `ArithmeticTensor.CoverageFurther` |
| ATG.09.C01 | `ArithmeticTensor.CoverageFurther.links_matrix_positive` | `ArithmeticTensor.CoverageFurther` |
| ATG.09.C01 | `ArithmeticTensor.CoverageFurther.closed_scale_constant_mode` | `ArithmeticTensor.CoverageFurther` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.block_energy_nonneg` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.two_charges` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.equal_cost_opposite_gain` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.pairing_integral` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.den_dvd_det` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.prime_of_den` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.order_of_group` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.total_kept` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T01 | `ArithmeticTensor.ChargeArithmetic.parity_kept` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.T02 | `ArithmeticTensor.Conversion.cost_split` | `ArithmeticTensor.Conversion` |
| ATG.09.T02 | `ArithmeticTensor.Conversion.equal_division_least` | `ArithmeticTensor.Conversion` |
| ATG.09.T02 | `ArithmeticTensor.Conversion.whole_channels` | `ArithmeticTensor.Conversion` |
| ATG.09.C02 | `ArithmeticTensor.ChargeArithmetic.inverse_distance` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.C02 | `ArithmeticTensor.ChargeArithmetic.scales_that_act` | `ArithmeticTensor.ChargeArithmetic` |
| ATG.09.C02 | `ArithmeticTensor.ChargeAcrossScales.even_labels_sum` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C02 | `ArithmeticTensor.ChargeAcrossScales.odd_labels_sum` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.unit_reading` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.two_scales` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.three_scales` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.readings_sum_zero` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.reading_multiple` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.readings_whole_iff` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.unit_product` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.ScaleShares.contrast_pairing` | `ArithmeticTensor.ScaleShares` |
| ATG.09.T03 | `ArithmeticTensor.PrimeThree.whole_charge_iff` | `ArithmeticTensor.PrimeThree` |
| ATG.09.T03 | `ArithmeticTensor.PrimeThree.whole_charge_rat` | `ArithmeticTensor.PrimeThree` |
| ATG.09.C03 | `ArithmeticTensor.ScaleShares.readings_sum_zero` | `ArithmeticTensor.ScaleShares` |
| ATG.09.C03 | `ArithmeticTensor.ChargeAcrossScales.far_only_the_constant` | `ArithmeticTensor.ChargeAcrossScales` |
| ATG.09.C04 | `ArithmeticTensor.Conversion.pair_from_light` | `ArithmeticTensor.Conversion` |
| ATG.09.C04 | `ArithmeticTensor.Conversion.net_number_general` | `ArithmeticTensor.Conversion` |
| ATG.09.C04 | `ArithmeticTensor.Conversion.net_number_six` | `ArithmeticTensor.Conversion` |
| ATG.09.C04 | `ArithmeticTensor.Conversion.net_number_six_with_units` | `ArithmeticTensor.Conversion` |
| ATG.09.C04 | `ArithmeticTensor.Conversion.free_order_counts_nothing` | `ArithmeticTensor.Conversion` |
| ATG.09.C04 | `ArithmeticTensor.Coverage.parts_parity_of_net_number` | `ArithmeticTensor.Coverage` |
| ATG.09.C04 | `ArithmeticTensor.CoverageFurther.conversion_of_light_counts` | `ArithmeticTensor.CoverageFurther` |
| ATG.09.C04 | `ArithmeticTensor.CoverageFurther.least_conversion_into_charge` | `ArithmeticTensor.CoverageFurther` |
| ATG.09.C04 | `ArithmeticTensor.CoverageCompletion.net_number_three_with_neutral` | `ArithmeticTensor.CoverageCompletion` |
| ATG.09.C04 | `ArithmeticTensor.CoverageCompletion.net_number_six_without_other_parts` | `ArithmeticTensor.CoverageCompletion` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.closed_path_half_turn` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.triangle_not_half_turn` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.square_not_third_turn` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.no_signs_on_triangle` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.signs_on_square` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.soft_mode_three` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.square_second_even` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.square_second_odd` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.window_square` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.square_steps_of_two` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.triangle_second` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.one_sublattice_bound` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.no_window_below_third` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.above_two_thirds_even` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.C05 | `ArithmeticTensor.LatticeLabels.above_two_thirds_odd` | `ArithmeticTensor.LatticeLabels` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.overlap_poly` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.overlap_deriv` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.overlap_deriv2` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.weight_of_inverse_distance` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.covariant_weight` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.any_shape_inverse_distance` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ScaleKernels.kernel_deriv2` | `ArithmeticTensor.ScaleKernels` |
| ATG.09.T04 | `ArithmeticTensor.ScaleKernels.weight_of_mode` | `ArithmeticTensor.ScaleKernels` |
| ATG.09.T04 | `ArithmeticTensor.ScaleKernels.weight_positive` | `ArithmeticTensor.ScaleKernels` |
| ATG.09.T04 | `ArithmeticTensor.ScaleKernels.double_cover` | `ArithmeticTensor.ScaleKernels` |
| ATG.09.T04 | `ArithmeticTensor.ScaleKernels.opposite_not_convex` | `ArithmeticTensor.ScaleKernels` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.count_mode_deriv` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.count_mode_deriv2` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.count_wave` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.step_motion` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.factor_not_periodic` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.step_fixes_places_iff` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.fibre_motion` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ScaleKernels.two_returns_constant` | `ArithmeticTensor.ScaleKernels` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.log_steps_independent` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.ThreeScales.weighted_response_exact` | `ArithmeticTensor.ThreeScales` |
| ATG.09.T04 | `ArithmeticTensor.CoverageCompletion.closed_scale_laws_as_sums` | `ArithmeticTensor.CoverageCompletion` |
| ATG.09.T04 | `ArithmeticTensor.CoverageCompletion.double_length_law` | `ArithmeticTensor.CoverageCompletion` |
| ATG.09.T04 | `ArithmeticTensor.CoverageCompletion.log_ratio_of_primes_irrational` | `ArithmeticTensor.CoverageCompletion` |
| ATG.09.T04 | `ArithmeticTensor.CoverageRemainder.sum_over_blocks_convex` | `ArithmeticTensor.CoverageRemainder` |
| ATG.09.T04 | `ArithmeticTensor.CoverageRemainder.common_volume_convex` | `ArithmeticTensor.CoverageRemainder` |
| ATG.09.T04 | `ArithmeticTensor.CoverageRemainder.opposite_law_no_sum_over_blocks` | `ArithmeticTensor.CoverageRemainder` |
| ATG.09.T04 | `ArithmeticTensor.CoverageClosing.opposite_law_unit_of_length` | `ArithmeticTensor.CoverageClosing` |
| ATG.09.T04 | `ArithmeticTensor.CoverageClosing.common_volume_scaling` | `ArithmeticTensor.CoverageClosing` |
| ATG.09.T04 | `ArithmeticTensor.CoverageClosing.term_of_two_charges_scaling` | `ArithmeticTensor.CoverageClosing` |
| ATG.09.T04 | `ArithmeticTensor.CoverageClosing.inverse_factor_law` | `ArithmeticTensor.CoverageClosing` |
| ATG.09.T04 | `ArithmeticTensor.CoverageClosing.mode_weights_add` | `ArithmeticTensor.CoverageClosing` |
| ATG.09.T04 | `ArithmeticTensor.CoverageClosing.mode_weights_summable` | `ArithmeticTensor.CoverageClosing` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.field_form` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.square_threshold` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.square_excess` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.square_excess_general` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.gain_eq` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.triangle_threshold` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.triangle_at_threshold` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.triangle_local` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.triangle_squares` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.triangle_excess_nonneg` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.large_pair` | `ArithmeticTensor.CollectiveMotion` |
| ATG.09.C06 | `ArithmeticTensor.MovingCarriers.levels_in_pairs` | `ArithmeticTensor.MovingCarriers` |
| ATG.09.C06 | `ArithmeticTensor.MovingCarriers.trace_cube_odd` | `ArithmeticTensor.MovingCarriers` |
| ATG.09.C06 | `ArithmeticTensor.MovingCarriers.cube_sum_three` | `ArithmeticTensor.MovingCarriers` |
| ATG.09.C06 | `ArithmeticTensor.LightMaterialsProblems.cubic_invariant_only_three` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.09.C06 | `ArithmeticTensor.LightMaterialsProblems.sudden_onset` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.09.C06 | `ArithmeticTensor.LightMaterialsProblems.no_order_above` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.09.C06 | `ArithmeticTensor.LightMaterialsProblems.gradual_without_cubic` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.09.C06 | `ArithmeticTensor.CollectiveMotion.quartic_form_threshold` | `ArithmeticTensor.CollectiveMotion` |
| ATG.10.D01 | `ArithmeticTensor.CoverageCompletion.lattice_eq_labels_unchanged_by_returns` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.allowed_iff_quotient` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.allowed_symm` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.allowed_trans` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.allowed_add` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.allowed_nsmul` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.prime_by_prime` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T01 | `ArithmeticTensor.LightInMaterials.prime_by_prime_six` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.Chapter17Lemmas.two_coordinates` | `ArithmeticTensor.Chapter17Lemmas` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.rule_two` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.rule_three` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.rule_four` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.rule_six` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.second_harmonic_three_fold` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.third_harmonic_three_fold` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.sense_four` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.sense_six` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.crystal_orders_units` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightInMaterials.five_has_other_units` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T02 | `ArithmeticTensor.LightMaterialsProblems2.least_order_is_label` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.C01 | `ArithmeticTensor.LightInMaterials.outputs_of_pump` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.C01 | `ArithmeticTensor.LightInMaterials.kept_by_both` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.C01 | `ArithmeticTensor.Chapter17Lemmas.pump_or_comb_lattice` | `ArithmeticTensor.Chapter17Lemmas` |
| ATG.10.C01 | `ArithmeticTensor.LightMaterialsProblems.mean_field_iff` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.10.C01 | `ArithmeticTensor.LightMaterialsProblems.mean_field_other_sense` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.10.C01 | `ArithmeticTensor.LightMaterialsProblems.pairs_even_order` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.10.C01 | `ArithmeticTensor.LightMaterialsProblems2.least_order_is_label` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.C01 | `ArithmeticTensor.Coverage.three_fold_orders` | `ArithmeticTensor.Coverage` |
| ATG.10.C01 | `ArithmeticTensor.CoverageFurther.positive_order_exists_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.10.C01 | `ArithmeticTensor.CoverageFurther.pump_material_lattice_index` | `ArithmeticTensor.CoverageFurther` |
| ATG.10.C01 | `ArithmeticTensor.CoverageFurther.least_order_permitted` | `ArithmeticTensor.CoverageFurther` |
| ATG.10.C01 | `ArithmeticTensor.CoverageCompletion.labels_trivial_on_common_returns` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C01 | `ArithmeticTensor.CoverageRemainder.state_unchanged_iff_coherent_labels` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C01 | `ArithmeticTensor.CoverageRemainder.coherent_labels_of_output` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.T03 | `ArithmeticTensor.LightMaterialsProblems.defect_turn` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.10.T03 | `ArithmeticTensor.CoverageCompletion.defect_returns` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T03 | `ArithmeticTensor.CoverageCompletion.defect_total_labels` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.screw_lattice` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.screw_is_shear` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.rotoreflection_even` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.rotoreflection_odd` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.bicircular_lattice` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.bicircular_in_material` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.LightInMaterials.bicircular_cases` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T04 | `ArithmeticTensor.CoverageCompletion.lattice_of_operation` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T04 | `ArithmeticTensor.CoverageRemainder.operation_characters` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.T05 | `ArithmeticTensor.Chapter17Lemmas.differences_of_multiple` | `ArithmeticTensor.Chapter17Lemmas` |
| ATG.10.T05 | `ArithmeticTensor.LightMaterialsProblems2.multiple_of_body` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T05 | `ArithmeticTensor.LightInMaterials.harmonic_map_bijective_iff` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T05 | `ArithmeticTensor.Coverage.composite_differences_example` | `ArithmeticTensor.Coverage` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.rates_matched` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.cube_integer` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.cubic_mismatch` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.mismatch_is_label` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.Chapter17Lemmas.closed_under_inverse` | `ArithmeticTensor.Chapter17Lemmas` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.golden_integer` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.silver_integer` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.ScaleStepCascade.golden_fifth` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C02 | `ArithmeticTensor.Chapter17Lemmas.cubic_general` | `ArithmeticTensor.Chapter17Lemmas` |
| ATG.10.C02 | `ArithmeticTensor.CoverageCompletion.stepInteger` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C02 | `ArithmeticTensor.CoverageCompletion.step_integer_powers` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C02 | `ArithmeticTensor.CoverageCompletion.odd_power_mismatch` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C02 | `ArithmeticTensor.CoverageCompletion.mismatch_is_label_every_step` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C02 | `ArithmeticTensor.CoverageCompletion.closed_labels_rank` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C03 | `ArithmeticTensor.ScaleStepCascade.conjugate_step` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C03 | `ArithmeticTensor.ScaleStepCascade.conjugate_small` | `ArithmeticTensor.ScaleStepCascade` |
| ATG.10.C03 | `ArithmeticTensor.CoverageCompletion.strength_along_cascade` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C03 | `ArithmeticTensor.CoverageCompletion.steps_within_bound` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C03 | `ArithmeticTensor.CoverageRemainder.conjugate_of_label` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C03 | `ArithmeticTensor.CoverageRemainder.strength_downward_tendsto_zero` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C03 | `ArithmeticTensor.CoverageRemainder.window_strength_limits` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C03 | `ArithmeticTensor.CoverageClosing.window_strength_limits_complex_conjugates` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.C03 | `ArithmeticTensor.CoverageClosing.window_strength_limits_number_field` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.C04 | `ArithmeticTensor.LightMaterialsProblems.golden_norm_ne_zero` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.10.C04 | `ArithmeticTensor.LightMaterialsProblems.golden_norm_ge_one` | `ArithmeticTensor.LightMaterialsProblems` |
| ATG.10.C04 | `ArithmeticTensor.CoverageCompletion.silver_norm_ge_one` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C04 | `ArithmeticTensor.CoverageCompletion.two_lines_bound` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C04 | `ArithmeticTensor.CoverageRemainder.two_lines_bound_with_label_zero` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C04 | `ArithmeticTensor.CoverageClosing.golden_two_lines_infimum` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.C04 | `ArithmeticTensor.CoverageClosing.silver_two_lines_infimum` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.C05 | `ArithmeticTensor.PrimeScaleDirections.geometric_sum` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C05 | `ArithmeticTensor.PrimeScaleDirections.amplitude_odd` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C05 | `ArithmeticTensor.PrimeScaleDirections.amplitude_even` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C05 | `ArithmeticTensor.PrimeScaleDirections.share` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C06 | `ArithmeticTensor.PrimeScaleDirections.doubling_label` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C06 | `ArithmeticTensor.PrimeScaleDirections.tripling_label` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C06 | `ArithmeticTensor.PrimeScaleDirections.sum_label` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C06 | `ArithmeticTensor.PrimeScaleDirections.mismatch_path_independent` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C06 | `ArithmeticTensor.PrimeScaleDirections.never_meet` | `ArithmeticTensor.PrimeScaleDirections` |
| ATG.10.C06 | `ArithmeticTensor.CoverageCompletion.mismatch_along_path` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C06 | `ArithmeticTensor.CoverageCompletion.step_labels_both_signs` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C06 | `ArithmeticTensor.CoverageCompletion.strengths_on_lattice_of_steps` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.C06 | `ArithmeticTensor.CoverageRemainder.strength_step_every_label` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C06 | `ArithmeticTensor.CoverageRemainder.rates_close_strengths_not` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.C06 | `ArithmeticTensor.CoverageClosing.rate_determines_steps` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.C06 | `ArithmeticTensor.CoverageClosing.strength_function_exists` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.C06 | `ArithmeticTensor.CoverageClosing.strength_continuous_at_no_rate` | `ArithmeticTensor.CoverageClosing` |
| ATG.10.T06 | `ArithmeticTensor.LightMaterialsProblems2.index_both_senses` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T06 | `ArithmeticTensor.LightMaterialsProblems2.index_wave_and_harmonic` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T06 | `ArithmeticTensor.LightMaterialsProblems2.lattice_wave_and_harmonic` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T06 | `ArithmeticTensor.LightMaterialsProblems2.index_with_label_zero` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T06 | `ArithmeticTensor.LightInMaterials.two_senses_lattice` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T06 | `ArithmeticTensor.Chapter17Lemmas.pump_or_comb_lattice` | `ArithmeticTensor.Chapter17Lemmas` |
| ATG.10.T06 | `ArithmeticTensor.LightInMaterials.comb_total_rate` | `ArithmeticTensor.LightInMaterials` |
| ATG.10.T06 | `ArithmeticTensor.CoverageCompletion.windings_count` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T06 | `ArithmeticTensor.CoverageRemainder.finite_index_lattice_has_basis` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.T06 | `ArithmeticTensor.CoverageRemainder.comb_reading_summed_round_ring` | `ArithmeticTensor.CoverageRemainder` |
| ATG.10.T07 | `ArithmeticTensor.LightMaterialsProblems2.network_two_lines` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T07 | `ArithmeticTensor.LightMaterialsProblems2.network_three_lines` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T07 | `ArithmeticTensor.LightMaterialsProblems2.network_two_lines_class` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T07 | `ArithmeticTensor.CoverageFurther.networkRows` | `ArithmeticTensor.CoverageFurther` |
| ATG.10.T07 | `ArithmeticTensor.CoverageFurther.network_class_every_m` | `ArithmeticTensor.CoverageFurther` |
| ATG.10.T07 | `ArithmeticTensor.CoverageCompletion.networkMatrix` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T07 | `ArithmeticTensor.CoverageCompletion.networkMatrix_rows` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T07 | `ArithmeticTensor.CoverageCompletion.network_det_every_m` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T07 | `ArithmeticTensor.CoverageCompletion.stable_states_of_network` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T07 | `ArithmeticTensor.CoverageCompletion.network_stable_states` | `ArithmeticTensor.CoverageCompletion` |
| ATG.10.T08 | `ArithmeticTensor.LightMaterialsProblems2.phase_classes` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T08 | `ArithmeticTensor.CoverageFurther.pulse_phase_displacement` | `ArithmeticTensor.CoverageFurther` |
| ATG.10.T09 | `ArithmeticTensor.LightMaterialsProblems2.neutral_labels` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.10.T09 | `ArithmeticTensor.LightMaterialsProblems2.neutral_label_fixed` | `ArithmeticTensor.LightMaterialsProblems2` |
| ATG.11.T01 | `ArithmeticTensor.invariant_iff_factors` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.T01 | `ArithmeticTensor.invariant_constant_of_one_class` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.T02 | `ArithmeticTensor.invariant_mean_exists` | `ArithmeticTensor.InvariantMean` |
| ATG.11.T02 | `ArithmeticTensor.invariant_mean_excludes` | `ArithmeticTensor.InvariantMean` |
| ATG.11.T02 | `ArithmeticTensor.functional_below_sublinear_vanishing` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.T02 | `ArithmeticTensor.mean_of_no_positive_difference` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.T02 | `ArithmeticTensor.no_mean_of_positive_difference` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.T03 | `ArithmeticTensor.invariant_mean_one_generator` | `ArithmeticTensor.InvariantMean` |
| ATG.11.T03 | `ArithmeticTensor.one_generator_no_positive_difference` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.X01 | `ArithmeticTensor.no_mean_two_collapsing_maps` | `ArithmeticTensor.InvariantAggregates` |
| ATG.11.X01 | `ArithmeticTensor.no_mean_two_collapsing_maps_bounded` | `ArithmeticTensor.InvariantMean` |
| ATG.11.X01 | `ArithmeticTensor.no_translation_invariant_probability` | `ArithmeticTensor.Completions` |
| ATG.11.X01 | `ArithmeticTensor.no_invariant_probability_on_integers` | `ArithmeticTensor.Completions` |
| ATG.11.T04 | `ArithmeticTensor.swap_average_not_multiplicative` | `ArithmeticTensor.LocalMaps` |
| ATG.11.T04 | `ArithmeticTensor.circle_average_not_multiplicative` | `ArithmeticTensor.LocalMaps` |
| ATG.11.T04 | `ArithmeticTensor.average_multiplicative_iff_constant` | `ArithmeticTensor.LocalMaps` |
| ATG.11.T04 | `ArithmeticTensor.Coverage.no_invariant_character` | `ArithmeticTensor.Coverage` |
| ATG.11.T04 | `ArithmeticTensor.CoverageFurther.average_of_characters_multiplicative_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.12.T01 | `ArithmeticTensor.descends_iff` | `ArithmeticTensor.LocalMaps` |
| ATG.12.T01 | `ArithmeticTensor.CoverageCompletion.descends_iff_between_formats` | `ArithmeticTensor.CoverageCompletion` |
| ATG.12.T01 | `ArithmeticTensor.CoverageCompletion.invariant_under_local_maps` | `ArithmeticTensor.CoverageCompletion` |
| ATG.12.T01 | `ArithmeticTensor.CoverageRemainder.coefficients_of_restriction` | `ArithmeticTensor.CoverageRemainder` |
| ATG.12.T02 | `ArithmeticTensor.rank_restriction_le` | `ArithmeticTensor.Completions` |
| ATG.12.T02 | `ArithmeticTensor.rank_identity` | `ArithmeticTensor.Completions` |
| ATG.12.T02 | `ArithmeticTensor.rank_identity_block` | `ArithmeticTensor.Completions` |
| ATG.12.T02 | `ArithmeticTensor.rank_normal_form` | `ArithmeticTensor.Completions` |
| ATG.12.T02 | `ArithmeticTensor.CoverageCompletion.rank_block_sum` | `ArithmeticTensor.CoverageCompletion` |
| ATG.12.T02 | `ArithmeticTensor.CoverageCompletion.rank_kronecker_product` | `ArithmeticTensor.CoverageCompletion` |
| ATG.12.T02 | `ArithmeticTensor.CoverageRemainder.rank_eq_of_mutual_restriction` | `ArithmeticTensor.CoverageRemainder` |
| ATG.12.T02 | `ArithmeticTensor.CoverageRemainder.rank_block_sum_rectangular` | `ArithmeticTensor.CoverageRemainder` |
| ATG.12.T02 | `ArithmeticTensor.CoverageRemainder.rank_kronecker_product_rectangular` | `ArithmeticTensor.CoverageRemainder` |
| ATG.12.T02 | `ArithmeticTensor.CoverageRemainder.mutual_restriction_with_identity` | `ArithmeticTensor.CoverageRemainder` |
| ATG.12.T02 | `ArithmeticTensor.CoverageRemainder.rank_only_evaluation` | `ArithmeticTensor.CoverageRemainder` |
| ATG.12.T02 | `ArithmeticTensor.CoverageClosing.rank_restriction_le_any_field` | `ArithmeticTensor.CoverageClosing` |
| ATG.12.T02 | `ArithmeticTensor.CoverageClosing.rank_unit_and_zero_any_field` | `ArithmeticTensor.CoverageClosing` |
| ATG.12.T03 | `ArithmeticTensor.additive_monotone_linear` | `ArithmeticTensor.Evaluations` |
| ATG.12.T03 | `ArithmeticTensor.log_law` | `ArithmeticTensor.Evaluations` |
| ATG.12.T04 | `ArithmeticTensor.soft_ge_max` | `ArithmeticTensor.Evaluations` |
| ATG.12.T04 | `ArithmeticTensor.soft_le_max_add` | `ArithmeticTensor.Evaluations` |
| ATG.12.T04 | `ArithmeticTensor.soft_scale` | `ArithmeticTensor.Evaluations` |
| ATG.12.T04 | `ArithmeticTensor.soft_variational` | `ArithmeticTensor.Evaluations` |
| ATG.12.T04 | `ArithmeticTensor.soft_variational_eq` | `ArithmeticTensor.Evaluations` |
| ATG.12.T05 | `ArithmeticTensor.nat_log_law` | `ArithmeticTensor.Evaluations` |
| ATG.12.T05 | `ArithmeticTensor.Coverage.sharedLabel_eq` | `ArithmeticTensor.Coverage` |
| ATG.12.T05 | `ArithmeticTensor.Coverage.sharedLabel_product` | `ArithmeticTensor.Coverage` |
| ATG.12.T05 | `ArithmeticTensor.Coverage.sharedLabel_projection` | `ArithmeticTensor.Coverage` |
| ATG.12.T06 | `ArithmeticTensor.nat_log_law` | `ArithmeticTensor.Evaluations` |
| ATG.12.T06 | `ArithmeticTensor.soft_variational` | `ArithmeticTensor.Evaluations` |
| ATG.12.T06 | `ArithmeticTensor.soft_variational_eq` | `ArithmeticTensor.Evaluations` |
| ATG.13.D01 | `ArithmeticTensor.Coverage.dirWidth_bounded` | `ArithmeticTensor.Coverage` |
| ATG.13.D01 | `ArithmeticTensor.Coverage.dirWidth_image` | `ArithmeticTensor.Coverage` |
| ATG.13.D01 | `ArithmeticTensor.Coverage.candidate_weight_consequences` | `ArithmeticTensor.Coverage` |
| ATG.13.T01 | `ArithmeticTensor.segment_width_integral` | `ArithmeticTensor.Completions` |
| ATG.13.T02 | `ArithmeticTensor.gram_of_points` | `ArithmeticTensor.PlanarRealization` |
| ATG.13.T02 | `ArithmeticTensor.distances_of_gram` | `ArithmeticTensor.PlanarRealization` |
| ATG.13.T02 | `ArithmeticTensor.CoverageFurther.planar_gram_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.13.T02 | `ArithmeticTensor.CoverageFurther.planar_realization_iff` | `ArithmeticTensor.CoverageFurther` |
| ATG.13.X01 | `ArithmeticTensor.no_four_unit_points` | `ArithmeticTensor.PlanarRealization` |
| ATG.13.X01 | `ArithmeticTensor.independent_of_unit_gram` | `ArithmeticTensor.PlanarRealization` |
| ATG.13.X01 | `ArithmeticTensor.three_unit_points_gram` | `ArithmeticTensor.PlanarRealization` |
| ATG.13.X01 | `ArithmeticTensor.CoverageCompletion.unit_distance_array_eigenvalues` | `ArithmeticTensor.CoverageCompletion` |
| ATG.13.X01 | `ArithmeticTensor.CoverageRemainder.unit_distance_array_posSemidef` | `ArithmeticTensor.CoverageRemainder` |
| ATG.13.X01 | `ArithmeticTensor.CoverageRemainder.three_unit_sites_planar` | `ArithmeticTensor.CoverageRemainder` |
| ATG.14.T01 | `ArithmeticTensor.envelope_limit` | `ArithmeticTensor.CommonLaws` |
| ATG.14.C01 | `ArithmeticTensor.exists_margin` | `ArithmeticTensor.Supplements` |
| ATG.14.T02 | `ArithmeticTensor.common_laws_iff` | `ArithmeticTensor.Completions` |
| ATG.14.T02 | `ArithmeticTensor.common_point_of_support` | `ArithmeticTensor.CommonLaws` |
| ATG.14.C02 | `ArithmeticTensor.finite_loss_bound` | `ArithmeticTensor.CommonLaws` |
| ATG.14.C02 | `ArithmeticTensor.local_bound_at_integral_place` | `ArithmeticTensor.CommonLaws` |
| ATG.14.C02 | `ArithmeticTensor.CoverageCompletion.expected_local_bound` | `ArithmeticTensor.CoverageCompletion` |
| ATG.14.C02 | `ArithmeticTensor.CoverageCompletion.finite_loss_bound_all_places` | `ArithmeticTensor.CoverageCompletion` |
| ATG.14.T03 | `ArithmeticTensor.soft_scale` | `ArithmeticTensor.Evaluations` |
| ATG.14.T03 | `ArithmeticTensor.Coverage.block_sum_law_under_scale` | `ArithmeticTensor.Coverage` |
| ATG.15.T01 | `ArithmeticTensor.entropy_ratio_deriv` | `ArithmeticTensor.Completions` |
| ATG.15.T01 | `ArithmeticTensor.entropy_ratio_deriv_nonneg` | `ArithmeticTensor.Completions` |
| ATG.15.T01 | `ArithmeticTensor.CoverageCompletion.entropy_ratio_monotone` | `ArithmeticTensor.CoverageCompletion` |
| ATG.15.T01 | `ArithmeticTensor.CoverageRemainder.margin_for_D` | `ArithmeticTensor.CoverageRemainder` |
| ATG.15.T01 | `ArithmeticTensor.CoverageClosing.entropyBits_eq` | `ArithmeticTensor.CoverageClosing` |
| ATG.15.T01 | `ArithmeticTensor.CoverageClosing.margin_for_D_base_two` | `ArithmeticTensor.CoverageClosing` |
| ATG.15.C01 | `ArithmeticTensor.two_error_from_D` | `ArithmeticTensor.TwoError` |
| ATG.15.C01 | `ArithmeticTensor.entropy_le_log_card` | `ArithmeticTensor.TwoError` |
| ATG.15.C02 | `ArithmeticTensor.asymptotic_lower_bound` | `ArithmeticTensor.TwoError` |
| ATG.15.C02 | `ArithmeticTensor.Coverage.additive_on_powers` | `ArithmeticTensor.Coverage` |
| ATG.16.C01 | `ArithmeticTensor.powers_of_agreement` | `ArithmeticTensor.ProductRealization` |
| ATG.16.C01 | `ArithmeticTensor.regroup_power` | `ArithmeticTensor.Completions` |
| ATG.16.C01 | `ArithmeticTensor.nat_log_law` | `ArithmeticTensor.Evaluations` |
| ATG.16.C01 | `ArithmeticTensor.two_error_from_D` | `ArithmeticTensor.TwoError` |
| ATG.16.C01 | `ArithmeticTensor.asymptotic_lower_bound` | `ArithmeticTensor.TwoError` |
| ATG.16.C01 | `ArithmeticTensor.Coverage.additive_on_powers` | `ArithmeticTensor.Coverage` |
| ATG.16.C01 | `ArithmeticTensor.CoverageCompletion.regroup_keeps_coefficients` | `ArithmeticTensor.CoverageCompletion` |
| ATG.16.C01 | `ArithmeticTensor.CoverageCompletion.regroup_keeps_sizes` | `ArithmeticTensor.CoverageCompletion` |
| ATG.16.C01 | `ArithmeticTensor.CoverageCompletion.euclidean_norm_tensor_power` | `ArithmeticTensor.CoverageCompletion` |
| ATG.16.C01 | `ArithmeticTensor.CoverageCompletion.euclidean_norm_tensor_product` | `ArithmeticTensor.CoverageCompletion` |
| ATG.16.C01 | `ArithmeticTensor.CoverageRemainder.coefficients_of_tensor_power` | `ArithmeticTensor.CoverageRemainder` |
| ATG.16.C01 | `ArithmeticTensor.CoverageClosing.regroupTensor` | `ArithmeticTensor.CoverageClosing` |
| ATG.16.C01 | `ArithmeticTensor.CoverageClosing.regroupTensor_coefficients` | `ArithmeticTensor.CoverageClosing` |
| ATG.16.C01 | `ArithmeticTensor.CoverageClosing.regroupTensor_power` | `ArithmeticTensor.CoverageClosing` |
| ATG.17.T01 | `ArithmeticTensor.transfer_iterate` | `ArithmeticTensor.Transfer` |
| ATG.17.T01 | `AbstractPhysics.AbstractStructure.Representation.readings_agree_of_compatible` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| ATG.17.T01 | `AbstractPhysics.AbstractStructure.Representation.readings_agree_iterate` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| ATG.17.X01 | `ArithmeticTensor.detector_of_total` | `ArithmeticTensor.Supplements` |
| ATG.17.T02 | `ArithmeticTensor.loss_of_multiple` | `ArithmeticTensor.Transfer` |
| ATG.17.T02 | `ArithmeticTensor.gap_scalar_invariant` | `ArithmeticTensor.Transfer` |
| ATG.17.X02 | `ArithmeticTensor.gap_example_pos` | `ArithmeticTensor.Transfer` |
| ATG.17.X02 | `ArithmeticTensor.CoverageCompletion.invariant_factors_two_rows` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X02 | `ArithmeticTensor.CoverageCompletion.invariant_factors_of_example` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X02 | `ArithmeticTensor.CoverageCompletion.gap_from_exponents` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X02 | `ArithmeticTensor.CoverageCompletion.loss_of_diag_one_two` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X02 | `ArithmeticTensor.CoverageCompletion.example_same_schmidt` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X03 | `ArithmeticTensor.rotation_family_identity` | `ArithmeticTensor.Observation` |
| ATG.17.X03 | `ArithmeticTensor.rotation_family_five` | `ArithmeticTensor.Observation` |
| ATG.17.X03 | `ArithmeticTensor.rotation_family_five_not` | `ArithmeticTensor.Observation` |
| ATG.17.X03 | `ArithmeticTensor.rotation_family_near` | `ArithmeticTensor.Observation` |
| ATG.17.X03 | `ArithmeticTensor.gap_family_lower` | `ArithmeticTensor.Observation` |
| ATG.17.X03 | `ArithmeticTensor.gap_example_pos` | `ArithmeticTensor.Transfer` |
| ATG.17.X03 | `ArithmeticTensor.Coverage.rotation_family_exponents` | `ArithmeticTensor.Coverage` |
| ATG.17.X03 | `ArithmeticTensor.gap_scalar_invariant` | `ArithmeticTensor.Transfer` |
| ATG.17.X03 | `ArithmeticTensor.CoverageCompletion.invariant_factors_two_rows` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X03 | `ArithmeticTensor.CoverageCompletion.rotation_family_invariant_factors` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X03 | `ArithmeticTensor.CoverageCompletion.gap_from_exponents` | `ArithmeticTensor.CoverageCompletion` |
| ATG.17.X03 | `ArithmeticTensor.CoverageCompletion.loss_of_diag_one_two` | `ArithmeticTensor.CoverageCompletion` |
