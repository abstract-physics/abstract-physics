# Abstract Physics II: Classical Physics

*Paper II of the series Abstract Physics.*

**Zhoumin Xie**

## Abstract

Abstract Physics is a physical theory that rests on two principles about actions on objects; this paper derives from them, with named choices and inputs, the equations of classical physics. A reciprocal change of scale, its two directions assigned to the sum and the difference of a converted time and a length, gives the hyperbolic transformations of kinematics; flat spacetime and the static gravitational geometry are two configurations of one geometry with a scale dimension. In the static exterior, $r>2m$ with a length $m>0$, the clock rate is $\sqrt{1-2m/r}$ and the radial factor of length is its reciprocal. In flat space, with one clock rate multiplying the whole local energy reading $\sqrt{c_*^2|\mathbf p|^2+\varepsilon_0^2}$ of every body, the canonical equations give free fall, with the same acceleration for all bodies of one kinematic family at the same place with the same rate of place. The field equation of the effective geometry follows from a source law on null directions together with conservation of the source. One functional gives the four equations of the electromagnetic field, two as identities of the representation and two as conditions of stationarity, and one coupling term gives both the source of the field and the force on a charge. For finitely many levels and a mean energy between the extreme levels, the Gibbs weights are the unique maximizer of the entropy at that mean, and counterparts of the four laws of thermodynamics are proved in finite models. All theorems and propositions but two are verified in Lean 4, seventeen of them in part. The equations are compared with classical observations in an appendix. The theory was conceived by the author and developed with the assistance of an AI system.

## Principles of Abstract Physics

Abstract Physics is a physical theory whose primitive concept is the action: an operation $A$ that is applied to an object $G$ and gives an outcome $AG$. The word does not denote the action functional $S$. The theory rests on two principles, which are stated and explained in Paper I.

**Principle 1 (Abstract Equivalence Equation).** *Two distinct actions on one object have equivalent outcomes:*

$$AG\doteq BG,\qquad A\neq B .\tag{1}$$

Here $A$ and $B$ are actions, $G$ is an object, and $\doteq$ is the abstract equality action: the comparison of the two outcomes gives zero, where zero is itself an action and not a fixed number (Paper I, chapter 20).

**Principle 2 (Abstract Generative Equation).** *An action on an element together with an action on its self-composition equals a source:*

$$\mathcal L(X)+\mathcal R(X^2)=K .\tag{2}$$

Here $X$ is an element, $X^2$ its composition with itself, $\mathcal L$ and $\mathcal R$ are actions, and $K$ is a source, given independently of the solution. Equations (1) and (2) are called the first and the second principle.

## Introduction

This paper derives the equations of classical physics from the foundation and states the premises on which each of them rests.

The derivation proceeds branch by branch from the two principles of Paper I and a list of constitutive choices, each named where it enters; how the two principles enter, chapter by chapter, is listed in Appendix A.0. Kinematics comes from a change of scale on two readings; gravitation from a configuration of scale, which gives the static geometry, from the clock rate, which gives free fall, and from a source law on null directions with conservation, which gives the field equation; motion from a stationary action; the electromagnetic field from one functional and one coupling term; thermodynamics from the entropy of weights on levels.

The chapters follow this order. Each opens with its equation; the proofs, the conditions in full, the examples and the formal declarations are in Appendix A, section by section, and the comparison with observations is in Appendix O.

## Basic equations of classical physics

These equations are derived in this paper from the two principles, together with the constitutive choices and inputs named in each chapter.

**Kinematics and static geometry.**

$$u'=e^{\sigma}u,\quad v'=e^{-\sigma}v;\qquad\qquad N=e^{-\sigma(r)},\quad\sqrt{q_{rr}}=e^{\sigma(r)} .$$

Here $u$, $v$ are the sum and the difference of a converted time and a length, and $\sigma$ is a parameter of scale; in the static exterior it is a function of the radius $r$, $N$ is the clock rate and $q_{rr}$ the radial entry of the spatial metric.

**Field equation of gravitation.**

$$\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda\,g=\kappa_{\rm g}\,T .$$

Here $g$ is the effective metric, $\mathrm{Ric}$ its Ricci tensor and $\mathrm{Scal}$ its scalar curvature, $T$ the conserved source, $\kappa_{\rm g}$ the coupling constant and $\Lambda$ a constant that the derivation does not fix.

**Equation of motion.**

$$\frac{d}{dt}L_v=L_q .$$

Here $L(q,v,t)$ is the Lagrangian, taken at the rate $v=\dot q$, and $L_q$, $L_v$ are its partial derivatives.

**Electromagnetic field.**

$$\nabla\cdot\mathbf E=\rho/\epsilon_s,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E,$$

$$\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B .$$

Here $\mathbf E$, $\mathbf B$ are the fields, $\rho$, $\mathbf J_{\rm eff}$ the source data and $\epsilon_s$, $\kappa$ constants. The two equations with sources are conditions of stationarity; the other two follow from the potentials.

**Equilibrium and heat.**

$$p_i=\frac{e^{-\beta E_i}}{Z(\beta)},\qquad dU=\delta W_{\rm on}+T\,dS .$$

Here $E_i$ are finitely many levels, $p_i$ their weights and $Z$ the sum of the $e^{-\beta E_i}$; $U$, $S$ and $T=1/\beta>0$ are the mean energy, the entropy and the temperature, and $\delta W_{\rm on}$ is the work done on the system.


## 0. What is taken from Paper I

*Paper II, chapter 0.*

### 0.1 The two principles and the results cited

$$AG\doteq BG,\quad A\ne B;\qquad\mathcal L(X)+\mathcal R(X^2)=K . \qquad\text{(I.02.F01, I.02.F02)}$$

Two distinct actions on one object have equivalent outcomes; an action on an object together with an action on its self-composition equals a source given independently. Also taken from Paper I are the step from first to second order for a map $D$ with the product rule, $DG=BG\Rightarrow D^2G=(DB+B^2)\,G$ (I.02.T02); the action functional of a closed response (I.04.T06); the criterion for an evolution to close on a reading, $r\circ U=V\circ r$ (I.16.T01); the action of a change of scale on directions of opposite weight (I.10.T04) and the reduction to a configuration (I.11.T02); the identities of a field strength (I.07.T03); states, their covariances and statistical generation (I.13.D01, I.13.T01, I.13.T03); that an equation does not fix its functional (I.05.X04); and the notion of a constitutive relation (I.08.D01). Each is cited where it is used, in the chapter or in its section of Appendix A.

Appendix A.0 says where the two principles enter, chapter by chapter, lists the results used, gives the proofs of some of them where these are short, and lists the geometric premises of this paper.


## 1. The classical description and its constitutive choices

*Paper II, chapter 1.*

### 1.1 Constitutive relations and prescribed backgrounds

$$C(G,J)=0 . \qquad\text{(I.08.D01)}$$

A constitutive relation holds between an object $G$ and a response $J$; a constitutive choice is such a relation, or a functional, that is selected and not derived (II.01.H01). A description consists of degrees of freedom, motion, states, sources, observables and constraints, and it is classical when its observables are functions on the space of states and all of them have simultaneous values in every state (II.01.D01). A background is a part of the description that is prescribed and does not respond (II.01.D02).

Each choice is named where it enters; Appendix A.1 holds the list of the principal choices, with what rests on each choice, and the map of the classical description to Paper I.


## 2. Reciprocal scale transformations

*Paper II, chapter 2.*

### 2.1 A change of scale on time and length

$$u'=e^{\sigma}u,\qquad v'=e^{-\sigma}v,\qquad u'v'=uv . \qquad\text{(II.02.T06)}$$

$u=y+\xi$ and $v=y-\xi$ are the two readings formed from a converted increment of time $y=c_*\,\Delta t$ and an increment of length $\xi$ along one direction; $c_*>0$ is the constant that converts time into length, identified in section 2.2 as the characteristic constant of the family, and $\sigma$ is the scale parameter, any real number. A change of scale acts on a pair of directions of weights $1$ and $-1$ by the reciprocal block $\mathrm{diag}(e^\sigma,e^{-\sigma})$ and keeps their pairing (I.10.T04); the assignment of the sum and the difference to the two directions is a choice and is not derived (II.02.C05). The half sum and the half difference give

$$y'=\cosh\sigma\,y+\sinh\sigma\,\xi,\qquad\xi'=\sinh\sigma\,y+\cosh\sigma\,\xi,\qquad y'^2-\xi'^2=y^2-\xi^2 .$$

The actions compose by addition of $\sigma$, and the inverse has the parameter $-\sigma$. A rate of place does not enter the definition of the family: for the line $\xi=0$ of the first description it is the derived ratio $\xi'/\Delta t'=c_*\tanh\sigma$ of two transformed increments, less than $c_*$ in absolute value.

### 2.2 The generator and its three branches

For a one-parameter group $J(\eta)=e^{\eta B}$ of maps of the increments $(dt,dx)$ that the reflection $R=\mathrm{diag}(1,-1)$ of the direction inverts, $R\,J(\eta)\,R=J(\eta)^{-1}$ (II.02.T01),

$$B=\begin{pmatrix}0&p\\q&0\end{pmatrix},\qquad B^2=pq\cdot I .$$

Differentiation of $RJ(\eta)R=J(-\eta)$ at $\eta=0$ gives $RBR=-B$, which holds exactly when the diagonal of $B$ vanishes. The sign of $pq$ is a datum and distinguishes three branches (II.02.T02): for $pq>0$ the hyperbolic members (II.02.C01), with the characteristic constant $c_*=\sqrt{q/p}$, which keep $c_*^2dt^2-dx^2$; for $pq=0$ the shears, which keep $dt$ or $dx$; for $pq<0$ the circular members, which keep $c_*^2dt^2+dx^2$ with $c_*=\sqrt{-q/p}$. The transformation of section 2.1 is the hyperbolic member with parameter $\sigma$, where, with $\lambda=\sqrt{pq}$, $\sigma=\lambda\eta$ for $p,q>0$ and $\sigma=-\lambda\eta$ for $p,q<0$. The constant $c_*$ is a property of one family; two families of actions may have different constants.

### 2.3 Frequency and wave number

Let a process have the frequency $\omega_0\ne0$ in the description in which it stays at one place and the pair $(\omega,k)$, $k\ne0$, in another, the pair being defined by the phase, $\omega\,dt-k\,dx=\omega_0\,dt_0$ for all increments. Let $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ be the map of $(dt,dx)$ from the former description to the latter. Under reciprocity, $(RJR)\,J=1$, its inverse is $RJR$, so that $dt_0=a\,dt-b\,dx$; comparison with the phase gives $a=\omega/\omega_0$ and $b=k/\omega_0\ne0$, and then $d=a$. Hence $dt=(\omega/\omega_0)\,dt_0$ along the process, which stays at one place in the former description; for $\omega/\omega_0>0$ the length, along the direction, of a body at rest in the former description, read at one time of the latter, is multiplied by $\omega_0/\omega$, lengths across the direction being taken as unchanged. Under closure (II.02.C02) the ratio $(\omega^2-\omega_0^2)/k^2$ is one constant of the family, and in the hyperbolic branch (II.02.T05)

$$\omega^2=\omega_0^2+c_*^2k^2 .$$

The characteristic constant is a ratio between a temporal and a spatial spectral scale; no velocity enters its definition.

Appendix A.2 holds the proofs, the full conditions, the composition of rates (II.02.T03), the matching of a clock with a process (II.02.C03) and three directions with one constant (II.02.C04).


## 3. Gravitation: the static geometry, free fall and the field equation

*Paper II, chapter 3.*

### 3.1 The static geometry as a configuration of scale

$$N=e^{-\sigma(r)},\qquad\sqrt{q_{rr}}=e^{\sigma(r)},\qquad\sigma(r)=-\tfrac12\ln A(r),\qquad A(r)=1-\frac{2m}{r} . \qquad\text{(II.03.T06)}$$

$N$ is the clock rate and $q_{rr}$ the radial entry of the spatial metric on the configuration $s=f_m(r)=2\sqrt{2m(r-2m)}$ of the model on time, space and scale, for a constant length $m>0$ and $r>2m$, over the flat spatial base $dr^2+r^2d\Omega^2$, with the coefficient $h=1$ of the scale direction and the clock $N_m(r,s)=\big(1+s^2/[4(r-2m)^2]\big)^{-1/2}$, which depends on $m$ and is part of the data. The profile $A$ is given here; section 3.3 obtains it from the field equation. The geometries for all $m>0$ form the *static family*. The reduction to a configuration (I.11.T02) gives the spatial metric $g_{ij}+h\,\partial_if\,\partial_jf$ and the clock rate $N|_f$:

$$q_{rr}=1+f_m'(r)^2=\frac{r}{r-2m}=A^{-1},\qquad N_m(r,f_m(r))^2=\frac{1}{1+f_m'(r)^2}=A .$$

On the configuration $s=0$ of the same data the clock rate is $1$ and the spatial metric is flat, $\sigma=0$. The flat reference of the kinematic branch and the static gravitational family are thus two configurations of one geometry (II.03.T08): the second has the clock rate and the radial length factor of the first multiplied by $e^{-\sigma(r)}$ and $e^{\sigma(r)}$, a reciprocal block of the form of II.02.T06 with a parameter that depends on the place, acting on this pair and not on the two readings. It keeps the product $N\sqrt{q_{rr}}=1$ and changes the interval from $c_*^2dt^2-dr^2$ to $c_*^2A\,dt^2-A^{-1}dr^2$. On each configuration the reciprocal action on the two local readings $c_*N\,dt\pm\sqrt{q_{rr}}\,dr$ preserves the interval (II.03.T07). The curvature is that of the resulting metric and is not a further datum.

### 3.2 Free fall in a clock rate that varies with place

In this section space is flat and only the clock rate varies with the place. Let the energy reading of a body be $H=N(\mathbf x)\,\varepsilon(\mathbf p)$ with the local reading $\varepsilon$, $\varepsilon^2=c_*^2|\mathbf p|^2+\varepsilon_0^2$, one clock rate $N>0$ multiplying the whole local reading of every body, and let the canonical equations $\dot x_i=\partial H/\partial p_i$, $\dot p_i=-\partial H/\partial x_i$ (chapter 4) hold; both are premises. With $c_2=c_*^2$ and $v_i=\dot x_i$, for $N$ independent of time and $\varepsilon\ne0$ (II.03.T02),

$$\dot v_i=-c_2N\,\partial_iN+\frac{2\,v_i\,(\mathbf v\cdot\nabla N)}{N} .$$

The canonical equations are $\dot x_i=Nc_2p_i/\varepsilon$ and $\dot p_i=-\varepsilon\,\partial_iN$. Since $N\varepsilon$ is constant along the motion, $\dot\varepsilon/\varepsilon=-\dot N/N$ with $\dot N=\mathbf v\cdot\nabla N$; the rates of $N$ and of $1/\varepsilon$ in $v_i$ therefore each give $v_i\dot N/N$, whence the factor two. The rate of place satisfies $|\mathbf v|\le c_*N$, a bound that varies with the place. The rest reading $\varepsilon_0$ does not occur: bodies of one kinematic family, with one constant $c_*$, at the same place with the same $\mathbf v$ have the same acceleration. No force is added; the acceleration is a consequence of the dependence of the energy reading on place. With $N=1+\Phi/c_2$ the acceleration at rest is $-\partial_i\Phi$ to first order in the amplitude of $\Phi$ and its derivatives (II.03.T03).

The motions are the geodesics of $c_*^2N^2dt^2-|d\mathbf x|^2$, not those of the static geometry of section 3.1, in which the radial length changes too. For $N^2=A$ the two laws of motion agree in the acceleration at rest to first order in $m/r$ (Appendix M.8). For orbits the static geometry is used (II.05.C01), and for light also, in the comparison with observations (Appendix O).

### 3.3 The field equation

Let $g$ be a metric of class $C^3$ with one direction of time, and hence with null directions, and with its torsion-free metric connection. Let the null source law hold, $\mathrm{Ric}(k,k)=\kappa_{\rm g}\,T(k,k)$ for every null direction $k$ at every point, with $T$ symmetric and differentiable and $\kappa_{\rm g}\ne0$ constant, and let the source be conserved, $\nabla\!\cdot T=0$; both are inputs. Then on a connected region (II.03.C01)

$$\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda\,g=\kappa_{\rm g}\,T .$$

The null source law holds exactly when $\mathrm{Ric}-\kappa_{\rm g}T=f\,g$ for a function $f$ (II.03.T01); the divergence, with the contracted Bianchi identity $\nabla_e\mathrm{Scal}=2\,\nabla^aR_{ae}$ (II.03.T05), gives

$$\kappa_{\rm g}\,\nabla\!\cdot T=-\tfrac12\,d\,(2f-\mathrm{Scal}) ,$$

so that $2f-\mathrm{Scal}$ is one constant, written $-2\Lambda$, which the argument does not fix. Where $T$ and $\Lambda$ vanish, the equation gives within the family $ds^2=c_*^2A\,dt^2-A^{-1}dr^2-r^2d\Omega^2$ two conditions, $A''/2+A'/r=0$, which is the flux law that II.03.C04 takes as a premise, hence $A=C_0+C_1/r$, and $1-(Ar)'=0$, hence $C_0=1$; the selection $C_1=-2m<0$ is the profile of section 3.1 (II.03.C04); the curvature does not vanish there, its quadratic (Kretschmann) invariant being $48m^2/r^6$. A body on a geodesic in a plane through the centre, with $y=1/r$ as a function of the angle $\varphi$ and the constant $j=r^2\,d\varphi/d\ell\ne0$ (written $h$ in Appendix A.5), $\ell=c_*\tau$ being its proper time $\tau$ read as a length, obeys $d^2y/d\varphi^2+y=m/j^2+3my^2$, and the pericentre of a bound orbit of eccentricity between zero and one advances in each revolution by $6\pi m/p$, $p=j^2/m$, to first order in $m/p$ (II.05.C01); geodesic motion of a test body is a premise of this result.

Appendix A.3 holds the proofs, the full conditions, the readings of energy at two places (II.03.T04), free fall as an instance of the first principle (II.03.P01), the motion of a pressureless source (II.03.C02) and a route to the null source law from local horizons, to leading order (II.03.C03).


## 4. Stationary action and the canonical equations

*Paper II, chapter 4.*

### 4.1 The stationary history

$$\frac{d}{dt}L_v(q,\dot q,t)=L_q(q,\dot q,t) . \qquad\text{(II.04.T02)}$$

$L(q,v,t)$ is a function of class $C^2$ of the configuration, the rate and the time, $L_q$ and $L_v$ are its partial derivatives, and $S[q]=\int_{t_0}^{t_1}L(q,\dot q,t)\,dt$ is the action functional on histories of class $C^2$. A history is stationary, $dS_q[\eta]=\frac{d}{d\epsilon}S[q+\epsilon\eta]\big|_{\epsilon=0}=0$ for every variation $\eta$ with $\eta(t_0)=\eta(t_1)=0$ (II.04.D01), exactly when the equation holds on $[t_0,t_1]$. A closed response is the differential of a functional on a star-shaped region (I.04.T06); the equation does not fix the functional (I.05.X04), and the functional is chosen. One integration by parts gives

$$dS_q[\eta]=\int_{t_0}^{t_1}\Big(L_q-\frac{d}{dt}L_v\Big)\eta\,dt+\Big[L_v\,\eta\Big]_{t_0}^{t_1} .$$

The boundary term is $p\,\eta$: on a stationary history the canonical momentum $p=L_v$ is the response of the action functional to a displacement of an end point. With the choice $L=\tfrac12m|v|^2-V(q)$, for which $V$ of class $C^1$ suffices because $L_v=m\dot q$, the momentum is $p=m\dot q$ and the equation is $m\ddot q=-\nabla V$ (II.04.T03).

### 4.2 The Legendre map and the canonical equations

At a fixed time $t$ let the map $v\mapsto p=L_v(q,v,t)$ be invertible for each $q$, with an inverse $v=\varphi(q,p,t)$ that is differentiable in $(q,p)$, and put $H(q,p,t)=p\,\varphi-L(q,\varphi,t)$. The pair of equations $p=L_v(q,\dot q,t)$, $\dot p=L_q(q,\dot q,t)$ holds at that time exactly when (II.04.T01)

$$\dot q=\partial_pH,\qquad\dot p=-\partial_qH .$$

These are the canonical equations of $H$; II.05.D01 defines them for any differentiable $H$, whether or not it comes from a Lagrangian. They follow from $dH=\varphi\,dp-L_q\,dq$ at fixed $t$, the terms in $d\varphi$ cancelling because $L_v=p$ along $\varphi$. For $L=\tfrac12mv^2-V$ the inverse is $\varphi=p/m$ and $H=p^2/2m+V$.

### 4.3 The Hamilton–Jacobi equation

For $H$ and $s(q,t)$ of class $C^2$, the flow of the canonical equations carries the graph $p=\partial_qs$ at one time into the graph at another exactly when $\partial_ts+H(q,\partial_qs,t)$ does not depend on $q$ on a connected domain of configurations; a function of time alone is absorbed into $s$ without changing the graph, which gives (II.04.T05)

$$\partial_ts+H(q,\partial_qs,t)=0 .$$

Appendix A.4 holds the proofs, the full conditions, the action functional of pairs, which needs no Legendre map (II.04.T04), two Lagrangians whose Legendre map is not invertible (II.04.X01, II.04.X02), and a potential from the cost of deformation of scale blocks (II.04.T06).


## 5. Conservation along Hamiltonian trajectories

*Paper II, chapter 5.*

### 5.1 The condition of conservation

$$\partial_tF+\{F,H\}=0 . \qquad\text{(II.05.T04)}$$

A differentiable observable $F(q,p,t)$ is constant along every solution of the canonical equations $\dot q=\partial_pH$, $\dot p=-\partial_qH$ exactly when this holds, provided that a solution passes through every point at every time; the bracket is $\{f,g\}=\partial_qf\,\partial_pg-\partial_pf\,\partial_qg$. The condition is the chain rule along a solution (II.05.T01),

$$\dot f=\partial_tf+\partial_qf\,\dot q+\partial_pf\,\dot p=\partial_tf+\{f,H\} .$$

The bodies of this chapter have the inertial response $m\ddot q$ with $m>0$ constant and a conservative force $-\nabla V(q)$, $V$ of class $C^1$; both are constitutive choices, and with them the equation of motion is that of the Lagrangian $\tfrac12m|v|^2-V$ of chapter 4 (II.04.T03). For $H=|p|^2/2m+V$ a pair of histories $(q,p)$ satisfies the canonical equations exactly when $p=m\dot q$ and $m\ddot q=-\nabla V$ (II.05.T01, II.05.D01), since $\partial_pH=p/m$ and $\partial_qH=\nabla V$. The equation of motion is an instance of the first principle: its solutions are the histories on which the two actions $q\mapsto m\ddot q$ and $q\mapsto-\nabla V(q)$ agree (II.05.P02, for a constant force). The form represents the law; the content of the law is in the two choices.

### 5.2 Energy, momentum and angular momentum

Each conserved quantity has its condition, and the condition is a property of $V$. For $V$ a function of the configuration alone, the energy is constant along every solution (II.05.T03),

$$\frac{d}{dt}\Big(\tfrac12m|\dot q|^2+V\Big)=0,\qquad\{H,H\}=0 .$$

For bodies at the places $\mathbf x_a$, the total momentum $\mathbf P=\sum_a\mathbf p_a$ is constant when $V$ depends only on the differences $\mathbf x_a-\mathbf x_b$, because $\dot{\mathbf P}=-\sum_a\nabla_aV$ and the invariance of $V$ under a common translation gives $\sum_a\nabla_aV=0$; the angular momentum $\mathbf L=\sum_a\mathbf x_a\times\mathbf p_a$ is constant when $V$ depends only on the distances $|\mathbf x_a-\mathbf x_b|$ (II.05.T04). For observables and $H$ of class $C^2$ the bracket and the product of two conserved observables are conserved.

### 5.3 The flow in the space of states

For $H$ of class $C^2$ the vector field of the canonical equations has divergence zero (II.05.T05),

$$\partial_q\partial_pH-\partial_p\partial_qH=0 .$$

By Liouville's theorem the flow, where it exists, preserves the volume of the space of states (phase space), and a density of class $C^1$ is transported by $\partial_tf+\{f,H\}=0$; the entropy $-\int f\ln f$ of a density is therefore constant under the flow, where the integral converges absolutely.

Appendix A.5 holds the proofs, the full conditions, the Newtonian energy reading from a clock rate (II.05.P01), the generator of a turning, where the step from first to second order (I.02.T02) is used (II.05.T06), the free rigid body (II.05.T07) and the orbit equation of the static family (II.05.C01).


## 6. The electromagnetic field and its sources

*Paper II, chapter 6.*

### 6.1 The four field equations

$$\nabla\cdot\mathbf E=\frac{\rho}{\epsilon_s},\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E . \qquad\text{(II.06.C01)}$$

The fields are the rate and the rotation of a generator of deformation $\mathbf a$ with a scalar $\psi$: $\mathbf E=-\gamma\mathbf X$ and $\mathbf B=\gamma\mathbf Y$, where $\mathbf X=\partial_t\mathbf a+\nabla\psi$ and $\mathbf Y=\nabla\times\mathbf a$. The source functions $\rho$, $\mathbf C$, $\mathbf M$ are given data of the state of matter at the selected scale, with $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$; the constants are $\epsilon_s=\rho_s/\gamma^2$ and $\kappa=\gamma^2/H$, with $\rho_s>0$ the inertia of the generator, $H>0$ its stiffness and $\gamma\neq0$ a conversion constant.

The equations come from one functional with a linear coupling to the sources; the functional, the coupling and the dictionary of $\mathbf E$ and $\mathbf B$ are a constitutive choice:

$$\mathcal S_{\rm EM}[\mathbf a,\psi]=\int\Big[\frac{\rho_s}{2}|\mathbf X|^2-\frac H2|\mathbf Y|^2+\gamma\big(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot\mathbf Y\big)\Big]dV\,dt,\qquad\delta\mathcal S_{\rm EM}=0 .$$

It is the standard action of the electromagnetic field in the variables of the generator. The second and third equations hold for every $\mathbf a$ and $\psi$ of class $C^2$, stationary or not, because the divergence of a curl and the curl of a gradient vanish (II.06.T02); they are the cyclic identity of a field strength that comes from a potential (I.07.T03). The replacement $\mathbf a\to\mathbf a+\nabla\chi$, $\psi\to\psi-\partial_t\chi$ leaves the fields unchanged (II.06.T03). The first and fourth are the conditions of stationarity under variations of $\psi$ and $\mathbf a$ with the source data held fixed and vanishing boundary terms (II.06.T04),

$$-\rho_s\nabla\cdot\mathbf X=\gamma\rho,\qquad\rho_s\,\partial_t\mathbf X+H\,\nabla\times\mathbf Y=\gamma\,\mathbf J_{\rm eff},$$

multiplied by $\gamma/\rho_s$ and $\gamma/H$, with constant $\rho_s$, $H$, $\gamma$. For $\mathbf X$, $\mathbf Y$ and $\mathbf M$ of class $C^2$ the divergence of the second of these with the time derivative of the first gives $\partial_t\rho+\nabla\cdot\mathbf C=0$ (II.06.T01), the conservation of the source of an antisymmetric field strength (I.07.T03). It is a condition on the source data, without which the equations have no solution, and not an equation of motion for matter. The four equations have the form of Maxwell's equations when $\epsilon_s$ and $\kappa$ are identified with the measured electric and magnetic constants and $\rho$, $\mathbf J_{\rm eff}$ with total charge and current; that identification is outside the derivation.

### 6.2 Waves and the constant of the field

Without sources and with uniform coefficients, the curl of the third equation with the fourth, and the curl of the fourth with the third, give a wave equation for each field, and a plane wave of non-zero amplitude exists exactly when (II.06.C02)

$$\omega^2=c_{\rm EM}^2\,|\mathbf k|^2,\qquad c_{\rm EM}^2=\frac H{\rho_s}=\frac1{\epsilon_s\kappa} .$$

The square of the constant is the ratio of stiffness to inertia of the generator. That $c_{\rm EM}$ equals the constant $c_*$ of a kinematic family (II.02.T05) is an identification between two branches, not a consequence of either.

### 6.3 Energy of the field and its flux

On solutions of the four equations with constant coefficients (II.06.T06),

$$\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff},\qquad u=\frac{\epsilon_s}2|\mathbf E|^2+\frac{|\mathbf B|^2}{2\kappa},\qquad\mathbf P=\frac{\mathbf E\times\mathbf B}{\kappa} ,$$

from the divergence of $\mathbf E\times\mathbf B$ with the third and fourth equations. In the generator, $u=\tfrac{\rho_s}2|\mathbf X|^2+\tfrac H2|\mathbf Y|^2\ge0$. The right side is the exchange with the source data; with no source and no flux through the boundary the field energy is constant.

Appendix A.6 holds the proofs with their conditions of regularity, the equations with sources as wave equations (II.06.T05), and the data that fix the fields.


## 7. The force on a charge and the momentum of the field

*Paper II, chapter 7.*

### 7.1 The force from the coupling term

$$\frac{d}{dt}\frac{\partial L_m}{\partial\dot{\mathbf r}}-\frac{\partial L_m}{\partial\mathbf r}=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big) . \qquad\text{(II.07.T01)}$$

A particle of charge $q$ at the place $\mathbf r(t)$ has a Lagrangian $L_m(\mathbf r,\dot{\mathbf r})$ of its own, which the coupling does not fix; for $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the left side is $m\ddot{\mathbf r}$. The fields are those of II.06.C01, of class $C^1$ at the place of the particle, its own field excluded.

The equation is the Euler–Lagrange equation (II.04.T02) of $L_m+L_{\rm int}$, where the source term of the field functional is realized for a particle, $\rho=q\,\delta(\mathbf x-\mathbf r)$, $\mathbf C=q\,\dot{\mathbf r}\,\delta(\mathbf x-\mathbf r)$, $\mathbf M=0$, with $\Phi=\gamma\psi$ and $\mathbf A_s=\gamma\mathbf a$:

$$L_{\rm int}=q\big(\mathbf A_s(\mathbf r,t)\cdot\dot{\mathbf r}-\Phi(\mathbf r,t)\big),$$

$$\frac{\partial L_{\rm int}}{\partial r_i}-\frac{d}{dt}\frac{\partial L_{\rm int}}{\partial\dot r_i}=q\big[-\partial_i\Phi-\partial_tA_{s,i}+\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})\big]=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big)_i .$$

The term of the functional that introduces the source data into the field equations also gives the force on the matter: one coupling term has both consequences. The rate $\dot{\mathbf r}$ enters the coupling only as the reading of the transport of the particle in the source data. The part $q\,\dot{\mathbf r}\times\mathbf B$ does no work (II.07.T02).

### 7.2 Momentum and stress of the field

On solutions of the four field equations with constant coefficients and $\mathbf M=0$ (II.07.T03),

$$\partial_tg_i-\partial_jT_{ij}=-\big(\rho\,\mathbf E+\mathbf C\times\mathbf B\big)_i ,\qquad\mathbf g=\epsilon_s\,\mathbf E\times\mathbf B,$$

with the stress $T_{ij}=\epsilon_s\big(E_iE_j-\tfrac12\delta_{ij}|\mathbf E|^2\big)+\kappa^{-1}\big(B_iB_j-\tfrac12\delta_{ij}|\mathbf B|^2\big)$. The momentum density and the stress are a choice: adding to both a pair that cancels in the balance changes the split, not the exchange term.

### 7.3 Charges and field together

The energy and the momentum that the field loses in the exchange terms are gained by the charges. For charges of a fixed extended shape that obey $\dot{\mathbf p}_a=q_a(\mathbf E+\dot{\mathbf r}_a\times\mathbf B)$ in the fields averaged over their shape, with energies $K_a(\mathbf p_a)$ and rates $\dot{\mathbf r}_a=\partial K_a/\partial\mathbf p_a$, let the fields solve the four equations with these charges as sources, constant coefficients and $\mathbf M=0$. Then, in a fixed region $\Omega$ and during a time in which the support of each charge stays wholly inside or wholly outside it, with the kinetic momenta $\mathbf p_a$ and the sums over the charges inside (II.07.T04),

$$\frac{d}{dt}\Big[\int_\Omega u\,dV+\sum_aK_a\Big]=-\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS,\qquad\frac{d}{dt}\Big[\int_\Omega g_i\,dV+\sum_ap_{a,i}\Big]=\int_{\partial\Omega}T_{ij}n_j\,dS ,$$

with $u$ and $\mathbf P$ the energy density and flux of II.06.T06. The source data of the charges obey continuity identically, and the balance holds for any $K(\mathbf p)$: it does not depend on the law of inertia of the matter. The restriction to extended charges is needed, because the field energy of a Gaussian charge of standard deviation $w$ at rest, for uniform $\rho_s$, $\gamma^2q^2/(8\pi^{3/2}\rho_sw)$, is unbounded as $w\to0$ (II.07.X01).

Appendix A.7 holds the proofs, the full conditions, the balances for a charged wave (II.07.C01) and in a background of deformation (II.07.C02), and the conditions for a closed system (II.07.P01).


## 8. Gibbs equilibrium and relaxation

*Paper II, chapter 8.*

### 8.1 The Gibbs weights

$$p_i=\frac{e^{-\beta E_i}}{Z(\beta)},\qquad Z(\beta)=\sum_ie^{-\beta E_i} . \qquad\text{(II.08.C01)}$$

A system has finitely many levels $E_1,\dots,E_n$, and a state is a list of weights $p_i\ge0$ with $\sum_ip_i=1$; $\beta$ is a real number, and for $\beta\ne0$ the temperature is $T=1/\beta$. The Gibbs weights are the unique maximizer of the entropy $S(p)=-\sum_ip_i\ln p_i$ among all weights of the same mean energy. The entropy is in units with Boltzmann's constant one and counts each level once, which is a choice of reference measure; equilibrium as the largest entropy at fixed normalization and mean energy is a selection principle and an input.

Gibbs' inequality $\sum_iq_i\ln(q_i/p_i)\ge0$, with equality only for $q=p$, and $\ln p_i=-\beta E_i-\ln Z$ give, for any weights $q$ with $\sum_iq_iE_i=\sum_ip_iE_i$,

$$S(q)\le-\sum_iq_i\ln p_i=\beta\sum_iq_iE_i+\ln Z=S(p) .$$

The result has three ingredients: normalization, the fixed mean energy and the concavity of the entropy. With finitely many levels $\beta$ may have either sign, and at $\beta=0$ the weights are uniform.

### 8.2 The partition function and the mean energy

For finitely many levels and real $\beta$, with $U=\sum_ip_iE_i$, differentiation of the finite sum gives (II.08.T01)

$$U=-\frac{d}{d\beta}\ln Z,\qquad\frac{dU}{d\beta}=-\big(\langle E^2\rangle-\langle E\rangle^2\big) .$$

The mean energy is therefore strictly decreasing in $\beta$ when the levels are not all equal, and every $U$ strictly between the least and the greatest level belongs to exactly one $\beta$. With $X=Z'/Z=-U$ the same differentiation reads $X'+X^2=Z''/Z$: the second principle $\mathcal L(X)+\mathcal R(X^2)=K$, with the source $K=Z''/Z$ defined from $Z$ (I.02.T02, I.13.T03).

### 8.3 Relaxation by exchange and by collisions

Let the weights change by jumps, $\dot p_i=\sum_j(W_{ij}p_j-W_{ji}p_i)$, with constant rates $W_{ij}>0$ in detailed balance at $\beta$, $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$, and let $\dot Q=\sum_i\dot p_iE_i$ be the heat absorbed per unit time. For positive weights (II.08.C02),

$$\dot S-\beta\dot Q=\tfrac12\sum_{i,j}(W_{ij}p_j-W_{ji}p_i)\ln\frac{W_{ij}p_j}{W_{ji}p_i}\ \ge0 ,$$

each term being of the form $(x-y)\ln(x/y)$. Equality holds exactly at the Gibbs weights at $\beta$, which are stationary and to which every solution converges. That $-\beta\dot Q$ is the rate of change of the entropy of the reservoir is assumed.

Without an additional process the entropy does not increase: under the flow of the canonical equations alone a density is carried along the solutions and $-\int f\ln f\,dq\,dp$, where finite, is constant (II.08.T02). Exchange is one such process; collisions with an assumption of independence are another. With the input that the mean number of pairs of carriers with labels $a$, $b$ is the product $f_af_b$ of the mean occupations (II.08.I01), and with symmetric rates that conserve momentum and energy, the sum $\sum_af_a\ln f_a$ over the occupations does not increase for positive occupations. When number, momentum, energy and their linear combinations are the only quantities conserved in every collision, the positive occupations at which the rate of $\sum_af_a\ln f_a$ is zero are exactly $f_a=\exp(\alpha+\boldsymbol\gamma\cdot\mathbf p_a-\beta e_a)$: the Gibbs form in the energy, obtained here from a dynamics and not from the principle of largest entropy (II.08.C06).

Appendix A.8 holds the proofs, the full conditions, the concentration of an aggregate (II.08.T03), and models of transport, among them diffusion along a chain (II.08.C04) and the mobility $\beta D$ (II.08.C05).


## 9. Work and heat in equilibrium

*Paper II, chapter 9.*

### 9.1 Work, heat and temperature

$$dU=\delta W_{\rm on}+T\,dS \qquad\text{(II.09.T01)}$$

along a family of Gibbs states. The levels $E_i(y)$, finitely many, depend differentiably on external parameters $y$ and carry the weights $p_i=e^{-\beta E_i}/Z$ of II.08.C01 with $\beta>0$; $U=\sum_ip_iE_i$, $S=-\sum_ip_i\ln p_i$ and $T=1/\beta$. The work done on the system and the heat absorbed are defined along a differentiable path of states and levels (II.09.D01),

$$\delta W_{\rm on}=\sum_ip_i\,dE_i,\qquad\delta Q=\sum_iE_i\,dp_i ,$$

the change of the energy due to the levels at fixed weights and that due to the weights at fixed levels. That an external agent changes the levels and exchange with a reservoir changes the weights is an assignment.

The product rule on $\sum_ip_iE_i$ gives $dU=\delta W_{\rm on}+\delta Q$ for any differentiable weights and levels. Equilibrium enters in the heat: with $\sum_idp_i=0$ and $\ln p_i=-\beta E_i-\ln Z$,

$$dS=-\sum_i(\ln p_i+1)\,dp_i=\beta\sum_iE_i\,dp_i ,\qquad\text{so}\qquad\delta Q=T\,dS .$$

The relation is an identity of a family of states; it does not say that a process passes through such states, nor how fast.

### 9.2 The free energy

With $F=U-TS$, the relation $S=\beta U+\ln Z$ gives (II.09.T02)

$$F=-T\ln Z,\qquad dF=-S\,dT+\delta W_{\rm on},\qquad S=-\frac{\partial F}{\partial T},\qquad\frac{\partial F}{\partial y}=\Big\langle\frac{\partial E}{\partial y}\Big\rangle .$$

The generalized force conjugate to $y$ is $f=-\partial F/\partial y$.

### 9.3 The heat capacity and the temperature as a reading

At fixed $y$, from $\partial_\beta U=-\mathrm{Var}(E)$ (II.08.T01) and $\partial_T=-\beta^2\partial_\beta$ (II.09.T03),

$$\frac{\partial U}{\partial T}=\frac{\mathrm{Var}(E)}{T^2}\ \ge0,\qquad T\frac{\partial S}{\partial T}=\frac{\partial U}{\partial T} .$$

The heat capacity is the variance of $E/T$. At fixed levels, not all equal, $U$ is strictly decreasing in $\beta$, so the mean energy fixes $\beta$ and with it the Gibbs state (II.09.T04): the temperature is not an additional variable but a reading of the state, determined by the energy and the parameters.

Appendix A.9 holds the proofs, the response of the entropy (II.09.T03), and an example off the Gibbs family in which mean energy and entropy do not fix the weights (II.09.X01).


## 10. Entropy production in thermal processes

*Paper II, chapter 10.*

### 10.1 The entropy of a step

$$S(q)\ \ge\ S(p),\qquad q_b=\sum_ap_aw_{ab} . \qquad\text{(II.10.T02)}$$

A step is given by a doubly stochastic matrix, weights $w_{ab}\ge0$ on pairs of levels with all row sums and all column sums equal to one; $p$ are the weights before it, $q$ those after, and $S(p)=-\sum_ap_a\ln p_a$. Such a step leaves equal weights unchanged and in this sense prefers no level; a mixture of permutations of the levels is one. The proof uses the concavity of $-x\ln x$: each $q_b$ is a mean of the $p_a$ by the column sums, so

$$-q_b\ln q_b\ \ge\ \sum_aw_{ab}\,(-p_a\ln p_a) ,$$

and the sum over $b$ with the row sums gives the result. A permutation preserves the entropy; a proper mixture can raise it, and represents an evolution whose details are not followed.

### 10.2 Heat and work with a reservoir

A reservoir is a finite system in Gibbs weights at one $\beta>0$, uncorrelated with the system before the step. For a system in any weights whose levels are changed from $E$ to $E'$, and any step on the pairs of levels of system and reservoir, with $Q=-\Delta E_R$ the energy the system receives from the reservoir and $W=\Delta U_S-Q$ the rest of the change of its energy, and $T=1/\beta$ (II.10.C05),

$$\Delta S_S\ \ge\ \beta\,Q,\qquad W\ \ge\ \Delta\big(U_S-T\,S_S\big) .$$

For a symmetric joint step that conserves the energy, at fixed levels, $W=0$ and $\Delta U_S=-\Delta E_R$: the first law with a reservoir (II.10.C03). In general the joint step does not lower the joint entropy, which is $S_S+S_R$ before the step, when the two are uncorrelated, and at most the sum of the two entropies after it; for the reservoir, whose levels are fixed, $\Delta S_R=-\beta Q-D\le-\beta Q$, where $D=\sum_ir'_i\ln(r'_i/r_i)\ge0$ is the relative entropy of its weights $r'$ after the step with respect to its Gibbs weights $r$. The second law rests here on two assumptions: a step with unit row and column sums; and a reservoir in Gibbs weights that is uncorrelated with the system before each step, the correlations made by the step being discarded. The direction of the second law is the direction in which the details of a mixing step or the correlations are omitted; whether that omission is always legitimate is not decided by the model.

### 10.3 Thermal contact

For continuous exchange by jumps with positive rates in detailed balance at each reservoir, the entropy production of II.08.C02 summed over the reservoirs is not negative, $\dot S-\sum_r\beta_r\,\dot Q_r\ge0$ for positive weights (II.10.C06). Here $-\beta_r\dot Q_r$ is identified with the rate of change of the entropy of the reservoir, exactly so when the reservoir stays in its Gibbs weights. For a system with levels not all equal, in contact with two reservoirs at $\beta_1$, $\beta_2$, a stationary state then has (II.10.C01)

$$\dot Q_1+\dot Q_2=0,\qquad(\beta_2-\beta_1)\,\dot Q_1\ \ge0,\qquad\dot Q_1=0\ \text{exactly when}\ \beta_1=\beta_2 .$$

Heat flows from the hotter reservoir to the colder, and the flow vanishes exactly when the temperatures are equal; this is the zeroth law in this model. That equal temperatures give no flow is nearly contained in the assumptions; the content is the converse.

### 10.4 The limit of low temperature

As $T\to0$ the entropy of the Gibbs state tends to $\ln g_0$, with $g_0$ the multiplicity of the lowest level, and this limit is zero exactly when that level is non-degenerate (II.10.T03). A system that has a level above the lowest and whose weights are all positive is not brought exactly into its lowest level by finitely many steps, each with a fresh finite reservoir at a positive temperature (II.10.C08).

Appendix A.10 holds the proofs and the full conditions, law by law, with detailed balance from a joint step (II.10.C02), the least work from an equilibrium state (II.10.C04), the cost of approaching the lowest level (II.10.C09) and the unattainability of the limit $T\to0$ at constant entropy (II.10.C10).


## 11. Exchange terms and characteristic constants

*Paper II, chapter 11.*

### 11.1 Exchange between the balances

$$\int\mathbf C\cdot\mathbf E\,dV=q\,\dot{\mathbf r}\cdot\mathbf E=\dot K . \qquad\text{(II.11.T01)}$$

The power that the field delivers to a charge is the rate at which the energy $K$ of the charge grows, for a charge of fixed extended shape with $\mathbf M=0$, $\mathbf E$ in the second term being the field averaged over the shape (II.06.T06, II.07.T04). In each pair of balances of the paper the term that one side loses is the term the other side gains (II.11.T01): between the field and a charge the power $q\,\dot{\mathbf r}\cdot\mathbf E$ and the rate of momentum $\int(\rho\mathbf E+\mathbf C\times\mathbf B)\,dV$, between the field and a charged wave the densities of these two, between a system and a reservoir the heat $Q=-\Delta E_R$.

### 11.2 The two characteristic constants

The two characteristic constants are not identified by the paper (II.11.P01): $c_*$ is the constant of a kinematic family and $c_{\rm EM}=\sqrt{H/\rho_s}$ that of the field, and $c_{\rm EM}=c_*$ is the matching condition $H/\rho_s=c_*^2$, which no chapter derives and none needs.

Appendix A.11 holds the tables of exchange terms, of constants (II.11.D01), signs (II.11.D02) and readings (II.11.D03), and the domain of validity of each chapter.


## Common couplings and balances

The classical equations are obtained branch by branch from the two principles of Paper I and named constitutive choices. A change of scale on the sum and the difference of a converted time and a length, an assignment that is a choice (II.02.C05), gives the hyperbolic transformations (II.02.T06):

$$u'=e^{\sigma}u,\qquad v'=e^{-\sigma}v,\qquad u'v'=uv .$$

The flat reference of this kinematics and the static gravitational family are two configurations of one geometry with a scale dimension (II.03.T08), the second with the clock rate and the radial factor of length reciprocal, $N=e^{-\sigma(r)}$ and $\sqrt{q_{rr}}=e^{\sigma(r)}$ (II.03.T06). In flat space, with one clock rate multiplying the whole local energy reading of every body, $H=N\varepsilon$, the canonical equations give free fall, with the same acceleration for all bodies of one kinematic family at the same place with the same rate of place (II.03.T02). The null source law and conservation of the source, both inputs, give the field equation $\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda\,g=\kappa_{\rm g}\,T$, with $\Lambda$ undetermined (II.03.C01).

Motion is the stationarity of a chosen action functional, $\frac{d}{dt}L_v=L_q$ (II.04.T02). One functional gives the four equations of the electromagnetic field, two as identities of the representation and two as conditions of stationarity (II.06.C01), and its coupling term gives the force on a charge, $q(\mathbf E+\dot{\mathbf r}\times\mathbf B)$ (II.07.T01). For finitely many levels the Gibbs weights $p_i=e^{-\beta E_i}/Z$ are the unique maximizer of the entropy at a given mean energy, the principle of largest entropy being an input (II.08.C01); along Gibbs states $dU=\delta W_{\rm on}+T\,dS$ (II.09.T01), and a step with unit row and column sums does not lower the entropy (II.10.T02).

The branches meet in their exchange terms: in each pair of balances the term that one side loses is the term the other gains, between the field and a charge the power $q\,\dot{\mathbf r}\cdot\mathbf E$, between a system and a reservoir the heat (II.11.T01). The two characteristic constants are not identified: $c_{\rm EM}=c_*$ is the matching condition $H/\rho_s=c_*^2$, which no chapter derives and none needs (II.11.P01).

The most important open points are a derivation of the constitutive choices from the two principles; how matter determines the clock rate, and with it the relation between the two derivations of gravitation, from the clock rate and from the null source law; the equality of the two characteristic constants; and one geometry for matter and for light. Appendix B gives the full account of what is conditional and what is open. Paper III builds on the relation $\omega^2=\omega_0^2+c_*^2k^2$ (II.02.T05) and on the two configurations of the geometry (II.03.T06), and Paper IV on that geometry with the reciprocal action of a change of scale (II.02.T06, II.03.T06 to II.03.T08), the constants, sources and readings, the two derivations of gravitation and the Gibbs family.


## Statements, verification and the role of AI

### The numbered statements and how to read them

Each chapter opens with its equation and shows its main results, others being named in a sentence; the statements in full, with their conditions, proofs and formal declarations, are in Appendix A, section by section. A numbered statement carries the paper, the chapter, a letter for its class (F a basic form of the theory, D a definition, T a theorem, P a proposition, C a conditional theorem, I an input, H a choice, X an example or counterexample, N a numerical result, K a known result, Q an open question) and a number. A statement marked *formal* has been verified in Lean 4, in full or, where marked *formal in part*, for the part named; *formal at a point* and *formal in a model* are cases of *formal in part*, in which the formal part concerns values at one point or one model. The Supplemental Material lists every statement with its evidence and the formal declarations. Where a statement restates one of Paper I, its section of Appendix A names the chapter or the statements of Paper I at its beginning; the pairs are listed in the file `papers/common/restatements.tsv` of the repository.

Chapters 1 and 11 assemble material of the other chapters and prove little of their own.

**Principal and supporting statements.** The principal results rest on the following statements, which can be read first. One geometry for the kinematic and the static gravitational branch: II.02.T06, II.03.T06, II.03.T07, II.03.T08; kinematics from reciprocity and closure: II.02.T01, II.02.C01, II.02.C02, II.02.T02, II.02.T05, II.02.C03; gravitation as a property of readings: II.03.T02, II.03.T01, II.03.T05, II.03.C01; the field equations and the balances: II.06.T01, II.06.C01, II.06.T04, II.06.T06, II.07.T01, II.07.T03, II.07.T04; mechanics: II.04.T02, II.04.T01, II.05.T04; equilibrium and the laws of thermodynamics: II.08.C01, II.08.C02, II.09.T01, II.10.C01, II.10.T02, II.10.C05, II.10.T03, II.10.C08. The other numbered statements are supporting material: definitions, examples and counterexamples, statements of detail, and comparisons. A statement of detail holds within the range and under the conditions that it names. A comparison with an established result compares results only, within the stated domain, and is not a verdict on either side.

### Derivations from individuals and from collective rules

Derivations that start from collective rules are retained beside those that start from individuals: the Gibbs form is obtained from a principle of selection (II.08.C01) and appears again, for mean occupations, as the form of the strictly positive occupations at which the rate of $\sum_af_a\ln f_a$ is zero under a collision equation, when number, momentum, energy and their linear combinations are the only quantities that the collisions conserve (II.08.C06); detailed balance is assumed in one model (II.08.C02) and derived, for the kernel of one joint step, in another (II.10.C02).

### Known results and existing work

Most of the equations derived here have the form of those of established classical physics, and they are named as such where they appear: the Lorentz transformations along one direction (chapter 2); Einstein's equation with a cosmological constant (chapter 3); the equations of Newton, Euler–Lagrange, Hamilton and Hamilton–Jacobi, and Liouville's theorem (chapters 4, 5); Maxwell's equations, the Lorentz force and the Poynting flux (chapters 6, 7); the Gibbs weights and Boltzmann's theorem on the functional of the collision equation (chapter 8); the laws of thermodynamics (chapters 9 and 10). Established theory is a comparison and not the standard by which a result is admitted here.

What this paper adds is an account of the premises on which each equation rests within one foundation:

- the characteristic constant defined without velocity, from the closure of a family of maps written in frequency and wave number (II.02.T05);
- universality of free fall from one energy reading with one clock rate and one constant $c_*$ (II.03.T02), kept separate from the field equation;
- the inventory of premises: one list of the principal constitutive choices (II.01.H01) and one set of tables of constants, signs and readings (Appendix A.11);
- finite-model counterparts of the laws of thermodynamics, with each premise stated (chapter 10).

The original publications are given in Appendix A under *Known results* and in the references. No priority is claimed for the results named as known. Many of the other statements are elementary or standard; the contribution here is their place in one foundation, the statement of the premises of each, and their formal verification.

### Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in brief written form and gave them to an AI system (Claude, Anthropic).

From these texts the AI system developed the detailed derivations under the author's direction and wrote the formal text. The literature was collected by both.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program used for the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.


## Symbols of Paper II

This table lists the principal symbols of the paper. Where a letter has more than one meaning, the chapters are given, and each chapter states which meaning is used.

| Symbol | Meaning | Chapters |
|---|---|---|
| $J$; $a,b,c,d$ | a map of the increments $(dt,dx)$; its entries | 2 |
| $R$ | the reflection $\mathrm{diag}(1,-1)$ | 2 |
| $B$; $p$, $q$ | the generator of a one-parameter family; its two entries | 2 |
| $\eta$, $\zeta$ | the parameter of a family; $\zeta=\lambda\eta$, written $\sigma$ in the main text for $p,q>0$ | 2 |
| $K$ | the constant of a closed family, $b=Kc$ | 2 |
| $c_*$ | the characteristic constant of a hyperbolic family | 2, 3, 5, 6, 7, 11 |
| $\omega$, $k$, $\mathbf k$; $\omega_0$ | frequency and wave number; frequency in the description where the process stays at one place | 2, 6 |
| $u$ | the ratio $c/a$ of a member; the rate of place of a process | 2 |
| $N$ | the rate of clocks at a place | 3, 5, 11 |
| $\varepsilon$, $\varepsilon_0$; $c_2$ | the local energy reading of a body, with $H=N\varepsilon$, and its value at rest; $c_2=c_*^2$ | 3, 5 |
| $H$ | a Hamiltonian (3, 4, 5, 8); the stiffness of the generator of the field (6, 7, 11) | |
| $S$ | $\nabla N\cdot\mathbf p$ (3); a symmetric matrix (3, the lemma); an action functional (4); an entropy (8, 9, 10) | |
| $\eta$ (metric) | $\mathrm{diag}(-1,1,\dots,1)$; also the coefficient of entropy per area in II.03.C03 | 3 |
| $g$, $\mathrm{Ric}$, $\mathrm{Scal}$, $T$ | metric, Ricci array, its trace, source | 3 |
| $\kappa_{\rm g}$ | the constant of the field equation of the geometry, written $\kappa$ in Appendix A.3 and Appendix A.11 | 3 |
| $\Lambda$ | the constant of the field equation | 3 |
| $f$ | the function with $\mathrm{Ric}-\kappa_{\rm g}T=fg$, and a configuration $s=f$ (3); a density on the space of states (5, 8); a generalized force (9) | |
| $A(r)$; $m$ (a length) | the profile of the static family; its constant | 3, 5 |
| $q$, $p$; $m$ | configuration and momentum; mass | 5, 4 |
| $V$; $T$ (kinetic) | potential; kinetic energy | 5, 4 |
| $E$, $h$, $y$; $p=h^2/m$; $\ell$ | constants of an orbit ($h$ is written $j$ in chapter 3) and $1/r$; a length of the orbit; the proper time read as a length, $c_*\tau$ | 3, 5 (II.05.C01) |
| $W$, $\boldsymbol\omega$, $I$, $\mathbf L$ | generator of a turning; its vector; inertia matrix (in II.02.T01 $I$ is the identity); angular momentum | 5 |
| $L$, $v$, $s(q,t)$ | Lagrangian; the rate as an argument; a solution of the Hamilton–Jacobi equation | 4 |
| $\mathbf a$, $\psi$ | the generator of deformation and its scalar | 6, 7 |
| $\rho_s$, $H$, $\gamma$ | inertia, stiffness and conversion constant of the generator | 6, 7, 11 |
| $\mathbf X$, $\mathbf Y$; $\mathbf E$, $\mathbf B$ | $\partial_t\mathbf a+\nabla\psi$, $\nabla\times\mathbf a$; $-\gamma\mathbf X$, $\gamma\mathbf Y$ | 6, 7 |
| $\Phi$, $\mathbf A_s$ | $\gamma\psi$, $\gamma\mathbf a$ (6, 7); in chapters 3 and 5 $\Phi$ is the potential in $N=1+\Phi/c_*^2$ | |
| $\epsilon_s$, $\kappa$ | $\rho_s/\gamma^2$, $\gamma^2/H$ | 6, 7 |
| $\rho$, $\mathbf C$, $\mathbf M$; $\mathbf J_{\rm eff}$ | source data; $\mathbf C+\nabla\times\mathbf M$ | 6, 7 |
| $c_{\rm EM}$ | $\sqrt{H/\rho_s}$ | 6, 11 |
| $u$ (energy), $\mathbf P$; $\mathbf g$, $T_{ij}$ | density and flux of field energy (in chapter 5 $\mathbf P$ is the total momentum); density of field momentum and stress | 6, 7 |
| $\mathbf r$, $q$ (charge), $L_m$, $K(\mathbf p)$ | place and charge of a particle; its Lagrangian; its energy | 7 |
| $\psi_m$; $a$, $b$, $V_0$ | a wave of matter; its two constants and potential | 7 |
| $\sigma$, $K_s$, $g_m$, $\rho_m$, $R_\xi$ | the scalar of deformation; its stiffness, coupling, source; the response to a state $\xi$ | 7 |
| $\sigma$; $u$, $v$; $U$, $V$, $P_U$, $P_V$ | the scale parameter of the reciprocal action; the two readings on which it acts; the reciprocal readings on a configuration and their duals | 2, 3 |
| $f_m$, $N_m$, $q_{rr}$ | the configuration of scale of the static family, its clock and the radial entry of its spatial metric | 3 |
| $p_i$, $E_i$; $Z$, $\beta$, $T$, $U$ | weights and levels; partition function, inverse temperature, temperature, mean energy | 8, 9, 10 |
| $\Gamma$ | covariance | 8 |
| $W_{ij}$; $a$, $b$ (rates) | rates of jumps; upward and downward rates of two levels | 8, 10 |
| $n_x$, $k$ (rate), $s$ (spacing), $D$ | mean occupations, hopping rate, spacing, diffusion coefficient | 8 |
| $f_a$, $w$, $C_a$; $\nu$ | occupations of labels, collision rates, collision term; reversal rate | 8 |
| $\delta W_{\rm on}$, $\delta Q$; $F$; $y$ | work on the system, heat; free energy; an external parameter | 9 |
| $w_{ab}$, $q_b$; $Q$, $W$; $D$ | weights of a step and the weights after it; heat and work in a step; relative entropy of the reservoir after a step | 10 |
| $m$ (bound) | a lower bound of joint weights | 10 |


## References

### Literature

- Arnold (1989) — V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, New York, 1989.
- Bailey et al. (1977) — J. Bailey et al., Measurements of relativistic time dilatation for positive and negative muons in a circular orbit, *Nature* 268 (1977) 301–305.
- Bekenstein (1973) — J. D. Bekenstein, Black holes and entropy, *Physical Review D* 7 (1973) 2333–2346.
- Boltzmann (1872) — L. Boltzmann, Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen, *Sitzungsberichte der Akademie der Wissenschaften zu Wien* 66 (1872) 275–370.
- Botermann et al. (2014) — B. Botermann et al., Test of time dilation using stored Li$^+$ ions as clocks at relativistic speed, *Physical Review Letters* 113 (2014) 120405.
- Callen (1985) — H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Wiley, New York, 1985.
- Clausius (1865) — R. Clausius, Ueber verschiedene für die Anwendung bequeme Formen der Hauptgleichungen der mechanischen Wärmetheorie, *Annalen der Physik und Chemie* 125 (1865) 353–400.
- Coddington and Levinson (1955) — E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw-Hill, New York, 1955.
- Delva et al. (2018) — P. Delva et al., Gravitational redshift test using eccentric Galileo satellites, *Physical Review Letters* 121 (2018) 231101.
- Einstein (1905a) — A. Einstein, Zur Elektrodynamik bewegter Körper, *Annalen der Physik* (4) 17 (1905) 891–921.
- Einstein (1905b) — A. Einstein, Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen, *Annalen der Physik* (4) 17 (1905) 549–560.
- Einstein (1915a) — A. Einstein, Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin, 1915) 831–839.
- Einstein (1915b) — A. Einstein, Die Feldgleichungen der Gravitation, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin, 1915) 844–847.
- Einstein (1917) — A. Einstein, Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin, 1917) 142–152.
- Einstein (1919) — A. Einstein, Spielen Gravitationsfelder im Aufbau der materiellen Elementarteilchen eine wesentliche Rolle?, *Sitzungsberichte der Preußischen Akademie der Wissenschaften* (Berlin, 1919) 349–356.
- Esposito, Lindenberg and Van den Broeck (2010) — M. Esposito, K. Lindenberg and C. Van den Broeck, Entropy production as correlation between system and reservoir, *New Journal of Physics* 12 (2010) 013013.
- Genova et al. (2018) — A. Genova et al., Solar system expansion and strong equivalence principle as seen by the NASA MESSENGER mission, *Nature Communications* 9 (2018) 289.
- Gibbs (1902) — J. W. Gibbs, *Elementary Principles in Statistical Mechanics*, Charles Scribner's Sons, New York, 1902.
- Hamilton (1834) — W. R. Hamilton, On a general method in dynamics, *Philosophical Transactions of the Royal Society of London* 124 (1834) 247–308.
- Hamilton (1835) — W. R. Hamilton, Second essay on a general method in dynamics, *Philosophical Transactions of the Royal Society of London* 125 (1835) 95–144.
- Hardy, Littlewood and Pólya (1934) — G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, Cambridge, 1934.
- Hawking (1975) — S. W. Hawking, Particle creation by black holes, *Communications in Mathematical Physics* 43 (1975) 199–220.
- von Ignatowsky (1910) — W. von Ignatowsky, Einige allgemeine Bemerkungen über das Relativitätsprinzip, *Physikalische Zeitschrift* 11 (1910) 972–976.
- Jackson (1999) — J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, New York, 1999.
- Jacobi (1837) — C. G. J. Jacobi, Über die Reduction der Integration der partiellen Differentialgleichungen erster Ordnung zwischen irgend einer Zahl Variabeln auf die Integration eines einzigen Systemes gewöhnlicher Differentialgleichungen, *Journal für die reine und angewandte Mathematik* 17 (1837) 97–162.
- Jacobson (1995) — T. Jacobson, Thermodynamics of spacetime: the Einstein equation of state, *Physical Review Letters* 75 (1995) 1260–1263.
- Jaynes (1957) — E. T. Jaynes, Information theory and statistical mechanics, *Physical Review* 106 (1957) 620–630.
- Jun et al. (2014) — Y. Jun, M. Gavrilov and J. Bechhoefer, High-precision test of Landauer's principle in a feedback trap, *Physical Review Letters* 113 (2014) 190601.
- Lagrange (1788) — J. L. Lagrange, *Méchanique analitique*, Veuve Desaint, Paris, 1788.
- Lambert and Le Poncin-Lafitte (2009) — S. B. Lambert and C. Le Poncin-Lafitte, Determination of the relativistic parameter gamma using very long baseline interferometry, *Astronomy and Astrophysics* 499 (2009) 331–335.
- Lenard (1978) — A. Lenard, Thermodynamical proof of the Gibbs formula for elementary quantum systems, *Journal of Statistical Physics* 19 (1978) 575–586.
- Liouville (1838) — J. Liouville, Note sur la théorie de la variation des constantes arbitraires, *Journal de Mathématiques Pures et Appliquées* 3 (1838) 342–349.
- Lorentz (1904) — H. A. Lorentz, Electromagnetic phenomena in a system moving with any velocity smaller than that of light, *Proceedings of the Royal Netherlands Academy of Arts and Sciences* 6 (1904) 809–831.
- The mathlib Community (2020) — The mathlib Community, The Lean mathematical library, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381.
- Maxwell (1865) — J. C. Maxwell, A dynamical theory of the electromagnetic field, *Philosophical Transactions of the Royal Society of London* 155 (1865) 459–512.
- de Moura and Ullrich (2021) — L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, Springer, Cham, 2021, pp. 625–635.
- Nernst (1906) — W. Nernst, Ueber die Berechnung chemischer Gleichgewichte aus thermischen Messungen, *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1906) 1–40.
- Nernst (1912) — W. Nernst, Thermodynamik und spezifische Wärme, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin, 1912) 134–140.
- Noether (1918) — E. Noether, Invariante Variationsprobleme, *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1918) 235–257.
- Park et al. (2017) — R. S. Park et al., Precession of Mercury's perihelion from ranging to the MESSENGER spacecraft, *The Astronomical Journal* 153 (2017) 121.
- Poynting (1884) — J. H. Poynting, On the transfer of energy in the electromagnetic field, *Philosophical Transactions of the Royal Society of London* 175 (1884) 343–361.
- Pusz and Woronowicz (1978) — W. Pusz and S. L. Woronowicz, Passive states and KMS states for general quantum systems, *Communications in Mathematical Physics* 58 (1978) 273–290.
- Reeb and Wolf (2014) — D. Reeb and M. M. Wolf, An improved Landauer principle with finite-size corrections, *New Journal of Physics* 16 (2014) 103011.
- Schnakenberg (1976) — J. Schnakenberg, Network theory of microscopic and macroscopic behavior of master equation systems, *Reviews of Modern Physics* 48 (1976) 571–585.
- Schwarzschild (1916) — K. Schwarzschild, Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin, 1916) 189–196.
- Tishchenko et al. (2013) — V. Tishchenko et al., Detailed report of the MuLan measurement of the positive muon lifetime and determination of the Fermi constant, *Physical Review D* 87 (2013) 052003.
- Touboul et al. (2022) — P. Touboul et al., MICROSCOPE mission: final results of the test of the equivalence principle, *Physical Review Letters* 129 (2022) 121102.
- Unruh (1976) — W. G. Unruh, Notes on black-hole evaporation, *Physical Review D* 14 (1976) 870–892.
- Yahalom (2022) — A. Yahalom, The weak field approximation of general relativity, retardation, and the problem of precession of the perihelion for Mercury, arXiv:2205.03228 (2022).


## Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

### A.0 What is taken from Paper I

**Order.** The concrete realizations of time and space come first (chapters 2, 3); mechanics (4, 5), fields (6, 7), statistics (8) and thermodynamics (9, 10) follow. Statistical readings of gravitation are not treated in this paper; they are reserved for Paper IV, chapter 5.

#### The two principles

The theory starts from two principles.

- **A0.** Two distinct actions $A\ne B$ on one object have equivalent outcomes: $AG\doteq BG$. (I.02.F01.)
- **A1.** An action on an object together with an action on its self-composition equals a source given independently: $\mathcal L(X)+\mathcal R(X^2)=K$. (I.02.F02.)

In this paper A0 appears as the statement that an equation of motion, or a law of exchange, is the set of objects on which two actions agree (II.05.P02, II.03.P01). Each such appearance is marked as a *representation*: writing a law in the form A0 does not derive the law. A1 appears through the following lemma.

**The bridge (I.02.T02).** Let $D$ be an additive map of an algebra with $D(ab)=D(a)\,b+a\,D(b)$. If $DG=BG$ then $D^2G=(DB+B^2)\,G$.

*Proof.* $D(BG)=D(B)\,G+B\,D(G)=D(B)\,G+B\,BG$. ∎

No inverse of $G$ is used. In this paper the lemma is the step from a first-order to a second-order relation: for a turning frame (II.05.T06), and for the partition function, where $X=Z'/Z$ and $K=Z''/Z$ (II.08.T01). In the second case the source is defined from the generating function; the relation then organizes the quantities and makes no prediction.

**Where the two principles enter, chapter by chapter.** *Chapter 2:* the action of a change of scale on two directions of opposite weight, which keeps their pairing (I.10.T04; II.02.T06). *Chapter 3:* the reduction to a configuration of scale (I.11.T02; II.03.T06), and A0 as a representation of free fall (II.03.P01). *Chapter 4:* a closed response and its action functional (I.04.T06; II.04.T02). *Chapter 5:* A0, the equation of motion as the agreement of two actions (II.05.P02), and the bridge (II.05.T06). *Chapter 6:* again a functional and its stationarity, and the identities of a field strength (I.07.T03; II.06.T02). *Chapter 7:* the functional of chapter 6, realized for particles. *Chapter 8:* states (I.13.D01) and, through the bridge, A1 in the partition function (I.02.T02, I.13.T03; II.08.T01). *Chapter 9:* the Gibbs family (I.13.T05, I.13.T06) and the criterion for an evolution to close on a reading (I.16.T01). *Chapter 10:* exchange with reservoirs (I.13.C01). A0 and A1 stand in the equations themselves in chapters 3, 5 and 8; the other chapters use the results of Paper I named here. In each chapter the constitutive choices of II.01.H01 are added.

#### Variation

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

**Admissible variation (I.20.D02).** In Paper I an admissible variation is a change of the object, of the actions or of the correspondence under which both outcomes and their comparison stay defined. In this paper only the history is varied, and the class is restricted further, by a choice of this paper: fixed end points (premise L2 of chapter 4) or vanishing boundary terms (chapter 6).

**A closed response has an action functional (I.04.T06).** A continuously differentiable response $\alpha$, a rule that assigns to a history $c$ a linear function $\alpha_c$ of variations, is the differential of a functional $S$ on an open region star-shaped about $c_0$ when $D\alpha_c[u](v)=D\alpha_c[v](u)$; then $S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau$.

*Proof.* The derivative of $S$ in the direction $v$ is $\int_0^1\big(\alpha(v)+\tau\,D\alpha[v](c-c_0)\big)d\tau$; by the symmetry the integrand is $\frac{d}{d\tau}\big[\tau\,\alpha_{c_0+\tau(c-c_0)}(v)\big]$. ∎

The equation does not fix the functional (I.05.X04); a closed response fixes it up to a constant on a star-shaped region. Chapters 4 and 6 each choose one functional.

#### Readings and reduction

**A reading** is a map from states to values. A relation $C(G,J)=0$ between an object and a response is a *constitutive relation* (I.08.D01); the readings of rest energy and of inertia at rest of a branch $\omega(\mathbf k)$ are $a\,\omega(0)$ and $a$ divided by the second derivative of $\omega$ at $\mathbf k=0$ (I.08.D03), and in the branch $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ they are in the ratio $c_*^2$ when the additive constant of the rest energy is set to zero (I.08.C01).

**When an evolution closes on a reading (I.16.T01).** Let $U$ be a map of states and $r$ a reading onto its values. A map $V$ of values with $r\circ U=V\circ r$ exists exactly when $r(x)=r(y)$ implies $r(Ux)=r(Uy)$.

*Proof.* If $V$ exists, equal readings give equal $V(r(x))$. Conversely define $V(r(x))=r(Ux)$; the condition says this does not depend on the choice of $x$. ∎

This result is used in chapter 9: macroscopic variables that are not constant have an evolution of their own under every map of a family of states into itself only when they distinguish its states; for given steps the criterion decides.

#### Time, space and the effective geometry

- There is one direction of history, when the increments form a non-zero real normed space of finite dimension and the forward increments a closed pointed set that with its negative is the whole space (I.09.C01), and there are three directions of space, under a non-zero alternating bilinear product of directions that is equivariant under rotations (I.09.C02). Both are conditional selections. This paper works in one time and three space dimensions and says where a statement holds in any dimension.
- An increment $(dt,d\mathbf x)$ and the pair $(\omega,\mathbf k)$ are paired by the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$; the dual vector $(\omega,-\mathbf k)$ transforms by the inverse transpose of the map of increments, so that the phase is preserved (I.12.T02; for the dual vector on a configuration see I.10.T01). Frequency and wave number are the basic spectral readings; a rate of place is a ratio derived from them.
- The effective geometry is a metric with its torsion-free connection, a selected realization (I.12.D01). The null source law and the conservation of the source are inputs (I.12.I01, I.12.I02).

#### Fields

A field is a family of values indexed by places and times. For commuting derivatives $D_i$ and a potential $P$, the field strength $F_{ij}=D_iP_j-D_jP_i$ satisfies the cyclic identity, and the source defined as its divergence is conserved (I.07.T03).

*Proof.* Each term $D_iD_jP_k$ occurs twice with opposite signs in the cyclic sum. $D_iD_jF_{ij}=0$ because $F$ is antisymmetric and the $D_i$ commute. ∎

#### Statistical inputs

- A *state* assigns to each observable a mean, linearly, with non-negative means of squares and mean one of the unit; for finitely many levels it is a list of weights (I.13.D01). $\Gamma(X,Y)$ is the mean of the product of the centred observables.
- The covariance of sums is the sum of the covariances, with no assumption of independence, and the mean of $N$ observables concentrates exactly when the sum of all their covariances is $o(N^2)$ (I.13.T01, I.13.T02). The proofs are given in II.08.T03.
- Sums over infinitely many levels need convergence, and an entropy depends on the reference measure (I.13.T04, I.13.X01).
- The reading of a weight as a probability is an input of Paper I (I.15.I01) and is used in chapters 8 to 10.
- *Statistical generation* (I.13.T03): for a generating function $M(t)=\langle e^{tX}\rangle$ of a self-adjoint $X$, the logarithmic derivative $m=M'/M$ is the mean in the tilted state, for real $t$ and on the commutative algebra generated by $X$, and $m'=M''/M-m^2$ is its variance; this is the bridge with $D=d/dt$. The result is used in II.08.T01 with $M=Z$.
- The selection of equilibrium by the largest entropy at fixed mean is an input (S3 of chapter 8).

#### The results of Paper I used, by chapter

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

#### The equations of chapter 0, with their domains and conditions

The equations displayed above hold under the conditions stated with them; a result cited without its equation has the domain given in Paper I.

#### Conditions and open points of chapter 0

**What a reader needs from Paper I.** Only the longer proofs are needed: those of the selection theorems for the dimensions (I.09) and of the theorem on periods of a closed response (I.04, I.05.T07), which this paper does not use beyond star-shaped regions.

**Geometric premises of this paper, in one list.** The premises are: one time and three space dimensions (conditional selections); the flat Euclidean space of chapters 4 to 8, apart from Appendix A.5 (Orbits in the static family); pairing of increments with dual vectors; a one-parameter group of transformations inverted by the reflection, or reciprocity and closure, with transverse lengths unchanged and, in three dimensions, one constant for all directions (chapter 2); the assignment of two readings to a scale block (II.02.C05); the measures $d\tau=N\,dt$ and $g_{ij}dx^idx^j+h\,ds^2$ of the scale-dependent form of the theory with its configurations $s=f$ (Paper I, *The deformation theory and its scale-dependent form*, C2 and C5; I.11.T02), and the data of the static geometry on them (chapter 3, G5); one clock rate for every process, in flat space (chapter 3, G1); a metric with its torsion-free connection, the null source law and conservation (chapter 3); a geometry with local horizons, for the horizon route (II.03.C03); a static family with a flux law, and geodesic motion of a test body in it (II.03.C04, II.05.C01). The list of the principal constitutive choices is II.01.H01.

**What is reserved.** Statistical and entropic readings of gravitation are treated in Paper IV, chapter 5. Quantum statistics is treated in Paper III and is not used here.

### A.1 The classical description and its constitutive choices

**Scope.** The chapter assembles the components of the map in one table and the constitutive choices in a second.

#### Definitions

**II.01.D01 (Definition).** A *description* of a system consists of:

1. *degrees of freedom*: a set of configurations, a point of $\mathbb R^n$ for bodies (chapter 5) or a pair of functions $(\mathbf a,\psi)$ on space and time for the field (chapter 6);
2. *motion*: a history, a map from an interval of time to configurations;
3. *states*: what must be given at one time to fix a history — a configuration with its rate or its momentum; for an ensemble, a list of weights or a density (chapter 8);
4. *sources*: functions given independently of the object they act on — a force, the source data $\rho$, $\mathbf C$, $\mathbf M$ of a field, the source $T_{ab}$ of the geometry;
5. *observables*: readings, maps from states to values, with a unit and a reference;
6. *constraints*: relations among configurations or rates that hold at all times. None is treated in this paper beyond the example II.04.X01.

A description is *classical* in the sense of this paper when its observables are functions on the space of states and all of them have simultaneous values in every state. No statement of this paper requires more than this.

**II.01.D02 (Definition).** A *background* is a part of the description that is prescribed and does not respond: the flat time and space of chapters 4 to 8 (apart from Appendix A.5 (Orbits in the static family), which uses the static family), a given clock rate $N(\mathbf x)$ in chapter 3, given source data in chapter 6, a reservoir in chapters 8 to 10. A statement that holds "in a background" does not say how the background is fixed.

#### The map to Paper I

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

#### The constitutive choices of this paper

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

#### The equations of chapter 1, with their domains and conditions

The chapter uses one relation, $C(G,J)=0$ of I.08.D01, and derives no equation.

#### Conditions and open points of chapter 1

**Representability alone.** The table of Appendix A.1 (The map to Paper I) as a whole shows that each item of the classical description has a place in the language of Paper I. That the classical laws follow from that language without the choices of Appendix A.1 (The constitutive choices of this paper) is not claimed.

**Not shown.**
- Constraints are defined but not treated.

### A.2 Reciprocal scale transformations

**Results of Paper I restated and used.** The chapter uses the action of a change of scale on directions of opposite weight (I.10.T04), and one temporal and three spatial directions, each under its condition (I.09.C01, I.09.C02). A dual vector, the pair of frequency and wave number, transforms by the inverse transpose of the map of increments (I.12.T02). The statements of I.12 on families of transformations are proved here in full.

**Premises of this chapter.** The leading route is the action of a change of scale on two directions of weights $1$ and $-1$ (I.10.T04), with the sum and the difference of a converted time and a length assigned to them; the assignment is a choice (II.02.C05). Its members form a one-parameter group inverted by the reflection, so that K1 below is satisfied, with the hyperbolic sign (II.02.T06). Without the assignment there are two alternative premises, each a choice; under them the sign that distinguishes the branches is a datum.

- *(K1) A one-parameter group with reflection.* The transformations $J(\eta)$ of the increments $(dt,dx)$ form a group, $J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2)$, differentiable in $\eta$, and the reflection $R=\mathrm{diag}(1,-1)$ of the direction inverts them: $R\,J(\eta)\,R=J(\eta)^{-1}$.
- *(K2) Alternatively: reciprocity and closure* of a family of maps, with no parameter assumed. *Reciprocity:* the map from the second description to the first is the reflected map, $(RJR)\,J=1$. *Closure:* the product of two members is a member. This second route, for members of determinant one, gives the normal forms of the same three branches, with either sign of the diagonal entries; the members through the identity are of the same three forms (Appendix A.2 (The same members from reciprocity and closure)).

**Standing rule.** The basic readings are the entries of the maps, and frequency and wave number. A rate of place appears only as a ratio of two entries. No universal bound on rates is derived or assumed.

**Notation.** $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ acts on $(dt,dx)$. $B$ is the generator, $J(\eta)=e^{\eta B}$. $(\omega,k)$ are frequency and wave number; $\omega_0$ is the frequency of a process in the description in which it stays at one place.

**Known results.** The transformations of the hyperbolic branch have the form of the Lorentz transformations, with $c_*$ in the place of their constant Lorentz (1904), Einstein (1905a); their derivation from reciprocity and a law of composition, without a postulate on light, goes back to von Ignatowsky (1910). II.02.T01 to II.02.C02 follow that known route in the variables of this paper; the statements in terms of frequency and wave number (II.02.T05, II.02.C03) and the counterexample II.02.X01 are worked out here.

#### The generator and the three branches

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

#### The same members from reciprocity and closure

**II.02.C02 (Conditional theorem, under K2; formal).** *Conditions.* Throughout, the members have determinant one and, where the branch through the identity is meant, also $a>0$.

1. If $(RJR)J=1$ then $(\det J)^2=1$; on the branch through the identity $\det J=1$ and $d=a$.
2. In a family of such maps closed under composition, equality of the diagonal entries of a product gives $b_2c_1=c_2b_1$; if some member has $c\ne0$ there is one constant $K$ with $b=Kc$ for all members.
3. If some member has $c\ne0$, the members are $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$ with $a^2-Kc^2=1$; they compose by $a_3=a_2a_1+Kc_2c_1$, $c_3=c_2a_1+a_2c_1$.
4. The family is contained in the normal form of (3), or in the shear with $c=0$ for every member. Where $K>0$ and all members have $a>0$, it is the full hyperbolic family when the parameters of the members contain an interval about zero.

*Proof.* (1) $RJR=\begin{pmatrix}a&-b\\-c&d\end{pmatrix}$, and $(RJR)J=\begin{pmatrix}a^2-bc&b(a-d)\\c(d-a)&d^2-bc\end{pmatrix}$. Equal to the identity, it gives $a=d$ where $b$ or $c$ is not zero, and $a^2-bc=1=\det J$; for $b=c=0$ it gives $a^2=d^2=1$, and $\det J=1$ gives $a=d$. (2) The diagonal entries of $J_2J_1$ are $a_2a_1+b_2c_1$ and $c_2b_1+a_2a_1$; equal by (1) for the product. (3) Substitution. (4) If no member has $c\ne0$, then $a=d=\pm1$ by (1) and the determinant; the other assertions are shown in the paragraph that follows. ∎ *(Formal: `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `closure_gives_K`, `member_normal_form_relation`, `collinear_group`; the form of the members in (3), `collinear_member_form`; that a member with $a>0$ and $K>0$ is the hyperbolic member of exactly one parameter, with $c_*=1/\sqrt K$, `normal_form_member_is_hyperbolic`; the full family from an interval of parameters, `closed_family_with_interval_is_hyperbolic_family`.)*

The sign of $K$ gives the branches again: $K=1/c_*^2>0$ is the hyperbolic one. For $K>0$ the condition $a^2=1+Kc^2$ admits both signs of $a$, and for the shears $a=\pm1$: the members with $a>0$ are those of II.02.T02, the others are their negatives; for $K<0$ both signs belong to one circle. (The shear with $c=0$ for every member and $b\ne0$ is not of the form $b=Kc$ and stands beside them.) The full hyperbolic family is obtained from an interval of parameters, because a set of real numbers closed under addition that contains an interval about zero is the whole line (formal: `additive_set_with_interval_is_line`; for the members themselves, `closed_family_with_interval_is_hyperbolic_family`). Composition alone leaves this sign open. If moreover $a>0$ is required of every member, and not only near the identity (every member preserves the order of events at one place), then $K\ge0$. Indeed, for $K<0$ a member has the entry $a=\cos\theta$ with $0<|\theta|<\pi/2$, the parameters of its powers are the multiples of $\theta$, and for the least $n$ with $n|\theta|\ge\pi/2$ the power has $a=\cos n\theta\le0$ (formal: `circular_member_reaches_nonpositive`). The circular branch is excluded by that requirement, which is a further condition and not part of K2. There is a further criterion: a one-parameter group over the whole line with $a>0$ throughout and $pq\ne0$ has $K>0$, because the circular branch reaches $a<0$ (II.02.T02). This paper only records the criterion and retains the alternatives.

#### Rates within the hyperbolic branch

**II.02.T03 (Theorem; formal).** In the hyperbolic branch let $u=c/a=c_*\tanh\zeta$ be the ratio of the two entries of the first column: the rate of place, in the second description, of a point at rest in the first. Then

1. $|u|<c_*$;
2. for two members in succession, $u_{31}=\dfrac{u_{32}+u_{21}}{1+u_{32}u_{21}/c_*^2}$;
3. the two rates $\pm c_*$ are fixed by composition with every member;
4. $\cosh\zeta=1/\sqrt{1-u^2/c_*^2}$.

*Proof.* (1) $|\tanh|<1$. (2) The addition formula of $\tanh$, or directly $c_3/a_3$ from II.02.C02 (3). (3) Put $u_{21}=\pm c_*$ in (2). (4) $\cosh^2=1/(1-\tanh^2)$. ∎ *(Formal: `speed_bound`, `velocity_composition`, `collinear_group`, `cosh_from_velocity`, `factor_from_velocity`, `hyp_add`; for (3) with the denominator of a member, `fixed_rates_of_member`.)*

**What the bound is and is not.** Statement 1 says that the members of *this* family are labelled by ratios below *its* constant. It is a statement about a parametrization. It does not say that a process described by another family of actions, with another constant, has its rates bounded by $c_*$; and it does not say that all families share one constant.

#### Readings of time and of frequency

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

#### Three dimensions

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

#### The equations of chapter 2, with their domains and conditions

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

#### Conditions and open points of chapter 2

**Conditional.** The hyperbolic branch depends on the sign of $pq$ (II.02.C01); the collinear family on reciprocity and closure (II.02.C02); the relation of time and frequency on matching (II.02.C03); the statement in three dimensions on one constant for all directions (II.02.C04); and the reading of the scale block on an assignment (II.02.C05).

**Alternatives retained.** The two shear branches and the circular branch are retained, as are different constants for different families and different constants for different directions (II.02.X01 shows what is then lost).

**Not shown.**
- Which branch a given family of actions realizes: the sign of $pq$ is data.
- That two families share a constant.
- The same constant for all directions: assumed in II.02.C04.
- A universal bound on rates: not derived, and not claimed.

### A.3 Gravitation: the static geometry, free fall and the field equation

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

#### Free fall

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

#### The pointwise lemma

**II.03.T01 (Theorem, the null-cone lemma; formal).** Let $S$ be a real symmetric matrix on $\mathbb R^{1+m}$, $m\ge1$, with $k^{\mathsf T}Sk=0$ for every $k$ with $k^{\mathsf T}\eta k=0$. Then $S=\lambda\,\eta$ with $\lambda=-S_{00}$.

*Proof.* For $i\ne0$ the vectors $e_0\pm e_i$ are null, so $S_{00}\pm2S_{0i}+S_{ii}=0$: hence $S_{0i}=0$ and $S_{ii}=-S_{00}$. For $i\ne j$, both non-zero, $5e_0+3e_i+4e_j$ is null, because $-25+9+16=0$, so
$$25S_{00}+9S_{ii}+16S_{jj}+30S_{0i}+40S_{0j}+24S_{ij}=0,$$
which with the first step is $24S_{ij}=0$. ∎ *(Formal: `null_cone`.)*

**II.03.X01 (Counterexample: the form matters; formal).** For the Euclidean form on $\mathbb R^2$ the only null vector is zero, so every symmetric $S$ satisfies the hypothesis, and the conclusion fails. The lemma therefore requires a form with null directions. *(Elementary.)* *(Formal: `euclidean_null_is_zero`, `euclidean_form_conclusion_fails`.)*

**Corollary (what the null source law contains).** Applied at each point in an orthonormal frame to $S=\mathrm{Ric}-\kappa T$, with $T$ symmetric: G3 holds exactly when

$$\mathrm{Ric}-\kappa\,T=f\,g\quad\text{for a function }f .$$

Equivalently, the trace-free parts agree: $\mathrm{Ric}-\tfrac1n\mathrm{Scal}\,g=\kappa\big(T-\tfrac1n\mathrm{tr}T\,g\big)$. The null source law supplies the trace-free content of the field equation and no information about its trace. The trace is recovered in the next step. *(Formal, in an orthonormal frame: `null_source_law_iff` at a point, `null_source_law_iff_field` at every point with a function $f$, `null_source_law_iff_trace_free` for the equivalent form; for a metric $P^{\mathsf T}\eta P$ with $P$ invertible, `null_source_law_iff_congruent`. That every metric of this signature has this form at a point is by hand.)*

#### The field equation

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

#### The origin of the null source law

G3 is an input. One route to it follows the known argument of Jacobson from a relation between heat and entropy on local horizons. The argument is restated here, with an indication of what is proved.

**II.03.C03 (Conditional theorem, the horizon route to leading order; formal).** Let $\mathrm{Ric}$ and $T$ stand for the values of $\mathrm{Ric}(k,k)$ and $T(k,k)$, constant on a segment $-\ell\le\lambda\le0$ of a pencil of null generators, and put $\delta Q=-a\int_{-\ell}^0\lambda\,T\,d\lambda$, $\delta S=-\eta\int_{-\ell}^0\lambda\,\mathrm{Ric}\,d\lambda$. If $\delta Q=\frac{a}{2\pi}\,\delta S$ with $a,\ell,\eta\ne0$, then $\mathrm{Ric}=\frac{2\pi}{\eta}\,T$.

*Proof.* $\int_{-\ell}^0\lambda\,d\lambda=-\ell^2/2$; the factors $a$ and $\ell^2/2$ cancel. ∎ *(Formal: `segment_weight`, `clausius_null_law`.)*

The inputs of the route are five: a geometry with local horizons; entropy proportional to area with coefficient $\eta$; local equilibrium, which enters as the equality $\delta Q=(a/2\pi)\,\delta S$; the identification of the heat flux; a temperature $a/2\pi$ on local horizons. The conclusion holds for one segment; G3, with $\kappa=2\pi/\eta$, requires the five inputs at every point and for every null direction, with the same $\eta$. The route mixes geometric and statistical inputs. The conclusion is proved to leading order in the length of the segment; no control of the remainder is proved as the segment shrinks. The origin of G3 is thus stated, and G3 remains an input of this chapter. *Units.* Here $\delta Q$ and $\delta S$ are taken per unit of transverse area, entropy has no unit, and energy is expressed in units of inverse length, as the temperature $a/2\pi$ is; $2\pi/\eta$ is then an area. For an energy in its own unit, equal to a constant $C$ (energy times length) times the energy in inverse length, the coefficient is $\kappa=2\pi/(C\eta)$, a length over an energy as in II.11.D01.

#### A static exterior family

The figure below compares the two profiles of the following statement.

<!-- figure: static_profiles -->

**II.03.C04 (Conditional theorem; within a chosen family, with the flux law as an added condition; formal in part).** Consider the family $ds^2=A(r)\,dT^2-A(r)^{-1}dr^2-r^2d\Omega^2$, $T=c_*t$, $A>0$, with the torsion-free metric connection.

1. $R_{TT}=A\,(A''/2+A'/r)$, $R_{rr}=-(A''/2+A'/r)/A$, $R_{\vartheta\vartheta}=1-(Ar)'$.
2. *The flux law.* Constancy of $r^2A'$ across spheres is, within the family, $A''/2+A'/r=0$; its solutions are $C_0+C_1/r$, and $R_{\vartheta\vartheta}=1-C_0$.
3. The normalization $A\to1$ at infinity fixes $C_0=1$; the sign $C_1<0$ is a further selection, with $m=-C_1/2>0$. Then $A=1-2m/r$ for $r>2m>0$, all three components vanish, and the quadratic invariant of the curvature (the Kretschmann invariant $R_{abcd}R^{abcd}$) is $48m^2/r^6$.
4. A second profile with the same first-order form, $A=e^{-2m/r}$, has $A''/2+A'/r=2m^2A/r^4\ne0$.

*(Proof: Appendix M.8. Formal: `flux_condition_iff`, `flux_profile_curvature`, `flux_profile_derivatives`, `ricci_temporal_identity`; the general solution on an open interval of positive radii, `flux_law_general_solution_on_interval`, and for all $r>0$, `flux_law_general_solution`; the profile of (3) on the exterior radii, `flux_profile_on_exterior`, with the normalization, `flux_profile_normalized`; that every $C_0+C_1/r$ satisfies the flux law, `flux_profile_general_constants`; the second profile, `sigma_flux_profile`, `sigma_flux_profile_second`; the sums of the displayed terms of $R_{rr}$ and $R_{\vartheta\vartheta}$, as identities of numbers, `ricci_radial_identity`, `ricci_angular_identity`. The coefficients of the connection, the expression of the components of the curvature by them, and the quadratic invariant as a function of $A$ are by hand.)*

The flux law is an added constitutive condition; it is not derived from the two principles of the theory. The constant $m$ is a length; its relation to a mass is not assumed. Both profiles can be written as a reciprocal pair of scale factors $A$, $A^{-1}$ depending on the radius, so that form alone does not select the profile; a dynamics is needed. Within this paper the field equation of II.03.C01, in a region where the source reading $T$ and $\Lambda$ vanish, supplies one: $\mathrm{Ric}=0$ gives, within the family, $A''/2+A'/r=0$ and $1-(Ar)'=0$, that is the flux law with $C_0=1$. The vanishing of the source reading in a region does not imply the vanishing of the curvature there: by (3) the three components of the Ricci array vanish while the quadratic invariant of the curvature equals $48m^2/r^6\ne0$. The zero of the source reading is a zero in the sense of I.20.X01. The flux law is used here as a closure within the family, independently of the field equation.

#### The kinematic and the static gravitational branch in one geometry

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

#### Discussion: one geometric origin of the two branches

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

#### The equations of chapter 3, with their domains and conditions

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

#### Conditions and open points of chapter 3

**Conditional.** The field equation depends on G3 and G4 (II.03.C01); the geodesic motion of a pressureless source on G4 (II.03.C02); the null source law to leading order on the five inputs of the horizon route (II.03.C03); and the static profile on the family and the flux law (II.03.C04).

**Representability alone.** This is the status of universality as an instance of the first principle (II.03.P01).

**Not shown.**
- How matter determines the clock rate $N$ in the first derivation. The two derivations of this chapter are separate; joining them requires the relation between $N$ and the metric, which is given here for the static family only, where II.03.T06 has the clock rate and the spatial metric together. Paper IV, chapter 5, compares the geometric with the statistical account of the mean force for a given $N$.
- A body of finite size, a source with pressure, the limit of a concentrated source.
- That the law under G1 holds beyond leading order: not claimed. G1 changes the reading of time alone and leaves the lengths unchanged; for slow bodies it agrees with the static family of Appendix A.3 (A static exterior family) at leading order, and for the advance of an orbit and for light the static family is used (II.05.C01; Appendix O.3).
- One geometry for matter and for light: not claimed. The behaviour of a signal in the family of Appendix A.3 (A static exterior family) needs a further condition on signals, which is not among the premises of this chapter.
- The remainder of the horizon route; the origin of its inputs.
- Existence and uniqueness of solutions of the field equation.

### A.4 Stationary action and the canonical equations

**Results of Paper I used.** The chapter uses the notion of an admissible variation (I.20.D02) and the following results. A response is the differential of an action functional on a star-shaped region when it is closed (I.04.T06). For the linear response of first order in the time treated in Paper I, tests in the interior recover the equation (I.05.T06; cited for comparison). The equation does not fix the action functional; the response fixes it up to a constant on a star-shaped region (I.05.X04).

**Premises of this chapter.**

- *(L1) The action functional.* $S[q]=\int_{t_0}^{t_1}L(q,\dot q,t)\,dt$ with $L$ of class $C^2$, on histories of class $C^2$.
- *(L2) Admissible variations.* Variations $\eta$ of class $C^2$ with $\eta(t_0)=\eta(t_1)=0$, otherwise arbitrary.
- *(L3) The source of the chosen action.* For the mechanics of chapter 5, $L=\tfrac12m|v|^2-V(q)$. This is a choice of realization: by I.05.X04, other functionals give the same equation.

**Notation.** $v$ stands for the rate in $L(q,v,t)$; $L_q$, $L_v$ are the partial derivatives; $p=L_v$; $H=p\,v-L$.

**Known results.** The Euler–Lagrange equation, the Legendre correspondence, the canonical form and the Hamilton–Jacobi equation are classical: the first is in Lagrange (1788), the characteristic function in Hamilton (1834), the canonical equations in Hamilton (1835), the last in Jacobi (1837); a standard account is Arnold (1989).

#### The first variation

**II.04.D01 (Definition).** The *first variation* of $S$ at $q$ in the direction $\eta$ is $dS_q[\eta]=\frac{d}{d\epsilon}S[q+\epsilon\eta]\big|_{\epsilon=0}$. A history is *stationary* if $dS_q[\eta]=0$ for every admissible $\eta$. The *canonical momentum* is $p=L_v(q,\dot q,t)$.

**II.04.T02 (Theorem, the Euler–Lagrange equation; formal).** Under L1,

$$dS_q[\eta]=\int_{t_0}^{t_1}\Big(L_q-\frac{d}{dt}L_v\Big)\eta\,dt+\Big[L_v\,\eta\Big]_{t_0}^{t_1}.$$

A history is stationary under L2 exactly when

$$\frac{d}{dt}L_v(q,\dot q,t)=L_q(q,\dot q,t)\qquad\text{on }[t_0,t_1].$$

*Proof.* Differentiating under the integral, $dS_q[\eta]=\int(L_q\eta+L_v\dot\eta)\,dt$; integrate the second term by parts. With L2 the boundary term vanishes. If the bracket vanishes the variation is zero. Conversely, if a continuous function $g$ has $\int g\,\eta\,dt=0$ for all admissible $\eta$, then $g=0$: where $g(t_*)\ne0$ take $\eta$ of one sign, supported in a neighbourhood of $t_*$ on which $g$ keeps its sign. ∎ *(Formal, for positions in a real normed space, hence for any number of degrees of freedom: the differentiation under the integral, `action_first_variation`, with the differential of $L$ as $L_q\eta+L_v\dot\eta$, `lagrangian_differential_split`; the formula with the boundary term, `first_variation_by_parts`; stationarity under L2 exactly when the equation holds on $[t_0,t_1]$, `stationary_iff_euler_lagrange`. For real functions the integration by parts with end points fixed, `first_variation_kinetic`; for a finite sum, where stationarity under interior variations is equivalent to the discrete equation at every interior index, `euler_lagrange_finite_dim`.)*

The boundary term is the response at the end points. It is $p\,\eta$: on a stationary history the canonical momentum is the response of the action functional to a displacement of an end point.

**II.04.T03 (Theorem, the mechanics of chapter 5; formal).** *(Proof: insert $L$ in II.04.T02.)* For $L=\tfrac12m|v|^2-V(q)$ with $V$ of class $C^1$ (for this $L$ the proof of II.04.T02 requires no more: along a history of class $C^2$, $L_v=m\dot q$ is of class $C^1$ and $L_q=-\nabla V(q)$ is continuous), $p=m\dot q$ and the Euler–Lagrange equation is $m\ddot q=-\nabla V$. *(Formal: the two derivatives of $L$, with the derivative of $V$ as its gradient, and the equation in both directions at an instant, `newtonian_euler_lagrange_iff`, with the parts `newtonian_lagrangian_derivatives`, `kinetic_lagrangian_gradient`, `newtonian_equation`; the insertion in II.04.T02, that the action is stationary exactly when the equation holds on $[t_0,t_1]$, for $V$ of class $C^1$, `newtonian_stationary_iff_class_one`, and with $p=m\dot q$ along the history for $V$ of class $C^2$, `newtonian_stationary_iff`; the form of II.04.T02 that this uses, for $L$ of class $C^1$ and a momentum of class $C^1$ along the history, `first_variation_by_parts_class_one`, `stationary_iff_euler_lagrange_class_one`.)*

For constant mass and a conservative force, stationarity of this functional and the equation of motion therefore select the same histories. For $V$ of class $C^2$ this is a case of I.04.T06: the response $-(m\ddot q+\nabla V)$ is closed.

#### The Legendre map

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

#### The Hamilton–Jacobi equation

**II.04.T05 (Theorem; formal in part).** *Conditions.* $H$ is of class $C^2$, so that the flow is unique. Let $s(q,t)$ be of class $C^2$. The flow of the canonical equations carries the graph $p=\partial_qs$ at one time into the graph at another exactly when $\partial_ts+H(q,\partial_qs,t)$ does not depend on $q$ (on a connected domain of configurations). A function of time alone can be absorbed into $s$ without changing the graph, which gives

$$\partial_ts+H(q,\partial_qs,t)=0 .$$

*Proof.* The graph is carried by the flow exactly when along every solution on it $\dot p=\partial_t\partial_qs+\partial_q^2s\,\dot q$, that is $-\partial_qH=\partial_q\partial_ts+\partial_q^2s\,\partial_pH$ at $p=\partial_qs$. Conversely, when this identity holds at every point of the graph, let $q$ solve $\dot q=\partial_pH(q,\partial_qs(q,t),t)$ from the place of a given point of the graph; the right side is of class $C^1$, so $q$ exists for times near the starting time. Put $p=\partial_qs(q,t)$; then $(q,p)$ satisfies the canonical equations, and by uniqueness it is the solution that starts at the given point of the graph, so this solution is on the graph for these times. The times at which the solution is on the graph thus form an open set, which is closed by continuity; so the solution stays on the graph as long as its configuration is in the domain of $s$. By the chain rule the right side of the identity minus the left is $\partial_q\big[\partial_ts+H(q,\partial_qs,t)\big]$. ∎ *(Formal, with the chain rule as a hypothesis: `hamilton_jacobi_gradient`, `hamilton_jacobi_iff`, and for several degrees of freedom `hamilton_jacobi_iff_pairs`; the chain rule for real functions, for one degree of freedom, `hamilton_jacobi_chain_rule`; the connected domain and the function of time, `hamilton_jacobi_function_of_time`. For several degrees of freedom: the chain rule, `hamilton_jacobi_chain_rule_several`; the gradient of the expression, `hamilton_jacobi_gradient_several`; that at a point of the graph the identity of the proof holds exactly when the expression has no gradient there, `graph_rate_under_flow`. Of the converse: that $(q,p)$ satisfies the canonical equations, `graph_curve_satisfies_canonical_equations`; the uniqueness, `integral_curves_eqOn_interval`; that a solution that is on the graph at one time stays on it, when $q$ exists on the whole interval of times and $s$ is given on all configurations and times, `graph_carried_into_itself`. By hand: the existence of the solutions, the continuation to the whole interval, and a domain that is not the whole space.)*

#### Singular Legendre maps

**II.04.X01 (Counterexample: a momentum that vanishes identically; formal).** Let $L=\tfrac12v_1^2-V(q_1,q_2)$. Then $p_2=L_{v_2}=0$ for every rate: the Legendre map is not invertible. The Euler–Lagrange equations are $\ddot q_1=-\partial_1V$ and $0=-\partial_2V$: the second is a relation among configurations that contains no rate, that is, a constraint. No function $H(q,p)$ on all pairs reproduces these equations by II.04.T01. *(Elementary.)* *(Formal: `vanishing_momentum`; `legendre_map_not_injective`, that the map is not one-to-one; $p_1=v_1$ and the two equations, `constraint_from_vanishing_momentum`; the last clause, that no pair of functions of $(q,p)$, hence no pair of derivatives of an $H$, gives the equivalence of II.04.T01 (2), `no_hamiltonian_for_vanishing_momentum`.)*

**II.04.X02 (Counterexample: a Lagrangian of degree one; formal).** Let $L=\mu\sqrt{v\cdot v}$ on $v\ne0$. Then $p=\mu v/|v|$ depends only on the direction of $v$, so the map is not one-to-one; moreover, $p\cdot v-L=0$ identically. The action functional is invariant under a change of the parameter of the history, and the rate along the history is not fixed by the equations. *(Elementary.)* *(Formal: `degree_one_energy_zero`, `degree_one_momentum_direction`; that $p=L_v$, `degree_one_momentum`; the invariance of the action, `degree_one_action_reparametrization`; that with $q$ every history $q\circ\tau$, $\dot\tau>0$, solves the equations, `degree_one_rate_not_fixed`.)*

**The limitation.** II.04.T01 requires an invertible map $v\mapsto L_v$. Where the matrix $L_{vv}$ is singular the correspondence of this chapter does not apply: the equations can then contain relations without second derivatives (II.04.X01) or leave a rate undetermined (II.04.X02); these are two possible behaviours, not a classification (for $L=v^4/4$ the map $v\mapsto v^3$ is one-to-one and only its inverse fails to be differentiable at zero). Such systems are not treated in this paper. The Euler–Lagrange equation II.04.T02 does not need the map and remains valid for them.

#### A potential from the cost of deformation

**II.04.T06 (Theorem; formal).** For $s\in\mathbb R^D$, $D\ge1$, and reciprocal blocks $F_i=\mathrm{diag}(e^{s_i},e^{-s_i})$, let $V(s)=\sum_ic_i\lVert F_i-I\rVert^2$ with $c_i\ge c_{\min}\ge0$, where $\lVert\cdot\rVert^2$ is the sum of the squares of the entries. Then

$$V(s)\ \ge\ c_{\min}\big(e^{|s|/\sqrt D}-1\big)^2 .$$

*Proof.* $\lVert F_i-I\rVert^2=(e^{s_i}-1)^2+(e^{-s_i}-1)^2\ge(e^{|s_i|}-1)^2$, and some coordinate has $|s_i|\ge|s|/\sqrt D$. ∎ *(Formal: `deformation_potential_lower`.)*

For $c_{\min}>0$ this is a potential that grows without bound in every direction, with one common lower bound. For $L=\tfrac12m|\dot s|^2-V(s)$ the motion in the scale coordinates is confined, by II.05.T03. It is an example of a source for the chosen action built from the scale blocks of I.21; it is not derived from the two principles.

#### The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\frac{d}{dt}L_v=L_q$ | L1, L2: $L$ and $q$ of class $C^2$; end points fixed; variations arbitrary in the interior |
| $p=L_v$ | any $L$ of class $C^1$ in $v$ |
| $\dot q=\partial_pH$, $\dot p=-\partial_qH$ with $H=pv-L$ | $v\mapsto L_v$ invertible with differentiable inverse |
| $\partial_ts+H(q,\partial_qs,t)=0$ | $s$ and $H$ of class $C^2$, on a connected domain of configurations; up to a function of time |

**Data and uniqueness.** With $L_{vv}$ invertible the Euler–Lagrange equation can be solved for $\ddot q$, and a configuration and a rate at one time fix the solution locally when the right side is Lipschitz. The variational problem itself is posed with two end points; a stationary history between two given configurations need not exist and need not be unique. A stationary history need not be a minimizer.

**Units.** $S$ has the unit of energy times time; $p$ of $S$ over the unit of $q$.

#### Conditions and open points of chapter 4

**Conditional.** The correspondence with the canonical form is proved for a Legendre map that is invertible with differentiable inverse.

**Representability alone.** The choice L3 of the action functional has this status: it is one functional with the given response.

**Not shown.**
- Systems with a singular Legendre map; they are stated as a limitation, with two examples (II.04.X01, II.04.X02).
- Existence of a stationary history between two given configurations; minimality.
- Variations that move the end points, beyond the boundary term displayed.

### A.5 Conservation along Hamiltonian trajectories

**Results of Paper I and of chapters 3 and 4 used.** The equation of motion of this chapter is that obtained from the stationary action in II.04.T03, and its canonical form is a case of II.04.T01. The chapter uses the reading of inertia at rest of a branch (I.08.D03, I.08.C01) and the energy reading with a clock rate, $H=N\varepsilon$ (premise G1 of chapter 3); for Appendix A.5 (Orbits in the static family) it uses the static family (II.03.C04).

**Premises of this chapter.**

- *(M1) Configurations and histories.* A configuration is a point $q$ of $\mathbb R^n$ (the places of the bodies together); a history is a twice differentiable map $t\mapsto q(t)$.
- *(M2) The inertial response.* The response of a body to a history is $m\,\ddot q$, with $m>0$ constant; for several bodies, $m_a\ddot{\mathbf x}_a$ for each, and the formulas below are written with one $m$ for brevity, $|p|^2/2m$ standing for $\sum_a|\mathbf p_a|^2/2m_a$. This is a constitutive choice; II.05.P01 shows where it comes from in the hyperbolic branch.
- *(M3) Conservative forces.* The force is $F=-\nabla V(q)$ for a function $V$ of class $C^1$ of the configuration. "Force" is the name of this term of the equation of motion. Where $V=m\Phi$ comes from a clock rate (II.05.P01) it is the first-order form of II.03.T02 and not an independent action of gravitation.

**Notation.** $p=m\dot q$ is the momentum; $T=\tfrac12m|\dot q|^2$ the kinetic energy; $H(q,p)=|p|^2/2m+V(q)$; $\{f,g\}=\partial_qf\,\partial_pg-\partial_pf\,\partial_qg$.

**Known results.** The canonical equations (Hamilton (1835)), the work–energy theorem, the conserved momenta and the theorem on the divergence of the flow Liouville (1838) are classical; a standard account is Arnold (1989). The connection between invariance and conserved quantities (II.05.T04) is that of Noether (1918). Existence and uniqueness of the motion are those of ordinary differential equations Coddington and Levinson (1955). The first-order advance of II.05.C01 has the form of the known relativistic advance of an orbit, Einstein (1915a), in the exterior field of Schwarzschild (1916).

#### Where the Newtonian form comes from

**II.05.P01 (Proposition; formal).** In the energy reading $H=N(\mathbf x)\,\varepsilon(\mathbf p)$ of chapter 3 put $N=1+\Phi/c_*^2$ and $m=\varepsilon_0/c_*^2$, with $\varepsilon_0>0$ for the positive mass of M2. To first order in $\Phi/c_*^2$ and in $c_*^2|\mathbf p|^2/\varepsilon_0^2$,

$$H=\varepsilon_0+\frac{|\mathbf p|^2}{2m}+m\,\Phi .$$

*Proof.* $\varepsilon=\varepsilon_0\sqrt{1+c_*^2|\mathbf p|^2/\varepsilon_0^2}=\varepsilon_0+c_*^2|\mathbf p|^2/2\varepsilon_0+\dots$, and $N\varepsilon=\varepsilon+\varepsilon_0\Phi/c_*^2+\dots$ ∎ *(Formal, the expansion with its remainder and the joined estimate, with $u=c_*^2\lvert\mathbf p\rvert^2/\varepsilon_0^2$ and $\varphi=\Phi/c_*^2$: `newtonian_energy_identity`, `newtonian_energy_remainder`, `newtonian_energy_estimate`; the estimate for $H=N\varepsilon$ with $N$, $\varepsilon(\mathbf p)$ and $m$ as in the statement, `newtonian_energy_reading`.)*

In this branch, to this order, the inertial response M2 and the potential $V=m\Phi$ therefore carry the same constant $m$, the inertia at rest. The additive constant $\varepsilon_0$ does not enter the equations of motion; it enters only through $m=\varepsilon_0/c_*^2$. Outside this branch M2 and M3 are premises.

#### The equation of motion in two forms

**II.05.D01 (Definition).** The *equation of motion* is $m\ddot q=-\nabla V(q)$ (Newton's equation). The *canonical equations* for a function $H(q,p)$, which may also depend on the time, are $\dot q=\partial_pH$, $\dot p=-\partial_qH$ (Hamilton's equations).

**II.05.T01 (Theorem; formal).** For $H=|p|^2/2m+V$ a pair $(q,p)$ of histories satisfies the canonical equations exactly when $p=m\dot q$ and $q$ satisfies the equation of motion. In general, for commuting derivations $\partial_q$, $\partial_p$ of a commutative algebra of observables with $\partial_qq=\partial_pp=1$ and $\partial_qp=\partial_pq=0$, and $D_Hf=\{f,H\}$: $D_Hq=\partial_pH$, $D_Hp=-\partial_qH$, and, for differentiable functions $f(q,p,t)$, along a solution $\dot f=\partial_tf+\{f,H\}$.

*Proof.* $\partial_pH=p/m$ and $\partial_qH=\nabla V$, so the canonical equations are $\dot q=p/m$, $\dot p=-\nabla V$; eliminate $p$. The bracket identities are computed from the definition; the last is the chain rule, $\dot f=\partial_tf+\partial_qf\,\dot q+\partial_pf\,\dot p$. ∎ *(Formal: the equivalence, for bodies with different masses and histories on an open set of times, `canonical_iff_newton_on_interval`, with the derivatives of $H$, `hamiltonian_partial_derivatives`; for histories defined at all times and one mass $m$, `canonical_iff_newton`, with `kinetic_energy_gradient`; `hamilton_iff_newton` for a constant force on polynomial histories; the bracket identities, `hamilton_equations` and for $n$ pairs `canonical_equations_pairs`; the chain rule along a solution, `rate_along_solution`.)*

#### Momentum, work and energy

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

#### Turning and the rigid body

**II.05.T06 (Theorem, the generator of a turning; formal).** *Conditions.* The frame $F$ is differentiable and invertible, $W$ is differentiable at the times at which $\dot W$ and $\ddot F$ are written, and $W_iv=e_i\times v$ for an oriented orthonormal basis. Let a frame $F(t)$ satisfy $\dot F=XF$. Then $\frac{d}{dt}(F^{\mathsf T}F)=F^{\mathsf T}(X^{\mathsf T}+X)F$, so lengths are kept exactly when $X=W$ is skew, and $\ddot F=(\dot W+W^2)F$. With $Wv=\boldsymbol\omega\times v$:

$$W^2=\boldsymbol\omega\boldsymbol\omega^{\mathsf T}-|\boldsymbol\omega|^2\,\mathbf 1,\qquad[W_1,W_2]=W_3\ \text{and cyclically}.$$

The source $\dot W+W^2$ has the skew part $\dot W$ and the symmetric part $W^2$; the eigenvalues of $W^2$ are $0,-|\boldsymbol\omega|^2,-|\boldsymbol\omega|^2$, and it is the centripetal term. *(Formal: `frame_metric_rate`, `lengths_kept_iff_skew`, `frame_second_rate`, `skew_symmetric_split`, `turning_square_on_perpendicular`, `crossMat_sq`, `crossMat_sq_apply_axis`, `crossMat_sq_trace`, `crossMat_bracket`, `deformation_second_rate`; that $\dot W$ is skew and $W^2$ symmetric, `skew_family_rate_skew`, `skew_square_symmetric`; the second eigenvalue with an eigenspace of dimension two for $\boldsymbol\omega\ne0$, `turning_square_eigenvalue_double`; one value of $F^{\mathsf T}F$ on an interval of times, `frame_lengths_constant`; the second rate for a frame on an interval, `frame_second_rate_local`.)*

This is the bridge of I.02.T02 for a frame: the second-order relation follows from the first-order one without division.

**II.05.T07 (Theorem, the free rigid body; formal).** Take as given the equation of a free rigid body in the frame of the body, $\dot{\mathbf L}=\mathbf L\times\boldsymbol\omega$ with $\mathbf L=I\boldsymbol\omega$, $I$ constant and symmetric. Along a solution, both $|\mathbf L|^2$ and $\boldsymbol\omega\cdot I\boldsymbol\omega$ are constant.

*Proof.* $\frac{d}{dt}|\mathbf L|^2=2\mathbf L\cdot(\mathbf L\times\boldsymbol\omega)=0$. $\frac{d}{dt}(\boldsymbol\omega\cdot I\boldsymbol\omega)=2\boldsymbol\omega\cdot I\dot{\boldsymbol\omega}=2\boldsymbol\omega\cdot\dot{\mathbf L}=2\boldsymbol\omega\cdot(\mathbf L\times\boldsymbol\omega)=0$, the first step by the symmetry of $I$. ∎ *(Formal: `rigid_body_constants`, the two rates along a solution; `rigid_body_momentum`, `rigid_body_energy`, `rigid_body_energy_rate`; one value of each on an interval of times, `rigid_body_constants_on_interval`.)*

#### The equation of motion and the first principle

**II.05.P02 (Proposition, representation; formal).** On histories $q\in\mathbb Q[t]$ let $Aq=m\ddot q$ and $Bq=f$, a constant force, with $m,f\in\mathbb Q$, $m\ne0$. The two actions are distinct (for $f\ne0$ they differ on $q=0$, for $f=0$ on $q=t^2$, where $Aq=2m$); $q=ft^2/2m$ satisfies $Aq=Bq$, and $q=0$ does not when $f\ne0$. The equation of motion is therefore an instance of $AG\doteq BG$, $A\ne B$, and the solutions are the objects on which the two actions agree. *(Formal: `newton_solution`, `newton_nonsolution`; that the two actions are distinct for every $f$, `newton_actions_distinct`.)*

Inserting the two sides of the equation into the first principle shows that the equation can be *represented* by this form. The insertion derives nothing: the content is in M2 and M3.

#### Orbits in the static family

**II.05.C01 (Conditional theorem; under the family and flux law of II.03.C04 and geodesic motion of a test body; formal in part).** *(Proof: Appendix M.8.)* In this statement $m$ is the length of II.03.C04 and $p=h^2/m$ a length of the orbit; they are not the mass and momentum of the rest of the chapter. In the family with $A=1-2m/r$, with $E=A\dot T$ and $h=r^2\dot\varphi\ne0$ constant (the dot is the derivative in $\ell=c_*\tau$, the proper time $\tau$ of the body read as a length; $h$ is written $j$ in chapter 3), $y=1/r$ and a prime for the derivative in $\varphi$, a body on a geodesic in the plane $\vartheta=\pi/2$ satisfies

$$y''+y=\frac{m}{h^2}+3my^2 .$$

To first order in $m/p$, with $p=h^2/m$, the pericentre of a bound orbit of eccentricity between zero and one advances by $6\pi m/p$ per revolution. *Proof of the equation.* The normalization of the proper time is $E^2-h^2y'^2=(1-2my)(1+h^2y^2)$; differentiate in $\varphi$ and divide by $2h^2y'$ where $y'\ne0$; where $y'=0$, at a turning point or along a circular orbit, it is the radial equation of the geodesic (the equation for $\ddot r$), written in $y$ with the normalization; at an isolated turning point it also follows by continuity. ∎ *(Formal, from the normalization: the equation where $y'\ne0$, `orbit_equation_from_normalization`, and at an isolated turning point, `orbit_equation_at_turning_point`; the linearization about $y=1/p$, `orbit_equation_linearization`; the solution of the linearized equation, `advance_general_eccentricity`, and its advance to first order, `advance_first_order`. By hand: the normalization and the radial equation from the geodesic, and that the quadratic remainder does not change the advance at this order; the first-order value is confirmed numerically.)*

Geodesic motion of a single test body in this family is assumed (a premise here); II.03.C02 gives geodesic motion only for a conserved pressureless continuum, and a concentrated source is not treated. Moreover, this law of free motion differs from that of II.03.T02: the energy reading $N\varepsilon$ gives (Appendix M.8, by hand) geodesics of $-N^2dt^2+|d\mathbf x|^2/c_*^2$, which is not the static family with $A=N^2$. The term $3my^2$ is the term that the family adds to the Newtonian equation $y''+y=m/h^2$. The comparison with a measured advance is in Appendix O.

#### The equations of chapter 5, with their domains and conditions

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

#### Conditions and open points of chapter 5

**Conditional.** The orbit equation and the advance depend on the static family, the flux law and geodesic motion (II.05.C01).

**Representability alone.** The Newtonian form from the hyperbolic branch to first order (II.05.P01) shows where the premises come from in one branch. The equation of motion is represented as an instance of the first principle (II.05.P02).

**Not shown.**
- Forces that are not conservative, beyond II.05.T02, II.05.X01 and the force of chapter 7.
- Constraints and their responses. No result on them is claimed in this paper.
- A mass that varies.
- Existence of solutions for all times.

### A.6 The electromagnetic field and its sources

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

#### The two identities

**II.06.T02 (Theorem, the field identities; formal).** For every $\mathbf a$ and $\psi$ of class $C^2$ and constant $\gamma$, with no equation assumed,

$$\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B .$$

*Proof.* $\nabla\cdot(\nabla\times\mathbf a)=0$. $\nabla\times\mathbf E=-\gamma\nabla\times(\partial_t\mathbf a+\nabla\psi)=-\partial_t(\gamma\nabla\times\mathbf a)$, because the curl of a gradient vanishes and the derivatives commute. ∎ *(Formal, for $\mathbf a$ and $\psi$ of class $C^2$ on time and space: `magnetic_divergence_zero`, `faraday_identity`; for modes, `div_fieldB`, `curl_fieldE`, with no hypothesis; in general form `potential_closed`: for commuting additive maps $D_i$ and $F_{ij}=D_iP_j-D_jP_i$, the cyclic sum $D_iF_{jk}+D_jF_{ki}+D_kF_{ij}$ vanishes.)*

These are the homogeneous equations. They are properties of the representation by a generator and hold also for histories that are not stationary.

**II.06.T03 (Theorem, the freedom of the representation; formal in part).** The replacement $\mathbf a\to\mathbf a+\nabla\chi$, $\psi\to\psi-\partial_t\chi$ leaves $\mathbf X$, $\mathbf Y$ and hence $\mathbf E$, $\mathbf B$ unchanged. For $\rho$ and $\mathbf C$ of class $C^1$ the functional E1 changes under this replacement by $\gamma\int(\rho\,\partial_t\chi+\mathbf C\cdot\nabla\chi)=-\gamma\int\chi\,(\partial_t\rho+\nabla\cdot\mathbf C)$ plus boundary terms: for $\chi$ of compact support the functional is unchanged for every such $\chi$ exactly when the source data obey continuity (II.06.T01); for other $\chi$, under continuity, it changes by a boundary term. *(Formal: `representation_freedom`, for functions on time and space with $\chi$ of class $C^2$; for modes, `genX_representation`, `genY_representation`, `fields_representation`; the change of the integrand of the functional, `lagrangian_change_under_representation`, and for $\chi$ of compact support the change of the functional, `functional_change_under_representation`, and its vanishing exactly under continuity, `functional_unchanged_iff_continuity`. For every $\chi$ of class $C^2$, with the functional over a box of time and space: the change with its boundary term, `functional_change_on_box`, which vanishes when $\chi$ vanishes on the faces, `functional_change_on_box_vanishing_boundary`. The boundary term for a region of another shape is by hand.)*

#### The two sourced equations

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

#### Continuity

**II.06.T01 (Theorem, continuity as a consequence of the sourced equations; formal).** If the two sourced equations hold, with $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$, then

$$\partial_t\rho+\nabla\cdot\mathbf C=0 .$$

*Proof.* Take the divergence of the second sourced equation: $\rho_s\partial_t(\nabla\cdot\mathbf X)=\gamma\nabla\cdot\mathbf C$, since the divergence of a curl vanishes. With the first, $-\gamma\partial_t\rho=\gamma\nabla\cdot\mathbf C$, and $\gamma\ne0$. ∎ *(Formal: `continuity_of_sources_class_two`, for $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$ on time and space; `continuity_of_sources`, for $\mathbf a$, $\psi$ of class $C^3$ and $\mathbf M$ of class $C^2$; for modes, `continuity`; in general form `Dynamics.source_conserved`: for an antisymmetric field strength and commuting additive maps, the source defined by its divergence has divergence zero. In integrated form, with no interchange of derivatives: `interval_continuity`, for an interval of the line, where the content changes at the rate of the flux through the two ends; `chain_continuity`, for a chain of cells.)*

The step uses the interchange of $\partial_t$ and $\nabla$ (for fields of a class in which it holds, for instance $\mathbf X$ of class $C^2$) and the constancy of $\rho_s$, $H$, $\gamma$. The part $\nabla\times\mathbf M$ of the effective source drops out identically, so that the statement constrains only $\rho$ and $\mathbf C$.

Continuity is a condition on the source data: the two sourced equations have no solution for data that violate it. It is not an equation of motion for matter.

#### Waves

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

#### Energy and its flux

**II.06.T06 (Theorem, the balance of field energy; formal).** On solutions of the four equations of II.06.C01 with constant coefficients,

$$\partial_tu+\nabla\cdot\mathbf P=-\mathbf E\cdot\mathbf J_{\rm eff},\qquad u=\frac{\epsilon_s}2|\mathbf E|^2+\frac{|\mathbf B|^2}{2\kappa},\qquad\mathbf P=\frac{\mathbf E\times\mathbf B}{\kappa}.$$

In terms of the generator, $u=\frac{\rho_s}2|\mathbf X|^2+\frac H2|\mathbf Y|^2\ge0$ and $\mathbf P=-H\,\mathbf X\times\mathbf Y$.

*Proof.* $\nabla\cdot(\mathbf E\times\mathbf B)=\mathbf B\cdot(\nabla\times\mathbf E)-\mathbf E\cdot(\nabla\times\mathbf B)=-\mathbf B\cdot\partial_t\mathbf B-\kappa\epsilon_s\,\mathbf E\cdot\partial_t\mathbf E-\kappa\,\mathbf E\cdot\mathbf J_{\rm eff}$, by the third and fourth equations. Divide by $\kappa$; the first two terms are $-\partial_tu$. ∎ *(Formal: the balance with its product rules, for differentiable fields on time and space, `energy_balance_fields`; $u\ge0$, `energyDensity_nonneg`; $u$ and $\mathbf P$ in terms of the generator, `kinetic_density`, `distortion_density`, `energy_flux`; for the values of the fields and of their derivatives at a point, `Electromagnetism.energy_balance`, `energy_flux_divergence`, `energy_balance_with_sources`.)*

The flux $\mathbf P$ is fixed, up to a field of divergence zero, by the requirement that the rate of $u$ on solutions be a divergence plus the exchange term. The right side is the exchange with the source data. Integration over a region gives

$$\frac{d}{dt}\int_\Omega u\,dV+\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS=-\int_\Omega\mathbf E\cdot\mathbf J_{\rm eff}\,dV .$$

With no source and no flux through the boundary the field energy is constant. The integrated form is by hand.

#### The equations of chapter 6, with their domains and conditions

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

#### Conditions and open points of chapter 6

**Conditional.** The Maxwell form depends on E1, E2 and constant coefficients (II.06.C01). Waves with the constant $c_{\rm EM}$ are derived in the uniform source-free linear branch (II.06.C02).

**Representability alone.** This is the status of the identification of $\epsilon_s$, $\kappa$ with measured responses, and of $\rho$, $\mathbf J_{\rm eff}$ with total charge and current.

**Not shown.**
- That E1 follows from the core forms of the deformation theory. It does not follow from them: it is a selected realization.
- The formal statements on general fields are for generators of class $C^2$ on all of time and space, with the derived fields (and $\mathbf M$) also of class $C^2$ for continuity and the wave equations. The first variation and stationarity (II.06.T04) are formal for variations of class $C^2$ with compact support, with the difference of the functional between the varied pair and the pair in place of the functional; the statements on plane waves are formal for components with arbitrary amplitudes and phases; the existence of the action integral is not formalized.
- Phase, packet and front rates in a dispersive medium.
- A law of evolution for the source data: chapter 7.
- A comparison of $c_{\rm EM}$ with a measured speed: the identification of the two constants is used as a calibration in Appendix O and is not tested there.
- How the equations of this chapter behave under the transformations of chapter 2; the transformation of $\mathbf E$, $\mathbf B$ is not derived in this paper.

### A.7 The force on a charge and the momentum of the field

**Results used.** The chapter uses the Euler–Lagrange equation (II.04.T02); the field equations, continuity and the balance of field energy (II.06.C01, II.06.T01, II.06.T06); and the relation of work and kinetic energy (II.05.T02).

**Premises of this chapter.**

- *(C1) The particle realization of the source term.* For a particle of charge $q$ at the place $\mathbf r(t)$, the source functions of chapter 6 are $\rho=q\,\delta(\mathbf x-\mathbf r)$, $\mathbf C=q\,\dot{\mathbf r}\,\delta(\mathbf x-\mathbf r)$, $\mathbf M=0$, and the interaction term of the functional E1 becomes
$$L_{\rm int}=q\big(\mathbf A_s(\mathbf r,t)\cdot\dot{\mathbf r}-\Phi(\mathbf r,t)\big),\qquad\Phi=\gamma\psi,\ \mathbf A_s=\gamma\mathbf a .$$

- *(C2) A law for matter.* The particle has a Lagrangian $L_m(\mathbf r,\dot{\mathbf r})$ of its own before the interaction is added; for the mechanics of chapter 5, $L_m=\tfrac12m|\dot{\mathbf r}|^2$. Its form is not fixed by the coupling.

*The separate treatment.* Under C1 and C2 the matter has a law of its own and the field is discussed apart from it; the balances of this chapter are written for that division, which is part of the premises and is not asserted beyond them. What the division does not affect is the joint balance (II.07.T04).

The rate $\dot{\mathbf r}$ enters only through C1: it is the reading of the transport of the particle in the source data. It is not a basic descriptor of the coupling.

**Notation.** The quantities $u$, $\mathbf P$ are as in II.06.T06. The vector $\mathbf g=\epsilon_s\,\mathbf E\times\mathbf B$ is the momentum density of the field and $T_{ij}=\epsilon_s\big(E_iE_j-\tfrac12\delta_{ij}|\mathbf E|^2\big)+\kappa^{-1}\big(B_iB_j-\tfrac12\delta_{ij}|\mathbf B|^2\big)$ its stress. In terms of the generator these are $\mathbf g=-\rho_s\mathbf X\times\mathbf Y$ and $T_{ij}=\rho_s(X_iX_j-\tfrac12\delta_{ij}|\mathbf X|^2)+H(Y_iY_j-\tfrac12\delta_{ij}|\mathbf Y|^2)$.

**Known results.** The force of II.07.T01 has the form of the Lorentz force, and the balances of momentum and energy of field and charges are those of classical electrodynamics Jackson (1999); the growth of the field energy of a shrinking charge (II.07.X01) is the classical problem of the self-energy of a point charge.

#### The force on a charge

**II.07.T01 (Theorem, the force law; formal).** *Conditions.* The term $-\partial L_m/\partial\mathbf r$ on the left is present when $L_m$ depends on the place. Under C1 and C2 the Euler–Lagrange equation of the particle is

$$\frac{d}{dt}\frac{\partial L_m}{\partial\dot{\mathbf r}}-\frac{\partial L_m}{\partial\mathbf r}=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big).$$

For $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the left side is $m\ddot{\mathbf r}$. The fields are taken of class $C^1$ at the place of the particle: its own field is excluded (Appendix A.7 (Matter and field together)).

*Proof.* $\partial L_{\rm int}/\partial\dot r_i=qA_{s,i}$ and $\frac{d}{dt}A_{s,i}(\mathbf r(t),t)=\partial_tA_{s,i}+\dot r_j\partial_jA_{s,i}$; $\partial L_{\rm int}/\partial r_i=q(\dot r_j\partial_iA_{s,j}-\partial_i\Phi)$. Hence
$$\frac{\partial L_{\rm int}}{\partial r_i}-\frac{d}{dt}\frac{\partial L_{\rm int}}{\partial\dot r_i}=q\big[-\partial_i\Phi-\partial_tA_{s,i}+\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})\big],$$
and $\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})=(\dot{\mathbf r}\times(\nabla\times\mathbf A_s))_i$. With the dictionary E2 this is $q(\mathbf E+\dot{\mathbf r}\times\mathbf B)_i$. ∎ *(Formal: the derivatives of $L_{\rm int}$, `coupling_rate_derivative`, `coupling_place_derivative`; the Euler–Lagrange equation of $L_m+L_{\rm int}$ holds exactly when the equation of the statement does, `euler_lagrange_iff_force_law`; for $L_m=\tfrac12m|\dot{\mathbf r}|^2$, `kinetic_lagrangian_partial_derivatives`, `euler_lagrange_kinetic_iff_force_law`, `kinetic_lagrangian_gradient`; the steps, `rate_along_history`, `force_law_along_history`, `lagrange_expression`, `lorentz_form`.)*

This has the form of the Lorentz force. It was obtained from the coupling term of the functional and the Euler–Lagrange equation; no transformation between descriptions was used. The term of the functional that introduces the source data into the field equations also gives the force on the matter: the two are one coupling, read from two sides.

**II.07.T02 (Theorem, the power; formal).** The part $q\,\dot{\mathbf r}\times\mathbf B$ does no work: $\mathbf F\cdot\dot{\mathbf r}=q\,\mathbf E\cdot\dot{\mathbf r}$. For $L_m=\tfrac12m|\dot{\mathbf r}|^2$, $\frac{d}{dt}\tfrac12m|\dot{\mathbf r}|^2=q\,\mathbf E\cdot\dot{\mathbf r}$. *(II.05.T02. Formal: `lorentz_power`, `particle_energy_rate`, `kinetic_energy_rate`; with the force inserted, `charged_particle_kinetic_rate`.)*

This force depends on the rate and has no potential of the kind used in chapter 5; it is the case mentioned after II.05.X01.

#### Momentum of the field

**II.07.T03 (Theorem, the balance of field momentum; formal).** On solutions of the four equations of II.06.C01 with constant coefficients and $\mathbf M=0$,

$$\partial_tg_i-\partial_jT_{ij}=-\big(\rho\,\mathbf E+\mathbf C\times\mathbf B\big)_i .$$

*Proof.* $\partial_t\mathbf g=\epsilon_s(\partial_t\mathbf E\times\mathbf B+\mathbf E\times\partial_t\mathbf B)$. Insert $\epsilon_s\partial_t\mathbf E=\kappa^{-1}\nabla\times\mathbf B-\mathbf C$ and $\partial_t\mathbf B=-\nabla\times\mathbf E$:
$$\partial_t\mathbf g=-\mathbf C\times\mathbf B-\kappa^{-1}\mathbf B\times(\nabla\times\mathbf B)-\epsilon_s\mathbf E\times(\nabla\times\mathbf E).$$
For any field $\mathbf V$, $-[\mathbf V\times(\nabla\times\mathbf V)]_i=\partial_j\big(V_iV_j-\tfrac12\delta_{ij}|\mathbf V|^2\big)-V_i\nabla\cdot\mathbf V$. With $\nabla\cdot\mathbf B=0$ and $\epsilon_s\nabla\cdot\mathbf E=\rho$ the statement follows. ∎ *(For uniform coefficients. Formal: `momentum_balance_fields`, for differentiable fields on time and space that satisfy the four equations; at a point, `momentum_density_rate`, `stress_divergence`, `momentum_balance`.)*

The momentum density and the stress are a choice, made here: adding to both a pair that cancels in the balance changes the split, not the exchange term. With this choice $T$ is symmetric, so, up to its flux through the boundary, the moment of momentum of the field about a point balances with the moment of the exchange term (this is neither formalized nor a numbered statement).

#### Matter and field together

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

#### A background of deformation

**II.07.C02 (Conditional theorem; coefficients that depend on states; formal at a point).** Let $\rho_s$ and $H$ depend on time and place only through finitely many states $\xi$ of the deformation, differentiably, with $\gamma$ constant; let the states be differentiable and be held fixed when E1 is varied in $\mathbf a$ and $\psi$, and let the fields be a classical solution of the equations so obtained. Put $R_\xi=\tfrac12(\partial_\xi\rho_s)|\mathbf X|^2-\tfrac12(\partial_\xi H)|\mathbf Y|^2$. With $\mathbf M=0$:

$$\partial_tu+\nabla\cdot\mathbf P=-\sum_\xi R_\xi\,\partial_t\xi-\mathbf C\cdot\mathbf E,\qquad\partial_tg_i-\partial_jT_{ij}=+\sum_\xi R_\xi\,\partial_i\xi-(\rho\mathbf E+\mathbf C\times\mathbf B)_i .$$

If the only such state is a scalar $\sigma$ of deformation, of class $C^2$, obeying the equation $-K_s\nabla^2\sigma=g_m\rho_m+R_\sigma$, with $K_s>0$ a constant stiffness, $\rho_m$ a given density of matter and $g_m$ its coupling, then with $u_\sigma=\tfrac{K_s}2|\nabla\sigma|^2$, $\mathbf P_\sigma=-K_s\partial_t\sigma\nabla\sigma$ and $S_{ij}=K_s(\partial_i\sigma\partial_j\sigma-\tfrac12\delta_{ij}|\nabla\sigma|^2)$:

$$\begin{aligned}\partial_t(u+u_\sigma)+\nabla\cdot(\mathbf P+\mathbf P_\sigma)&=-\mathbf C\cdot\mathbf E+g_m\rho_m\partial_t\sigma,\\ \partial_tg_i-\partial_j(T_{ij}-S_{ij})&=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i-g_m\rho_m\partial_i\sigma .\end{aligned}$$

*(Proof: Appendix M.8. Formal, for values at a point: `energy_balance_with_sources`, `momentum_balance_background`, `stress_divergence`, `scalar_stress_divergence`, `joint_momentum_balance`, `joint_balance_light_scalar`, `energy_flux_divergence`, `momentum_density_rate`. The time derivative of the density of energy, `field_energy_density_rate`; the chain rule through the states that turns the coefficient terms into $R_\xi$, `coefficient_rates_through_states`; for the scalar, the product rule for the stress, `scalar_stress_product_rule`, and the rate of $u_\sigma$ with the divergence of $\mathbf P_\sigma$, `scalar_energy_rates`. Joined for functions of time and place, at a point: the balances of the field in $\mathbf X$ and $\mathbf Y$, with its equations as hypotheses, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`; the equality $\partial_t\nabla\sigma=\nabla\partial_t\sigma$, `scalar_mixed_derivatives`, and the balances of the scalar, `scalar_balances_of_function`; the addition of the balances of field and scalar, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`. By hand: the equations of the field with varying coefficients from the functional, and the rewriting of the balances of the field in $\mathbf E$, $\mathbf B$, $\mathbf C$ by the dictionary E2.)*

The same response $R_\xi$ exchanges energy through the rate of the state in time and momentum through its rate in place, with opposite signs. When $\sigma$ is the only variable state, no term with $R$ remains in the joint balance: the scalar takes up what the field gives to the background. The scalar sector is stated for a fixed distribution of matter and a scalar without dynamics of its own in time; moving matter is not treated here.

#### When the system is closed

**II.07.P01 (Proposition, conditions for a closed system).** The equations of this chapter and of chapter 6 specify a system in which the fields and the motion are to be solved for together when:

1. *a law for matter is given* — $L_m$ or $K(\mathbf p)$ in C2, regular, so that its equations determine the accelerations; the coupling does not supply this law;
2. *the source data are functions of the state of matter* as in C1, so that continuity holds identically (II.07.T04 (1)) and is not an extra condition;
3. *the charges are extended* as in II.07.T04, or only mutual terms are kept, with the regular field at each particle prescribed (II.07.X01);
4. *no further state of the background varies*, or those that do have independent equations of their own (II.07.C02);
5. *data are given*: the fields and the states of matter at one time, the fields satisfying $\nabla\cdot\mathbf E=\rho/\epsilon_s$ (for a coefficient that varies in place, $\nabla\cdot(\epsilon_s\mathbf E)=\rho$) and $\nabla\cdot\mathbf B=0$ at that time, with conditions at the boundary or at infinity; $\mathbf B$ is at that time the curl of a field on the whole region, as the representation by a generator requires (that is, its flux through every closed surface in the region vanishes, which on a contractible region follows from $\nabla\cdot\mathbf B=0$).

Then the unknowns are $(\mathbf a,\psi)$ up to the replacement of II.06.T03 (on a region where every curl-free field is a gradient, Appendix A.6 (The equations of chapter 6, with their domains and conditions)), $(\mathbf r_a,\mathbf p_a)$, and the states of the background that vary; the equations are the two sourced equations, which with continuity satisfy one differential identity corresponding to that replacement, and the equations of motion. Existence and uniqueness of solutions of this coupled system are not proved here.

With prescribed source data the field equations, with compatible data at one time and boundary conditions under which the flux $\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS$ of the difference of two solutions vanishes, fix the fields (Appendix A.6 (The equations of chapter 6, with their domains and conditions)); on smooth sources they impose locally only continuity: it is necessary by II.06.T01, and conversely the two equations with a curl give $\partial_t(\epsilon_s\nabla\cdot\mathbf E-\rho)=-(\partial_t\rho+\nabla\cdot\mathbf C)$ and $\partial_t(\nabla\cdot\mathbf B)=0$, so that under continuity the two divergence equations hold at all times when they hold at one (that the two equations with a curl have a smooth solution locally, for smooth sources and smooth data, is the standard theorem on linear symmetric hyperbolic systems and is used here without proof); boundary data can add an integral condition, such as the total charge fixed by the flux of $\mathbf E$. These assertions, that the fields are fixed and that locally only continuity is imposed, are by hand and are not formalized.

#### The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dot{\mathbf p}=q(\mathbf E+\dot{\mathbf r}\times\mathbf B)$ | C1, C2; $L_m$ independent of the place; a point charge with no moment; fields of class $C^1$ at its place |
| $\partial_tg_i-\partial_jT_{ij}=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i$ | solutions of chapter 6; constant coefficients; $\mathbf M=0$ |
| joint balances with boundary fluxes | extended charges, each wholly inside or wholly outside the region |
| balances with $R_\xi$ | coefficients depending on place and time through states only; $\mathbf M=0$ |

**Signs.** The right sides of II.06.T06 and II.07.T03 are the negatives of the losses of the field; those of II.07.T04 (2), (3) are the gains of the matter. For $\mathbf M=0$ and extended charges they are equal and opposite, term by term, when the terms of the field are integrated over the charge.

**Units.** The unit of $u$ is the joule per cubic metre, that of $\mathbf P$ the watt per square metre, that of $\mathbf g$ the newton second per cubic metre, and that of $T$ the pascal.

#### Conditions and open points of chapter 7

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

### A.8 Gibbs equilibrium and relaxation

**Results of Paper I and of chapter 5 used.** The chapter uses states as positive normalized functionals and the covariance $\Gamma$ (I.13.D01); the covariance of an aggregate and the criterion of concentration (I.13.T01, I.13.T02); and the preservation of volume by the flow (II.05.T05). These are restated with their proofs where the proofs are short. II.08.C01, II.08.X01 and II.08.T01 restate I.13.T05 and I.13.T06, and II.08.C02 restates the first part of I.13.C01; statistical generation (I.13.T03) is used in Appendix A.8 (Equilibrium).

**Premises of this chapter.**

- *(S1) Finite levels.* A system has levels $E_1,\dots,E_n$ and a state is a list of weights $p_i\ge0$ with $\sum_ip_i=1$. The reading of a weight as a probability is the named input of Paper I (I.15) and is used as such.
- *(S2) The entropy functional.* $S(p)=-\sum_ip_i\ln p_i$, in units with Boltzmann's constant one. It counts each level once: this is the reference measure of equal weights, and it is a choice (I.13.X01 shows the dependence on the measure).
- *(S3) Equilibrium as the largest entropy* at fixed normalization and mean energy. This is a selection principle and an input.
- *(S4) Exchange by jumps in detailed balance*, for the processes of Appendix A.8 (Relaxation by exchange) and Appendix A.8 (Transport in finite models). II.08.C06 and II.08.C07 name their own rates and do not use S4. The models of these sections are not derived from the two principles.

No quantum statistics is used in this chapter: carriers are independent or are described by mean occupations, and no exchange symmetry enters.

**Notation.** $Z(\beta)=\sum_ie^{-\beta E_i}$; $U=\sum_ip_iE_i$; $\beta=1/T$.

**Known results.** The weights of II.08.C01 are the canonical weights of Gibbs (1902), obtained here from the principle of largest entropy as in Jaynes (1957). The statements on rates in detailed balance (II.08.C02) are standard for master equations Schnakenberg (1976); II.08.C05 is the relation of Einstein (1905b) between mobility and diffusion; II.08.C06 is the theorem of Boltzmann (1872) on the collision functional in a discrete model.

#### Ensembles and the dynamics of a distribution

**II.08.D01 (Definition).** An *ensemble* is a state in the sense of S1, or a density $f(q,p)\ge0$ with $\int f\,dq\,dp=1$ on the space of states of chapter 5. The *mean* of an observable $F$ is $\sum_ip_iF_i$, or $\int Ff\,dq\,dp$.

**II.08.T02 (Theorem, the dynamics of a density without collisions; formal in a model).** *Conditions.* For the pointwise equation the initial density is of class $C^1$ (for $H$ of class $C^2$ the flow is of class $C^1$); for a density that is only integrable the equation holds in the weak sense, $\frac{d}{dt}\int f\chi=\int f\{\chi,H\}$ for $\chi$ of class $C^1$ with compact support. The flow exists on the support of the density during the time considered (II.05.T05); for the integrals, existence for almost every point of the support suffices. The pointwise equation holds at the points whose solution extends back to the initial time (at the other points no initial point arrives and the density is zero); it holds on the whole space when the support of the initial density is compact and the flow exists at every point of it, or when the flow is complete; otherwise the equation is understood in the weak sense. The integrals are assumed finite; for the mean, $F$ is of class $C^1$, does not depend on time, and $\lvert\{F,H\}\rvert$ along the flow is bounded, locally uniformly in time, by a function integrable against the initial density, so that the mean may be differentiated under the integral. Under the flow of the canonical equations a density obeys $\partial_tf+\{f,H\}=0$; the mean of an observable obeys $\frac{d}{dt}\langle F\rangle=\langle\{F,H\}\rangle$; and $-\int f\ln f\,dq\,dp$ is constant.

*Proof.* The density is transported by a flow that preserves volume (II.05.T05), so it is constant along solutions: $\frac{d}{dt}f(q(t),p(t),t)=0$, which is the equation. For the mean, $\langle F\rangle(t)=\int F(\phi_t(z))f_0(z)\,dz$ by the invariance of volume, with $\phi_t$ the flow; differentiate under the integral, $\frac{d}{dt}F(\phi_t)=\{F,H\}(\phi_t)$. The weak form is the statement on the mean for $F=\chi$; the bound holds because $\{\chi,H\}$ is bounded. A function of $f$ is transported with $f$. ∎ *(Formal: `liouville_solution`, an instance on polynomials; `hamiltonian_divergence_free`; with the invariance of volume as a hypothesis, for a flow that maps the whole space of states one to one onto itself, the transport of the density, `density_carried_by_flow`, and the constant entropy, `integral_of_density_constant`. By hand: the differential equation and its weak form, the equation of the mean, and a flow that does not exist everywhere.)*

This dynamics alone therefore produces no increase of entropy and no approach of the density itself to an equilibrium of larger entropy, although means of selected observables may still relax. An increase of entropy and such an approach both require an additional element: an exchange (Appendix A.8 (Relaxation by exchange)) or collisions with an assumption of independence (Appendix A.8 (An equation with collisions)).

#### Means and fluctuations

**II.08.T03 (Theorem; formal).** *Conditions.* Concentration is understood in mean square. For observables $X_1,\dots,X_N$ in a state, with no assumption of independence:

1. $\Gamma\big(\sum_iX_i,\sum_jX_j\big)=\sum_{i,j}\Gamma(X_i,X_j)=:C_N\ge0$;
2. the centred mean $Z_N=N^{-1}\sum_i(X_i-\langle X_i\rangle)$ has $\langle Z_N^*Z_N\rangle=C_N/N^2$, which tends to zero exactly when $C_N=o(N^2)$;
3. if $\Gamma(X_i,X_j)=\sigma^2\delta_{ij}$, the mean has variance $\sigma^2/N$;
4. if all $X_i$ are equal to one observable $X$, the mean has variance $\Gamma(X,X)$ for every $N$.

*Proof.* (1) $\Gamma$ is additive in each argument. (2) $Z_N$ is $N^{-1}$ times a centred sum. (3), (4) Insert into (1). ∎ *(Formal: `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `centred_mean_tendsto_iff`, `cov_mean_identical`, `centred_mean_sq`, `cov_self_im`, `centred_mean_sq_re`.)*

**Where independence enters.** Statement 3 uses that the $X_i$ are uncorrelated, which independence implies, and that their variances are equal, which is a separate condition. Statement 4 shows what happens without it: perfectly correlated copies of a reading with positive variance do not concentrate, whatever their number. The criterion (2) is the exact condition and, for bounded variances, it is weaker than independence. The law $\sigma/\sqrt N$ is therefore a statement about correlations, not about aggregation as such.

#### Equilibrium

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

#### Relaxation by exchange

**II.08.C02 (Conditional theorem; under S4; formal).** Let the weights change by jumps, $\dot p_i=\sum_j(W_{ij}p_j-W_{ji}p_i)$, with rates $W_{ij}>0$ for all $i$ and $j$ (the terms with $j=i$ cancel in the equation, and the proof keeps them in its sums), constant in time, in detailed balance at $\beta$: $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$. Let $\dot Q=\sum_i\dot p_iE_i$ be the heat absorbed per unit time. Then:

1. the Gibbs weights at $\beta$ are stationary;
2. for positive weights (with all rates positive, weights that are non-negative with total one at the start are positive for $t>0$), $\dot S-\beta\dot Q=\tfrac12\sum_{i,j}(W_{ij}p_j-W_{ji}p_i)\ln\dfrac{W_{ij}p_j}{W_{ji}p_i}\ \ge0$, with equality exactly at the Gibbs weights;
3. every solution converges to the Gibbs weights. For two levels with rates $a$ up and $b$ down, and $p$ the weight of the upper level, $p(t)=\pi+(p_0-\pi)e^{-(a+b)t}$ with $\pi=a/(a+b)$.

*Proof.* (1) Each bracket vanishes. (2) *Positive weights.* With $m_i=\min(p_i,0)$ the rate equation gives $\frac{d}{dt}\sum_im_i^2\le c\sum_im_i^2$ with a constant $c$, since $m_ip_i=m_i^2$ and $m_ip_j\le m_im_j$; so weights that are non-negative at the start stay non-negative. Then, with $\lambda_i=\sum_jW_{ji}$, $\frac{d}{dt}\big(p_ie^{\lambda_it}\big)=e^{\lambda_it}\sum_jW_{ij}p_j>0$, because the total stays one, and $p_i(t)>0$ for $t>0$. *The inequality.* $\dot S=-\sum_i\dot p_i\ln p_i$ and, by detailed balance, $\beta(E_i-E_j)=\ln(W_{ji}/W_{ij})$; antisymmetrize the double sum. Each term is of the form $(x-y)\ln(x/y)\ge0$, and vanishes only for $x=y$; with all rates positive, equality $x=y$ on every pair gives the Gibbs form. (3) The quantity $\sum_ip_i\ln(p_i/\pi_i)$, with $\pi_i$ the Gibbs weights, decreases strictly away from $\pi$ and is bounded below. With $a_i=\min_jW_{ij}>0$ one has $\dot p_i\ge a_i-\lambda_ip_i$, so $p_i(t)\ge a_i(1-e^{-\lambda_it})/\lambda_i$, and every limit point of a solution has positive weights. By continuity the quantity is constant along the solution that starts at a limit point, so its rate of decrease is zero there, which by (2) holds only at $\pi$; since the weights stay in a compact set, the solution converges to $\pi$. The two-level formula solves $\dot p=a(1-p)-bp$. ∎ *(Formal: `entropy_production_nonneg`, `two_level_relaxation`, `two_level_relaxation_tendsto`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`, `split`, `antisymmetric_sum_half`; (1), `gibbs_weights_stationary`; the displayed form of the sum in (2), `entropy_production_displayed_form`; the logarithmic form $\ln W_{ij}-\ln W_{ji}=\beta(E_j-E_i)$ of the balance, in which the declarations for (2) take it, `detailed_balance_log_form`; that every two-level solution is the one stated, `two_level_solution_unique_from_start` for $t\ge0$ and `two_level_solution_unique` for all times; that each current vanishes at the Gibbs weights, `currents_vanish_at_equilibrium`; the inequality of (2) with equality exactly at the Gibbs weights, from the balance as displayed, `population_entropy_production`; that the weights stay non-negative, `weights_stay_nonneg`, and are positive for $t>0$, with the bound $p_i(t)\ge p_i(0)e^{-\lambda_it}$, `weights_positive_after_start`, for one function `positivity_kept'`; the convergence of (3) for any finite number of levels, `solutions_converge_to_gibbs`, whose proof uses $\sum_i(p_i-\pi_i)^2/\pi_i$ in place of the relative entropy.)*

*Remark (formal: `relative_entropy_rate`).* With $\pi$ the Gibbs weights and all $p_i>0$, $\dot S-\beta\dot Q=-\frac{d}{dt}\sum_ip_i\ln(p_i/\pi_i)$: the entropy production is the rate of decrease of the relative entropy with respect to the Gibbs weights (from $\sum_i\dot p_i=0$ and $\ln\pi_i=-\beta E_i-\ln Z$).

All rates are taken to be positive, so every level is joined to every other; if the rates leave a level isolated, there are further cases of equality. That $-\beta\dot Q$ is the rate of change of the entropy of the reservoir is assumed. Detailed balance itself can be obtained, for a joint step of system and reservoir that is symmetric and conserves the total energy, with the reservoir in its Gibbs weights and uncorrelated with the system before the step (II.10.C02 (1)). Independence enters here through the absence of correlation before the step.

#### Transport in finite models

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

#### An equation with collisions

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

#### The equations of chapter 8, with their domains and conditions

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

#### Conditions and open points of chapter 8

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

### A.9 Work and heat in equilibrium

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

#### The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $dU=\delta W_{\rm on}+\delta Q$ | any differentiable weights and levels; finitely many levels |
| $\delta Q=T\,dS$ | along a Gibbs family |
| $F=-T\ln Z$; $S=-\partial_TF$; $f=-\partial_yF$ | a Gibbs family; $T>0$ |
| $\partial_TU=\mathrm{Var}(E)/T^2$ | fixed levels |

**Units.** With Boltzmann's constant restored, $S$ is multiplied by $k_B$ and $\beta=1/k_BT$.

**What is not a law here.** The relation $dU=\delta W_{\rm on}+T\,dS$ is an identity of a family of states. It does not say that a process passes through such states, nor how fast.

#### Conditions and open points of chapter 9

**Conditional.** The decomposition of $dU$ into work and heat (II.09.T01 (1)) holds for any differentiable weights and levels. The other results are conditional on Q1: a finite system in Gibbs states.

**Representability alone.** This is the status of the names "work" and "heat" for the two terms (II.09.D01).

**Not shown.** Infinitely many levels, and phases, are not treated.

### A.10 Entropy production in thermal processes

**Scope.** An explanation of macroscopic irreversibility requires testable conditions, such as the discarding of correlations and the repeated application of a doubly stochastic mixing step. Concavity then ensures that the Shannon entropy does not decrease. On the premise P1 and the discarding of correlations the chapter builds finite models: reservoirs in Gibbs weights, steps that conserve the energy, and the statements on contact, work and low temperature. The models are not derived from the two principles. The claim is that, under these stated conditions, each law holds in the stated form. Nothing is claimed outside these conditions.

**Results used.** The chapter uses relaxation and entropy production under detailed balance (II.08.C02); the contact between two reservoirs (II.08.C03); and the equilibrium identity (II.09.T01). II.10.C02 and II.10.C06 restate parts of I.13.C01, and II.10.C05 uses I.13.T05.

**Premises of this chapter.**

- *(P1) A step.* Weights $w_{ab}\ge0$ on pairs of levels with all row sums and all column sums equal to one; the weights after the step are $q_b=\sum_ap_aw_{ab}$. A mixture of permutations of the levels is such a step. In II.10.C02 the kernel is written with the level after the step first, as the rates of chapter 8; since both sums are required, nothing depends on the order.
- *(P2) A reservoir.* A finite system in Gibbs weights at one number $\beta>0$, uncorrelated with the system before a step.
- *(P3) A joint step* of system and reservoir: a step in the sense of P1 on the pairs of levels that is symmetric and conserves the sum of the two energies.
- *(P4) Continuous exchange.* Jumps with positive rates in detailed balance at the reservoir's $\beta$, as in II.08.C02.

**Notation.** $F=-T\ln Z$. The words heat and work are used in two settings, which are kept apart. *Along a path* (II.09.D01, II.10.T01): heat is $\sum_iE_idp_i$ and work $\sum_ip_idE_i$. *In a step* (II.10.C03 to II.10.C05, II.10.C07): $Q$ is the energy the system receives from the reservoir, $Q=-\Delta E_R$, and $W=\Delta U_S-Q$ is the rest of the change of its energy, supplied by an outside agent; with no reservoir, $Q=0$ and $W$ is the whole change of energy. The two settings agree when the weights change only by exchange at fixed levels and the levels change only at fixed weights. A step that mixes the weights without a reservoir counts as work in the second setting and has no counterpart in the first.

**Known results.** The four statements correspond to the laws of thermodynamics, for which see Callen (1985); the first and the second law in the form of energy and entropy are in Clausius (1865); the limiting entropy (II.10.T03) corresponds to the heat theorem of Nernst (1906), and unattainability (II.10.C08 to II.10.C10) to Nernst (1912). That a step with row and column sums one does not lower the entropy (II.10.T02) is the classical result on doubly stochastic matrices (Hardy, Littlewood and Pólya (1934)); that no work is obtained from a Gibbs state by a cyclic change (II.10.C04) is the property known as passivity (Pusz and Woronowicz (1978); Lenard (1978)); the inequalities for a system and an initially uncorrelated reservoir in its Gibbs state (II.10.C05, II.10.C07) and bounds on reaching the lowest level with finite resources (II.10.C08, II.10.C09) are known in the literature on the thermodynamics of finite systems (Esposito, Lindenberg and Van den Broeck (2010); Reeb and Wolf (2014)). They are derived here in the finite models of this paper, each with the condition under which it holds, and are not claimed as new.

#### Thermal contact (the zeroth law)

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

#### The general exchange of energy (the first law)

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

#### Non-negative production of entropy (the second law)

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

#### The limiting entropy and unattainability (the third law)

**II.10.T03 (Theorem, the limiting entropy; formal).** *(Proof: Appendix M.8.)* As $\beta\to\infty$ the Gibbs weight of every level above the lowest tends to zero, and the entropy of the Gibbs state tends to $\ln g_0$, with $g_0$ the multiplicity of the lowest level. *(Formal: `excited_weight_le`, `excited_weight_vanishes`; the limit of the entropy, `gibbs_entropy_tendsto_log_multiplicity`; the limit of each weight above the lowest level, `excited_weight_tendsto_zero`.)*

The limit is zero exactly when the lowest level is simple. This limit is a property of the Gibbs family of a finite system; no process is involved.

**II.10.C08 (Conditional theorem, the lowest level is not reached exactly; under P1, P2 with finite reservoirs; formal).** If every joint weight of system and reservoir is at least $m>0$ before a step, every joint weight is at least $m$ after it. Hence for a system with a level above the lowest, whose weights are all positive, and finite reservoirs in Gibbs weights at positive temperatures, no step, and no finite sequence of steps each with a fresh reservoir, brings the system exactly into its lowest level.

*Proof.* $q_b=\sum_aw_{ab}p_a\ge m\sum_aw_{ab}=m$, by the column sums. After a step every weight of the system is at least $m$ times the number of levels of the reservoir, so the joint weights with the next reservoir are again bounded from below. ∎ *(Formal: `weights_stay_bounded_below`, `lowest_level_not_reached`, `upper_levels_keep_weight`; the sequence of steps: every weight of the system stays positive, for reservoirs with positive weights whose sets of levels may differ from step to step, `system_weights_stay_positive_any_reservoirs`, and for one set of levels `system_weights_stay_positive`; for reservoirs in Gibbs weights and a lowest level that is simple, the weights are never those of that level alone, `lowest_level_not_reached_by_steps`.)*

**II.10.C09 (Conditional theorem, the cost of approaching the lowest level; under P1, P2; formal).** *(Proof: Appendix M.8.)* *Conditions.* The least weight of the system, the number of upper levels and $\epsilon$ are positive. With one reservoir at $\beta$, the weight above the lowest level after any step is at least $p^S_{\min}\,e^{-\beta(E^R_{\max}-E^R_{\min})}$ times the number of upper levels, $p^S_{\min}$ being the least weight of the system before the step. To bring the weight above the lowest level below $\epsilon$, the spread of the levels of the reservoir must be at least $T\ln(1/\epsilon)-T\ln\big(1/(n_{\rm up}\,p^S_{\min})\big)$, with $n_{\rm up}$ the number of upper levels. *(Formal: `reservoir_spread_bound`, `upper_levels_keep_weight`; the bound on the weight above the lowest level, `weight_above_lowest_after_step`; the spread that is needed, `reservoir_spread_needed`.)*

**II.10.C10 (Conditional theorem, unattainability and the limiting entropy; for families with one number of levels; formal).** *(Proof: Appendix M.8.)* Consider a family of sets of $n$ levels, none with all levels equal, and changes at constant entropy between its equilibrium states. If the multiplicity $g$ of the lowest level is the same for all members, a change at constant entropy from a positive temperature ends at a positive temperature. If $g$ is larger at the end, there is a positive starting temperature from which the change ends at the limit in which the temperature tends to zero. Hence, when changes between any two members are admitted in either direction, unattainability in this form is equivalent to the limiting entropy being the same along the family. Between two given members, the limit is reached from no positive starting temperature exactly when $g$ does not increase (if $g$ increases to $g'$, it is reached from the one starting temperature at which the entropy is $\ln g'$; from a higher entropy the change ends at a positive temperature, and from a lower one no equilibrium end state exists). *(Formal, the entropy strictly above $\ln g$: `gibbs_entropy_gt_log_ground`; its limit $\ln g$: `gibbs_entropy_tendsto_log_multiplicity`; the limit $\ln n$, the continuity and the strict monotonicity in the temperature: `gibbsEntropy_in_temperature`; the values at positive temperatures, which are exactly those between $\ln g$ and $\ln n$, each at one temperature: `gibbsEntropy_values`; the sentences of the statement: `constant_entropy_change_same_multiplicity`, `constant_entropy_change_reaches_limit`, `unattainability_iff_common_limiting_entropy`, `limit_reached_iff_multiplicity_increases`.)*

**What is and is not shown about the third law.** The claim of II.10.C08 and II.10.C09 is about the *weight above the lowest level*, not about a temperature of the system; it holds for finite reservoirs. A second statement is weaker than it appears and is recorded for that reason: with bounded rates an occupied level stays occupied at every finite time, $p_i(t)\ge p_i(0)e^{-\lambda_it}$ ($\lambda_i$ is a bound on the total rate out of the level $i$; the estimate is elementary, from $\dot p_i\ge-\lambda_ip_i$; formal: `positivity_kept'`). Temperature plays no part in this estimate. The estimate bounds the weight above the lowest level from below at every finite time, but not uniformly in time, and it is not a statement about the unattainability of a temperature.

#### The equations of chapter 10, with their domains and conditions

| Law | Form proved | Conditions |
|---|---|---|
| zeroth | no heat exactly at equal $\beta$; heat to the colder; transitive | reservoirs in Gibbs weights at one number; levels not all equal; a step that moves energy between the systems compared |
| first | $\dot U=\dot Q+\dot W$ (identity); $Q=-\Delta E_R$; $W\ge F'-F$ | definitions; a joint step keeping the energy; a start in Gibbs weights; for the last, a step with row and column sums one |
| second | $\dot S-\sum_r\beta_r\dot Q_r\ge0$; $\Delta S_S\ge\beta Q$ | detailed balance, or a joint step with an uncorrelated reservoir |
| third | $S\to\ln g_0$; the lowest level not reached; the cost | a finite system with a level above the lowest and all weights positive before; finitely many steps, each with a fresh finite reservoir at a positive temperature |

**Restriction to equilibrium, stated explicitly.** Statement II.10.C04 starts from equilibrium. II.10.C10 is about the function $S(T,y)$ of equilibrium states. II.10.T03 concerns the Gibbs state, II.10.C02 (2) products of Gibbs states, II.10.C01 a stationary state, and II.10.C08 and II.10.C09 weights with positive support. The remaining statements hold for arbitrary weights of the system (positive weights in II.10.C06), with the reservoirs in equilibrium.

#### Conditions and open points of chapter 10

**Conditional.** Each law holds in its model: thermal contact (II.10.C01, II.10.C02); the balance with a reservoir and the least work (II.10.C03 to II.10.C05); entropy production (II.10.C06, II.10.C07); the lowest level, its cost, and the equivalence with the limiting entropy (II.10.C08 to II.10.C10).

**Representability alone.** This is the status of the identification of $-\beta_r\dot Q_r$ with the rate of change of the entropy of a reservoir.

**Not shown.**
- A derivation of the models from the two principles. The models are added assumptions and are marked as such.
- Why correlations may be discarded: the place where irreversibility enters is named, not derived.
- Repeated contact with one reservoir; reservoirs of infinitely many levels; the time a step takes; a sharp bound in II.10.C09.
- Unattainability of a temperature, as distinct from the weight above the lowest level, beyond changes at constant entropy between equilibrium states (II.10.C10).

### A.11 Exchange terms and characteristic constants

#### Constants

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

#### Signs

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

#### Sources and exchange terms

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

#### Readings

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

#### Domains of validity, side by side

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

#### The equations of chapter 11, with their domains and conditions

The equation that opens the chapter, $\int\mathbf C\cdot\mathbf E\,dV=q\,\dot{\mathbf r}\cdot\mathbf E=\dot K$, joins the first row of II.11.T01 with II.07.T04 (2); it holds for $\mathbf M=0$ and a charge of fixed extended shape, with the field averaged over the shape. Appendix A.11 (Domains of validity, side by side) gives the table of domains.

#### Conditions and open points of chapter 11

**Representability alone.** The tables of constants, signs and readings (II.11.D01 to II.11.D03) are the shared vocabulary that Paper IV takes from this paper.

**Not shown.**
- The equality of the two characteristic constants (II.11.P01).
- One geometry for matter and for light.
- A joint treatment of the geometric and the statistical account of gravitation: Paper IV, chapter 5.

**Conventions that differ between chapters.** Several letters have more than one meaning; two signatures are used in one chapter; there are two conventions for the sign of the stress, two settings for heat and work (chapter 10, notation) and two laws of free motion. Each is kept as it stands in its chapter and is listed above.


## Appendix B: what is established, what is conditional and what is open

This appendix records, for the whole paper, what has been established, on what each result rests, what is not shown, and what the other papers take from this one.

### What has been established

**Kinematics.** The reciprocal action of a change of scale on the sum and the difference of a converted time and a length, an assignment that is a choice, is the hyperbolic transformation (II.02.T06). In general, a one-parameter group of transformations inverted by the reflection has a generator with zero diagonal whose square is a multiple of the identity. The sign of that multiple is data and gives three branches. In the hyperbolic branch the constant $c_*$ is the ratio of a temporal to a spatial spectral scale, fixed by closure; the relation $\omega^2=\omega_0^2+c_*^2k^2$ and the relation between readings of time and of frequency follow, the second for matched processes only.

**Gravitational geometry.** The flat reference of the kinematics and the static geometry are two configurations of one geometry on time, space and scale (II.03.T06 to II.03.T08). Beside this, two separate derivations have been given, of free fall and of the field equation. The three are related in the static family: the field equation without source and with $\Lambda=0$ gives the profile $A=1-2m/r$ within it, the sign of $m$ being selected (II.03.C04), and free fall under G1 with the same clock rate agrees with it in the acceleration at rest to first order (Appendix M.8). From the energy reading $N\varepsilon$ follows the acceleration of a body, which at one place and rate of place is the same for all bodies of one kinematic family (one constant $c_*$). From the null source law, a pointwise lemma, the contracted identity and conservation follows the field equation with one undetermined constant. Gravitation enters as a property of the readings of time and of the effective geometry; no force is added.

**Motion.** For constant mass and conservative forces with a potential of class $C^1$ (class $C^2$ for the invariance of volume), the paper establishes the equation of motion in three equivalent forms, the conservation laws with their conditions, and the invariance of volume.

**Fields.** A generator of deformation and one functional of it give the four equations, two of them as identities of the representation; continuity as a condition on source data; waves with $c_{\rm EM}^2=H/\rho_s$; and the balance of energy with its flux.

**Coupling.** The coupling term gives the force on a charge. For $\mathbf M=0$ the exchange terms in the balances of the field and of extended charges, or of a charged wave, are equal and opposite, and the joint balances hold with their fluxes; a given potential $V_0$ of the wave adds the sources $n\,\partial_tV_0$ of energy and $-n\nabla V_0$ of momentum; for point charges the rates of gain in a field regular at the particle are given; and the conditions for a closed system are listed.

**Statistics and thermodynamics.** The paper establishes means and fluctuations with the exact criterion of concentration; the Gibbs weights from a principle of selection, and the Gibbs form of the strictly positive stationary occupations of a collision equation, when number, momentum and energy are the only quantities that the collisions conserve; the equilibrium identity $dU=\delta W_{\rm on}+T\,dS$; and counterparts of the four laws as theorems of finite models.

### What each result rests on

The list of constitutive choices is II.01.H01. The principal ones are:

- the assignment of a converted time and a length to the scale block, or the sign of the generator; one constant for all directions;
- the static model on time, space and scale, with its clock and its configuration;
- the energy reading with a clock rate; the null source law and conservation of the source;
- constant mass and conservative forces;
- the generator functional with its coupling and its dictionary;
- a law for matter, which the coupling does not supply;
- the entropy functional with its reference measure, and the largest entropy at fixed mean;
- in the models of processes: detailed balance, independence of colliding carriers, an uncorrelated reservoir.

### What is not shown

- **A derivation of the constitutive choices from the two principles.** Two laws are written explicitly as an agreement of two actions (the equation of motion, II.05.P02; free fall, II.03.P01), and Appendix A.1 places each item of the classical description in the language of Paper I; none of the choices above is derived from A0 and A1.
- **The behaviour of the equations of chapters 4 to 7 under the transformations of chapter 2.**
- **How matter determines the clock rate**, and the joining of the two derivations of chapter 3.
- **The equality of the two characteristic constants**, $c_*$ and $c_{\rm EM}$.
- **One geometry for matter and for light.**
- **Constraints; forces that are not conservative, beyond II.05.T02, II.05.X01 and the force of chapter 7; a varying mass; singular Legendre maps.**
- **The integrals over space of the balances of chapters 6 and 7 in the formal statements**; the first variation of chapter 6 (II.06.T04) is formal for variations of compact support.
- **Self-force; a moment density in the momentum balance; a scalar of deformation with its own dynamics.**
- **A formula for the transport coefficients in terms of the collision rates**; conduction of energy by collisions.
- **The origin of the discarding of correlations**, where irreversibility enters.
- **Unattainability of a temperature**, as distinct from the weight above the lowest level, beyond changes at constant entropy between equilibrium states (II.10.C10); infinite reservoirs.
- **Existence and uniqueness** for the field equation of the geometry and for the coupled system of matter and field.
- **A decision by observation between this theory and an established one.** The comparisons of Appendix O test equations whose form both share.

### What the other papers take from this paper

Paper III takes the relation $\omega^2=\omega_0^2+c_*^2k^2$ (II.02.T05), the geometry with its two configurations and the reciprocal readings on them (II.03.T06, II.03.T07), the balances of a charged wave (II.07.C01), the Gibbs weights (II.08.C01) and the step that does not lower the entropy (II.10.T02). The first paper of the series Abstract Physics Topics takes the field equations with the freedom of their representation (II.06.C01, II.06.T03), the charged wave (II.07.C01) and the entropy production with exchange of heat (II.10.C06).

Paper IV rests its first chapter on the geometry with its two configurations and on the reciprocal action of a change of scale (II.02.T06, II.03.T06 to II.03.T08). It takes the balances in a background of deformation (II.07.C02) and the tables of Appendix A.11: constants, signs, sources with their conditions, and readings. For the comparison of the geometric and the statistical account of gravitation it takes the two derivations of chapter 3, kept separate, together with the Gibbs family and the entropic part of a force (II.09.T03). For the comparison of classical and quantum descriptions it takes the source-free branch of chapter 6 and the relation of chapter 2.


## Appendix L: formal verification

The form and the meaning of the states are those of Appendix L of Paper I, which is not repeated; this appendix gives what differs for Paper II. The proof assistant is Lean 4, de Moura and Ullrich (2021), with the library Mathlib, The mathlib Community (2020).

### L.1 Scope

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of named formal statements | 72 |
| L2 | selected lemmas or cases are formal; the gap is stated in the table of statements (Supplemental Material) | 19 |
| L0 | not formalized | 2 |
| NA | outside formal proof | 12 |

The table above covers 105 statements. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less, the entry is L2 and the gap is stated. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built without network access.

**Excluded.** Every physical identification is excluded: that $\epsilon_s$ and $\kappa$ are the measured responses, that a clock rate is that of a place near matter, that a weight is a probability. Also excluded are the cited theorems of analysis (existence and uniqueness for differential equations; the invariance of volume from zero divergence; the existence of coordinates with vanishing first derivatives of the metric).

### L.2 Representation: what the formal statements of this paper are about

The restrictions here are stronger than in Paper I and should be read before the table of statements.

| Subject | In Lean | Restriction |
|---|---|---|
| transformations of chapter 2 | real two-by-two matrices; real functions of the parameter | one direction; the three-dimensional brackets, and the members along the three axes with one general constant, as four-by-four matrices |
| free fall | motions in a real inner product space of any dimension, with derivatives along the motion; also identities between real numbers | the canonical equations are taken in the form stated in II.03.T02; that they are those of $H=N\varepsilon$ is formal through the gradients of $H$ in momentum and place |
| the null-cone lemma | real symmetric matrices of size $m+1$ | the Minkowski form in an orthonormal frame; for the null source law also a metric congruent to it, the frame being a hypothesis |
| the contracted identity | arrays on a finite index set with the symmetries as hypotheses | no manifold; the existence of the coordinates is not formalized |
| the field equation | a module of tensors over a ring of functions with additive maps for divergence and gradient | the differential geometry is in the hypotheses |
| brackets and conservation | a commutative ring with two commuting derivations, or $n$ pairs of them; trajectories in a real inner product space of any dimension | solutions on open intervals of times, whose existence is not formalized; for the bracket of conserved observables, an algebra closed under the bracket, or functions of class $C^2$ of the coordinates; the flow as a map of the space of states is not formalized; in its place, for the transport of a density, stands a measurable bijection of the space of states with the invariance of volume as a hypothesis |
| the Legendre correspondence; the first variation of an action | positions and rates in a real normed space, momenta in its dual; functions differentiable everywhere, for the first variation of class $C^2$ (in II.04.T03 the potential, and in II.04.T04 $H$, of class $C^1$) | the inverse of the Legendre map is differentiable everywhere; the domain is the whole space |
| the field equations | functions on all of time and space, $\mathbb R^4$, with partial derivatives, of class $C^2$ (for continuity and the wave equations the derived fields, and $\mathbf M$, are of class $C^2$); also **single modes**: the values of amplitudes with symbols $s$, $\mathbf k$ for the derivatives, over a commutative ring | the first variation (II.06.T04) for variations of class $C^2$ with compact support; plane waves whose components have arbitrary amplitudes and phases, and single modes; the change of the functional with its boundary term (II.06.T03) on a box |
| energies, fluxes, balances | for constant coefficients, differentiable fields on all of time and space, with the product rules; for the charged wave and for coefficients that depend on states, **values at a point**: independent real vectors for the fields and for their derivatives | no integral over a region of space is formalized |
| the force on a charge | the rates along a differentiable history, with the derivatives of the coupling term in place and rate and the Euler–Lagrange equation of $L_m+L_{\rm int}$; identities at a point | one particle; the fields are differentiable at its place |
| statistics | finite sums over a finite index set; real functions of $\beta$ | finitely many levels |
| processes | finite matrices of rates or of step weights | finite systems and reservoirs |

**Six statements with their formal counterparts.**

| Identifier | Target | Formal statement | Scope |
|---|---|---|---|
| II.02.T01 | the generator-square identity | `one_parameter_group_generator_form`, `reflection_inverse_is_opposite_member`; `group_law_generator_odd`, `generator_form`, `generator_square` | real two-by-two matrices; the reflection $\mathrm{diag}(1,-1)$ |
| II.03.T01 | the lemma on a symmetric bilinear form that vanishes on null directions | `null_cone` | dimension $m+1$, $m\ge1$; the form $\mathrm{diag}(-1,1,\dots,1)$; no source hypothesis. The differential steps of the field equation are separate: II.03.T05, II.03.C01 |
| II.04.T01 | the regular Legendre correspondence | `legendre_correspondence_several`; for one degree of freedom `legendre_correspondence` and four lemmas | any number of degrees of freedom; an inverse that is differentiable everywhere |
| II.06.T01 | continuity from the sourced equations | `continuity_of_sources_class_two`; `continuity_of_sources`; `continuity`; `Dynamics.source_conserved`; `interval_continuity`, `chain_continuity` | for $\mathbf X$, $\nabla\times\mathbf a$ and $\mathbf M$ of class $C^2$ on time and space; for modes; in the general algebraic form with commuting additive maps; integrated on an interval and on a chain with no interchange of derivatives |
| II.08.T01 | the variance identity of the partition function | `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy` | finitely many levels; real $\beta$ |
| II.09.T01 | the differential of the energy at equilibrium | `energy_differential_split`, `heat_term_is_T_dS`; joined in `gibbs_energy_rate` | finitely many levels with differentiable weights and levels; the laws of processes of chapter 10 are separate |

**Statements whose hypotheses carry part of the work.** `bianchi_step`, `conservation_iff_constant` (the contracted identity and the compatibility of the metric are hypotheses); `contracted_bianchi` (the cyclic identity); `dust_motion` (the divergence of $\mu u\otimes u$); `hamilton_jacobi_iff`, `hamilton_jacobi_iff_pairs` (the chain rule; `hamilton_jacobi_chain_rule_several` supplies it); `density_carried_by_flow`, `integral_of_density_constant` (the invariance of volume); `mean_derivative_is_sum_of_rates`, `mean_square_place_derivative`, `mean_place_derivative` (a summable bound of the terms on an interval of times); `newtonian_equation` (the Euler–Lagrange equation as the rate of $m\dot q$; only the derivative of $m\dot q$ is added); `conserved_iff_bracket_zero`, `conserved_iff_bracket_zero_time_dependent`, `conserved_iff_total_rate_zero`, `bracket_and_product_conserved_time_dependent` (a solution through every point); `graph_carried_into_itself` (the existence of the auxiliary solution on the whole interval); `momentum_balance_background`, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions` (the equations of the field at a point); `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions` (the separate balances of field and scalar; `scalar_balances_of_function` supplies those of the scalar); `sourced_vector_equation`, `sourced_scalar_equation` (the condition on the representation); `wave_number_balance`, `wave_energy_balance`, `wave_momentum_balance` (the commutators of the covariant derivatives); `lowest_level_not_reached` (the least joint weight); `variance_from_mean_energy` (the derivatives of the two sums are hypotheses; `partition_deriv` and `moment_deriv` supply them); `entry_d` (the entries $a$, $b$ are given); `joint_momentum_balance` (its conclusion is the hypothesis multiplied by a gradient); `deviation_decays` (a lower bound of the form is a hypothesis; `chain_dirichlet_bound` supplies it for the chain); `momentum_balance` (the sourced equations at a point). Apart from `joint_momentum_balance`, in none of these statements is the hypothesis a restatement of the conclusion.

**Remarks outside the numbered statements.** They are not formalized unless a declaration is named at the place.

### L.3 Theorem map

The map of formal statements is in the Supplemental Material. Most declarations stand in two groups of modules:

- `AbstractPhysics.ClassicalPhysics`: `Mechanics`, `Electromagnetism`, `StatisticalMechanics`, `Thermodynamics`;
- `AbstractPhysics.SpacetimePhysics`: `Kinematics`, `GravitationalPhenomena`.

The statements with derivatives along a motion, fields on time and space, limits and several degrees of freedom stand for the most part in the modules `PhaseOne.CoverageClassical`, `PhaseOne.CoverageClassicalFurther`, `PhaseOne.CoverageClassicalCompletion`, `PhaseOne.CoverageClassicalRemainder` and `PhaseOne.CoverageClosing`.

### L.4 Assumptions and trust

As in Paper I, only the three standard axioms are used; there is no `sorry` and no added axiom.

### L.5 Reproduction

The build is reproduced as described in Paper I, section L.5.

### L.6 Results and limits

- **Not formal (L0):** II.08.N01, a computed numerical result (Appendix R); II.11.T01, a pairwise comparison of statements already proved, which is not formalized. Every other theorem, conditional theorem, example and counterexample has a formal part, and so has every proposition except II.07.P01 (NA), which is read from the statements it cites, with the uniqueness of the fields by hand; what is not formalized is stated in the row of each statement marked L2.
- The proofs for which the chapters refer to an appendix are in Appendix M.
- **The largest gaps between a claim and its formal part** are these: the integrals of the balances over a region of space and the uniqueness of the fields (chapters 6 and 7); the invariance of volume under the flow and the differential equation of a transported density (II.05.T05, II.08.T02); the curvature of the static family from its metric and the differential geometry of the field equation (II.03.C04, II.03.C01); and the normalization of the orbit from the geodesic, with the effect of the quadratic remainder on the first-order advance (II.05.C01).


## Appendix M: mathematics

This appendix contains the longer computations to which the chapters refer: the exponential of the generator, tensor identities, the variation of the field functional with its boundary terms, the identity behind the stress, statistical sums, worked checks, and the proofs for which the statements refer to this appendix (M.8).

### M.1 The exponential of a generator whose square is a multiple of the identity (II.02.T02)

Let $B^2=\mu I$. Then $e^{\eta B}=C(\eta)I+S(\eta)B$ with $C=\sum_n\mu^n\eta^{2n}/(2n)!$ and $S=\sum_n\mu^n\eta^{2n+1}/(2n+1)!$, because the even powers of $B$ are multiples of $I$ and the odd powers multiples of $B$.

- $\mu=\lambda^2>0$: $C=\cosh\lambda\eta$, $S=\sinh(\lambda\eta)/\lambda$. For $p,q>0$ (for $p,q<0$ replace $\zeta$ by $-\zeta$), with $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, $\lambda=\sqrt{pq}$, $c_*=\sqrt{q/p}$ and $\zeta=\lambda\eta$: the entries are $\cosh\zeta$, $(p/\lambda)\sinh\zeta=\sinh\zeta/c_*$, $(q/\lambda)\sinh\zeta=c_*\sinh\zeta$, $\cosh\zeta$.
- $\mu=0$: $C=1$, $S=\eta$: $e^{\eta B}=I+\eta B$.
- $\mu=-\lambda^2<0$: $C=\cos\lambda\eta$, $S=\sin(\lambda\eta)/\lambda$; with $q>0>p$ and $c_*=\sqrt{-q/p}$ the entries are $\cos\theta$, $-\sin\theta/c_*$, $c_*\sin\theta$, $\cos\theta$.

*The invariant.* For the hyperbolic member, $c_*^2(\cosh\zeta\,dt+\sinh\zeta\,dx/c_*)^2-(c_*\sinh\zeta\,dt+\cosh\zeta\,dx)^2=c_*^2dt^2-dx^2$: the mixed terms cancel and $\cosh^2-\sinh^2=1$.

### M.2 The contracted identity (II.03.T05)

At a point choose coordinates in which the first derivatives of the metric vanish there; such coordinates exist for a metric of any signature. Then the connection coefficients vanish at the point, and the covariant derivative of the curvature there is

$$\nabla_eR_{abcd}=\tfrac12\big(\partial_e\partial_b\partial_cg_{ad}+\partial_e\partial_a\partial_dg_{bc}-\partial_e\partial_b\partial_dg_{ac}-\partial_e\partial_a\partial_cg_{bd}\big).$$

In the cyclic sum $\nabla_eR_{abcd}+\nabla_cR_{abde}+\nabla_dR_{abec}$ there are twelve terms, made of six distinct third derivatives, each of which occurs once with each sign, since third derivatives are symmetric; hence the sum vanishes. As a tensor equation, the identity holds in all coordinates. Contract with $g^{ac}g^{bd}$: the first term gives $\nabla_e\mathrm{Scal}$; the second and the third, by the antisymmetry of the curvature in a pair of indices, $-\nabla^aR_{ae}$ and $-\nabla^bR_{be}$. Hence $\nabla_e\mathrm{Scal}=2\nabla^aR_{ae}$.

### M.3 The first variation of the field functional, with its boundary terms (II.06.T04)

With $\mathbf X=\partial_t\mathbf a+\nabla\psi$, $\mathbf Y=\nabla\times\mathbf a$ and the density
$$\mathcal L=\tfrac{\rho_s}2|\mathbf X|^2-\tfrac H2|\mathbf Y|^2+\gamma\big(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot\mathbf Y\big),$$
the first-order change under $\delta\psi$, $\delta\mathbf a$ is
$$\delta\mathcal L=\rho_s\mathbf X\cdot(\partial_t\delta\mathbf a+\nabla\delta\psi)-H\mathbf Y\cdot(\nabla\times\delta\mathbf a)-\gamma\rho\,\delta\psi+\gamma\mathbf C\cdot\delta\mathbf a+\gamma\mathbf M\cdot(\nabla\times\delta\mathbf a).$$
Use, for constant coefficients,
$$\rho_s\mathbf X\cdot\partial_t\delta\mathbf a=\partial_t(\rho_s\mathbf X\cdot\delta\mathbf a)-\rho_s\partial_t\mathbf X\cdot\delta\mathbf a,\qquad\rho_s\mathbf X\cdot\nabla\delta\psi=\nabla\cdot(\rho_s\delta\psi\,\mathbf X)-\rho_s(\nabla\cdot\mathbf X)\,\delta\psi,$$
$$\mathbf V\cdot(\nabla\times\delta\mathbf a)=(\nabla\times\mathbf V)\cdot\delta\mathbf a-\nabla\cdot(\mathbf V\times\delta\mathbf a)\qquad\text{for }\mathbf V=\mathbf Y,\ \mathbf M .$$
Collecting,
$$\begin{aligned}\delta\mathcal L={}&\big[-\rho_s\nabla\cdot\mathbf X-\gamma\rho\big]\delta\psi+\big[-\rho_s\partial_t\mathbf X-H\nabla\times\mathbf Y+\gamma(\mathbf C+\nabla\times\mathbf M)\big]\cdot\delta\mathbf a\\&+\partial_t\big[\rho_s\mathbf X\cdot\delta\mathbf a\big]+\nabla\cdot\big[\rho_s\delta\psi\,\mathbf X+H\,\mathbf Y\times\delta\mathbf a-\gamma\,\mathbf M\times\delta\mathbf a\big].\end{aligned}$$
The last two terms integrate to values on the boundary of the region of space and time. They vanish for variations of compact support and for variations that vanish on the boundary. If the coefficients depend on place, $\rho_s$ and $H$ remain inside the derivatives: $\nabla\cdot(\rho_s\mathbf X)$, $\nabla\times(H\mathbf Y)$.

### M.4 The identity behind the stress (II.07.T03)

For a differentiable vector field $\mathbf V$,
$$-\big[\mathbf V\times(\nabla\times\mathbf V)\big]_i=V_j\partial_jV_i-V_j\partial_iV_j=\partial_j\big(V_iV_j-\tfrac12\delta_{ij}|\mathbf V|^2\big)-V_i\,\partial_jV_j .$$
*Proof.* $[\mathbf V\times(\nabla\times\mathbf V)]_i=V_j\partial_iV_j-V_j\partial_jV_i$ by the identity for two alternating symbols; $\partial_j(V_iV_j)=V_j\partial_jV_i+V_i\partial_jV_j$ and $\partial_i\tfrac12|\mathbf V|^2=V_j\partial_iV_j$. ∎

Applied to $\mathbf E$ with $\epsilon_s\nabla\cdot\mathbf E=\rho$ and to $\mathbf B$ with $\nabla\cdot\mathbf B=0$, it turns $\partial_t\mathbf g=-\mathbf C\times\mathbf B-\kappa^{-1}\mathbf B\times(\nabla\times\mathbf B)-\epsilon_s\mathbf E\times(\nabla\times\mathbf E)$ into $\partial_tg_i=\partial_jT_{ij}-\rho E_i-(\mathbf C\times\mathbf B)_i$.

### M.5 The force on a charge, by components (II.07.T01)

$L_{\rm int}=q(A_{s,j}\dot r_j-\Phi)$. Then $\partial L_{\rm int}/\partial\dot r_i=qA_{s,i}$, whose rate along the history is $q(\partial_tA_{s,i}+\dot r_j\partial_jA_{s,i})$, and $\partial L_{\rm int}/\partial r_i=q(\dot r_j\partial_iA_{s,j}-\partial_i\Phi)$. The difference is $q[-\partial_i\Phi-\partial_tA_{s,i}]+q\,\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})$. The first bracket is $E_i$. For the second, $(\dot{\mathbf r}\times\mathbf B)_i=\epsilon_{ijk}\dot r_j\epsilon_{klm}\partial_lA_{s,m}=\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})$.

### M.6 Statistical sums

*Gibbs' inequality.* For positive weights $p$, $q$ with total one, $\sum_iq_i\ln(p_i/q_i)\le\sum_iq_i(p_i/q_i-1)=0$, by $\ln x\le x-1$, with equality only when every $p_i/q_i=1$.

*The partition function.* With $Z=\sum_ie^{-\beta E_i}$, $A=\sum_iE_ie^{-\beta E_i}$, $B=\sum_iE_i^2e^{-\beta E_i}$: $Z'=-A$, $A'=-B$, so $U=A/Z$ has $U'=-B/Z+A^2/Z^2=-(\langle E^2\rangle-\langle E\rangle^2)$, and $(\ln Z)''=B/Z-A^2/Z^2$.

*Entropy production.* With $J_{ij}=W_{ij}p_j-W_{ji}p_i$: $\dot S=-\sum_i\dot p_i\ln p_i=-\sum_{i,j}J_{ij}\ln p_i=\tfrac12\sum_{i,j}J_{ij}\ln(p_j/p_i)$ by antisymmetry of $J$. $\beta\dot Q=\beta\sum_{i,j}J_{ij}E_i=\tfrac12\sum_{i,j}J_{ij}\,\beta(E_i-E_j)=\tfrac12\sum_{i,j}J_{ij}\ln(W_{ji}/W_{ij})$ by detailed balance. So $\dot S-\beta\dot Q=\tfrac12\sum_{i,j}J_{ij}\ln\dfrac{W_{ij}p_j}{W_{ji}p_i}$, a sum of terms $(x-y)\ln(x/y)\ge0$.

*The weak form of the collision term.* $\sum_a\varphi_aC_a=\sum_{abcd}w(ab\to cd)(f_cf_d-f_af_b)\varphi_a$. Renaming $(a,b,c,d)\to(b,a,d,c)$ gives the same with $\varphi_b$; renaming $(a,b,c,d)\to(c,d,a,b)$ changes the sign of the bracket and gives $-\varphi_c$, and likewise $-\varphi_d$. The average of the four forms is the stated identity.

### M.7 Worked checks

*Free fall.* For $N=1+gz/c_*^2$ a body at rest has the acceleration $-c_*^2N\,\partial_zN=-g(1+gz/c_*^2)$; to first order in $g$ this is $-g$, for every $\varepsilon_0$.

*The Newtonian energy.* With $\varepsilon_0=mc_*^2$ one has $N\varepsilon=(1+\Phi/c_*^2)(mc_*^2+|\mathbf p|^2/2m+\dots)=mc_*^2+|\mathbf p|^2/2m+m\Phi+\dots$

*A plane wave.* For $\mathbf E_0=E_0\hat{\mathbf x}$, $\mathbf k=k\hat{\mathbf z}$ and $\omega=c_{\rm EM}k$ one has $\mathbf B_0=(k/\omega)E_0\hat{\mathbf y}$, $u=\epsilon_sE_0^2$ at a crest, and $\mathbf P=(E_0^2/\kappa c_{\rm EM})\hat{\mathbf z}=c_{\rm EM}u\,\hat{\mathbf z}$, using $\epsilon_s\kappa c_{\rm EM}^2=1$.

*Two levels.* For the levels $E=0,\Delta$ one has $Z=1+e^{-\beta\Delta}$, $U=\Delta/(e^{\beta\Delta}+1)$, $\mathrm{Var}(E)=\Delta^2e^{\beta\Delta}/(e^{\beta\Delta}+1)^2=-dU/d\beta$. As $\beta\to\infty$, $S\to0$; if the lowest level is double, $S\to\ln2$.

### M.8 Proofs to which the chapters refer

**The brackets of the six generators (II.02.C04).** On $(t,x_1,x_2,x_3)$ let $E_{\mu\nu}$ be the matrix with one entry $1$ at $(\mu,\nu)$, $B_i=E_{0i}/c_*+c_*E_{i0}$ and $J_{ij}=E_{ij}-E_{ji}$. Then $B_iB_j=\delta_{ij}E_{00}+E_{ij}$, so $[B_i,B_j]=E_{ij}-E_{ji}=J_{ij}$. And $J_{ij}B_k=c_*(\delta_{jk}E_{i0}-\delta_{ik}E_{j0})$, $B_kJ_{ij}=(\delta_{ki}E_{0j}-\delta_{kj}E_{0i})/c_*$, so $[J_{ij},B_k]=\delta_{jk}B_i-\delta_{ik}B_j$. *The invariant.* A member along the axis $i$ preserves $\omega^2-c_*^2k_i^2$ and leaves the other $k_j$ unchanged, so it preserves $\omega^2-c_*^2|\mathbf k|^2$, and so does every composite. *Non-commutation.* The entry $(x_1,x_2)$ of $e^{\zeta_1B_1}e^{\zeta_2B_2}$ is $\sinh\zeta_1\sinh\zeta_2$ and that of the product in the other order is zero, so two members along different axes with non-zero parameters do not commute. ∎

**The equations with sources as wave equations, under the condition on the representation stated there (II.06.T05).** Under $\rho_s\partial_t\psi+H\nabla\cdot\mathbf a=0$: the second sourced equation is $\rho_s\partial_t^2\mathbf a+\rho_s\nabla\partial_t\psi+H\nabla(\nabla\cdot\mathbf a)-H\nabla^2\mathbf a=\gamma\mathbf J_{\rm eff}$, and the two middle terms are the gradient of the condition. The first is $-\rho_s\partial_t\nabla\cdot\mathbf a-\rho_s\nabla^2\psi=\gamma\rho$; with $\nabla\cdot\mathbf a=-(\rho_s/H)\partial_t\psi$ it is $(\rho_s^2/H)\partial_t^2\psi-\rho_s\nabla^2\psi=\gamma\rho$. ∎

**The field energy of a Gaussian charge (II.07.X01).** For a static density $\rho$, $\rho_s\nabla^2\psi=-\gamma\rho$ gives $\psi(\mathbf x)=\frac{\gamma}{4\pi\rho_s}\int\frac{\rho(\mathbf y)}{|\mathbf x-\mathbf y|}d\mathbf y$, and the field energy $\frac{\rho_s}2\int|\nabla\psi|^2=\frac\gamma2\int\rho\psi=\frac{\gamma^2}{8\pi\rho_s}\iint\frac{\rho(\mathbf x)\rho(\mathbf y)}{|\mathbf x-\mathbf y|}$. For $\rho=q$ times a Gaussian of standard deviation $w$ in each coordinate, $\mathbf x-\mathbf y$ is Gaussian with standard deviation $\sqrt2\,w$, and the mean of $1/r$ for a Gaussian of standard deviation $\sigma$ in three dimensions is $\sqrt{2/\pi}/\sigma$. Hence the energy is $\frac{\gamma^2q^2}{8\pi\rho_s}\cdot\frac1{\sqrt\pi\,w}=\frac{\gamma^2q^2}{8\pi^{3/2}\rho_sw}$. Alternatively, in terms of the wave numbers, with $\hat\rho(\mathbf k)=q\,e^{-w^2k^2/2}$ the energy is $\frac{\gamma^2q^2}{2\rho_s}(2\pi)^{-3}\int e^{-w^2k^2}k^{-2}\,d^3k=\frac{\gamma^2q^2}{4\pi^2\rho_s}\int_0^\infty e^{-w^2k^2}dk$, with the same value. ∎

**The two-level contact (II.08.C03).** Let $p$ be the weight of the upper level. Then $\dot p=(a_1+a_2)(1-p)-(b_1+b_2)p$, which is stationary at $p_*=(a_1+a_2)/\Sigma$ with $\Sigma=a_1+a_2+b_1+b_2$. The heat from the first reservoir is $\dot Q_1=\Delta\,[a_1(1-p_*)-b_1p_*]=\Delta\,(a_1b_2-b_1a_2)/\Sigma=\Delta\,b_1b_2\,(e^{-\beta_1\Delta}-e^{-\beta_2\Delta})/\Sigma$. At equal temperatures the bracket vanishes, so only its derivative contributes: $\partial_{T_1}e^{-\beta_1\Delta}=\Delta\beta^2e^{-\beta\Delta}$, and $G=\Delta^2b_1b_2\,\beta^2e^{-\beta\Delta}/\Sigma$. ∎

**Diffusion along a chain (II.08.C04).** In the stationary state $n_{j+1}-2n_j+n_{j-1}=0$ for the inner layers, so $n_j$ is of first degree in $j$, fixed by $n_0=n_L$, $n_{N+1}=n_R$; a maximum principle for the differences gives uniqueness without the assumption that the profile is uniform across the layers. The current through a link is $k(n_j-n_{j+1})=k(n_L-n_R)/(N+1)$. For one carrier on a line, $\frac d{dt}\langle x^2\rangle=k\,[(x+s)^2+(x-s)^2-2x^2]$ averaged, which is $2ks^2$; on the simple cubic lattice in three dimensions $6ks^2=6D$. *The derivative under the sum.* Let the carrier start at one site and let $x$ be counted from it. The total rate of its hops is constant, so the number $N$ of hops up to a time $t_1$ has a Poisson distribution, with finite moments. Up to $t_1$ the carrier visits at most $N+1$ sites, all at a distance of at most $sN$, so $\sum_x|x|^2\sup_{t\le t_1}p_x(t)\le s^2\langle(N+1)N^2\rangle$, and with the weight of a neighbouring site in place of $p_x$ the sum is at most $s^2\langle(N+1)^3\rangle$. The rates $\dot p_x$ are finite sums of such weights, so the terms $|x|^2\dot p_x$ are bounded on $[0,t_1]$ by a convergent series that does not depend on the time, and the mean may be differentiated term by term. ∎

**Relaxation along a chain (II.08.C04, statement 1).** Let $\delta_j$ be the deviation from the stationary profile; it vanishes at the two ends, and $\dot\delta_j=k(\delta_{j+1}-2\delta_j+\delta_{j-1})$. Then $\frac{d}{dt}\sum_j\delta_j^2=-2k\sum_j(\delta_{j+1}-\delta_j)^2\le-c\sum_j\delta_j^2$ with a constant $c>0$, because the differences all vanish only for $\delta=0$ and the space of deviations has finite dimension. Hence every initial profile relaxes to the stationary one. ∎

**The mobility (II.08.C05).** The mean place changes at the rate $s(k_r-k_l)=s\,k_l(F)\,(e^{\beta Fs}-1)$, the derivative being taken under the sum over the sites as for II.08.C04. Its derivative at $F=0$ is $s\cdot k\cdot\beta s=\beta ks^2=\beta D$, for every $k_l$ continuous at zero with $k_l(0)=k$. ∎

**Diffusion with reversal (II.08.C07).** The place is a sum of hops of size $s$ at the rate $k$ in the direction $\sigma(t)=\pm1$, and $\sigma$ is reversed at the rate $\nu$. By moments, the derivative being taken under the sum over the sites as for II.08.C04 (reversals do not change the place): $\frac{d}{dt}\langle x^2\rangle=ks^2+2ks\langle x\sigma\rangle$ and $\frac{d}{dt}\langle x\sigma\rangle=ks-2\nu\langle x\sigma\rangle$, so $\langle x\sigma\rangle\to ks/2\nu$ and $\frac{d}{dt}\langle x^2\rangle\to ks^2+k^2s^2/\nu$, half of which is the stated coefficient. In words, half the asymptotic growth rate of the mean square displacement is the sum of two contributions. The hops, as a Poisson process around their mean rate, give $ks^2/2$. The mean rate $ks\,\sigma(t)$ has the correlation $k^2s^2e^{-2\nu|t|}$, whose integral over $t\ge0$ is $k^2s^2/2\nu$. ∎

**The cost of approaching the lowest level (II.10.C09).** Before a step every joint weight is at least $p^S_{\min}\,e^{-\beta E^R_{\max}}/Z_R\ge p^S_{\min}\,e^{-\beta(E^R_{\max}-E^R_{\min})}/d_R$, since $Z_R\le d_Re^{-\beta E^R_{\min}}$, with $d_R$ the number of levels of the reservoir. By II.10.C08 every joint weight is at least this after the step, so each level of the system has weight at least $p^S_{\min}e^{-\beta(E^R_{\max}-E^R_{\min})}$, and the $n_{\rm up}$ upper levels together at least $n_{\rm up}$ times that. For this to be below $\epsilon$: $E^R_{\max}-E^R_{\min}\ge T\ln(n_{\rm up}p^S_{\min}/\epsilon)$. ∎

**Unattainability and the limiting entropy (II.10.C10).** For $n$ levels not all equal the entropy of the Gibbs state is continuous and strictly increasing in $T$ (II.09.T03), with limits $\ln g$ as $T$ tends to zero and $\ln n$ as $T$ grows without bound. A change at constant entropy from a member with multiplicity $g$ at $T>0$ has entropy $S_0>\ln g$. If the end member has the same $g$, its temperature at the entropy $S_0$ is positive. If it has $g'>g$ (and $g'<n$), the starting temperature at which $S_0=\ln g'$ exists and is positive, and from it the end state is the limit in which the temperature tends to zero. Hence, when changes in either direction are admitted, the limit is reached by no such change exactly when $g$ is the same along the family. ∎

**The reciprocal block as a hyperbolic member, and the principal part (II.02.C05).** Put $u=T+x$, $v=T-x$, and let the block act by $u\mapsto e^\sigma u$, $v\mapsto e^{-\sigma}v$. Then $T'=\tfrac12(u'+v')=T\cosh\sigma+x\sinh\sigma$ and $x'=\tfrac12(u'-v')=T\sinh\sigma+x\cosh\sigma$: the hyperbolic member with parameter $\sigma$. Under the block $\partial_u\mapsto e^{-\sigma}\partial_u$ and $\partial_v\mapsto e^{\sigma}\partial_v$, so the second-order part $\alpha\,\partial_u^2+\beta\,\partial_u\partial_v+\gamma\,\partial_v^2$ with constant $\alpha$, $\beta$, $\gamma$ becomes $\alpha e^{-2\sigma}\partial_u^2+\beta\,\partial_u\partial_v+\gamma e^{2\sigma}\partial_v^2$. It is preserved for one $\sigma\ne0$ exactly when $\alpha=\gamma=0$. The block keeps the order of each term, and terms $b_1\partial_u+b_2\partial_v+b_0$ of lower order become $b_1e^{-\sigma}\partial_u+b_2e^{\sigma}\partial_v+b_0$; so an operator that contains them is preserved exactly when in addition $b_1=b_2=0$, and its second-order part is then preserved by itself. With $\partial_u=\tfrac12(\partial_T+\partial_x)$ and $\partial_v=\tfrac12(\partial_T-\partial_x)$ the remaining term is $\tfrac\beta4(\partial_T^2-\partial_x^2)$. ∎

**The curvature of the static family (II.03.C04).** For $ds^2=A\,dT^2-A^{-1}dr^2-r^2(d\vartheta^2+\sin^2\vartheta\,d\varphi^2)$ the non-zero coefficients of the connection are, with a prime for $d/dr$,

$$\begin{aligned}&\Gamma^T_{Tr}=\frac{A'}{2A},\quad\Gamma^r_{TT}=\frac{AA'}2,\quad\Gamma^r_{rr}=-\frac{A'}{2A},\quad\Gamma^r_{\vartheta\vartheta}=-rA,\quad\Gamma^r_{\varphi\varphi}=-rA\sin^2\vartheta,\\&\Gamma^\vartheta_{r\vartheta}=\Gamma^\varphi_{r\varphi}=\frac1r,\quad\Gamma^\vartheta_{\varphi\varphi}=-\sin\vartheta\cos\vartheta,\quad\Gamma^\varphi_{\vartheta\varphi}=\cot\vartheta\end{aligned}$$

(they do not change when the metric is multiplied by $-1$). Hence $\Gamma^\lambda_{\lambda r}=2/r$ and $\Gamma^\lambda_{\lambda\vartheta}=\cot\vartheta$. With $R_{\mu\nu}=\partial_\lambda\Gamma^\lambda_{\mu\nu}-\partial_\nu\Gamma^\lambda_{\mu\lambda}+\Gamma^\lambda_{\lambda\sigma}\Gamma^\sigma_{\mu\nu}-\Gamma^\lambda_{\nu\sigma}\Gamma^\sigma_{\mu\lambda}$:

$$R_{TT}=\tfrac12(AA')'+\tfrac2r\cdot\tfrac{AA'}2-2\cdot\tfrac{A'}{2A}\cdot\tfrac{AA'}2=A\Big(\frac{A''}2+\frac{A'}r\Big),$$

$$R_{rr}=-\Big(\frac{A'}{2A}\Big)'+\frac2{r^2}-\frac{A'}{rA}-2\Big(\frac{A'}{2A}\Big)^2-\frac2{r^2}=-\frac1A\Big(\frac{A''}2+\frac{A'}r\Big),$$

$$R_{\vartheta\vartheta}=-(rA)'+\frac1{\sin^2\vartheta}-2A+2A-\cot^2\vartheta=1-(rA)' .$$

(2) $(r^2A')'=2r^2\,(A''/2+A'/r)$, so $r^2A'$ is constant exactly when $A''/2+A'/r=0$, that is $A=C_0+C_1/r$, and then $(rA)'=C_0$. (3) With $C_0=1$, $C_1=-2m$ the three components vanish. Also $R_{\varphi\varphi}=\sin^2\vartheta\,R_{\vartheta\vartheta}$ and the components off the diagonal vanish. For this family the squares of the independent components of the curvature in an orthonormal frame are $A''^2/4$ (once), $A'^2/(4r^2)$ (four times) and $(1-A)^2/r^4$ (once), and the quadratic invariant, four times their sum, is $A''^2+4A'^2/r^2+4(1-A)^2/r^4$, which for $A=1-2m/r$ is $(4m/r^3)^2+4(2m/r^3)^2+4(2m/r^3)^2=48m^2/r^6$. (4) For $A=e^{-2m/r}$: $A'=2mA/r^2$ and $A''=(4m^2/r^4-4m/r^3)A$, so $A''/2+A'/r=2m^2A/r^4$. ∎

**The balances of a charged wave (II.07.C01).** With $\mathbf E=-(\partial_t\mathbf A_s+\nabla\Phi)$ and $\mathbf B=\nabla\times\mathbf A_s$, the covariant derivatives satisfy $[\mathcal D_t,\mathcal D_i]=\tfrac{iq}aE_i$ and $[\mathcal D_i,\mathcal D_j]=-\tfrac{iq}a\epsilon_{ijk}B_k$, and for products of the form $\phi^*\chi$ the ordinary derivative obeys the Leibniz rule with the covariant derivatives. Write $\psi$ for $\psi_m$.

*Energy.* $\partial_t\big(b\,(\mathcal D_i\psi)^*\mathcal D_i\psi\big)=2b\,\mathrm{Re}\big((\mathcal D_t\mathcal D_i\psi)^*\mathcal D_i\psi\big)$, and $\mathcal D_t\mathcal D_i\psi=\mathcal D_i\mathcal D_t\psi+\tfrac{iq}aE_i\psi$. The second term gives $\tfrac{2bq}aE_i\,\mathrm{Im}(\psi^*\mathcal D_i\psi)=\mathbf C\cdot\mathbf E$. The first is $\partial_i\big[2b\,\mathrm{Re}((\mathcal D_t\psi)^*\mathcal D_i\psi)\big]-2b\,\mathrm{Re}\big((\mathcal D_t\psi)^*\boldsymbol{\mathcal D}^2\psi\big)$, and by the equation $b\,\boldsymbol{\mathcal D}^2\psi=V_0\psi-ia\,\mathcal D_t\psi$, so $-2\,\mathrm{Re}\big((\mathcal D_t\psi)^*(V_0\psi-ia\mathcal D_t\psi)\big)=-V_0\,\partial_tn$. Hence $\partial_t(b|\boldsymbol{\mathcal D}\psi|^2)+\nabla\cdot\mathbf S_m=\mathbf C\cdot\mathbf E-V_0\partial_tn$; adding $\partial_t(V_0n)$ gives the first balance.

*Momentum.* $\partial_tg_{m,i}=a\,\mathrm{Im}\big((\mathcal D_t\psi)^*\mathcal D_i\psi+\psi^*\mathcal D_i\mathcal D_t\psi\big)+qnE_i$. Insert $\mathcal D_t\psi=\tfrac ia(b\boldsymbol{\mathcal D}^2\psi-V_0\psi)$: the terms with $V_0$ leave $-n\,\partial_iV_0$, and the others are $b\,\mathrm{Re}\big(\psi^*\mathcal D_i\mathcal D_j\mathcal D_j\psi-(\mathcal D_j\mathcal D_j\psi)^*\mathcal D_i\psi\big)$. Now $\mathcal D_i\mathcal D_j\mathcal D_j\psi=\mathcal D_j\mathcal D_j\mathcal D_i\psi+\mathcal D_j([\mathcal D_i,\mathcal D_j]\psi)+[\mathcal D_i,\mathcal D_j]\mathcal D_j\psi$. The first part gives $\partial_j\mathrm{Re}\big(\psi^*\mathcal D_j\mathcal D_i\psi-(\mathcal D_j\psi)^*\mathcal D_i\psi\big)=\partial_j\big[\tfrac12\partial_i\partial_jn-2\,\mathrm{Re}((\mathcal D_i\psi)^*\mathcal D_j\psi)\big]$, since $\partial_i\partial_jn=2\,\mathrm{Re}\big((\mathcal D_j\psi)^*\mathcal D_i\psi+\psi^*\mathcal D_j\mathcal D_i\psi\big)$; multiplied by $b$ this is $-\partial_jT^m_{ij}$, since $\partial_j(\delta_{ij}\nabla^2n)=\partial_j(\partial_i\partial_jn)$: the stress of the statement and this one have the same divergence. The commutators give $b\,\mathrm{Re}\big(-\tfrac{iq}a(\partial_j\epsilon_{ijk}B_k)\,n-\tfrac{2iq}a\epsilon_{ijk}B_k\,\psi^*\mathcal D_j\psi\big)=\tfrac{2bq}a\epsilon_{ijk}\,\mathrm{Im}(\psi^*\mathcal D_j\psi)\,B_k=(\mathbf C\times\mathbf B)_i$. Together these terms give the second balance. ∎

**The balances with coefficients that depend on states (II.07.C02).** Put $\mathbf D=\rho_s\mathbf X$ and $\mathbf K=H\mathbf Y$. With coefficients that vary, stationarity of the functional gives $\nabla\cdot\mathbf D=-\gamma\rho$ and $\partial_t\mathbf D+\nabla\times\mathbf K=\gamma\mathbf J_{\rm eff}$, and the identities are $\nabla\cdot\mathbf Y=0$, $\partial_t\mathbf Y=\nabla\times\mathbf X$.

*Energy.* With $u=\tfrac12\rho_s|\mathbf X|^2+\tfrac12H|\mathbf Y|^2$: $\partial_tu=-\tfrac12(\partial_t\rho_s)|\mathbf X|^2+\tfrac12(\partial_tH)|\mathbf Y|^2+\mathbf X\cdot\partial_t\mathbf D+\mathbf K\cdot\nabla\times\mathbf X$. Insert the second equation and use $\mathbf K\cdot\nabla\times\mathbf X-\mathbf X\cdot\nabla\times\mathbf K=\nabla\cdot(\mathbf X\times\mathbf K)$: $\partial_tu+\nabla\cdot(\mathbf K\times\mathbf X)=-\sum_\xi R_\xi\partial_t\xi+\gamma\,\mathbf J_{\rm eff}\cdot\mathbf X$. Here $\mathbf K\times\mathbf X=\mathbf E\times\mathbf B/\kappa=\mathbf P$ and $\gamma\mathbf J_{\rm eff}\cdot\mathbf X=-\mathbf C\cdot\mathbf E$ for $\mathbf M=0$.

*Momentum.* $\partial_t(\mathbf D\times\mathbf Y)=(\gamma\mathbf J_{\rm eff}-\nabla\times\mathbf K)\times\mathbf Y+\mathbf D\times(\nabla\times\mathbf X)$. By components, $(\mathbf D\times(\nabla\times\mathbf X))_i=\partial_i(\tfrac12\rho_s|\mathbf X|^2)-\tfrac12(\partial_i\rho_s)|\mathbf X|^2-\partial_j(D_jX_i)+X_i\nabla\cdot\mathbf D$ and $(\mathbf Y\times(\nabla\times\mathbf K))_i=\partial_i(\tfrac12H|\mathbf Y|^2)+\tfrac12(\partial_iH)|\mathbf Y|^2-\partial_j(Y_jK_i)$. So

$$\partial_t(\mathbf D\times\mathbf Y)_i+\partial_j\big[\rho_sX_iX_j+HY_iY_j-\delta_{ij}u\big]=\gamma(\mathbf J_{\rm eff}\times\mathbf Y-\rho\mathbf X)_i-\sum_\xi R_\xi\,\partial_i\xi .$$

With $\mathbf g=-\mathbf D\times\mathbf Y=\epsilon_s\mathbf E\times\mathbf B$, $T_{ij}=\epsilon_sE_iE_j+B_iB_j/\kappa-\delta_{ij}u$ and $\gamma(\mathbf J_{\rm eff}\times\mathbf Y-\rho\mathbf X)=\mathbf C\times\mathbf B+\rho\mathbf E$ for $\mathbf M=0$, this is the second balance of the statement.

*The scalar.* From $-K_s\nabla^2\sigma=g_m\rho_m+R_\sigma$: $\partial_tu_\sigma=\nabla\cdot(K_s\partial_t\sigma\nabla\sigma)-K_s\partial_t\sigma\nabla^2\sigma$, so $\partial_tu_\sigma+\nabla\cdot\mathbf P_\sigma=(g_m\rho_m+R_\sigma)\partial_t\sigma$; and $\partial_jS_{ij}=K_s\,\partial_i\sigma\,\nabla^2\sigma=-(g_m\rho_m+R_\sigma)\partial_i\sigma$. When these are added to the two balances of the field, the terms with $R_\sigma$ cancel. ∎

**Contact of two finite systems (II.10.C02, statement 2).** Let $w(j,r)=e^{-\beta_AE_j-\beta_B\varepsilon_r}/Z_AZ_B$ and let the step $T$ be symmetric, with row sums one, and zero unless $E_i+\varepsilon_s=E_j+\varepsilon_r$. If $\beta_A=\beta_B$, $w$ is a function of the total energy and is constant on the support of each row, so $\sum_{(j,r)}T_{(i,s),(j,r)}w(j,r)=w(i,s)$: the product is unchanged. In general the change of the mean energy of $A$ is $\sum T_{(i,s),(j,r)}w(j,r)(E_i-E_j)$, and by the symmetry of $T$ it equals $\tfrac12\sum T_{(i,s),(j,r)}\big(w(j,r)-w(i,s)\big)(E_i-E_j)$. On the support $\varepsilon_r-\varepsilon_s=E_i-E_j$, so $w(j,r)/w(i,s)=e^{(\beta_A-\beta_B)(E_i-E_j)}$. For $\beta_A>\beta_B$ every term is therefore non-negative, and positive wherever $T>0$ and $E_i\ne E_j$: if the step moves energy at all, the energy of $A$, the colder system, increases and the product is changed. ∎

**The advance of an orbit to first order (II.05.C01).** With $y=1/r$ the orbit equation of the statement is $y''+y=1/p+3my^2$ (a prime for $d/d\varphi$). Put $y=(1+e\cos((1-\delta)\varphi))/p$ and keep the first order in $m/p$: the terms in $\cos$ give $1-(1-\delta)^2=6m/p$, so $\delta=3m/p$, and the angle between two successive nearest points exceeds $2\pi$ by $2\pi\delta=6\pi m/p$. ∎

**The orbit to first order, the remaining terms (II.05.C01).** The value holds for the solution itself. Put $z=py$ and $x=m/p$; then $z''+z=1+3xz^2$. Count $\varphi$ from a nearest point, so that $z'(0)=0$, and let $z(0)=1+e$ with fixed $0<e<1$ (a change of $z(0)$ of order $x$ adds to the first correction below only a multiple of $\cos\varphi$). The solution depends smoothly on $x$ and $\varphi$, and on a bounded interval of angles $z=1+e\cos\varphi+xw+O(x^2)$, with the same order for the derivatives in $\varphi$, where $w''+w=3(1+e\cos\varphi)^2$ and $w(0)=w'(0)=0$. The part $6e\cos\varphi$ of the right side gives $3e\varphi\sin\varphi$, and the rest of $w$ consists of a constant and of multiples of $\cos\varphi$ and $\cos2\varphi$, whose derivatives vanish at $2\pi$; so $w'(2\pi)=6\pi e$. Since $z''(2\pi)=-e\ne0$ at $x=0$, the implicit function theorem gives one zero of $z'$ near $2\pi$, the next nearest point, at $\varphi=2\pi+6\pi x+O(x^2)$. ∎

**The two laws of free motion (II.03.T02, II.05.C01).** Let $N$ be independent of time. The geodesics of the metric $-N^2dt^2+|d\mathbf x|^2/c_*^2$ are the solutions of the canonical equations of $K=\tfrac12\big(c_*^2|\mathbf p|^2-p_t^2/N^2\big)$ in an affine parameter $\lambda$; $K$ and $p_t=-E$ are constant along them, and

$$\frac{d\mathbf x}{d\lambda}=c_*^2\,\mathbf p,\qquad\frac{dt}{d\lambda}=\frac E{N^2},\qquad\frac{d\mathbf p}{d\lambda}=-\frac{E^2}{N^3}\,\nabla N .$$

For $K=-\varepsilon_0^2/2$ one has $E^2=N^2\varepsilon^2$; with $E=N\varepsilon$, division by $dt/d\lambda$ gives $\dot{\mathbf x}=Nc_*^2\,\mathbf p/\varepsilon$ and $\dot{\mathbf p}=-\varepsilon\,\nabla N$, the canonical equations of $H=N\varepsilon$. In the static family a body on a geodesic, at rest at one time, has there $\ddot r=-\tfrac12c_*^2AA'=-c_*^2A\,m/r^2$, the dots being derivatives in $t$; II.03.T02 with $N^2=A$ gives $-c_*^2NN'=-\tfrac12c_*^2A'=-c_*^2m/r^2$. The two values differ by the factor $A=1-2m/r$ and agree to first order in $m/r$. ∎

**The limiting entropy (II.10.T03).** As $\beta\to\infty$ the Gibbs weights tend to $1/g_0$ on the $g_0$ lowest levels and to zero on the others, and $-x\ln x$ is continuous on $[0,1]$ with the value zero at zero; so $S\to g_0\cdot\tfrac1{g_0}\ln g_0=\ln g_0$. ∎

**The waves of the source-free branch (II.06.C02), the converse.** For $\omega^2=c_{\rm EM}^2|\mathbf k|^2$ with $\mathbf k\ne0$, take $\mathbf E_0\perp\mathbf k$ and $\mathbf B_0=\mathbf k\times\mathbf E_0/\omega$: the two divergences vanish, $\mathbf k\times\mathbf E_0=\omega\mathbf B_0$, and $\mathbf k\times\mathbf B_0=-|\mathbf k|^2\mathbf E_0/\omega=-\epsilon_s\kappa\,\omega\,\mathbf E_0$, and these are the four equations for the plane wave. If $\mathbf E_0=0$ and $\mathbf B_0\ne0$ the equations force $\omega=0$ and $\mathbf k=0$, which satisfies the relation. ∎


## Appendix O: comparison with observations

This appendix compares equations of the paper with classical measurements of relative motion, free fall, clock rates, orbits, light near the Sun and heat. The comparisons are secondary to the theory: no statement of the chapters rests on them, and no equation was changed to fit a value. The computed value follows from the statement named and from constants that are measured; which constants are calibrated is said in section O.1. The error is one standard error as the source gives it. Where the equation used has the form of one of established physics, that theory gives the same number, and the agreement does not decide between the two.

### O.1 Constants that are calibrated

The constant $c_*$ of the kinematic family is given the value $299\,792\,458$ m/s, the measured rate of light. This is an identification of two constants, the matching condition named in II.11.P01 for the rate of the waves of II.06.C02; it is used here as a calibration and is not a result. The length $m$ of the static family is $GM/c_*^2$ with $GM$ taken from the periods of the planets; it is $1.476625$ km for the Sun. No other constant is adjusted.

### O.2 The comparisons

<!-- caption: Equations of the paper and classical observations -->
| Observation | Statement | Computed | Measured | Result |
|---|---|---|---|---|
| mean life of muons in a storage ring, frequency ratio $29.33$; life at rest $2.19698\,\mu$s (Tishchenko et al. (2013)) | II.02.T05 (1) | $64.437\,\mu$s | $64.419\pm0.058$ (positive), $64.368\pm0.029$ (negative) $\mu$s (Bailey et al. (1977)) | agrees; negative muon lower by $0.11\,\%$ |
| two light frequencies in resonance with fast lithium ions, one from behind and one from ahead | II.02.T06 with the phase of II.02.T05: factors $e^{\sigma}$ and $e^{-\sigma}$, with the product one | product less one: $0$; $c_*\tanh\sigma=0.3383\,c_*$ | $(2.9\pm4.6)\cdot10^{-9}$, from the frequencies of Botermann et al. (2014) | agrees |
| free fall of titanium and platinum | II.03.T02 (4) | relative difference $0$ | $(-1.5\pm2.3\pm1.5)\cdot10^{-15}$ (Touboul et al. (2022)) | agrees |
| clocks on two satellites on eccentric orbits | II.03.T03, II.03.T04 | relative deviation $0$ | $(0.19\pm2.48)\cdot10^{-5}$ (Delva et al. (2018)) | agrees |
| advance of the perihelion of Mercury | II.05.C01: $6\pi m/p$ in a revolution | $42.981''$ in a century | $42.980''\pm0.002''$, the total less the other known causes (Park et al. (2017)) | agrees |
| deflection of radio waves by the Sun | static family of II.03.C04: $4m/b$, which is $1.751''$ at the limb | coefficient of the lengths $1$ | $0.99984\pm0.00015$ (Lambert and Le Poncin-Lafitte (2009)) | agrees |
| least work to erase one binary record in slow cycles | II.10.C05 | lower bound in the limit of a complete erasure, $\ln2=0.693$ in units of $T$ | $0.71\pm0.03$ (Jun et al. (2014)) | agrees |

*The muons.* The frequency ratio is taken to the four digits of the abstract of the source; a change of its last digit by one half changes the computed life by $0.011\,\mu$s. The positive muon agrees within one standard error, and for it the source states agreement within $0.2\,\%$ at a confidence of $95\,\%$. The life of the negative muon is lower than the computed one by $0.11\,\%$, or $2.4$ standard errors of the measurement alone; the source does not test it separately but derives from it, with the time factor assumed, a life at rest of $2.1948\pm0.0010\,\mu$s. The muons move on a circle: II.02.T05 (1) is a statement for one map between two descriptions, and that the factor along such a path is that of the momentary rate is a further premise of the comparison.

*The lithium ions.* The four frequencies of the source are, in MHz, $\nu_1=546\,455\,143.0$ and $\nu_2=546\,474\,960.7$ for the ion at rest, and $\nu_a=384\,225\,534.98$ and $\nu_p=777\,210\,326.98$ for the light from ahead and from behind. The scale parameter follows from each of the two pairs alone: $\ln(\nu_1/\nu_a)=0.352222513$ and $\ln(\nu_p/\nu_2)=0.352222516$. The two readings are thus multiplied by reciprocal factors, which follows from II.02.T06 and the phase of II.02.T05; no rate of place enters, and the rate of the ions is computed from the parameter afterwards, $0.3383\,c_*$, in agreement with the $0.338\,c_*$ that the source names; this is not a second independent comparison.

*The clocks.* With the clock rate $N=1+\Phi/c_*^2$ of premise G1 and the $\Phi$ of free fall (II.03.T03), the rates of two identical clocks at rest at two places differ, to first order, by the fraction $(\Phi_2-\Phi_1)/c_*^2$, and the local readings of one conserved energy are in the inverse ratio of the clock rates (II.03.T04). The value compared is the coefficient of this difference, and its computed deviation from one is zero. That the contributions of the motion of the satellites and of the transfer of the signals are accounted for separately is a premise of the comparison.

*The erasure.* For a record with two states of equal energy and equal weights, brought with the same levels to the weights $1-\delta$ and $\delta$ in contact with a reservoir, II.10.C05 gives $W\ge\Delta(U_S-TS_S)=T\,(\ln2-h(\delta))$ with $h(\delta)=-\delta\ln\delta-(1-\delta)\ln(1-\delta)$. The bound tends to $T\ln2$ as $\delta\to0$, and this limit is the value compared; $\delta=0$ itself is not reached by finitely many steps with finite reservoirs (II.10.C08). The statement is the lower bound; that slow cycles approach it is what the measurement shows and is not proved in the paper. II.10.T02 and II.10.C04 alone, without a reservoir, do not admit such a step.

*Light near the Sun.* A ray in the static family has, to first order and in the isotropic radius $R$ with $r=R\,(1+m/2R)^2$, the index $1+(1+g)\,m/R$ with $g=1$ the coefficient of the factor of lengths, and the deflection $2(1+g)\,m/b$ at the distance $b$. The coefficient $g$ is what the source reports. That a ray is a null geodesic of the family, which in a static metric is a path of stationary time of travel, is a premise here, as free motion along the geodesics of the family is for II.05.C01; the first-order value $4m/b$ is computed in program O01 and is not a numbered statement of the paper. The index and the deflection $2(1+g)\,m/b$ are by hand. *(Formal, in part: `bending_rate`, that the bending is governed by the gradient of the logarithm of the ratio of the two factors; `bending_with_spatial_scale`, that two reciprocal factors contribute twice as much as the clock rate alone to first order; `light_first_correction`, the algebraic equation of the first correction of a ray.)*

*Mercury.* The advance is computed from $a=0.38709927$ astronomical units, the eccentricity $0.20563593$ and the period $87.9691$ days, with $149\,597\,870.7$ km for the astronomical unit and $36\,525$ days for a century; the exact orbit of the family gives the same value to the digits shown. The measured total is $575.3100''\pm0.0015''$; the other causes, $532.3035''$ from the planets, $0.0286''$ from the form of the Sun and $-0.0020''$ from its rotation, are computed values (Park et al. (2017), as tabulated by Yahalom (2022)). A fit of the same kind of data gives for the coefficient $\beta_2$ in the square of the clock rate, $1-2m/R+2\beta_2(m/R)^2+\dots$ in the isotropic radius $R$, which is one in the static family, the value $1+(-1.6\pm1.8)\cdot10^{-5}$ (Genova et al. (2018)).

### O.3 A difference, and its reason

The law of free motion of II.03.T02 contains the clock rate and leaves the lengths unchanged (premise G1: the momentum is one in flat space). For slow bodies this is sufficient at leading order. Applied to light it gives (by hand, as in section O.2) the deflection $2m/b$, half of the measured one. The law under premise G1, applied to light, differs from the measurement; the static family does not. The reason is a difference of two readings: this law contains the reading of time alone, and the static family contains the readings of time and of length, which are reciprocal (II.03.T06). For light the two contribute equally. The measurement is in agreement with the static family and not with the law that contains the clock rate alone. For the advance of an orbit premise G1 alone fixes no value, since the advance depends on the second order of the clock rate: for $N=1-m/r+\alpha\,(m/r)^2+\dots$ in the flat radius $r$ it is $\pi(3-2\alpha)\,m/p$ to first order (by hand), which equals the value $6\pi m/p$ of the static family only for $\alpha=-\tfrac32$. With the clock rate of the static family, $N=\sqrt{1-2m/r}$, one has $\alpha=-\tfrac12$ and the advance $4\pi m/p$, two thirds of that value. For orbits the paper uses the static family (II.05.C01).

### O.4 What is not compared

The following well-known observations need results that the paper does not derive: the loss of energy of a close pair of stars and waves of gravitation (a static family is treated, and no radiation of the geometry); the turning of a gyroscope near a rotating body; the expansion of the universe. The program is O01 (Appendix R).


## Appendix R: computations

The computations of this paper are, apart from the comparison with observations (O01, Appendix O), checks of mathematical statements, performed exactly where the statement is exact and in floating point with a stated tolerance otherwise, and one numerical result (II.08.N01). The programs use the Python standard library only. The programs of the electromagnetic, quantum-mechanical and spectral branches are the files `em…`, `qm…` and `wp21…` of the folder `computations/`. The program with a given code is the file of that folder whose name begins with that code in lower-case letters (P08: `p08_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

### R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| S11 (the collinear family) | 2 | reciprocity, closure and composition on rational members, for both signs of the constant; the fixed rates; the matching condition |
| `wp21_spectral_entries_checks.py` (the map in spectral entries) | 2 | the entries from $(\omega_0;\omega,k)$; composition; two directions, 300 random cases; the control with two constants |
| U35 (the reciprocal block) | 2 | the block in the basis of sum and difference; the brackets of the six generators |
| P08 (the contracted identity) | 3 | the differential identity and the contracted identity, computed directly from the definitions, in four dimensions; the product rule for a pressureless source |
| U36 (the static exterior family) | 3, 5 | the curvature of the family from the metric at three radii; the two profiles; the first-order advance of II.05.C01 by integration of the orbit equation (the program also checks a light ray; in this paper light is treated only in the comparison of Appendix O.2) |
| U17 (turning) | 5 | the generator of a turning, its square and bracket, over the rationals |
| the programs of the electromagnetic branch (`em0…` to `em10…`) | 6 | checks of the modes and of the solutions with sources |
| the charged wave (in the files `em7…`, `qm1…`, `qm2…`) | 7 | the three balances at a point for a wave, potentials and potential without symmetry; controls with a sign reversed |
| P07 (the joint balance) | 7 | the balances in a background; the energy of a Gaussian charge; the closed solution with a background that responds |
| P04 (processes from exchange rules) | 8, 10 | relaxation; entropy production; the contact; the joint step, in exact arithmetic |
| P16 (transport along a chain) | 8 | the stationary profile; the current; spreading; the mobility; the chain of two-level sites for $N=2,3$ exactly |
| P18 (an equation with collisions) | 8 | the conserved totals; the functional; the equilibrium in a model of nine momenta; the coefficient of II.08.N01 |
| P17 (work and low temperature) | 10 | the least work; the bounds on the weight above the lowest level; changes at constant entropy |
| R01 (one geometry on time, space and scale) | 2, 3 | two prescribed geometries on two slices of one geometry (300 pairs); the reciprocal action of scale as the hyperbolic member, its invariant, composition, generator and derived rate; the static family as a configuration of scale with its clock (120 points); the product of the reciprocal readings; the first check concerns I.11.T04 of Paper I; further checks of the same program belong to Paper III |
| O01 (observations) | App. O | muons, lithium ions, free fall, clock rates, the advance of Mercury to first order and by the exact orbit, light near the Sun in two laws, the work of an erasure |

### R.2 The numerical result II.08.N01

The model has nine momenta in the plane, the collision rates of II.08.C06, hops along one axis, and a row of sites between two reservoirs whose occupations have opposite mean momentum along the layers. The mean equations are integrated to the stationary state. The quantity reported is the ratio of the flow of momentum to the difference of mean momentum between neighbouring inner sites, for two lengths and for collision rates over a factor of sixteen. The result is a constant part plus a part inversely proportional to the collision rate: with the hopping rate one and the collision rates multiplied by $\lambda=0.5$, $1$, $2$, $8$, the coefficient on four inner sites is $2.0478$, $1.7027$, $1.5300$, $1.4003$ (on eight sites at $\lambda=2$: $1.5300$); the two parts fixed at the two extreme rates are $1.3571+0.3453/\lambda$, and they reproduce the two intermediate values within $0.02\,\%$. No error analysis beyond the comparison of the two lengths was made; the result is stated as numerical and no formula is claimed.

### R.3 Parameters, units and errors

No physical unit and no measured value is used, except in O01, where the constants and the measured values are data with their sources. Random cases come from a seeded generator. Tolerances are stated in each check.

### R.4 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.


## Table of statements

This table lists every numbered statement of the paper, with its class, its evidence and its state of formal verification: L3, the whole claim is formal; L2, a part is formal, and the rest is named in the row; L0, not formalized; NA, outside formal proof (an original form, a definition, an input, a cited result, an open question).

Formal state of the 105 statements: L0: 2, L2: 19, L3: 72, NA: 12.
An entry is marked L3 only when the declarations cited state the claim with its hypotheses (Appendix L of the paper, section L.1).

| Identifier | Class | Claim | Evidence | Formal state | Chapter |
|---|---|---|---|---|---|
| II.01.D01 | Definition | classical description: degrees of freedom, motion, states, sources, observables, constraints | in the text | NA | [The classical description and its constitutive choices](#1-the-classical-description-and-its-constitutive-choices) |
| II.01.D02 | Definition | background | in the text | NA | [The classical description and its constitutive choices](#1-the-classical-description-and-its-constitutive-choices) |
| II.01.H01 | Choice | the constitutive choices of the paper, in one list | the premises at the head of each section of Appendix A | NA | [The classical description and its constitutive choices](#1-the-classical-description-and-its-constitutive-choices) |
| II.02.T01 | Theorem | the generator of a group inverted by the reflection has zero diagonal; its square is $pq\,I$ | `generator_form`, `generator_square`, `group_law_generator_odd`, `reflection_inverse_is_opposite_member`, `one_parameter_group_generator_form` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.T02 | Theorem | three branches by the sign of $pq$; the circular branch reverses the order of time | `time_direction_kept`, `sign_of_K`, `time_factor_branches`, `exp_generator_hyperbolic`, `exp_generator_shear_lower`, `exp_generator_shear_upper`, `exp_generator_circular`, `exp_generator_hyperbolic_neg`, `exp_generator_circular_neg`, `event_interval_invariant`, `shear_members_invariants`, `circular_member_invariant`, `hyp_member_coefficients`, `hyperbolic_coefficients_tend_to_shear`, `circular_coefficients_tend_to_shear`, `one_parameter_group_is_exponential`, `reflection_group_is_exponential`, `circular_member_coefficients`, `members_tend_to_shear` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.C01 | Conditional theorem | the hyperbolic members, their composition and inverse; the constant $c_*$ | `characteristic_constant`, `hyp_add`, `hyp_inverse`, `hyp_reflection`, `hyp_deriv`, `hyp_zero`, `generated_group_unique`, `exp_generator_hyperbolic`, `group_law_gives_linear_equation`, `one_parameter_group_is_exponential`, `reflection_group_is_exponential` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.C02 | Conditional theorem | reciprocity and closure give the collinear family | `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `closure_gives_K`, `collinear_group`; for the remark on $a>0$, `circular_member_reaches_nonpositive`; `member_normal_form_relation`, `additive_set_with_interval_is_line`, `normal_form_member_is_hyperbolic`, `closed_family_with_interval_is_hyperbolic_family`, `collinear_member_form` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.T03 | Theorem | the labels are bounded by the constant; the composition of rates; the fixed rates | `speed_bound`, `velocity_composition`, `collinear_group`, `cosh_from_velocity`, `factor_from_velocity`, `fixed_rates_of_member`, `hyp_add` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.T04 | Theorem | the invariants of increments and of frequency and wave number; the phase | `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `quadratic_form_kept`, `hyperbolic_phase_kept` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.T05 | Theorem | the map in spectral entries; time, length, and the constant from closure | `entry_d`, `phase_all_increments`, `contraction`, `composite_diag`, `common_ratio`, `every_species`, `closure_gives_K`, `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `common_ratio_two_rest_frequencies` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.C03 | Conditional theorem | the matching condition | `conservation_iff_matching`, `temporal_law_matched_modes`, `branch_packet_rate`, `time_frequency_difference`, `conservation_under_matching`, `matching_condition_cross_multiplied`, `matching_condition_ratio_form`; for every direction of comparison `matching_from_map_iff`, `matching_ratios_from_map_iff` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.C04 | Conditional theorem | the brackets of the six generators; the relation preserved by transformations along two directions | `bracket_boost_boost`, `bracket_turn_boost`, `bracket_turn_turn`, `boosts_do_not_commute`, `relation_kept`, `composite_two_directions_keeps_relation`, `exp_boost_first_axis`, `exp_boost_second_axis`, `members_two_axes_do_not_commute`, `generated_members_do_not_commute`, `boost_brackets_general_constant`, `exp_boost_generator`, `members_distinct_directions_do_not_commute`, `generated_members_distinct_directions_do_not_commute`, `member_along_keeps_relation`, `composite_members_keep_relation` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.X01 | Counterexample | two constants: along one direction and on two perpendicular directions | by computation; `two_constants_one_direction`, `two_constants_two_directions`, `relation_kept`, `two_constants_maps_and_composites` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.C05 | Conditional theorem | the reciprocal block of scale as a hyperbolic member; the principal part | `reciprocal_block_in_sum_difference`, `principal_part_from_invariance`, `principal_part_reciprocal`, `operator_under_reciprocal_block`, `operator_preserved_iff_no_squared_term`, `mixed_term_is_wave_operator`, `fullSecondOrderOperator`, `full_operator_under_reciprocal_block`, `full_operator_preserved_iff`, `principal_part_of_preserved_operator` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.02.T06 | Theorem | the reciprocal action of a change of scale on the sum and the difference of two increments is the hyperbolic member; the preserved form, composition, generator, constants of the branch, and the rate of place as a derived ratio | `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`, `hyperbolic_compose`, `hyperbolic_inverse`, `hyperbolic_generator`, `branch_constants`, `derived_rate` | L3 | [Reciprocal scale transformations](#2-reciprocal-scale-transformations) |
| II.03.T01 | Theorem | the null-cone lemma | `null_cone`; for the corollary on the null source law `null_source_law_iff`, `null_source_law_iff_field`, `null_source_law_iff_trace_free`, `null_source_law_iff_congruent` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.X01 | Counterexample | a form without null directions | the text (elementary); `euclidean_null_is_zero`, `euclidean_form_conclusion_fails` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T02 | Theorem | free fall from the energy reading with a clock rate; universality | `GravitationalPhenomena.energy_conserved`, `acceleration_at_rest`, `acceleration_in_motion`, `free_fall_universal`, `first_integral_static`, `free_fall_energy_constant`, `free_fall_acceleration`, `free_fall_motion_term_bound`, `free_fall_acceleration_at_rest_limit`, `free_fall_universal_motion`, `free_fall_first_integral`, `free_fall_hamiltonian_gradients`, `free_fall_energy_constant_on_interval`, `free_fall_acceleration_local`, `free_fall_universal_motion_local`; for a clock rate that depends on time, `free_fall_acceleration_time_dependent` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T03 | Theorem | the first-order form of the acceleration | `newtonian_limit`, `free_fall_acceleration_at_rest_limit`, `first_order_clock_rate_gradient`, `first_order_acceleration_remainder` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T04 | Theorem | local readings of energy in the inverse ratio of clock rates | `local_energy_ratio`, `gradient_is_reciprocal_scale` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.P01 | Proposition | universality as an instance of the first principle | `free_fall_instance`, `free_fall_class` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T05 | Theorem | the contracted identity | `second_bianchi_normal`, `contracted_bianchi`, `contracted_bianchi_normal` | L2: the contraction and the cyclic identity are formal; the coordinates are by hand; the covariant derivative of the curvature is there the array of third derivatives, and that it has this expression in those coordinates, and that contraction with the metric commutes with the covariant derivative, are by hand | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.C01 | Conditional theorem | the field equation with one constant; conservation exactly when $2f-\mathrm{Scal}$ is constant | `bianchi_step`, `field_equation`, `conservation_iff_constant`, `conservation_corrected`, `constant_on_connected`, `constant_on_preconnected`; for the remark on the constant `null_source_factor`, `cosmological_constant_from_trace`; `zero_gradient_locally_constant`, `contraction_of_scalar_times_metric` | L2: the algebra from the contracted identity to the constant is formal, and so is that a function with gradient zero is constant on a connected region (`constant_on_connected`; `zero_gradient_locally_constant` with `constant_on_preconnected`); the contracted identity and $\nabla\!\cdot(fg)=df$ are hypotheses; that the second follows from the product rule and $\nabla g=0$ is formal as algebra at a point (`contraction_of_scalar_times_metric`); that the covariant derivative has these two properties is by hand | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.C02 | Conditional theorem | a conserved pressureless source moves on geodesics | `dust_motion`, `dust_acceleration_zero`, `dust_motion_iff` | L2: the algebraic step is formal in both directions (`dust_motion_iff`); the divergence of $\mu u\otimes u$ is by hand; $g(u,a)=0$ from $g(u,u)$ constant is a hypothesis, by hand | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.C03 | Conditional theorem | the null source law to leading order on a horizon segment | `segment_weight`, `clausius_null_law` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.C04 | Conditional theorem | the static family: components of the curvature, flux law, two profiles | `flux_condition_iff`, `flux_profile_curvature`, `flux_profile_derivatives`, `ricci_temporal_identity`, `flux_law_general_solution`, `flux_profile_normalized`, `sigma_flux_profile`, `sigma_flux_profile_second`, `flux_law_general_solution_on_interval`, `flux_profile_on_exterior`, `flux_profile_general_constants`, `ricci_radial_identity`, `ricci_angular_identity` | L2: the flux condition, its general solution $C_0+C_1/r$ with $(Ar)'=C_0$ on every open interval of positive radii, that every $C_0+C_1/r$ satisfies the flux law (`flux_profile_general_constants`), the profile $1-2m/r$ on the radii $r>a\ge0$ from the flux law and $A\to1$ at infinity, the first profile with the derivatives, and the second profile with its two derivatives and the value $2m^2A/r^4$ are formal; `ricci_temporal_identity`, `ricci_radial_identity` and `ricci_angular_identity` are identities of numbers, the last step toward $R_{TT}$, $R_{rr}$ and $R_{\vartheta\vartheta}$ from the terms displayed in Appendix M.8; by hand and by program are the coefficients of the connection of the family, the expression of the components of the curvature by them (hence $R_{\vartheta\vartheta}=1-C_0$) and the quadratic invariant as a function of $A$: they need the connection and the curvature of a metric in coordinates | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T06 | Theorem | the static family as a configuration of scale over the flat base, with its clock; the clock rate and the radial length factor are reciprocal | `scale_configuration_profile`, `scale_configuration_clock`, `static_reciprocal_parameter`; for the reduction (I.11.T02) `effective_metric_on_graph`, `reduced_metric`; program R01 | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T07 | Theorem | the product of the two reciprocal readings is the local interval on both configurations; the reciprocal action and its dual preserve it | `reciprocal_readings_interval`, `reciprocal_scaling_invariant`, `dual_reciprocal_form`; program R01 | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.03.T08 | Theorem | the kinematic and the static gravitational branch in one geometry on time, space and scale | I.11.T04, II.02.T06, II.03.T06, II.03.T07, I.10.T04; `configuration_reciprocal_block`, `configuration_block_changes_interval`, `static_reciprocal_parameter`, `static_density` | L3 | [Gravitation: the static geometry, free fall and the field equation](#3-gravitation-the-static-geometry-free-fall-and-the-field-equation) |
| II.04.D01 | Definition | first variation; stationary history; canonical momentum | a definition | NA | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.T02 | Theorem | the first variation; stationarity exactly when the Euler–Lagrange equation holds | `first_variation_kinetic`, `euler_lagrange_finite_dim`, `action_first_variation`, `lagrangian_differential_split`, `first_variation_by_parts`, `stationary_iff_euler_lagrange` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.T03 | Theorem | for $L=\tfrac12m\lvert v\rvert^2-V$ the equation is that of chapter 5 | the text (by substitution); `newtonian_lagrangian_derivatives`, `newtonian_equation`, `kinetic_lagrangian_gradient`, `newtonian_euler_lagrange_iff`, `newtonian_stationary_iff`, `newtonian_stationary_iff_class_one`, `stationary_iff_euler_lagrange_class_one`, `first_variation_by_parts_class_one` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.T01 | Theorem | the regular Legendre correspondence | `legendre_differential`, `legendre_regular`, `legendre_joint`, `hamilton_iff_lagrange`, `legendre_correspondence`, `legendre_quadratic`, `legendre_correspondence_several` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.T04 | Theorem | the variation of $\int(p\dot q-H)dt$ | `action_variation_identity`, `pair_action_stationary_iff`, `pair_action_first_variation`, `pair_action_stationary_iff_class_one` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.T05 | Theorem | a graph $p=\partial_qs$ is carried by the flow exactly when the Hamilton–Jacobi expression has no gradient | `hamilton_jacobi_gradient`, `hamilton_jacobi_iff`, `hamilton_jacobi_iff_pairs`, `hamilton_jacobi_chain_rule`, `hamilton_jacobi_function_of_time`, `hamilton_jacobi_chain_rule_several`, `hamilton_jacobi_gradient_several`, `graph_rate_under_flow`, `integral_curves_eqOn_interval`, `graph_curve_satisfies_canonical_equations`, `graph_carried_into_itself` | L2: for any number of degrees of freedom, with $s$ of class $C^2$ on all configurations and times and $H$ differentiable at the point considered, the chain rule for $q\mapsto H(q,\partial_qs,t)$ is formal (`hamilton_jacobi_chain_rule_several`), and so are the derivative in $q$ of the expression, with the interchange of the derivatives in the time and in the configuration (`hamilton_jacobi_gradient_several`), and that at a point of the graph the difference $p-\partial_qs$ along a solution has minus this derivative as its rate, so that the identity of the proof holds there exactly when the expression has no gradient (`graph_rate_under_flow`; with the chain rule as a hypothesis, `hamilton_jacobi_gradient`, `hamilton_jacobi_iff`, `hamilton_jacobi_iff_pairs`; for one degree of freedom, `hamilton_jacobi_chain_rule`); on an open connected set of configurations it is formal that the expression, when its derivative in $q$ is zero, is a function $c(t)$ of the time alone, and that $s-C$ with $C'=c$ has the same graph and satisfies the equation (`hamilton_jacobi_function_of_time`); of the converse it is formal that along a solution $\tilde q$ of $\dot{\tilde q}=\partial_pH(\tilde q,\partial_qs(\tilde q,t),t)$ the pair $(\tilde q,\partial_qs(\tilde q,t))$ satisfies the canonical equations where the expression has no gradient (`graph_curve_satisfies_canonical_equations`), that two solutions on an open interval that agree at one time are equal (`integral_curves_eqOn_interval`), and that a solution of the canonical equations that is on the graph at one time of an open interval stays on it, under three restrictions: $\tilde q$ exists on the whole interval, $s$ is given and the expression has no gradient on all configurations and times, and $\partial_pH$ is a function of class $C^1$ with values in the configurations, which in finite dimension is no condition (`graph_carried_into_itself`); by hand are the existence of a solution through each point of the graph and of $\tilde q$ for short times (the theorem of existence for differential equations), the continuation from short times to the whole interval, and the case of a domain of configurations that is not the whole space | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.X01 | Counterexample | a momentum that vanishes identically gives a constraint | the text (elementary); `vanishing_momentum`, `legendre_map_not_injective`, `constraint_from_vanishing_momentum`, `no_hamiltonian_for_vanishing_momentum` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.X02 | Counterexample | a Lagrangian of degree one has $pv-L=0$ | the text (elementary); `degree_one_energy_zero`, `degree_one_momentum_direction`, `degree_one_momentum`, `degree_one_action_reparametrization`, `degree_one_rate_not_fixed` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.04.T06 | Theorem | the lower bound of the cost of deformation | `deformation_potential_lower` | L3 | [Stationary action and the canonical equations](#4-stationary-action-and-the-canonical-equations) |
| II.05.P01 | Proposition | the Newtonian energy from the hyperbolic branch to first order | the text (elementary expansion); `newtonian_energy_estimate`; compare `newtonian_limit`, `inertia_at_rest`; `newtonian_energy_identity`, `newtonian_energy_remainder`, `newtonian_energy_reading` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.D01 | Definition | equation of motion; canonical equations | a definition | NA | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T01 | Theorem | the canonical equations hold exactly when $p=m\dot q$ and the equation of motion holds | `hamilton_equations`, `hamilton_iff_newton`, `canonical_iff_newton`, `kinetic_energy_gradient`, `canonical_equations_pairs`, `rate_along_solution`, `hamiltonian_partial_derivatives`, `canonical_iff_newton_on_interval` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T02 | Theorem | work and kinetic energy | the text (elementary); `kinetic_energy_rate`, `work_energy_integral` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T03 | Theorem | conservation of energy for a conservative force | `Mechanics.energy_conserved`, `energy_conserved_pairs`, `newtonian_energy_constant`, `conservative_work`, `newtonian_energy_constant_on_interval`, `newtonian_energy_constant_masses` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T04 | Theorem | conditions for conserved observables; momentum; angular momentum | `conserved_bracket`, `conserved_product`, `conserved_iff_bracket_zero`, `rate_along_solution`, `translation_invariant_forces_sum_zero`, `total_momentum_rate`, `moment_rate_isotropic`, `conserved_iff_bracket_zero_time_dependent`, `function_of_differences_translation_invariant`, `total_momentum_constant`, `function_of_distances_rotation_invariant`, `rotation_invariant_moments_sum_zero`, `angular_momentum_constant`, `conserved_bracket_class_two`, `conserved_product_class_two`, `bracket_is_rate_along_solution`, `conserved_iff_coordinate_bracket_zero`, `bracket_and_product_conserved_along_solutions`, `timeBracket`, `totalRate`, `timeBracket_differentiable`, `conserved_bracket_time_dependent`, `conserved_product_time_dependent`, `IsTimeCanonicalSolution`, `total_rate_along_solution`, `conserved_iff_total_rate_zero`, `bracket_and_product_conserved_time_dependent` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T05 | Theorem | the flow has divergence zero | `hamiltonian_divergence_free`, `liouville_formula`, `hamiltonian_flow_divergence_free`, `hamiltonian_divergence_free_pairs`, `density_carried_by_flow`, `integral_of_density_constant` | L2: the divergence is formal, for $H$ of class $C^2$ and $n$ degrees of freedom, and so is the determinant along a linear equation (`liouville_formula`); with the invariance of volume as a hypothesis, and for a flow that is a one-to-one map of the whole space of states onto itself, it is formal that a density is carried along the flow, $f\mapsto f\circ\phi^{-1}$ (`density_carried_by_flow`), and that every integral $\int\Phi(f)$ keeps its value (`integral_of_density_constant`); by hand are the invariance of volume, which is the cited theorem (the library has no theorem on the volume under the flow of a field without divergence), the differential equation $\partial_tf+\{f,H\}=0$ of the transported density, which needs the derivative of the flow in the initial point, and the case of a flow that exists only for almost every point of the support | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.X01 | Counterexample | a force proportional to the rate loses energy | the text (elementary); `damped_energy_rate`, `damping_term_nonpos`, `damped_total_energy_rate`, `damped_work_closed_history`, `damped_force_has_no_potential` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T06 | Theorem | the generator of a turning, its square and bracket | `crossMat_sq`, `crossMat_sq_apply_axis`, `crossMat_sq_trace`, `crossMat_bracket`, `deformation_second_rate`, `frame_metric_rate`, `lengths_kept_iff_skew`, `frame_second_rate`, `skew_symmetric_split`, `turning_square_on_perpendicular`, `skew_family_rate_skew`, `skew_square_symmetric`, `turning_square_eigenvalue_double`, `frame_lengths_constant`, `frame_second_rate_local` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.T07 | Theorem | the motion of the free rigid body conserves $\lvert\mathbf L\rvert^2$ and $\boldsymbol\omega\cdot I\boldsymbol\omega$ | `rigid_body_momentum`, `rigid_body_energy`, `rigid_body_energy_rate`, `rigid_body_constants`, `rigid_body_constants_on_interval` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.P02 | Proposition | the equation of motion as an instance of the first principle | `newton_solution`, `newton_nonsolution`, `newton_actions_distinct` | L3 | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.05.C01 | Conditional theorem | the orbit equation in the static family; the advance to first order | proof in the text; `advance_general_eccentricity`, `orbit_equation_from_normalization`, `orbit_equation_at_turning_point`, `orbit_equation_linearization`, `advance_first_order` | L2: from the normalization $E^2-h^2y'^2=(1-2my)(1+h^2y^2)$ the orbit equation is formal at every angle with $y'\ne0$ (`orbit_equation_from_normalization`), and at an isolated zero of $y'$ at which $y''$ is continuous (`orbit_equation_at_turning_point`); formal are also the identity $1/p+3my^2=F_0+F_1y+3m(y-1/p)^2$ with $F_1=6m/p$ and $F_0=1/p-3m/p^2$ (`orbit_equation_linearization`), that $y=\frac{F_0}{1-F_1}(1+e\cos\omega\varphi)$ with $\omega^2=1-F_1$ solves the linearized equation $y''+y=F_0+F_1y$ (`advance_general_eccentricity`), and that for this solution the advance $2\pi/\sqrt{1-6x}-2\pi$, $x=m/p$, has the derivative $6\pi$ at $x=0$ (`advance_first_order`); by hand are the constants $E$, $h$ and the normalization from the geodesic, the radial equation where $y'=0$ (a circular orbit), and that the quadratic remainder $3m(y-1/p)^2$ does not change the advance at this order (Appendix M.8; it needs an estimate of a perturbed equation), the value $6\pi m/p$ being confirmed by program | [Conservation along Hamiltonian trajectories](#5-conservation-along-hamiltonian-trajectories) |
| II.06.T02 | Theorem | the two field identities, for every generator | `div_fieldB`, `curl_fieldE`, `potential_closed`, `magnetic_divergence_zero`, `faraday_identity` | L3 | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.T03 | Theorem | the freedom of the representation | `genX_representation`, `genY_representation`, `fields_representation`, `representation_freedom`, `lagrangian_change_under_representation`, `functional_change_under_representation`, `functional_unchanged_iff_continuity`, `functional_change_on_box`, `functional_change_on_box_vanishing_boundary` | L2: that $\mathbf X$ and $\mathbf Y$, hence $\mathbf E$ and $\mathbf B$, are unchanged is formal for modes and for functions on time and space with $\chi$ of class $C^2$; the change $\gamma(\rho\,\partial_t\chi+\mathbf C\cdot\nabla\chi)$ of the integrand of the functional is formal for every such $\chi$ (`lagrangian_change_under_representation`), and for $\chi$ of compact support and $\rho$, $\mathbf C$ of class $C^1$ the change $-\gamma\int\chi(\partial_t\rho+\nabla\cdot\mathbf C)$ of the functional, taken as the integral of the difference of the integrands (`functional_change_under_representation`), and that it is zero for every such $\chi$ exactly under continuity (`functional_unchanged_iff_continuity`); for every $\chi$ of class $C^2$ and the functional over a box of time and space the change with its boundary term, the integrals of $\gamma\chi\rho$ and $\gamma\chi C_i$ over the opposite faces, is formal (`functional_change_on_box`), and that this term vanishes when $\chi$ vanishes on the faces (`functional_change_on_box_vanishing_boundary`); by hand is the boundary term for a region that is not a box: the library has the divergence theorem for boxes only | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.T04 | Theorem | the first variation; stationarity exactly when the two sourced equations hold | `density_expansion`, `firstVariationGeneral_eq`, `stationary_iff`, `generatorX_variation`, `fieldCurl_variation`, `integralZero_curl_pairing`, `field_first_variation`, `continuous_eq_zero_of_integral_mul_eq_zero`, `field_stationary_iff` | L2: for general fields on all of time and space, with $\mathbf a$, $\psi$ of class $C^2$, $\rho$, $\mathbf C$ continuous and $\mathbf M$ of class $C^1$, the first variation, as the derivative of the difference of the functional between the varied pair and the pair, is formal for variations of class $C^2$ with compact support (`field_first_variation`), and so is that it vanishes for all of them exactly when the two sourced equations hold at every point (`field_stationary_iff`); for a field mode and a variation mode, `density_expansion`, `firstVariationGeneral_eq`, `stationary_iff`; by hand is the formula for variations without compact support whose boundary terms vanish, such as those that vanish on the boundary of a region: it needs the divergence theorem on a region of time and space | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.C01 | Conditional theorem | the four equations in the Maxwell form | `first_field_equation`, `fourth_field_equation`, `four_equations`, `maxwell_form`, `stationary_pair_maxwell_form` | L3 | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.T01 | Theorem | continuity follows from the two sourced equations | `continuity`, `Dynamics.source_conserved`, `interval_continuity`, `chain_continuity`, `continuity_of_sources`, `continuity_of_sources_class_two` | L3 | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.C02 | Conditional theorem | wave equations, the relation of frequency and wave number, the amplitudes | `wave_equation_E`, `wave_equation_B`, `dispersion`, `nonzero_amplitude_dispersion`, `planeWave_amplitudes`, `epsS_mul_kappa`, `free_transverse_solves`, `free_scalar`, `transverse_fields`, `wave_equations_generator`, `wave_equations_fields`, `wave_equations_of_maxwell_form`, `wave_equations_fields_class_two`, `plane_wave_equations_iff_amplitudes`, `plane_wave_exists_iff`, `phased_wave_equations_iff_amplitudes`, `phased_wave_exists_iff` | L3 | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.T05 | Theorem | the equations with sources as wave equations | `sourced_vector_equation`, `sourced_scalar_equation`, `sourced_wave_equations` | L3 | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.06.T06 | Theorem | the balance of the field energy with its flux | `Electromagnetism.energy_balance`, `energy_flux`, `energy_flux_divergence`, `energy_balance_with_sources`, `kinetic_density`, `distortion_density`, `energy_balance_fields`, `energyDensity_nonneg` | L3 | [The electromagnetic field and its sources](#6-the-electromagnetic-field-and-its-sources) |
| II.07.T01 | Theorem | the force on a charge from the coupling term | `lagrange_expression`, `lorentz_form`, `rate_along_history`, `force_law_along_history`, `kinetic_lagrangian_gradient`, `coupling_rate_derivative`, `coupling_place_derivative`, `euler_lagrange_iff_force_law`, `kinetic_lagrangian_partial_derivatives`, `euler_lagrange_kinetic_iff_force_law` | L3 | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.T02 | Theorem | the magnetic part does no work; the rate of kinetic energy | `lorentz_power`, `particle_energy_rate`, `kinetic_energy_rate`, `charged_particle_kinetic_rate` | L3 | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.T03 | Theorem | the balance of field momentum | `momentum_density_rate`, `stress_divergence`, `momentum_balance`, `momentum_balance_fields` | L3 | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.T04 | Theorem | joint balances of energy and momentum for particles and field | `lorentz_power`, `particle_energy_rate`, `particle_total_energy_rate`, `extended_charge_continuity`, `extended_charges_continuity`, `point_charges_continuity_weak` | L2: statement 1 is formal for finitely many charges of fixed extended shapes with differentiable profiles, at places whose rates are differentiable in the time (`extended_charge_continuity`, `extended_charges_continuity`), and for finitely many point charges at places of class $C^1$ in the sense of distributions, against every function of class $C^1$ with compact support on time and space (`point_charges_continuity_weak`); the rates of one particle are formal; by hand are the reading of the rates in (2) and (3) as the losses of the field, and the integrals over a region with the flux through its boundary in (4), which need the divergence theorem on a general region | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.X01 | Example | the field energy of a Gaussian charge grows without bound as its width shrinks | by hand (Appendix M.8) and by program; `gaussian_charge_energy`; `gaussian_charge_energy_unbounded` | L2: the value of the energy from the radial integral, and that $C/w$ grows without bound as $w\to0$ for a constant $C>0$ (here $C=\gamma^2q^2/(8\pi^{3/2}\rho_s)$, positive for $\rho_s>0$ and $\gamma q\ne0$), are formal (`gaussian_charge_energy`, `gaussian_charge_energy_unbounded`); the reduction of the field energy to that integral over the wave number is by hand (Appendix M.8); the value is confirmed by program; the clause on point charges and mutual terms is by hand | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.C01 | Conditional theorem | the balances of a charged wave; the joint balances of field and wave | `wave_number_balance`, `wave_energy_balance`, `wave_momentum_balance` | L2: formal as identities at a point with the commutators as hypotheses; the product rule and the sum of the halves are by hand | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.C02 | Conditional theorem | the balances in a background of deformation; the joint balances of field and scalar | `energy_balance_with_sources`, `momentum_balance_background`, `stress_divergence`, `scalar_stress_divergence`, `joint_momentum_balance`, `joint_balance_light_scalar`, `energy_flux_divergence`, `momentum_density_rate`, `field_energy_density_rate`, `coefficient_rates_through_states`, `scalar_stress_product_rule`, `scalar_energy_rates`, `field_energy_balance_of_functions`, `field_momentum_balance_of_functions`, `scalar_mixed_derivatives`, `scalar_balances_of_function`, `joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions` | L2: formal for values at a point: the algebra of the two balances of the field, with the equations of the field for coefficients that vary as hypotheses (`energy_balance_with_sources`, `momentum_balance_background`, `energy_flux_divergence`); the rates of the densities of energy and of momentum (`field_energy_density_rate`, `momentum_density_rate`); the product rules for the stress of the field and of the scalar (`stress_divergence`; `scalar_stress_product_rule`, `scalar_stress_divergence`); the chain rule through finitely many states, along a line of time or of place, that turns the coefficient terms into $\sum_\xi R_\xi\,\partial\xi$ (`coefficient_rates_through_states`); and the rate of $u_\sigma$, the divergence of $\mathbf P_\sigma$ and the balances of the scalar (`scalar_energy_rates`, `joint_balance_light_scalar`, `joint_momentum_balance`); joined for functions of time and place, at a point: the two balances of the field in $\mathbf X$, $\mathbf Y$ and the rates of the coefficients, with the equations of the field for coefficients that vary as hypotheses (`field_energy_balance_of_functions`, `field_momentum_balance_of_functions`); for a scalar of class $C^2$ the equality $\partial_t\nabla\sigma=\nabla\partial_t\sigma$ (`scalar_mixed_derivatives`) and its two balances from its equation (`scalar_balances_of_function`); and the addition of the balances of field and scalar, in which the terms with $R_\sigma$ cancel (`joint_energy_balance_of_functions`, `joint_momentum_balance_of_functions`); by hand are the equations of the field with varying coefficients from the stationarity of the functional, which need the variation of a functional of fields, and the rewriting of the balances of the field by the dictionary E2, $\gamma\,\mathbf J_{\rm eff}\cdot\mathbf X=-\mathbf C\cdot\mathbf E$ and $\gamma(\mathbf J_{\rm eff}\times\mathbf Y-\rho\mathbf X)=\mathbf C\times\mathbf B+\rho\mathbf E$ for $\mathbf M=0$ | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.07.P01 | Proposition | conditions for a closed system of equations | in the text | NA | [The force on a charge and the momentum of the field](#7-the-force-on-a-charge-and-the-momentum-of-the-field) |
| II.08.D01 | Definition | ensemble; mean | a definition | NA | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.T02 | Theorem | a density is carried by the flow; its entropy is constant | `liouville_solution`, `hamiltonian_divergence_free`, `density_carried_by_flow`, `integral_of_density_constant` | L2: the divergence and one polynomial solution of the equation (not a density) are formal; with the invariance of volume as a hypothesis, and for a flow that is a one-to-one map of the whole space of states onto itself, it is formal that the density is carried along the flow (`density_carried_by_flow`) and that $-\int f\ln f$ keeps its value (`integral_of_density_constant`); by hand are the invariance of volume, which is the cited theorem, the differential equation of the density and its weak form, the equation of the mean, which need the derivative of the flow in the initial point or under the integral, and the case of a flow that exists only on the support or for almost every point of it | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.T03 | Theorem | the covariance of an aggregate; the variance of a mean; the criterion of concentration | `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `centred_mean_tendsto_iff`, `cov_mean_identical`, `centred_mean_sq`, `cov_self_im`, `centred_mean_sq_re` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C01 | Conditional theorem | the Gibbs weights are the unique maximizer of the entropy at fixed mean energy; one $\beta$ for each admissible mean | `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`; `reservoir_gibbs_inequality`, `beta_of_mean_energy`, `gibbs_maximizer_unique_with_zeros`, `exists_beta_of_mean_energy`, `existsUnique_beta_of_mean_energy` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.X01 | Example | aggregation alone does not select weights | the text (elementary); `uniform_maximizes_entropy`, `gibbs_maximizes_entropy`; `uniform_entropy`, `gibbs_maximizer_unique`, `reservoir_gibbs_inequality`, `entropy_max_uniform`, `gibbs_maximizer_unique_with_zeros`, `existsUnique_beta_of_mean_energy`, `weights_are_state` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.T01 | Theorem | the partition function, the mean energy and its variance | `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy`, `moment_deriv`, `finite_levels_assembled`, `log_partition_second_derivative` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C02 | Conditional theorem | stationarity, entropy production and convergence under detailed balance | `entropy_production_nonneg`, `two_level_relaxation`, `two_level_relaxation_tendsto`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`, `split`, `antisymmetric_sum_half`, `gibbs_weights_stationary`, `entropy_production_displayed_form`, `two_level_solution_unique`, `positivity_kept'`, `detailed_balance_log_form`, `two_level_solution_unique_from_start`, `currents_vanish_at_equilibrium`; for the remark on the relative entropy `relative_entropy_rate`; from the balance as displayed `population_entropy_production`; for the positivity and the convergence `weights_stay_nonneg`, `weights_positive_after_start`, `solutions_converge_to_gibbs` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C03 | Conditional theorem | the heat current and conductance of a two-level contact | `two_level_heat_current`, `two_level_contact`, `two_level_heat_currents_opposite`, `two_level_conductance` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C04 | Conditional theorem | diffusion between two reservoirs: the unique stationary profile, the current, the spreading | `stationary_unique_ends`, `stationary_unique_graph`, `deviation_decays`, `chain_bound`, `linear_profile_stationary`, `mean_square_place_rate`, `chain_dirichlet_bound`, `chain_deviation_decays`, `mean_derivative_is_sum_of_rates`, `mean_square_place_derivative`, `mean_square_place_rate_three_directions` | L2: statements 1 and 2 are formal: that the linear profile is stationary, its uniqueness and the current through every link, the lower bound $k/((N+1)(N+2))$ of the Dirichlet form of the chain (`chain_dirichlet_bound`, from `chain_bound`), and that every deviation from the stationary profile decays, $\sum_j\delta_j(t)^2\le e^{-2\mu t}\sum_j\delta_j(0)^2$ with $\mu$ this bound (`chain_deviation_decays`, from `deviation_decays`); for (3) it is formal, for weights with total one and finite first and second moments, that the sum over the sites of $x^2$ times the rate of the weight is $2ks^2$ along one direction (`mean_square_place_rate`) and $6ks^2$ on the lattice in three dimensions (`mean_square_place_rate_three_directions`), that the derivative of a mean is the sum of the reading times the rates when these terms are bounded on an interval of times by a convergent series (`mean_derivative_is_sum_of_rates`), and with this bound as a hypothesis that $\frac d{dt}\langle x^2\rangle=2ks^2$ along one direction (`mean_square_place_derivative`); by hand are, in (3), that the weights of a carrier that starts at one site satisfy this bound (Appendix M.8), which needs the hopping process, and the insertion of the sum in three dimensions into the derivative; the spreading is confirmed by program | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C05 | Conditional theorem | the mobility is $\beta D$ to first order | `mobility_general_split`, `mobility_eq_beta_D`, `mean_place_rate_summable`, `mean_place_derivative`, `link_current_uniform_occupation` | L2: the derivatives at zero force of $(k_r-k_l)n$ and of $s(k_r-k_l)$, with $D=ks^2$, are formal, and so is that the net number of hops per unit time across the link from $j$ to $j+1$, $k_rn_j-k_ln_{j+1}$, which accounts for the rate of every occupation, is $(k_r-k_l)n$ at uniform occupation (`link_current_uniform_occupation`); for weights with total one and a mean place it is formal that the sum over the sites of the place times the rate of the weight is $s(k_r-k_l)$ (`mean_place_rate_summable`), and that this is the derivative of the mean place when the terms of the sum are bounded on an interval of times by a convergent series (`mean_place_derivative`); by hand is only that the weights of a carrier that starts at one site satisfy this bound (Appendix M.8), which needs the hopping process | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.I01 | Input | independence of colliding carriers | an input | NA | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C06 | Conditional theorem | the quantities conserved by collisions; the functional that does not increase; the equilibrium and its uniqueness | `collision_weak_form`, `collision_keeps`, `h_theorem`, `h_equality`, `equilibrium_unique`, `stationary_of_products_equal`, `h_functional_rate`, `zero_rate_iff_equilibrium_form`, `zero_rate_iff_stationary` | L3 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.C07 | Conditional theorem | a diffusion coefficient with a prescribed reversal rate | proof in the text; `reversal_generator`, `reversal_moments`, `reversal_late_rate`, `reversal_process_moment_rates`, `mean_derivative_is_sum_of_rates` | L2: the action of the two transitions on the readings $x^2$ and $x\sigma$, the solution of the two equations of the moments, and the late rate $D$ are formal (`reversal_generator`, `reversal_moments`, `reversal_late_rate`); for weights on the sites of the line and the two labels, with total one and finite first and second moments, it is formal that the sums of $x^2$ and of $x\sigma$ times the rates of the weights are the right sides of these two equations (`reversal_process_moment_rates`), and that the derivative of a mean is such a sum when its terms are bounded on an interval of times by a convergent series (`mean_derivative_is_sum_of_rates`); by hand are that the weights of a carrier that starts at one site satisfy this bound (Appendix M.8), which needs the process itself, and the insertion of the two sums into the derivatives; the value is confirmed by program | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.08.N01 | Numerical result | the transport coefficient of momentum between layers | by program (Appendix R) | L0 | [Gibbs equilibrium and relaxation](#8-gibbs-equilibrium-and-relaxation) |
| II.09.D01 | Definition | work done on the system; heat absorbed; temperature | a definition | NA | [Work and heat in equilibrium](#9-work-and-heat-in-equilibrium) |
| II.09.T01 | Theorem | $dU=\delta W_{\rm on}+\delta Q$; along a Gibbs family $\delta Q=T\,dS$ | `energy_differential_split`, `heat_term_is_T_dS`, `gibbs_entropy_rate`, `gibbs_energy_rate`, `rates_sum_zero` | L3 | [Work and heat in equilibrium](#9-work-and-heat-in-equilibrium) |
| II.09.T02 | Theorem | the free energy and its derivatives | `gibbs_free_energy`, `log_partition_rate`, `gibbs_entropy_eq`, `free_energy_temperature_derivative`, `free_energy_total_differential` | L3 | [Work and heat in equilibrium](#9-work-and-heat-in-equilibrium) |
| II.09.T03 | Theorem | the heat capacity is a variance; the response of the entropy and of the entropic force | `gibbs_energy_rate`, `gibbs_entropy_rate`, `gibbs_entropy_response`, `gibbs_entropic_force`, `finite_levels_assembled`, `variance_pos`, `temperature_derivative`, `log_partition_second_derivative`, `gibbs_entropy_parameter_derivative`, `heat_capacity_is_variance`, `entropy_temperature_derivative`, `entropic_force_of_levels` | L3 | [Work and heat in equilibrium](#9-work-and-heat-in-equilibrium) |
| II.09.T04 | Theorem | the mean energy fixes $\beta$ | `mean_energy_strictAnti`, `beta_of_mean_energy` | L3 | [Work and heat in equilibrium](#9-work-and-heat-in-equilibrium) |
| II.09.X01 | Example | mean energy and entropy do not fix the weights, and have no evolution of their own, off the Gibbs family | `thermal_reading_not_injective`, `thermal_reading_no_evolution`, `gibbs_reading_induces_evolution`, `beta_of_mean_energy` | L3 | [Work and heat in equilibrium](#9-work-and-heat-in-equilibrium) |
| II.10.C01 | Conditional theorem | between two reservoirs the heat flow vanishes exactly at equal parameters, and otherwise heat flows to the colder reservoir | `stationary_no_heat_iff`, `stationary_heat_direction`, `two_level_contact`, `stationary_total`, `stationary_weights_positive`, `two_reservoirs_stationary_state`, `stationary_state_exists` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C02 | Conditional theorem | detailed balance from a joint step; contact of two finite systems; transitivity | `reduced_kernel_detailed_balance`, `contact_of_two_systems`, `equal_parameter_equivalence` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.T01 | Theorem | the rate of the energy is heat plus work, under the definitions | `energy_differential_split`, `heat_rate_several_reservoirs` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C03 | Conditional theorem | at fixed levels the change of the energy of the system is the energy lost by the reservoir | proof in the text; `joint_step_keeps_mean_energy`, `joint_step_balance`, `joint_mean_energy_split` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C04 | Conditional theorem | the least work from Gibbs weights; no work extracted by a cyclic change | `work_lower_bound`, `no_work_at_one_temperature` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C05 | Conditional theorem | work with a reservoir, and with exchange of quanta | proof in the text; `joint_step_entropy_heat_of_matrix`, `work_bound_of_heat_bound`; `entropy_subadditive`, `reservoir_gibbs_inequality`, `entropy_of_product`, `work_bound_with_quanta` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.T02 | Theorem | a step with row and column sums one does not lower the entropy | `doubly_stochastic_entropy` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C06 | Conditional theorem | entropy production with one and with several reservoirs | `entropy_production_nonneg`, `two_reservoir_entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `entropy_rate`, `zero_production_iff_gibbs`, `detailed_balance_log_form`, `entropy_production_nonneg_reservoirs`, `entropy_production_nonneg_moving_levels` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C07 | Conditional theorem | in one joint step $\Delta S_S\ge\beta Q$ and $\Delta S_R\le-\beta Q$ | `joint_step_entropy_heat_of_matrix` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.X01 | Example | the increase of entropy belongs to the coarser reading | the text, from II.10.T02 and II.08.T02; `doubly_stochastic_entropy`, `entropy_permutation_invariant`; `shannon_point_mass`, `uniform_entropy`, `mixture_of_permutations_is_step`, `uniform_step_point_to_equal`, `flow_induces_step`, `uniform_step_is_mean_of_cyclic`, `step_is_mixture_of_permutations`, `weights_after_flow`, `integral_of_density_constant` | L2: formal are that a mixture of permutations is a step with row and column sums one and does not lower the entropy (`mixture_of_permutations_is_step`), that conversely every such step is a mixture of permutations (`step_is_mixture_of_permutations`, by Birkhoff's theorem), that a permutation keeps the entropy (`entropy_permutation_invariant`), that the step with all entries $1/n$ is the mean of the $n$ cyclic permutations (`uniform_step_is_mean_of_cyclic`) and carries a point weight, of entropy zero, to equal weights, of entropy $\ln n$ (`uniform_step_point_to_equal`), that for a measurable bijection that keeps the volume and finitely many cells of equal finite volume that cover the space the fractions of the cells carried into one another have row and column sums one (`flow_induces_step`), that for a density uniform inside each cell the weights after the map are those given by these fractions (`weights_after_flow`), and that such a map keeps $-\int f\ln f$ (`integral_of_density_constant`); by hand is only that the closed flow of chapter 5 is such a map: that it keeps the volume is Liouville's theorem, which is cited, and that it is defined on all the states considered is assumed; the uniform density is the assumption of the example | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.T03 | Theorem | the entropy of the Gibbs state tends to the logarithm of the multiplicity of the lowest level | `excited_weight_vanishes`, `excited_weight_le`, `gibbs_entropy_tendsto_log_multiplicity`, `excited_weight_tendsto_zero` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C08 | Conditional theorem | the lowest level is not reached exactly by finitely many steps | `weights_stay_bounded_below`, `lowest_level_not_reached`, `upper_levels_keep_weight`, `system_weights_stay_positive`, `system_weights_stay_positive_any_reservoirs`; for a lowest level that is simple, with the reservoirs in Gibbs weights, `lowest_level_not_reached_by_steps` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C09 | Conditional theorem | the bound by the spread of the levels of the reservoir | `reservoir_spread_bound`, `upper_levels_keep_weight`, `weight_above_lowest_after_step`, `reservoir_spread_needed` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.10.C10 | Conditional theorem | for families with one number of levels, and with changes admitted in either direction, unattainability by changes at constant entropy is equivalent to a common limiting entropy | proof in the text; `gibbs_entropy_gt_log_ground`, `gibbs_entropy_tendsto_log_multiplicity`, `gibbsEntropy_in_temperature`, `gibbsEntropy_values`, `constant_entropy_change_same_multiplicity`, `constant_entropy_change_reaches_limit`, `limit_reached_iff_multiplicity_increases`, `unattainability_iff_common_limiting_entropy` | L3 | [Entropy production in thermal processes](#10-entropy-production-in-thermal-processes) |
| II.11.D01 | Definition | the constants of the paper and what fixes each | The chapters named | NA | [Exchange terms and characteristic constants](#11-exchange-terms-and-characteristic-constants) |
| II.11.P01 | Proposition | the two characteristic constants are not identified by this paper | in the text; `electromagnetic_constant_not_fixed` | L2: that the ratio $H/\rho_s$ of two free positive constants can equal $c_*^2$ and can differ from it is formal; that no other statement of the paper relates the two constants is a reading of the chapters, by hand | [Exchange terms and characteristic constants](#11-exchange-terms-and-characteristic-constants) |
| II.11.D02 | Definition | the conventions of sign | The chapters named | NA | [Exchange terms and characteristic constants](#11-exchange-terms-and-characteristic-constants) |
| II.11.T01 | Theorem | the exchange terms agree pair by pair | The statements named in the table | L0 | [Exchange terms and characteristic constants](#11-exchange-terms-and-characteristic-constants) |
| II.11.D03 | Definition | readings of matter, light, energy and statistical quantities | The chapters named | NA | [Exchange terms and characteristic constants](#11-exchange-terms-and-characteristic-constants) |


## Map of formal statements

For every statement of the paper that names a formal declaration: the module and the full name of each declaration. Where a short name is declared more than once, every declaration is listed. The names of modules are those of the source files of the formal package; the first part of a name (`AbstractPhysics`, `ArithmeticTensor`, `SDGT`, `SDGTEM`, `SDGTQM`, `SDGTS`, `SDGTG`, `Entities`, `PhaseOne`) is the name of a library of that package and has no further meaning. A name that is broken at the end of a line continues on the next line without a space. 

| Statement | Declaration | Module |
|---|---|---|
| II.02.T01 | `AbstractPhysics.SpacetimePhysics.Kinematics.generator_form` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.T01 | `AbstractPhysics.SpacetimePhysics.Kinematics.generator_square` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.T01 | `PhaseOne.CoverageClassical.group_law_generator_odd` | `PhaseOne.CoverageClassical` |
| II.02.T01 | `PhaseOne.CoverageClassicalFurther.reflection_inverse_is_opposite_member` | `PhaseOne.CoverageClassicalFurther` |
| II.02.T01 | `PhaseOne.CoverageClassicalFurther.one_parameter_group_generator_form` | `PhaseOne.CoverageClassicalFurther` |
| II.02.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.time_direction_kept` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearDynamics` |
| II.02.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.sign_of_K` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.time_factor_branches` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.T02 | `PhaseOne.CoverageClassical.exp_generator_hyperbolic` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.exp_generator_shear_lower` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.exp_generator_shear_upper` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.exp_generator_circular` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.exp_generator_hyperbolic_neg` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.exp_generator_circular_neg` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.event_interval_invariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| II.02.T02 | `PhaseOne.CoverageClassical.shear_members_invariants` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.circular_member_invariant` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.hyp_member_coefficients` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.hyperbolic_coefficients_tend_to_shear` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassical.circular_coefficients_tend_to_shear` | `PhaseOne.CoverageClassical` |
| II.02.T02 | `PhaseOne.CoverageClassicalFurther.one_parameter_group_is_exponential` | `PhaseOne.CoverageClassicalFurther` |
| II.02.T02 | `PhaseOne.CoverageClassicalFurther.reflection_group_is_exponential` | `PhaseOne.CoverageClassicalFurther` |
| II.02.T02 | `PhaseOne.CoverageClassicalFurther.circular_member_coefficients` | `PhaseOne.CoverageClassicalFurther` |
| II.02.T02 | `PhaseOne.CoverageClassicalFurther.members_tend_to_shear` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.characteristic_constant` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_add` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_inverse` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_reflection` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_deriv` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_zero` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.C01 | `PhaseOne.CoverageClassical.generated_group_unique` | `PhaseOne.CoverageClassical` |
| II.02.C01 | `PhaseOne.CoverageClassical.exp_generator_hyperbolic` | `PhaseOne.CoverageClassical` |
| II.02.C01 | `PhaseOne.CoverageClassicalFurther.group_law_gives_linear_equation` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C01 | `PhaseOne.CoverageClassicalFurther.one_parameter_group_is_exponential` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C01 | `PhaseOne.CoverageClassicalFurther.reflection_group_is_exponential` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C02 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_unit_product` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.C02 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_equal_diagonal` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.C02 | `AbstractPhysics.SpacetimePhysics.Kinematics.closure_gives_K` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.C02 | `AbstractPhysics.SpacetimePhysics.Kinematics.collinear_group` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.C02 | `AbstractPhysics.Unification.FurtherStatements.circular_member_reaches_nonpositive` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| II.02.C02 | `PhaseOne.CoverageClassical.member_normal_form_relation` | `PhaseOne.CoverageClassical` |
| II.02.C02 | `PhaseOne.CoverageClassical.additive_set_with_interval_is_line` | `PhaseOne.CoverageClassical` |
| II.02.C02 | `PhaseOne.CoverageClassicalCompletion.normal_form_member_is_hyperbolic` | `PhaseOne.CoverageClassicalCompletion` |
| II.02.C02 | `PhaseOne.CoverageClassicalCompletion.closed_family_with_interval_is_hyperbolic_family` | `PhaseOne.CoverageClassicalCompletion` |
| II.02.C02 | `PhaseOne.CoverageFoundations.collinear_member_form` | `PhaseOne.CoverageFoundations` |
| II.02.T03 | `AbstractPhysics.SpacetimePhysics.Kinematics.speed_bound` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearDynamics` |
| II.02.T03 | `AbstractPhysics.SpacetimePhysics.Kinematics.velocity_composition` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearDynamics` |
| II.02.T03 | `AbstractPhysics.SpacetimePhysics.Kinematics.collinear_group` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.T03 | `AbstractPhysics.SpacetimePhysics.Kinematics.cosh_from_velocity` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearDynamics` |
| II.02.T03 | `AbstractPhysics.SpacetimePhysics.Kinematics.factor_from_velocity` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearDynamics` |
| II.02.T03 | `PhaseOne.fixed_rates_of_member` | `PhaseOne.FurtherParts` |
| II.02.T03 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_add` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.event_interval_invariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| II.02.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.dispersion_invariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| II.02.T04 | `AbstractPhysics.SpacetimePhysics.Kinematics.spectral_invariant` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.T04 | `AbstractPhysics.SpacetimePhysics.Kinematics.quadratic_form_kept` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| II.02.T04 | `PhaseOne.hyperbolic_phase_kept` | `PhaseOne.FurtherParts` |
| II.02.T05 | `SDGTS.SpectralEntries.entry_d` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.T05 | `SDGTS.SpectralEntries.phase_all_increments` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.T05 | `SDGTS.SpectralEntries.contraction` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.T05 | `SDGTS.SpectralEntries.composite_diag` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.T05 | `SDGTS.SpectralEntries.common_ratio` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.T05 | `SDGTS.SpectralEntries.every_species` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.T05 | `AbstractPhysics.SpacetimePhysics.Kinematics.closure_gives_K` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.T05 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_unit_product` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.T05 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_equal_diagonal` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.T05 | `PhaseOne.CoverageClassical.reciprocity_excludes_negative_determinant` | `PhaseOne.CoverageClassical` |
| II.02.T05 | `PhaseOne.CoverageClassical.first_row_from_phase` | `PhaseOne.CoverageClassical` |
| II.02.T05 | `PhaseOne.CoverageClassicalCompletion.common_ratio_two_rest_frequencies` | `PhaseOne.CoverageClassicalCompletion` |
| II.02.C03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.conservation_iff_matching` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ConservationLaw` |
| II.02.C03 | `AbstractPhysics.SpacetimePhysics.Kinematics.temporal_law_matched_modes` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| II.02.C03 | `AbstractPhysics.Unification.FurtherStatements.branch_packet_rate` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| II.02.C03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.time_frequency_difference` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| II.02.C03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.conservation_under_matching` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| II.02.C03 | `PhaseOne.CoverageClassical.matching_condition_cross_multiplied` | `PhaseOne.CoverageClassical` |
| II.02.C03 | `PhaseOne.CoverageClassicalCompletion.matching_condition_ratio_form` | `PhaseOne.CoverageClassicalCompletion` |
| II.02.C03 | `PhaseOne.CoverageFoundationsFurther.matching_from_map_iff` | `PhaseOne.CoverageFoundationsFurther` |
| II.02.C03 | `PhaseOne.CoverageFoundationsCompletion.matching_ratios_from_map_iff` | `PhaseOne.CoverageFoundationsCompletion` |
| II.02.C04 | `AbstractPhysics.SpacetimePhysics.Kinematics.bracket_boost_boost` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C04 | `AbstractPhysics.SpacetimePhysics.Kinematics.bracket_turn_boost` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C04 | `AbstractPhysics.SpacetimePhysics.Kinematics.bracket_turn_turn` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C04 | `AbstractPhysics.SpacetimePhysics.Kinematics.boosts_do_not_commute` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C04 | `SDGTS.SpectralEntries.relation_kept` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.C04 | `PhaseOne.CoverageClassical.composite_two_directions_keeps_relation` | `PhaseOne.CoverageClassical` |
| II.02.C04 | `PhaseOne.CoverageClassical.exp_boost_first_axis` | `PhaseOne.CoverageClassical` |
| II.02.C04 | `PhaseOne.CoverageClassical.exp_boost_second_axis` | `PhaseOne.CoverageClassical` |
| II.02.C04 | `PhaseOne.CoverageClassical.members_two_axes_do_not_commute` | `PhaseOne.CoverageClassical` |
| II.02.C04 | `PhaseOne.CoverageClassical.generated_members_do_not_commute` | `PhaseOne.CoverageClassical` |
| II.02.C04 | `PhaseOne.CoverageClassicalFurther.boost_brackets_general_constant` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C04 | `PhaseOne.CoverageClassicalFurther.exp_boost_generator` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C04 | `PhaseOne.CoverageClassicalFurther.members_distinct_directions_do_not_commute` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C04 | `PhaseOne.CoverageClassicalFurther.generated_members_distinct_directions_do_not_commute` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C04 | `PhaseOne.CoverageClassicalFurther.member_along_keeps_relation` | `PhaseOne.CoverageClassicalFurther` |
| II.02.C04 | `PhaseOne.CoverageClassicalFurther.composite_members_keep_relation` | `PhaseOne.CoverageClassicalFurther` |
| II.02.X01 | `AbstractPhysics.Unification.FurtherStatements.two_constants_one_direction` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.02.X01 | `AbstractPhysics.Unification.FurtherStatements.two_constants_two_directions` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.02.X01 | `SDGTS.SpectralEntries.relation_kept` | `SDGTS.Kinematic.SpectralEntries` |
| II.02.X01 | `PhaseOne.CoverageClassicalCompletion.two_constants_maps_and_composites` | `PhaseOne.CoverageClassicalCompletion` |
| II.02.C05 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocal_block_in_sum_difference` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C05 | `AbstractPhysics.SpacetimePhysics.Kinematics.principal_part_from_invariance` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C05 | `AbstractPhysics.SpacetimePhysics.Kinematics.principal_part_reciprocal` | `AbstractPhysics.SpacetimePhysics.Kinematics.HyperbolicAndTurningGenerators` |
| II.02.C05 | `PhaseOne.CoverageClassicalRemainder.operator_under_reciprocal_block` | `PhaseOne.CoverageClassicalRemainder` |
| II.02.C05 | `PhaseOne.CoverageClassicalRemainder.operator_preserved_iff_no_squared_term` | `PhaseOne.CoverageClassicalRemainder` |
| II.02.C05 | `PhaseOne.CoverageClassicalRemainder.mixed_term_is_wave_operator` | `PhaseOne.CoverageClassicalRemainder` |
| II.02.C05 | `PhaseOne.CoverageClosing.fullSecondOrderOperator` | `PhaseOne.CoverageClosing` |
| II.02.C05 | `PhaseOne.CoverageClosing.full_operator_under_reciprocal_block` | `PhaseOne.CoverageClosing` |
| II.02.C05 | `PhaseOne.CoverageClosing.full_operator_preserved_iff` | `PhaseOne.CoverageClosing` |
| II.02.C05 | `PhaseOne.CoverageClosing.principal_part_of_preserved_operator` | `PhaseOne.CoverageClosing` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.reciprocal_scaling_hyperbolic` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.reciprocal_scaling_product` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.hyperbolic_compose` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.hyperbolic_inverse` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.hyperbolic_generator` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.branch_constants` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.02.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.derived_rate` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.03.T01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.null_cone` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.FocusingAndFieldEquation` |
| II.03.T01 | `PhaseOne.CoverageClassical.null_source_law_iff` | `PhaseOne.CoverageClassical` |
| II.03.T01 | `PhaseOne.CoverageClassical.null_source_law_iff_field` | `PhaseOne.CoverageClassical` |
| II.03.T01 | `PhaseOne.CoverageClassical.null_source_law_iff_trace_free` | `PhaseOne.CoverageClassical` |
| II.03.T01 | `PhaseOne.CoverageClassical.null_source_law_iff_congruent` | `PhaseOne.CoverageClassical` |
| II.03.X01 | `AbstractPhysics.Unification.FurtherStatements.euclidean_null_is_zero` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.03.X01 | `PhaseOne.CoverageClassical.euclidean_form_conclusion_fails` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.energy_conserved` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.T02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.acceleration_at_rest` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.T02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.acceleration_in_motion` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.T02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.free_fall_universal` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.T02 | `AbstractPhysics.Unification.FurtherStatements.first_integral_static` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| II.03.T02 | `PhaseOne.CoverageClassical.free_fall_energy_constant` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `PhaseOne.CoverageClassical.free_fall_acceleration` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `PhaseOne.CoverageClassical.free_fall_motion_term_bound` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `PhaseOne.CoverageClassical.free_fall_acceleration_at_rest_limit` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `PhaseOne.CoverageClassical.free_fall_universal_motion` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `PhaseOne.CoverageClassical.free_fall_first_integral` | `PhaseOne.CoverageClassical` |
| II.03.T02 | `PhaseOne.CoverageClassicalFurther.free_fall_hamiltonian_gradients` | `PhaseOne.CoverageClassicalFurther` |
| II.03.T02 | `PhaseOne.CoverageClassicalFurther.free_fall_energy_constant_on_interval` | `PhaseOne.CoverageClassicalFurther` |
| II.03.T02 | `PhaseOne.CoverageClassicalFurther.free_fall_acceleration_local` | `PhaseOne.CoverageClassicalFurther` |
| II.03.T02 | `PhaseOne.CoverageClassicalFurther.free_fall_universal_motion_local` | `PhaseOne.CoverageClassicalFurther` |
| II.03.T02 | `PhaseOne.CoverageClassicalFurther.free_fall_acceleration_time_dependent` | `PhaseOne.CoverageClassicalFurther` |
| II.03.T03 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.newtonian_limit` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.T03 | `PhaseOne.CoverageClassical.free_fall_acceleration_at_rest_limit` | `PhaseOne.CoverageClassical` |
| II.03.T03 | `PhaseOne.CoverageClassical.first_order_clock_rate_gradient` | `PhaseOne.CoverageClassical` |
| II.03.T03 | `PhaseOne.CoverageClassical.first_order_acceleration_remainder` | `PhaseOne.CoverageClassical` |
| II.03.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.local_energy_ratio` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.gradient_is_reciprocal_scale` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.03.P01 | `AbstractPhysics.Unification.FurtherStatements.free_fall_instance` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.03.P01 | `PhaseOne.free_fall_class` | `PhaseOne.FurtherParts` |
| II.03.T05 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.second_bianchi_normal` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.T05 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.contracted_bianchi` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.T05 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.contracted_bianchi_normal` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.bianchi_step` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.FocusingAndFieldEquation` |
| II.03.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.field_equation` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.FocusingAndFieldEquation` |
| II.03.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.conservation_iff_constant` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.conservation_corrected` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.constant_on_connected` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.constant_on_preconnected` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C01 | `PhaseOne.CoverageClassical.null_source_factor` | `PhaseOne.CoverageClassical` |
| II.03.C01 | `PhaseOne.CoverageClassical.cosmological_constant_from_trace` | `PhaseOne.CoverageClassical` |
| II.03.C01 | `PhaseOne.CoverageFoundations.zero_gradient_locally_constant` | `PhaseOne.CoverageFoundations` |
| II.03.C01 | `PhaseOne.CoverageFoundationsCompletion.contraction_of_scalar_times_metric` | `PhaseOne.CoverageFoundationsCompletion` |
| II.03.C02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.dust_motion` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.dust_acceleration_zero` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| II.03.C02 | `PhaseOne.dust_motion_iff` | `PhaseOne.FurtherParts` |
| II.03.C03 | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.segment_weight` | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.HorizonAndEntropicForce` |
| II.03.C03 | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.clausius_null_law` | `AbstractPhysics.Unification.GeometricStatisticalCorrespondence.HorizonAndEntropicForce` |
| II.03.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.flux_condition_iff` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.flux_profile_curvature` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.flux_profile_derivatives` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ricci_temporal_identity` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.C04 | `PhaseOne.CoverageClassical.flux_law_general_solution` | `PhaseOne.CoverageClassical` |
| II.03.C04 | `PhaseOne.CoverageClassical.flux_profile_normalized` | `PhaseOne.CoverageClassical` |
| II.03.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.sigma_flux_profile` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.sigma_flux_profile_second` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.C04 | `PhaseOne.CoverageClassicalFurther.flux_law_general_solution_on_interval` | `PhaseOne.CoverageClassicalFurther` |
| II.03.C04 | `PhaseOne.CoverageClassicalFurther.flux_profile_on_exterior` | `PhaseOne.CoverageClassicalFurther` |
| II.03.C04 | `PhaseOne.CoverageClassicalCompletion.flux_profile_general_constants` | `PhaseOne.CoverageClassicalCompletion` |
| II.03.C04 | `PhaseOne.CoverageClassicalCompletion.ricci_radial_identity` | `PhaseOne.CoverageClassicalCompletion` |
| II.03.C04 | `PhaseOne.CoverageClassicalCompletion.ricci_angular_identity` | `PhaseOne.CoverageClassicalCompletion` |
| II.03.T06 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.scale_configuration_profile` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.T06 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.scale_configuration_clock` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_reciprocal_parameter` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.03.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.effective_metric_on_graph` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| II.03.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.reduced_metric` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ForwardReduction` |
| II.03.T07 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.reciprocal_readings_interval` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.T07 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.reciprocal_scaling_invariant` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.StaticExteriorFamily` |
| II.03.T07 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.dual_reciprocal_form` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.03.T08 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.configuration_reciprocal_block` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.03.T08 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.configuration_block_changes_interval` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.03.T08 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_reciprocal_parameter` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.03.T08 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.static_density` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| II.04.T02 | `AbstractPhysics.ClassicalPhysics.Mechanics.first_variation_kinetic` | `AbstractPhysics.ClassicalPhysics.Mechanics.KineticVariation` |
| II.04.T02 | `AbstractPhysics.Unification.ScaleAndRenormalization.euler_lagrange_finite_dim` | `AbstractPhysics.Unification.ScaleAndRenormalization.ScaleAction` |
| II.04.T02 | `PhaseOne.CoverageClassicalCompletion.action_first_variation` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T02 | `PhaseOne.CoverageClassicalCompletion.lagrangian_differential_split` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T02 | `PhaseOne.CoverageClassicalCompletion.first_variation_by_parts` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T02 | `PhaseOne.CoverageClassicalCompletion.stationary_iff_euler_lagrange` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T03 | `AbstractPhysics.Unification.FurtherStatements.newtonian_lagrangian_derivatives` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.04.T03 | `AbstractPhysics.Unification.FurtherStatements.newtonian_equation` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.04.T03 | `PhaseOne.CoverageClassical.kinetic_lagrangian_gradient` | `PhaseOne.CoverageClassical` |
| II.04.T03 | `PhaseOne.CoverageClassicalCompletion.newtonian_euler_lagrange_iff` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T03 | `PhaseOne.CoverageClassicalCompletion.newtonian_stationary_iff` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T03 | `PhaseOne.CoverageClassicalRemainder.newtonian_stationary_iff_class_one` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T03 | `PhaseOne.CoverageClassicalRemainder.stationary_iff_euler_lagrange_class_one` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T03 | `PhaseOne.CoverageClassicalRemainder.first_variation_by_parts_class_one` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.legendre_differential` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.04.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.legendre_regular` | `AbstractPhysics.ClassicalPhysics.Mechanics.LegendreCorrespondence` |
| II.04.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.legendre_joint` | `AbstractPhysics.ClassicalPhysics.Mechanics.LegendreCorrespondence` |
| II.04.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamilton_iff_lagrange` | `AbstractPhysics.ClassicalPhysics.Mechanics.LegendreCorrespondence` |
| II.04.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.legendre_correspondence` | `AbstractPhysics.ClassicalPhysics.Mechanics.LegendreCorrespondence` |
| II.04.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.legendre_quadratic` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.04.T01 | `PhaseOne.CoverageClassicalCompletion.legendre_correspondence_several` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T04 | `AbstractPhysics.ClassicalPhysics.Mechanics.action_variation_identity` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.04.T04 | `PhaseOne.CoverageClassicalCompletion.pair_action_stationary_iff` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T04 | `PhaseOne.CoverageClassicalRemainder.pair_action_first_variation` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T04 | `PhaseOne.CoverageClassicalRemainder.pair_action_stationary_iff_class_one` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T05 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamilton_jacobi_gradient` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.04.T05 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamilton_jacobi_iff` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.04.T05 | `PhaseOne.CoverageClassical.hamilton_jacobi_iff_pairs` | `PhaseOne.CoverageClassical` |
| II.04.T05 | `PhaseOne.CoverageClassicalCompletion.hamilton_jacobi_chain_rule` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T05 | `PhaseOne.CoverageClassicalCompletion.hamilton_jacobi_function_of_time` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T05 | `PhaseOne.CoverageClassicalRemainder.hamilton_jacobi_chain_rule_several` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T05 | `PhaseOne.CoverageClassicalRemainder.hamilton_jacobi_gradient_several` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T05 | `PhaseOne.CoverageClassicalRemainder.graph_rate_under_flow` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.T05 | `PhaseOne.CoverageClosing.integral_curves_eqOn_interval` | `PhaseOne.CoverageClosing` |
| II.04.T05 | `PhaseOne.CoverageClosing.graph_curve_satisfies_canonical_equations` | `PhaseOne.CoverageClosing` |
| II.04.T05 | `PhaseOne.CoverageClosing.graph_carried_into_itself` | `PhaseOne.CoverageClosing` |
| II.04.X01 | `AbstractPhysics.Unification.FurtherStatements.vanishing_momentum` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.04.X01 | `AbstractPhysics.Unification.FurtherStatements.legendre_map_not_injective` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.04.X01 | `PhaseOne.CoverageClassicalCompletion.constraint_from_vanishing_momentum` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.X01 | `PhaseOne.CoverageClassicalRemainder.no_hamiltonian_for_vanishing_momentum` | `PhaseOne.CoverageClassicalRemainder` |
| II.04.X02 | `AbstractPhysics.Unification.FurtherStatements.degree_one_energy_zero` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.04.X02 | `AbstractPhysics.Unification.FurtherStatements.degree_one_momentum_direction` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.04.X02 | `PhaseOne.CoverageClassicalCompletion.degree_one_momentum` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.X02 | `PhaseOne.CoverageClassicalCompletion.degree_one_action_reparametrization` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.X02 | `PhaseOne.CoverageClassicalCompletion.degree_one_rate_not_fixed` | `PhaseOne.CoverageClassicalCompletion` |
| II.04.T06 | `AbstractPhysics.AbstractStructure.QuantumTheory.deformation_potential_lower` | `AbstractPhysics.AbstractStructure.QuantumTheory.ConfinementAndOccupationCounts` |
| II.05.P01 | `AbstractPhysics.Unification.FurtherStatements.newtonian_energy_estimate` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.05.P01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.newtonian_limit` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.NonUniformTemporalScale` |
| II.05.P01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| II.05.P01 | `AbstractPhysics.Unification.FurtherStatements.newtonian_energy_identity` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.05.P01 | `AbstractPhysics.Unification.FurtherStatements.newtonian_energy_remainder` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.05.P01 | `PhaseOne.CoverageClassicalCompletion.newtonian_energy_reading` | `PhaseOne.CoverageClassicalCompletion` |
| II.05.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamilton_equations` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T01 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamilton_iff_newton` | `AbstractPhysics.ClassicalPhysics.Mechanics.NewtonAndHamiltonHistories` |
| II.05.T01 | `PhaseOne.CoverageClassical.canonical_iff_newton` | `PhaseOne.CoverageClassical` |
| II.05.T01 | `PhaseOne.CoverageClassical.kinetic_energy_gradient` | `PhaseOne.CoverageClassical` |
| II.05.T01 | `PhaseOne.CoverageClassical.canonical_equations_pairs` | `PhaseOne.CoverageClassical` |
| II.05.T01 | `PhaseOne.CoverageClassical.rate_along_solution` | `PhaseOne.CoverageClassical` |
| II.05.T01 | `PhaseOne.CoverageClassicalFurther.hamiltonian_partial_derivatives` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T01 | `PhaseOne.CoverageClassicalFurther.canonical_iff_newton_on_interval` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T02 | `AbstractPhysics.Unification.FurtherStatements.kinetic_energy_rate` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.05.T02 | `PhaseOne.CoverageClassical.work_energy_integral` | `PhaseOne.CoverageClassical` |
| II.05.T03 | `AbstractPhysics.ClassicalPhysics.Mechanics.energy_conserved` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T03 | `PhaseOne.CoverageClassical.energy_conserved_pairs` | `PhaseOne.CoverageClassical` |
| II.05.T03 | `PhaseOne.CoverageClassical.newtonian_energy_constant` | `PhaseOne.CoverageClassical` |
| II.05.T03 | `PhaseOne.CoverageClassical.conservative_work` | `PhaseOne.CoverageClassical` |
| II.05.T03 | `PhaseOne.CoverageClassicalFurther.newtonian_energy_constant_on_interval` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T03 | `PhaseOne.CoverageClassicalFurther.newtonian_energy_constant_masses` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `AbstractPhysics.ClassicalPhysics.Mechanics.conserved_bracket` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T04 | `AbstractPhysics.ClassicalPhysics.Mechanics.conserved_product` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T04 | `PhaseOne.CoverageClassical.conserved_iff_bracket_zero` | `PhaseOne.CoverageClassical` |
| II.05.T04 | `PhaseOne.CoverageClassical.rate_along_solution` | `PhaseOne.CoverageClassical` |
| II.05.T04 | `PhaseOne.CoverageClassical.translation_invariant_forces_sum_zero` | `PhaseOne.CoverageClassical` |
| II.05.T04 | `PhaseOne.CoverageClassical.total_momentum_rate` | `PhaseOne.CoverageClassical` |
| II.05.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.moment_rate_isotropic` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.05.T04 | `PhaseOne.CoverageClassicalFurther.conserved_iff_bracket_zero_time_dependent` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `PhaseOne.CoverageClassicalFurther.function_of_differences_translation_invariant` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `PhaseOne.CoverageClassicalFurther.total_momentum_constant` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `PhaseOne.CoverageClassicalFurther.function_of_distances_rotation_invariant` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `PhaseOne.CoverageClassicalFurther.rotation_invariant_moments_sum_zero` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `PhaseOne.CoverageClassicalFurther.angular_momentum_constant` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T04 | `PhaseOne.CoverageClassicalCompletion.conserved_bracket_class_two` | `PhaseOne.CoverageClassicalCompletion` |
| II.05.T04 | `PhaseOne.CoverageClassicalCompletion.conserved_product_class_two` | `PhaseOne.CoverageClassicalCompletion` |
| II.05.T04 | `PhaseOne.CoverageClassicalRemainder.bracket_is_rate_along_solution` | `PhaseOne.CoverageClassicalRemainder` |
| II.05.T04 | `PhaseOne.CoverageClassicalRemainder.conserved_iff_coordinate_bracket_zero` | `PhaseOne.CoverageClassicalRemainder` |
| II.05.T04 | `PhaseOne.CoverageClassicalRemainder.bracket_and_product_conserved_along_solutions` | `PhaseOne.CoverageClassicalRemainder` |
| II.05.T04 | `PhaseOne.CoverageClosing.timeBracket` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.totalRate` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.timeBracket_differentiable` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.conserved_bracket_time_dependent` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.conserved_product_time_dependent` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.IsTimeCanonicalSolution` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.total_rate_along_solution` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.conserved_iff_total_rate_zero` | `PhaseOne.CoverageClosing` |
| II.05.T04 | `PhaseOne.CoverageClosing.bracket_and_product_conserved_time_dependent` | `PhaseOne.CoverageClosing` |
| II.05.T05 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamiltonian_divergence_free` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T05 | `AbstractPhysics.AbstractStructure.Dynamics.liouville_formula` | `AbstractPhysics.AbstractStructure.Dynamics.DeterminantOfLift` |
| II.05.T05 | `PhaseOne.CoverageClassical.hamiltonian_flow_divergence_free` | `PhaseOne.CoverageClassical` |
| II.05.T05 | `PhaseOne.CoverageClassical.hamiltonian_divergence_free_pairs` | `PhaseOne.CoverageClassical` |
| II.05.T05 | `PhaseOne.CoverageClassicalRemainder.density_carried_by_flow` | `PhaseOne.CoverageClassicalRemainder` |
| II.05.T05 | `PhaseOne.CoverageClassicalRemainder.integral_of_density_constant` | `PhaseOne.CoverageClassicalRemainder` |
| II.05.X01 | `AbstractPhysics.Unification.FurtherStatements.damped_energy_rate` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.05.X01 | `AbstractPhysics.Unification.FurtherStatements.damping_term_nonpos` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.05.X01 | `PhaseOne.CoverageClassical.damped_total_energy_rate` | `PhaseOne.CoverageClassical` |
| II.05.X01 | `PhaseOne.CoverageClassical.damped_work_closed_history` | `PhaseOne.CoverageClassical` |
| II.05.X01 | `PhaseOne.CoverageClassicalFurther.damped_force_has_no_potential` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T06 | `AbstractPhysics.AbstractStructure.Action.crossMat_sq` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| II.05.T06 | `AbstractPhysics.AbstractStructure.Action.crossMat_sq_apply_axis` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| II.05.T06 | `AbstractPhysics.AbstractStructure.Action.crossMat_sq_trace` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| II.05.T06 | `AbstractPhysics.AbstractStructure.Action.crossMat_bracket` | `AbstractPhysics.AbstractStructure.Action.RotationAlgebra` |
| II.05.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.deformation_second_rate` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DeformationRatesAndVariation` |
| II.05.T06 | `PhaseOne.CoverageClassical.frame_metric_rate` | `PhaseOne.CoverageClassical` |
| II.05.T06 | `PhaseOne.CoverageClassical.lengths_kept_iff_skew` | `PhaseOne.CoverageClassical` |
| II.05.T06 | `PhaseOne.CoverageClassical.frame_second_rate` | `PhaseOne.CoverageClassical` |
| II.05.T06 | `PhaseOne.CoverageClassical.skew_symmetric_split` | `PhaseOne.CoverageClassical` |
| II.05.T06 | `PhaseOne.CoverageClassical.turning_square_on_perpendicular` | `PhaseOne.CoverageClassical` |
| II.05.T06 | `PhaseOne.CoverageClassicalFurther.skew_family_rate_skew` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T06 | `PhaseOne.CoverageClassicalFurther.skew_square_symmetric` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T06 | `PhaseOne.CoverageClassicalFurther.turning_square_eigenvalue_double` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T06 | `PhaseOne.CoverageClassicalFurther.frame_lengths_constant` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T06 | `PhaseOne.CoverageClassicalFurther.frame_second_rate_local` | `PhaseOne.CoverageClassicalFurther` |
| II.05.T07 | `AbstractPhysics.ClassicalPhysics.Mechanics.rigid_body_momentum` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T07 | `AbstractPhysics.ClassicalPhysics.Mechanics.rigid_body_energy` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T07 | `AbstractPhysics.ClassicalPhysics.Mechanics.rigid_body_energy_rate` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.05.T07 | `PhaseOne.CoverageClassical.rigid_body_constants` | `PhaseOne.CoverageClassical` |
| II.05.T07 | `PhaseOne.CoverageClassicalFurther.rigid_body_constants_on_interval` | `PhaseOne.CoverageClassicalFurther` |
| II.05.P02 | `AbstractPhysics.ClassicalPhysics.Mechanics.newton_solution` | `AbstractPhysics.ClassicalPhysics.Mechanics.NewtonAndHamiltonHistories` |
| II.05.P02 | `AbstractPhysics.ClassicalPhysics.Mechanics.newton_nonsolution` | `AbstractPhysics.ClassicalPhysics.Mechanics.NewtonAndHamiltonHistories` |
| II.05.P02 | `PhaseOne.CoverageClassicalFurther.newton_actions_distinct` | `PhaseOne.CoverageClassicalFurther` |
| II.05.C01 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.advance_general_eccentricity` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ExactStaticStateAndBalances` |
| II.05.C01 | `PhaseOne.CoverageClassicalCompletion.orbit_equation_from_normalization` | `PhaseOne.CoverageClassicalCompletion` |
| II.05.C01 | `PhaseOne.CoverageClassicalCompletion.orbit_equation_at_turning_point` | `PhaseOne.CoverageClassicalCompletion` |
| II.05.C01 | `PhaseOne.CoverageClassicalCompletion.orbit_equation_linearization` | `PhaseOne.CoverageClassicalCompletion` |
| II.05.C01 | `PhaseOne.CoverageClassicalCompletion.advance_first_order` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.div_fieldB` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations` |
| II.06.T02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.curl_fieldE` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations` |
| II.06.T02 | `AbstractPhysics.AbstractStructure.Dynamics.potential_closed` | `AbstractPhysics.AbstractStructure.Dynamics.FieldIdentities` |
| II.06.T02 | `PhaseOne.CoverageClassical.magnetic_divergence_zero` | `PhaseOne.CoverageClassical` |
| II.06.T02 | `PhaseOne.CoverageClassical.faraday_identity` | `PhaseOne.CoverageClassical` |
| II.06.T03 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.genX_representation` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations` |
| II.06.T03 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.genY_representation` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations` |
| II.06.T03 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.fields_representation` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations` |
| II.06.T03 | `PhaseOne.CoverageClassical.representation_freedom` | `PhaseOne.CoverageClassical` |
| II.06.T03 | `PhaseOne.CoverageClassicalCompletion.lagrangian_change_under_representation` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T03 | `PhaseOne.CoverageClassicalCompletion.functional_change_under_representation` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T03 | `PhaseOne.CoverageClassicalCompletion.functional_unchanged_iff_continuity` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T03 | `PhaseOne.CoverageClassicalRemainder.functional_change_on_box` | `PhaseOne.CoverageClassicalRemainder` |
| II.06.T03 | `PhaseOne.CoverageClassicalRemainder.functional_change_on_box_vanishing_boundary` | `PhaseOne.CoverageClassicalRemainder` |
| II.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.density_expansion` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEnergy` |
| II.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.firstVariationGeneral_eq` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorVariation` |
| II.06.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.stationary_iff` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorVariation` |
| II.06.T04 | `PhaseOne.CoverageClassicalCompletion.generatorX_variation` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T04 | `PhaseOne.CoverageClassicalCompletion.fieldCurl_variation` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T04 | `PhaseOne.CoverageClassicalCompletion.integralZero_curl_pairing` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T04 | `PhaseOne.CoverageClassicalCompletion.field_first_variation` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T04 | `PhaseOne.CoverageClassicalCompletion.continuous_eq_zero_of_integral_mul_eq_zero` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T04 | `PhaseOne.CoverageClassicalCompletion.field_stationary_iff` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.C01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.first_field_equation` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEquations` |
| II.06.C01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.fourth_field_equation` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEquations` |
| II.06.C01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.four_equations` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEquations` |
| II.06.C01 | `PhaseOne.CoverageClassical.maxwell_form` | `PhaseOne.CoverageClassical` |
| II.06.C01 | `PhaseOne.CoverageClassicalCompletion.stationary_pair_maxwell_form` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.T01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.continuity` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEquations` |
| II.06.T01 | `AbstractPhysics.AbstractStructure.Dynamics.source_conserved` | `AbstractPhysics.AbstractStructure.Dynamics.FieldIdentities` |
| II.06.T01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.interval_continuity` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.Continuity` |
| II.06.T01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.chain_continuity` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.Continuity` |
| II.06.T01 | `PhaseOne.CoverageClassical.continuity_of_sources` | `PhaseOne.CoverageClassical` |
| II.06.T01 | `PhaseOne.CoverageClassicalFurther.continuity_of_sources_class_two` | `PhaseOne.CoverageClassicalFurther` |
| II.06.C02 | `SDGTEM.wave_equation_E` | `SDGTEM.Field.Waves` |
| II.06.C02 | `SDGTEM.wave_equation_B` | `SDGTEM.Field.Waves` |
| II.06.C02 | `SDGTEM.dispersion` | `SDGTEM.Field.Waves` |
| II.06.C02 | `SDGTEM.nonzero_amplitude_dispersion` | `SDGTEM.Field.Waves` |
| II.06.C02 | `SDGTEM.planeWave_amplitudes` | `SDGTEM.Field.Waves` |
| II.06.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.epsS_mul_kappa` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEquations` |
| II.06.C02 | `SDGTEM.free_transverse_solves` | `SDGTEM.Field.Waves` |
| II.06.C02 | `SDGTEM.free_scalar` | `SDGTEM.Field.Waves` |
| II.06.C02 | `SDGTEM.transverse_fields` | `SDGTEM.Field.Waves` |
| II.06.C02 | `PhaseOne.CoverageClassical.wave_equations_generator` | `PhaseOne.CoverageClassical` |
| II.06.C02 | `PhaseOne.CoverageClassical.wave_equations_fields` | `PhaseOne.CoverageClassical` |
| II.06.C02 | `PhaseOne.CoverageClassicalFurther.wave_equations_of_maxwell_form` | `PhaseOne.CoverageClassicalFurther` |
| II.06.C02 | `PhaseOne.CoverageClassicalFurther.wave_equations_fields_class_two` | `PhaseOne.CoverageClassicalFurther` |
| II.06.C02 | `PhaseOne.CoverageClassicalCompletion.plane_wave_equations_iff_amplitudes` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.C02 | `PhaseOne.CoverageClassicalCompletion.plane_wave_exists_iff` | `PhaseOne.CoverageClassicalCompletion` |
| II.06.C02 | `PhaseOne.CoverageClassicalRemainder.phased_wave_equations_iff_amplitudes` | `PhaseOne.CoverageClassicalRemainder` |
| II.06.C02 | `PhaseOne.CoverageClassicalRemainder.phased_wave_exists_iff` | `PhaseOne.CoverageClassicalRemainder` |
| II.06.T05 | `SDGTEM.sourced_vector_equation` | `SDGTEM.Radiation.Retarded` |
| II.06.T05 | `SDGTEM.sourced_scalar_equation` | `SDGTEM.Radiation.Retarded` |
| II.06.T05 | `PhaseOne.CoverageClassical.sourced_wave_equations` | `PhaseOne.CoverageClassical` |
| II.06.T06 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEnergy` |
| II.06.T06 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_flux` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEnergy` |
| II.06.T06 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_flux_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.06.T06 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_balance_with_sources` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.06.T06 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.kinetic_density` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEnergy` |
| II.06.T06 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.distortion_density` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldEnergy` |
| II.06.T06 | `PhaseOne.CoverageClassical.energy_balance_fields` | `PhaseOne.CoverageClassical` |
| II.06.T06 | `PhaseOne.CoverageClassical.energyDensity_nonneg` | `PhaseOne.CoverageClassical` |
| II.07.T01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.lagrange_expression` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.ForceLaw` |
| II.07.T01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.lorentz_form` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.ForceLaw` |
| II.07.T01 | `PhaseOne.CoverageClassical.rate_along_history` | `PhaseOne.CoverageClassical` |
| II.07.T01 | `PhaseOne.CoverageClassical.force_law_along_history` | `PhaseOne.CoverageClassical` |
| II.07.T01 | `PhaseOne.CoverageClassical.kinetic_lagrangian_gradient` | `PhaseOne.CoverageClassical` |
| II.07.T01 | `PhaseOne.CoverageClassicalFurther.coupling_rate_derivative` | `PhaseOne.CoverageClassicalFurther` |
| II.07.T01 | `PhaseOne.CoverageClassicalFurther.coupling_place_derivative` | `PhaseOne.CoverageClassicalFurther` |
| II.07.T01 | `PhaseOne.CoverageClassicalFurther.euler_lagrange_iff_force_law` | `PhaseOne.CoverageClassicalFurther` |
| II.07.T01 | `PhaseOne.CoverageClassicalFurther.kinetic_lagrangian_partial_derivatives` | `PhaseOne.CoverageClassicalFurther` |
| II.07.T01 | `PhaseOne.CoverageClassicalFurther.euler_lagrange_kinetic_iff_force_law` | `PhaseOne.CoverageClassicalFurther` |
| II.07.T02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.lorentz_power` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.particle_energy_rate` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T02 | `AbstractPhysics.Unification.FurtherStatements.kinetic_energy_rate` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.07.T02 | `PhaseOne.CoverageClassical.charged_particle_kinetic_rate` | `PhaseOne.CoverageClassical` |
| II.07.T03 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.momentum_density_rate` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T03 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.stress_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T03 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.momentum_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldMomentum` |
| II.07.T03 | `PhaseOne.CoverageClassical.momentum_balance_fields` | `PhaseOne.CoverageClassical` |
| II.07.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.lorentz_power` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.particle_energy_rate` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T04 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.particle_total_energy_rate` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.T04 | `PhaseOne.CoverageClassicalCompletion.extended_charge_continuity` | `PhaseOne.CoverageClassicalCompletion` |
| II.07.T04 | `PhaseOne.CoverageClassicalCompletion.extended_charges_continuity` | `PhaseOne.CoverageClassicalCompletion` |
| II.07.T04 | `PhaseOne.CoverageClassicalRemainder.point_charges_continuity_weak` | `PhaseOne.CoverageClassicalRemainder` |
| II.07.X01 | `AbstractPhysics.Unification.FurtherStatements.gaussian_charge_energy` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| II.07.X01 | `AbstractPhysics.Unification.FurtherStatements.gaussian_charge_energy_unbounded` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| II.07.C01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.wave_number_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.ChargedWaveBalance` |
| II.07.C01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.wave_energy_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.ChargedWaveBalance` |
| II.07.C01 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.wave_momentum_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.ChargedWaveBalance` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_balance_with_sources` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.momentum_balance_background` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.stress_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.scalar_stress_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.joint_momentum_balance` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.joint_balance_light_scalar` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ExactStaticStateAndBalances` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.energy_flux_divergence` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `AbstractPhysics.ClassicalPhysics.Electromagnetism.momentum_density_rate` | `AbstractPhysics.ClassicalPhysics.Electromagnetism.FieldAndMatterBalance` |
| II.07.C02 | `PhaseOne.CoverageClassicalRemainder.field_energy_density_rate` | `PhaseOne.CoverageClassicalRemainder` |
| II.07.C02 | `PhaseOne.CoverageClassicalRemainder.coefficient_rates_through_states` | `PhaseOne.CoverageClassicalRemainder` |
| II.07.C02 | `PhaseOne.CoverageClassicalRemainder.scalar_stress_product_rule` | `PhaseOne.CoverageClassicalRemainder` |
| II.07.C02 | `PhaseOne.CoverageClassicalRemainder.scalar_energy_rates` | `PhaseOne.CoverageClassicalRemainder` |
| II.07.C02 | `PhaseOne.CoverageClosing.field_energy_balance_of_functions` | `PhaseOne.CoverageClosing` |
| II.07.C02 | `PhaseOne.CoverageClosing.field_momentum_balance_of_functions` | `PhaseOne.CoverageClosing` |
| II.07.C02 | `PhaseOne.CoverageClosing.scalar_mixed_derivatives` | `PhaseOne.CoverageClosing` |
| II.07.C02 | `PhaseOne.CoverageClosing.scalar_balances_of_function` | `PhaseOne.CoverageClosing` |
| II.07.C02 | `PhaseOne.CoverageClosing.joint_energy_balance_of_functions` | `PhaseOne.CoverageClosing` |
| II.07.C02 | `PhaseOne.CoverageClosing.joint_momentum_balance_of_functions` | `PhaseOne.CoverageClosing` |
| II.08.T02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.liouville_solution` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.LiouvilleAndOpenPopulations` |
| II.08.T02 | `AbstractPhysics.ClassicalPhysics.Mechanics.hamiltonian_divergence_free` | `AbstractPhysics.ClassicalPhysics.Mechanics.CanonicalMechanics` |
| II.08.T02 | `PhaseOne.CoverageClassicalRemainder.density_carried_by_flow` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.T02 | `PhaseOne.CoverageClassicalRemainder.integral_of_density_constant` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_sum_sum` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.gram_nonneg` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_mean_orthogonal` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.centred_mean_tendsto_iff` | `AbstractPhysics.AbstractStructure.Statistics.Concentration` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_mean_identical` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.centred_mean_sq` | `AbstractPhysics.AbstractStructure.Statistics.Concentration` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_self_im` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| II.08.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.centred_mean_sq_re` | `AbstractPhysics.AbstractStructure.Statistics.Concentration` |
| II.08.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_maximizes_entropy` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.GibbsMaximum` |
| II.08.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_maximizer_unique` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.GibbsMaximum` |
| II.08.C01 | `AbstractPhysics.Unification.FurtherStatements.reservoir_gibbs_inequality` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.08.C01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.beta_of_mean_energy` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.08.C01 | `PhaseOne.CoverageClassical.gibbs_maximizer_unique_with_zeros` | `PhaseOne.CoverageClassical` |
| II.08.C01 | `PhaseOne.CoverageClassical.exists_beta_of_mean_energy` | `PhaseOne.CoverageClassical` |
| II.08.C01 | `PhaseOne.CoverageClassical.existsUnique_beta_of_mean_energy` | `PhaseOne.CoverageClassical` |
| II.08.X01 | `AbstractPhysics.Unification.FurtherStatements.uniform_maximizes_entropy` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.08.X01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_maximizes_entropy` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.GibbsMaximum` |
| II.08.X01 | `AbstractPhysics.Unification.FurtherStatements.uniform_entropy` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.08.X01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_maximizer_unique` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.GibbsMaximum` |
| II.08.X01 | `AbstractPhysics.Unification.FurtherStatements.reservoir_gibbs_inequality` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.08.X01 | `PhaseOne.entropy_max_uniform` | `PhaseOne.TimeAverage` |
| II.08.X01 | `PhaseOne.CoverageClassical.gibbs_maximizer_unique_with_zeros` | `PhaseOne.CoverageClassical` |
| II.08.X01 | `PhaseOne.CoverageClassical.existsUnique_beta_of_mean_energy` | `PhaseOne.CoverageClassical` |
| II.08.X01 | `PhaseOne.CoverageClassicalFurther.weights_are_state` | `PhaseOne.CoverageClassicalFurther` |
| II.08.T01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.partition_deriv` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.PartitionDerivatives` |
| II.08.T01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.mean_energy_from_log_partition` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.PartitionDerivatives` |
| II.08.T01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.variance_from_mean_energy` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.PartitionDerivatives` |
| II.08.T01 | `AbstractPhysics.AbstractStructure.Statistics.moment_deriv` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| II.08.T01 | `AbstractPhysics.AbstractStructure.Statistics.finite_levels_assembled` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| II.08.T01 | `PhaseOne.log_partition_second_derivative` | `PhaseOne.FurtherParts` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_level_relaxation` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_level_relaxation_tendsto` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_eq_zero_iff` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_ratio` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_rate` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.split` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.antisymmetric_sum_half` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `PhaseOne.CoverageClassical.gibbs_weights_stationary` | `PhaseOne.CoverageClassical` |
| II.08.C02 | `PhaseOne.CoverageClassical.entropy_production_displayed_form` | `PhaseOne.CoverageClassical` |
| II.08.C02 | `PhaseOne.CoverageClassical.two_level_solution_unique` | `PhaseOne.CoverageClassical` |
| II.08.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.positivity_kept'` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C02 | `PhaseOne.CoverageClassicalFurther.detailed_balance_log_form` | `PhaseOne.CoverageClassicalFurther` |
| II.08.C02 | `PhaseOne.CoverageClassicalFurther.two_level_solution_unique_from_start` | `PhaseOne.CoverageClassicalFurther` |
| II.08.C02 | `PhaseOne.CoverageQuantumFurther.currents_vanish_at_equilibrium` | `PhaseOne.CoverageQuantumFurther` |
| II.08.C02 | `PhaseOne.CoverageClassical.relative_entropy_rate` | `PhaseOne.CoverageClassical` |
| II.08.C02 | `PhaseOne.CoverageQuantumFurther.population_entropy_production` | `PhaseOne.CoverageQuantumFurther` |
| II.08.C02 | `PhaseOne.CoverageClassicalCompletion.weights_stay_nonneg` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C02 | `PhaseOne.CoverageClassicalCompletion.weights_positive_after_start` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C02 | `PhaseOne.CoverageClassicalCompletion.solutions_converge_to_gibbs` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C03 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_level_heat_current` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C03 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_level_contact` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.08.C03 | `PhaseOne.CoverageClassical.two_level_heat_currents_opposite` | `PhaseOne.CoverageClassical` |
| II.08.C03 | `PhaseOne.CoverageClassicalCompletion.two_level_conductance` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C04 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.stationary_unique_ends` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.StationaryStates` |
| II.08.C04 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.stationary_unique_graph` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.StationaryStates` |
| II.08.C04 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.deviation_decays` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.StationaryStates` |
| II.08.C04 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.chain_bound` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.StationaryStates` |
| II.08.C04 | `PhaseOne.CoverageClassical.linear_profile_stationary` | `PhaseOne.CoverageClassical` |
| II.08.C04 | `PhaseOne.CoverageClassicalCompletion.mean_square_place_rate` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C04 | `PhaseOne.CoverageClassicalRemainder.chain_dirichlet_bound` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C04 | `PhaseOne.CoverageClassicalRemainder.chain_deviation_decays` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C04 | `PhaseOne.CoverageClassicalRemainder.mean_derivative_is_sum_of_rates` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C04 | `PhaseOne.CoverageClassicalRemainder.mean_square_place_derivative` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C04 | `PhaseOne.CoverageClassicalRemainder.mean_square_place_rate_three_directions` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.mobility_general_split` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Mobility` |
| II.08.C05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.mobility_eq_beta_D` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Mobility` |
| II.08.C05 | `PhaseOne.CoverageClassicalCompletion.mean_place_rate_summable` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C05 | `PhaseOne.CoverageClassicalRemainder.mean_place_derivative` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C05 | `PhaseOne.CoverageClassicalRemainder.link_current_uniform_occupation` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.collision_weak_form` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions` |
| II.08.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.collision_keeps` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions` |
| II.08.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.h_theorem` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions` |
| II.08.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.h_equality` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions` |
| II.08.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.equilibrium_unique` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions` |
| II.08.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.stationary_of_products_equal` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.Collisions` |
| II.08.C06 | `PhaseOne.CoverageClassical.h_functional_rate` | `PhaseOne.CoverageClassical` |
| II.08.C06 | `PhaseOne.CoverageClassicalCompletion.zero_rate_iff_equilibrium_form` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C06 | `PhaseOne.CoverageClassicalCompletion.zero_rate_iff_stationary` | `PhaseOne.CoverageClassicalCompletion` |
| II.08.C07 | `AbstractPhysics.Unification.FurtherStatements.reversal_generator` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| II.08.C07 | `AbstractPhysics.Unification.FurtherStatements.reversal_moments` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| II.08.C07 | `AbstractPhysics.Unification.FurtherStatements.reversal_late_rate` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| II.08.C07 | `PhaseOne.CoverageClassicalRemainder.reversal_process_moment_rates` | `PhaseOne.CoverageClassicalRemainder` |
| II.08.C07 | `PhaseOne.CoverageClassicalRemainder.mean_derivative_is_sum_of_rates` | `PhaseOne.CoverageClassicalRemainder` |
| II.09.T01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.energy_differential_split` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EnergyDifferential` |
| II.09.T01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.heat_term_is_T_dS` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EnergyDifferential` |
| II.09.T01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_entropy_rate` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates` |
| II.09.T01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_energy_rate` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates` |
| II.09.T01 | `PhaseOne.rates_sum_zero` | `PhaseOne.FurtherParts` |
| II.09.T02 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_free_energy` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EntropicResponse` |
| II.09.T02 | `SDGTG.log_partition_rate` | `SDGTG.Static.DeformationAndStatistics` |
| II.09.T02 | `PhaseOne.CoverageClassical.gibbs_entropy_eq` | `PhaseOne.CoverageClassical` |
| II.09.T02 | `PhaseOne.CoverageClassical.free_energy_temperature_derivative` | `PhaseOne.CoverageClassical` |
| II.09.T02 | `PhaseOne.CoverageClassicalFurther.free_energy_total_differential` | `PhaseOne.CoverageClassicalFurther` |
| II.09.T03 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_energy_rate` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates` |
| II.09.T03 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_entropy_rate` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.GibbsRates` |
| II.09.T03 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_entropy_response` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EntropicResponse` |
| II.09.T03 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_entropic_force` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EntropicResponse` |
| II.09.T03 | `AbstractPhysics.AbstractStructure.Statistics.finite_levels_assembled` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| II.09.T03 | `AbstractPhysics.AbstractStructure.Statistics.variance_pos` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| II.09.T03 | `PhaseOne.CoverageClassical.temperature_derivative` | `PhaseOne.CoverageClassical` |
| II.09.T03 | `PhaseOne.log_partition_second_derivative` | `PhaseOne.FurtherParts` |
| II.09.T03 | `PhaseOne.CoverageClassicalCompletion.gibbs_entropy_parameter_derivative` | `PhaseOne.CoverageClassicalCompletion` |
| II.09.T03 | `PhaseOne.CoverageClassicalCompletion.heat_capacity_is_variance` | `PhaseOne.CoverageClassicalCompletion` |
| II.09.T03 | `PhaseOne.CoverageClassicalCompletion.entropy_temperature_derivative` | `PhaseOne.CoverageClassicalCompletion` |
| II.09.T03 | `PhaseOne.CoverageClassicalRemainder.entropic_force_of_levels` | `PhaseOne.CoverageClassicalRemainder` |
| II.09.T04 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.mean_energy_strictAnti` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.09.T04 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.beta_of_mean_energy` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.09.X01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.thermal_reading_not_injective` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.09.X01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.thermal_reading_no_evolution` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.09.X01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.gibbs_reading_induces_evolution` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.09.X01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.beta_of_mean_energy` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| II.10.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.stationary_no_heat_iff` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.stationary_heat_direction` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_level_contact` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.stationary_total` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C01 | `PhaseOne.CoverageClassicalCompletion.stationary_weights_positive` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C01 | `PhaseOne.CoverageClassicalCompletion.two_reservoirs_stationary_state` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C01 | `PhaseOne.CoverageClassicalCompletion.stationary_state_exists` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C02 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reduced_kernel_detailed_balance` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C02 | `PhaseOne.CoverageClassicalCompletion.contact_of_two_systems` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C02 | `PhaseOne.CoverageClassicalCompletion.equal_parameter_equivalence` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.T01 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.energy_differential_split` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.EnergyDifferential` |
| II.10.T01 | `AbstractPhysics.Unification.FurtherStatements.heat_rate_several_reservoirs` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C03 | `AbstractPhysics.Unification.FurtherStatements.joint_step_keeps_mean_energy` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C03 | `AbstractPhysics.Unification.FurtherStatements.joint_step_balance` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C03 | `PhaseOne.CoverageClassical.joint_mean_energy_split` | `PhaseOne.CoverageClassical` |
| II.10.C04 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.work_lower_bound` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C04 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.no_work_at_one_temperature` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C05 | `AbstractPhysics.Unification.FurtherStatements.joint_step_entropy_heat_of_matrix` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C05 | `AbstractPhysics.Unification.FurtherStatements.work_bound_of_heat_bound` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C05 | `AbstractPhysics.Unification.FurtherStatements.entropy_subadditive` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C05 | `AbstractPhysics.Unification.FurtherStatements.reservoir_gibbs_inequality` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C05 | `AbstractPhysics.Unification.FurtherStatements.entropy_of_product` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.C05 | `PhaseOne.CoverageClassicalCompletion.work_bound_with_quanta` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.T02 | `AbstractPhysics.AbstractStructure.Statistics.doubly_stochastic_entropy` | `AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy` |
| II.10.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_reservoir_entropy_production_nonneg` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_eq_zero_iff` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_ratio` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_rate` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.C06 | `ArithmeticTensor.Coverage.zero_production_iff_gibbs` | `ArithmeticTensor.Coverage` |
| II.10.C06 | `PhaseOne.CoverageClassicalFurther.detailed_balance_log_form` | `PhaseOne.CoverageClassicalFurther` |
| II.10.C06 | `PhaseOne.CoverageClassicalCompletion.entropy_production_nonneg_reservoirs` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C06 | `PhaseOne.CoverageClassicalCompletion.entropy_production_nonneg_moving_levels` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C07 | `AbstractPhysics.Unification.FurtherStatements.joint_step_entropy_heat_of_matrix` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.X01 | `AbstractPhysics.AbstractStructure.Statistics.doubly_stochastic_entropy` | `AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy` |
| II.10.X01 | `AbstractPhysics.AbstractStructure.Statistics.entropy_permutation_invariant` | `AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy` |
| II.10.X01 | `AbstractPhysics.AbstractStructure.Statistics.shannon_point_mass` | `AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy` |
| II.10.X01 | `AbstractPhysics.Unification.FurtherStatements.uniform_entropy` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| II.10.X01 | `PhaseOne.CoverageClassicalCompletion.mixture_of_permutations_is_step` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.X01 | `PhaseOne.CoverageClassicalCompletion.uniform_step_point_to_equal` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.X01 | `PhaseOne.CoverageClassicalCompletion.flow_induces_step` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.X01 | `PhaseOne.CoverageClassicalRemainder.uniform_step_is_mean_of_cyclic` | `PhaseOne.CoverageClassicalRemainder` |
| II.10.X01 | `PhaseOne.CoverageClassicalRemainder.step_is_mixture_of_permutations` | `PhaseOne.CoverageClassicalRemainder` |
| II.10.X01 | `PhaseOne.CoverageClassicalRemainder.weights_after_flow` | `PhaseOne.CoverageClassicalRemainder` |
| II.10.X01 | `PhaseOne.CoverageClassicalRemainder.integral_of_density_constant` | `PhaseOne.CoverageClassicalRemainder` |
| II.10.T03 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.excited_weight_vanishes` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| II.10.T03 | `PhaseOne.CoverageClassical.excited_weight_le` | `PhaseOne.CoverageClassical` |
| II.10.T03 | `PhaseOne.CoverageClassical.gibbs_entropy_tendsto_log_multiplicity` | `PhaseOne.CoverageClassical` |
| II.10.T03 | `PhaseOne.CoverageClassicalFurther.excited_weight_tendsto_zero` | `PhaseOne.CoverageClassicalFurther` |
| II.10.C08 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.weights_stay_bounded_below` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C08 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.lowest_level_not_reached` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C08 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.upper_levels_keep_weight` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C08 | `PhaseOne.CoverageClassical.system_weights_stay_positive` | `PhaseOne.CoverageClassical` |
| II.10.C08 | `PhaseOne.CoverageClassicalFurther.system_weights_stay_positive_any_reservoirs` | `PhaseOne.CoverageClassicalFurther` |
| II.10.C08 | `PhaseOne.CoverageClassicalFurther.lowest_level_not_reached_by_steps` | `PhaseOne.CoverageClassicalFurther` |
| II.10.C09 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.reservoir_spread_bound` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C09 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.upper_levels_keep_weight` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.LowTemperature` |
| II.10.C09 | `PhaseOne.CoverageClassicalCompletion.weight_above_lowest_after_step` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C09 | `PhaseOne.CoverageClassicalCompletion.reservoir_spread_needed` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C10 | `AbstractPhysics.Unification.FurtherStatements.gibbs_entropy_gt_log_ground` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| II.10.C10 | `PhaseOne.CoverageClassical.gibbs_entropy_tendsto_log_multiplicity` | `PhaseOne.CoverageClassical` |
| II.10.C10 | `PhaseOne.CoverageClassicalCompletion.gibbsEntropy_in_temperature` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C10 | `PhaseOne.CoverageClassicalCompletion.gibbsEntropy_values` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C10 | `PhaseOne.CoverageClassicalCompletion.constant_entropy_change_same_multiplicity` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C10 | `PhaseOne.CoverageClassicalCompletion.constant_entropy_change_reaches_limit` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C10 | `PhaseOne.CoverageClassicalCompletion.limit_reached_iff_multiplicity_increases` | `PhaseOne.CoverageClassicalCompletion` |
| II.10.C10 | `PhaseOne.CoverageClassicalCompletion.unattainability_iff_common_limiting_entropy` | `PhaseOne.CoverageClassicalCompletion` |
| II.11.P01 | `PhaseOne.CoverageClassical.electromagnetic_constant_not_fixed` | `PhaseOne.CoverageClassical` |
