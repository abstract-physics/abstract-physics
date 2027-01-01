# Abstract Physics I: Foundations

*Paper I of the series Abstract Physics.*

**Zhoumin Xie**

## Abstract

Abstract Physics is a physical theory that starts from actions, not from particles, fields or a given spacetime. It rests on two principles. By the first, two distinct actions on one object have equivalent outcomes, $AG\doteq BG$ with $A\neq B$; by the second, an action on an element together with an action on its self-composition equals a source, $\mathcal L(X)+\mathcal R(X^2)=K$. One differentiation joins them: with the product rule, $\nabla G=BG$ implies $\nabla^2G=(DB+B^2)\,G$, and a given source $K$ makes $DB+B^2=K$ an instance of the second. A closed response is locally the differential of an action functional, and under stated symmetries the second principle is the stationarity of such a functional. One direction of time, three of space and one of scale are selected, each under one stated condition. Any two pairs of a positive clock rate and a positive definite spatial metric, prescribed on one domain, are the reductions of one geometry on time, space and scale to two values of the scale. A coarser description has an evolution of its own exactly when equal readings stay equal. Statistical moments, quantum labels and the weights of outcomes are constructed in an algebra with a state on it, a chosen realization. Every theorem and proposition of the paper is verified in Lean 4, six of them in part. The theory was conceived by the author and developed with the assistance of an AI system.

## Principles of Abstract Physics

### Subject of the theory

Abstract Physics (AP) is a physical theory whose primitive concept is the action. It presupposes neither particles nor fields nor a spacetime. An action is applied to an object and has an outcome. Time, space, scale, fields and states, with their equations, are obtained from relations between actions, each in a mathematical representation that is stated where it is used. The theory is applied to mechanics, kinematics and gravitation, electromagnetism, thermodynamics and statistics, quantum mechanics and quantum fields.

### Basic concepts

1. *Action, object, outcome.* An action $A$ is an operation that is applied to an object $G$ and gives an outcome $AG$. One element may be an action in one relation and an object in another. No time, space, derivative or linearity is presupposed. The word does not denote the action functional $S$ of mechanics.
2. *Reading.* A reading is a map that assigns a value to an outcome; the value is also called the reading.
3. *Abstract equality.* The sign $\doteq$ denotes the abstract equality action. $AG\doteq BG$ states that the comparison of the two outcomes gives zero, and zero is here itself an action, not a fixed number. Where actions can be subtracted it reads $(A-B)\,G=0\,G$, with $0$ the zero action. The outcomes themselves may be compared, or a declared reading of them, and the rule of comparison may itself change (chapter 20).
4. *Self-composition.* Where elements can be composed with one another, $X^2$ denotes the composition of an element $X$ with itself.
5. *Source.* A source $K$ is the term of an equation that is given, by itself or by a law, independently of the solution.
6. *Realization.* A realization is a mathematical representation of actions together with its physical interpretation. Derivatives, algebras, metrics and states belong to realizations.
7. *Scale.* Scale is a direction beside time and space; its coordinate $s$ labels the state of scale of a structure. A configuration of scale is a function $s=f(t,x)$ of time and place.

### The two principles

**Principle 1 (Abstract Equivalence Equation).** *Two distinct actions on one object have equivalent outcomes:*

$$AG\doteq BG,\qquad A\neq B .\tag{1}$$

Here $A$ and $B$ are actions and $G$ is an object. The principle is asserted for the objects of a class that is specified independently of it.

**Principle 2 (Abstract Generative Equation).** *An action on an element together with an action on its self-composition equals a source:*

$$\mathcal L(X)+\mathcal R(X^2)=K .\tag{2}$$

Here $X$ is an element, $\mathcal L$ and $\mathcal R$ are actions on $X$ and on $X^2$, and $K$ is a source. The equation has content only where $K$, or a law for it, is given independently of the solution.

The two principles are postulated. They are independent: in general neither is derived from the other. In the chapters, equations (1) and (2) are called the first and the second principle, and in the appendices A0 and A1.

*Examples.* For a particle of mass $m$ in a potential $V(q)$, the actions $q\mapsto m\ddot q$ and $q\mapsto-\nabla V(q)$ have the same outcome on the actual motions $q(t)$; Newton's equation is an instance of (1). For a stationary wave $u(x)$ of energy $E$ in one dimension, the element $X=u'/u$ satisfies $X'+X^2=(V-E)/b$ where $u\neq0$, with $b=a^2/2m$ and $a$ the action constant; the stationary wave equation gives an instance of (2).

### Structure of the theory

A *choice* selects among alternatives that remain possible; an *input* is assumed and not derived. Each is named where it enters, and chapter 22 lists them. All other statements are definitions or are derived, in four steps.

1. *Relation of the two principles.* When one of the two actions in (1) is a derivative, one differentiation gives the quadratic expression on the left of (2) (chapter 2).
2. *General equations.* A response, that is, a one-form on a space of configurations, is locally the differential of an action functional $S$ when it is closed, and under stated symmetries (2) is the condition $\delta S=0$. A differentiable evolution has a generator. A configuration of scale determines an effective geometry (chapters 4 to 12).
3. *Branches.* The equations of classical physics (Paper II) and of quantum physics (Paper III) are obtained from these with the choices and inputs of each branch. Two paths of derivation are used: the Abstract Analysis Path starts from given elements and their equations, the Abstract Statistics Path from the properties of an aggregate (chapter 17).
4. *Relations between descriptions.* One criterion decides when a description may be replaced by a coarser one (chapters 16 to 21); Paper IV applies it to the branches.

### Scope

The two principles alone do not determine the equations of a branch; each equation rests in addition on the choices and inputs named with it, and holds on the domain stated with it. Frequency and wave number are the basic quantities of motion. Velocity and temperature are derived quantities: a velocity is a ratio of an increment of place to an increment of time, and a temperature is read from a state of equilibrium.

## Introduction

This paper states the two principles of Abstract Physics and derives their general consequences: how actions carry spacetime and scale, classical dynamics, fields, quantum theory and statistics in one mathematical language.

Chapters 1 to 3 treat actions, readings and composition, and the passage from the first to the second order. Chapters 4 to 8 treat action functionals, evolution and its generator, field strength and the conservation of its source, and mass, energy and charge as readings of a spectral relation and of the response to a field. Chapters 9 to 12 treat the conditions that select the numbers of directions of time, space and scale, the effective geometry on a configuration of scale, and the field equation. Chapters 13 to 15 treat statistical moments, amplitudes, and the weights of outcomes, for states on an algebra. Chapters 16 to 21 treat the relations between descriptions, and chapter 22 lists the principles, the choices and the inputs. Appendix A gives the statements in full, with their conditions, proofs, examples and formal declarations, chapter by chapter.

Established theory is used as a comparison; known results are named as such, with their references, where they are used and in the section *Known results* at the end of the main text.

## Basic equations of the theory

The following equations are derived in Papers I to IV from the two principles, together with the choices and inputs named in the last column. None of them is a principle.

**First and second order.** One differentiation joins the two principles:

$$\nabla G=BG\ \Longrightarrow\ \nabla^2G=(DB+B^2)\,G;\qquad\text{with } DB+B^2=K,\quad\nabla^2G=KG .$$

**General equations**

| Subject | Equation | Derived from |
|---|---|---|
| Action | $\delta S_0=0\iff\mathcal L(X)+\mathcal R(X^2)=K$ | the second principle, for a non-degenerate symmetric form $g$, $\mathcal L$ self-adjoint for $g$ and a cyclic cubic form |
| Evolution | $\partial_bG_b=X_bG_b$ | an instance of the first principle, for a differentiable evolution |
| Geometry | $g_{\rm eff}=g+h\,pp^{\mathsf T},\quad p=\nabla f$ | a configuration $s=f$ of the scale |

Here $D$ is a map with the product rule and $\nabla$ its extension to the objects $G$; $S_0$ is the action functional of the second principle and $g$ a bilinear form on the elements $X$; $G_b$ is the object at the parameter $b$ and $X_b$ the generator; in the last line $g$ is the metric of space and $h$ the coefficient of the scale direction. Under three conditions, stated in chapter 9, there are one direction of time, three of space and one of scale.

**Classical physics**

| Subject | Equation | Derived from |
|---|---|---|
| Kinematics | $u'=e^{\sigma}u,\quad v'=e^{-\sigma}v$ | a change of scale |
| Gravitation | $\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda g=\kappa_{\rm g}T$ | inputs: a source law on null directions, and conservation of the source |
| Mechanics | $dL_v/dt=L_q$ | $\delta S=0$ |
| Electromagnetism | $\nabla\cdot\mathbf E=\rho/\epsilon_s$ | $\delta S_{\rm EM}=0$ |
| | $\nabla\times\mathbf B=\kappa\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E$ | $\delta S_{\rm EM}=0$ |
| | $\nabla\cdot\mathbf B=0,\quad\nabla\times\mathbf E=-\partial_t\mathbf B$ | the potentials |
| Statistics and heat | $p_i=e^{-\beta E_i}/Z$ | input: largest entropy at a given mean energy |

Here $u$, $v$ are the sum and the difference of a converted time and a length, and $\sigma$ is a parameter of scale; $g$ is the effective metric, $\mathrm{Ric}$ its Ricci tensor and $\mathrm{Scal}$ its scalar curvature, $T$ the source, $\kappa_{\rm g}$ the coupling constant and $\Lambda$ a constant; $L(q,v,t)$ is the Lagrangian at $v=\dot q$, with the partial derivatives $L_q$, $L_v$; $\mathbf E$, $\mathbf B$ are the fields, $\rho$, $\mathbf J_{\rm eff}$ the source data and $\epsilon_s$, $\kappa$ constants; $E_i$ are the levels, $p_i$ their weights, $\beta$ is the inverse temperature and $Z$ the sum of the $e^{-\beta E_i}$.

**Quantum physics**

| Subject | Equation | Derived from |
|---|---|---|
| States | $\langle[x],[y]\rangle=\varphi(x^*y)$ | a state on the algebra of observables |
| Wave motion | $ia\,\partial_t\psi=-b\,\nabla^2\psi+V\psi$ | $\delta S_\psi=0$ |
| Measurement | $p_j=\mathrm{Tr}(\rho E_j)$ | the weights of a state; their reading as probabilities is an input |
| Fields | $(\Box+\mu^2)\phi=0,\quad D_\mu F^{\mu\nu}=0$ | $\delta S=0$ |

Here $\varphi$ is a state on an algebra and $[x]$ the class of an element $x$; $\psi$ is the wave function, $a$ the action constant, $b=a^2/2m$ with the mass $m$, and $V$ a potential; $\rho$ is a state and $E_j$ an effect; $\phi$ is a scalar field with the frequency $\mu$ at rest, and $F^{\mu\nu}$ the field strength of a connection with the covariant derivative $D_\mu$.

**Common geometry of the branches.** Kinematics, static gravitation and the free quantum equations are read from one geometry on time, space and scale:

$$N=e^{-\sigma(r)},\quad\sqrt{q_{rr}}=e^{\sigma(r)};\qquad G_f=c_*^2N_f^2\,dt^2-q_f,\quad(\gamma_f^\alpha p_\alpha)^2=Q_f(p)\,I .$$

Here $\sigma(r)$ is the parameter of a change of scale that depends on the place, $N$ the clock rate and $q$ the spatial metric; $N_f$ and $q_f$ are the two on a configuration $f$, $G_f$ is the metric that they form, $Q_f$ its quadratic form on covectors $p$, and $\gamma_f^\alpha$ are matrices with the square displayed.

**Reduction to a coarser description.** A coarser description has an evolution of its own exactly when a map $V_t$ exists with

$$P\,U_t=V_t\,P ,$$

where $P$ is the map to the coarser description and $U_t$ the evolution.

The general equations and the condition for a reduction are derived in this paper, as are the field equation of gravitation, the Gibbs weights, the inner product of a state and the weights of outcomes; the other equations of classical physics are derived in Paper II, the others of quantum physics in Paper III, and the common geometry in Paper IV.


## 1. Actions and observable equivalence

*Paper I, chapter 1.*

### 1.1 Two actions that agree on a class of objects

The first principle is

$$AG\doteq BG,\qquad A\neq B .$$

$A$ and $B$ are two distinct actions, $G$ is an object, and $AG$ and $BG$ are the outcomes. The sign $\doteq$ is the abstract equality action: it states that the comparison of the two outcomes gives zero, and zero is here itself an action, not a fixed number (chapter 20). Where actions can be subtracted, $AG\doteq BG$ reads $(A-B)\,G=0\,G$ with $0$ the zero action, so that $G$ lies in the kernel of $A-B$. The outcomes themselves may be compared, written $AG=BG$, or a declared map of observation of them, $o(AG)=o(BG)$ (section 1.3).

When the outcomes themselves are compared, over a class $K$ of objects, no observation distinguishes the two actions:

$$AG=BG\ \ (G\in K)\quad\Longrightarrow\quad o(AG)=o(BG)\ \ (G\in K,\ \text{every map }o) . \qquad\text{(I.01.T02)}$$

Here $o$ is any map of the outcomes. In this chapter the letter $K$ denotes the class, and in chapter 2 the source of the second principle. For a total action, write $A\sim_KB$ when $AG=BG$ for every $G\in K$. The relation is an equivalence of actions, and its classes act on the objects of the class by

$$[A]\,G=AG ,$$

faithfully: two classes with the same outcome on every object of $K$ are equal. The two distinct actions are thereby replaced by one class. For $K\subseteq K'$ the assertion on $K'$ implies that on $K$, so the larger class gives the stronger statement. For a partial action the same holds for the actions that are defined on every object of $K$. The class must be specified independently of the equality; a class obtained from the equality itself gives the assertion no content; which classes are admissible is open (I.01.Q01).

### 1.2 Action, object and outcome

The operation by which an action acts on an object, taken binary and single-valued, has two inputs and one output (I.01.D01):

$$c:S\times M\rightharpoonup N,\qquad AG=c(A,G),$$

with $S$ the type of actions, $M$ of objects, $N$ of outcomes, and $c$ a partial map on a specified domain of admissibility. An instance of the first principle is a triple $(A,B,G)$ with $AG$ and $BG$ both defined, $AG=BG$ and $A\neq B$ (I.01.D02). The form requires no primitive time, space, derivative, linearity, associativity, commutativity, unit, inverse or scalar field, and one element may stand in the place of an action in one instance and of an object in another. The combination $c$ need not be associative, while the composition of the partial maps of objects that actions induce is associative wherever it is defined (I.01.T01, I.01.X01).

### 1.3 Readings and realizations

A reading is a map from outcomes to values (I.01.D04); the value itself is also called the reading, and the map is then called the readout. Where physical equivalence is weaker than equality, a map of observation $o$ is declared and the first principle reads $o(AG)=o(BG)$; this is the same definition for the action $o\circ c$ (I.01.D03). A realization consists of a mathematical representation, which preserves the specified operations on their domains, and a physical interpretation (I.01.D06). The definition proposed here for its mathematical part is a map $f=(f_S,f_M,f_N)$ between two structures of actions, which sends a defined outcome to the defined outcome of the images (I.01.D07); it preserves agreement (I.01.T03):

$$AG=BG\ \Longrightarrow\ f_S(A)\,f_M(G)=f_S(B)\,f_M(G) .$$

It preserves an instance when the images of the two actions stay distinct, and it reflects instances when $f_N$ and $f_S$ are injective and $f$ reflects definedness. A realization that preserves and reflects instances is called faithful.

Appendix A.1 gives the proofs, the definition of equivalent realizations (I.01.D06), and a map that preserves one instance and fails to reflect another (I.01.X02).


## 2. From first to second order

*Paper I, chapter 2.*

### 2.1 The quadratic term from the product rule

$$\nabla G=BG\ \Longrightarrow\ \nabla^2G=(DB+B^2)\,G . \qquad\text{(I.02.T02)}$$

$D$ is a derivation of an associative algebra, an additive map with $D(ab)=D(a)\,b+a\,D(b)$; $\nabla$ is an additive map of a module of the algebra with $\nabla(aG)=D(a)\,G+a\,\nabla G$; $B$ is an element of the algebra and $G$ of the module. For functions of one variable the relation reads $G'=XG\Rightarrow G''=(X'+X^2)\,G$.

One differentiation gives the relation, which Appendix A calls the bridge:

$$\nabla^2G=\nabla(BG)=D(B)\,G+B\,\nabla G=(DB+B^2)\,G .$$

No division is used, and $G$ need not be invertible.

### 2.2 Where the two principles meet

The relation $\nabla G=BG$ is an instance of the first principle when the map $\nabla$ and multiplication by $B$ are distinct actions: the two have the same outcome on $G$. The relation $DB+B^2=K$ is the second principle with $\mathcal L=D$, $\mathcal R=\mathrm{id}$ and $X=B$; this choice is the product realization. Together,

$$\nabla G=BG,\qquad DB+B^2=K\qquad\Longrightarrow\qquad\nabla^2G=KG .$$

The element $X$ of the second principle is then the action $B$ of the first. A solution determines its source (I.04.T04): where $K$ is defined afterwards from the solution chosen, the second principle restricts nothing; it can have content only when the source, or a law for it, is given independently of the solution.

### 2.3 Recovering the second principle and the first-order relation

From second order to the second principle, $G$ must be cancelled. In the algebra acting on itself, with $DG=BG$ and $G$ invertible, so that $aG=0$ implies $a=0$ (I.02.T03),

$$DB+B^2=K\iff D^2G=KG .$$

From second order to first order, one value suffices. For real functions on the line, with $X$ differentiable, the defect $Y=G'-XG$ of a solution of $G''=(X'+X^2)\,G$ obeys (I.02.T04)

$$Y'=-XY ,$$

so a defect that vanishes at one parameter vanishes at all. In every product realization $(\nabla+B)(\nabla-B)\,G=\nabla^2G-(DB+B^2)\,G$: the second-order relation $\nabla^2G=(DB+B^2)\,G$ is equivalent to the equation $\nabla Y=-BY$ of the defect $Y=\nabla G-BG$, and only the step from one zero to all uses the real line.

Appendix A.2 gives the proofs, the instances of the two principles taken separately, and, for each reverse step, an example in which it fails without its hypothesis (I.02.X03, I.02.X04).


## 3. Composition and aggregation

*Paper I, chapter 3.*

### 3.1 Descent of an action to a coarser level

$$\kappa\circ T_1=T_2\circ\kappa\quad\Longrightarrow\quad\big(\kappa g=\kappa g'\ \Rightarrow\ \kappa(T_1g)=\kappa(T_1g')\big) . \qquad\text{(I.03.T02)}$$

$\kappa$ is a map from the objects of one level to those of another, $T_1$ an action on the first level and $T_2$ an action on the second; $T_1$ is then said to descend to $T_2$ along $\kappa$ (I.03.D01). Objects with the same image keep the same image after the action, because

$$\kappa(T_1g)=T_2(\kappa g)$$

depends on $g$ through $\kappa g$ only. This is the first appearance of the criterion of chapters 16 and 18 (I.16.T01): an action descends to a coarser description exactly when it respects the fibres of the map to that description; for a partial action this includes that it is defined either on a whole fibre or nowhere on it. Within one level, two actions, each of which reads and changes one member of a family only, commute when the members are different; on the same member they need not.

### 3.2 The weighted mean

The aggregation that carries a weight (I.03.X02),

$$(w_1,x_1)\oplus(w_2,x_2)=\Big(w_1+w_2,\ \frac{w_1x_1+w_2x_2}{w_1+w_2}\Big),$$

exists when the total weight is not zero; for positive weights it is associative and commutative and gives the weighted mean of a family in every bracketing. The aggregate does not determine the members. This aggregation is an example; the theory imposes none. A change of values $\varphi$ that is applied to every member and keeps the weights commutes with this aggregation for all positive weights and all families exactly when $\varphi$ is affine on the convex set of values (I.03.P01):

$$\varphi\big(\lambda x+(1-\lambda)y\big)=\lambda\,\varphi(x)+(1-\lambda)\,\varphi(y),\qquad 0\le\lambda\le1 .$$

The weighted mean is thus a map between levels along which, among the collective actions that apply one change of values to every member, exactly the affine ones descend. For a collective action that is not affine, the aggregate of the changed members is not in general the change of the aggregate.

### 3.3 The second-order relation for a discrete step

Let $D$ be additive on a ring with the twisted product rule $D(xy)=D(x)\,y+\sigma(x)\,D(y)$. Then (I.03.T05)

$$DG=BG\ \Longrightarrow\ D^2G=D(BG)=D(B)\,G+\sigma(B)\,D(G)=\big(DB+\sigma(B)\,B\big)\,G .$$

With $\sigma$ the identity this is the relation of chapter 2 (I.02.T02). With $D$ the difference of a sequence and $\sigma$ the shift, the one-step generation $G_{n+1}=(1+B_n)\,G_n$ has the quadratic term $B_{n+1}B_n$. One identity covers the differentiable and the discrete product rule; the discrete case is limited to this one relation.

Appendix A.3 gives the proofs, the actions induced on wholes (I.03.T03), the laws of the weighted aggregation (I.03.X02), and the commutation forced by a product of one-parameter groups (I.03.T06).


## 4. Closed responses and action functionals

*Paper I, chapter 4.*

### 4.1 The action of a closed response

$$d\alpha=0\quad\Longrightarrow\quad\alpha=dS,\qquad S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau . \qquad\text{(I.04.T06)}$$

A response is a one-form $\alpha$ on a space of configurations: $\alpha_c(v)$ is the response at $c$ in the direction $v$. An action functional for it, in chapters 4 and 5 called its action, is a function $S$ with $dS=\alpha$. The statement holds for $\alpha$ of class $C^1$ on every open region that is star-shaped about a point $c_0$, and the action is unique up to a constant. It follows by differentiating the radial integral in a direction $v$,

$$dS_c(v)=\int_0^1\Big(\alpha_{c_0+\tau h}(v)+\tau\,D\alpha_{c_0+\tau h}[v](h)\Big)\,d\tau,\qquad h=c-c_0 ,$$

and using closedness, $D\alpha[v](h)=D\alpha[h](v)$, which makes the integrand the derivative in $\tau$ of $\tau\,\alpha_{c_0+\tau h}(v)$.

### 4.2 Periods

The statement is local. On a connected open domain $d\alpha=0$ is necessary for $\alpha=dS$ and is sufficient when the domain is simply connected; in general a closed form is exact exactly when its periods $\oint\alpha$ over generators of the first homology vanish (I.04.K01, the theorem of de Rham in degree one, cited). On the plane without the origin the form $(-y\,dx+x\,dy)/(x^2+y^2)$ is closed with period $2\pi$ round the origin: the angle is an action on the plane cut along a half-line and jumps by the period across the cut (I.04.X02). The condition $\alpha_c=0$ is meaningful whether or not the periods vanish, and on every simply connected part it is the stationarity of an action there.

### 4.3 Closedness from two first-order relations

For two maps $D_1$, $D_2$ of a commutative ring with the product rule, and an invertible $G$ with $D_1D_2G=D_2D_1G$ (I.04.T05),

$$D_1G=B_1G,\quad D_2G=B_2G\quad\Longrightarrow\quad D_1B_2=D_2B_1 ,$$

since $D_1D_2G=(D_1B_2+B_2B_1)\,G$ and $D_2D_1G=(D_2B_1+B_1B_2)\,G$. Each relation may have invertible solutions separately; their joint compatibility needs this condition.

Appendix A.4 gives the proofs, the existence, joint compatibility and closure of common solution sets (I.04.T01), and the transport of solutions and sources by a realization (I.04.T03).


## 5. Stationarity of the quadratic equation

*Paper I, chapter 5.*

### 5.1 The action functional of the second principle

$$\delta S_0=0\iff\mathcal L(X)+\mathcal R(X^2)=K,\qquad S_0[X]=\tfrac12\,g(X,\mathcal LX)+\tfrac16\,t(X,X,X)-g(K,X) . \qquad\text{(I.05.C01)}$$

The residual $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ takes its values in the algebra, $g$ is a symmetric, non-degenerate bilinear form on the algebra, and $t(U,V,W)=g(\mathcal R(UV+VU),W)$. The equivalence holds for $\mathcal L$, $\mathcal R$ linear, $\mathcal L$ self-adjoint for $g$, $t$ invariant under cyclic permutation, and $2\neq0$, $3\neq0$ in the field of scalars. The expansion is exact:

$$S_0[X+\epsilon Y]=S_0[X]+\epsilon\,g(F(X),Y)+\epsilon^2\big[\tfrac12g(Y,\mathcal LY)+\tfrac12t(X,Y,Y)\big]+\tfrac16\epsilon^3\,t(Y,Y,Y) .$$

Self-adjointness makes the linear coefficient of $g(X,\mathcal LX)$ equal to $2g(\mathcal LX,Y)$, and the symmetry of $t$ makes that of $t(X,X,X)$ equal to $6g(\mathcal R(X^2),Y)$; with the factors $\tfrac12$ and $\tfrac16$ the first variation is $g(F(X),Y)$, and non-degeneracy gives $F(X)=0$. The conditions on $\mathcal L$ and $t$ express the symmetry of the response: over the real numbers, where one of them fails, no functional has the first variation $g(F(X),Y)$.

### 5.2 The multiplier form

The product realization $DB+B^2=K$ of chapter 2 is generally outside these conditions: for a pairing invariant under the derivation, $g(DX,Y)=-g(X,DY)$, so that $D$ is skew, and for a non-degenerate $g$ a skew $D\neq0$ is not self-adjoint. For it, and for every residual with a first variation, the multiplier action

$$S[X,Y]=p(F(X),Y)$$

remains, with $p$ a chosen bilinear pairing that separates the points of the space of values: the first members of its stationary pairs are exactly the solutions of $F(X)=0$, and over every solution the multiplier $Y=0$ is stationary (I.05.T03). The squared residual cannot replace the multiplier action: $\tfrac12(y^2-1)^2$ is stationary at $y=0$, where the residual is $-1$ (I.05.X02).

### 5.3 Histories of a symmetric generator and of a force on a circle

For histories $c(t)$ of class $C^1$ with compact support in time, with values in a complex inner product space, a real constant $\hbar$ and a bounded symmetric operator $T$, the response $\alpha_c(v)=2\,\mathrm{Re}\int\langle v,\,i\hbar\dot c-Tc\rangle\,dt$ is linear in the history with a symmetric derivative, and the radial integral of chapter 4 gives its action (I.05.T06):

$$S[c]=\mathrm{Re}\int\langle c,\,i\hbar\dot c-Tc\rangle\,dt,\qquad \alpha_c(v)=0\ \text{ for all interior tests } v\iff i\hbar\dot c=Tc \ \text{ there} .$$

The interior tests are the smooth ones supported in a given open set of times, and *there* refers to this set; compact support removes the boundary term from the symmetry. A closed response can have a non-zero period. For a particle on a circle with a force $f(q)$ of class $C^1$ and period $2\pi$, and closed histories of class $C^2$ and of duration $\tau_0$ (written $T$ in Appendix A.5), periodic together with their rate, with variations of the same class, the period of the response $\alpha_q(v)=\int_0^{\tau_0}(f(q)-m\ddot q)\,v\,dt$ round the loop of histories $q+s$, $0\le s\le2\pi$, is $\tau_0\oint f\,dq$ (I.05.T07). A single-valued action exists exactly when $\oint f=0$; the condition $\alpha_q=0$ is the equation $m\ddot q=f(q)$ in either case.

Appendix A.5 gives the proofs, the conditions in full, stationarity under reduction with its failing converse (I.05.T05), and an example in which the response does not fix the action (I.05.X04).


## 6. Evolution and its generator

*Paper I, chapter 6.*

### 6.1 The generator of an evolution

$$\partial_bG_b=X_bG_b,\qquad X_b=(\partial_bU_{b,a})\,U_{b,a}^{-1} . \qquad\text{(I.06.T04)}$$

$U_{b,a}$ takes the object at parameter $a$ to the object at parameter $b$, $G_b=U_{b,a}G_a$; the parameter is real, and the family is a two-way evolution, $U_{c,b}U_{b,a}=U_{c,a}$ for all parameters, of linear maps of a normed space, differentiable in the norm or on each vector. Differentiating $G_b=U_{b,a}G_a$ in $b$ gives the first relation, and the generator $X_b$ does not depend on the start $a$. This is the first-order relation of chapter 2, read for a generated evolution. A two-way evolution is exactly a ratio of frames, $U_{b,a}=V_bV_a^{-1}$ with $V_a$ invertible (I.06.T01), for example $V_a=U_{a,o}$ with a fixed $o$, and so

$$(\partial_bU_{b,a})\,U_{b,a}^{-1}=(\partial_bV_b)\,V_a^{-1}V_aV_b^{-1}=(\partial_bV_b)\,V_b^{-1} .$$

Where the product rule holds for $X_bG_b$, for example for bounded $X_b$ differentiable in the operator norm, the evolution satisfies $\partial_b^2G_b=(\partial_bX_b+X_b^2)\,G_b$ (I.02.T02), and the second principle reads $\partial_bX_b+X_b^2=K_b$ for an independently given source $K_b$.

### 6.2 Composable evolution

A two-way evolution is a family $U_{b,a}$ for all pairs of parameters with (I.06.D01)

$$U_{a,a}=\mathrm{id},\qquad U_{c,b}\,U_{b,a}=U_{c,a} ;$$

an ordered evolution has these for $a\le b\le c$ only, need not be invertible, and is the form of an irreversible evolution. The law of composition is a condition on the family and does not follow from $G_b=U_{b,a}G_a$ on one history. A generator is a further condition: $U_{b,a}x=(f(b)/f(a))\,x$ is composable for every function $f$ without zeros, differentiable or not. Existence of an evolution from a given generator is a matter of the realization; for a self-adjoint $H$ on a Hilbert space it is the unitary group $U(t)=\exp(-itH/\hbar)$ (I.06.K01, cited). Composition does not fix the unit of the parameter (I.06.T06), and the parameter is read as time only in a realization that supplies a clock reading.

### 6.3 Evolution of readings

An evolution descends to the readings of a readout $P$ exactly when equal readings stay equal: for a map $\hat U$ of the full objects, a map $U$ with $U(PG)=P\,\hat UG$ exists exactly when $PG_1=PG_2$ implies $P\hat UG_1=P\hat UG_2$ (I.06.T05). This is the criterion of chapter 3 (I.03.T02); chapter 16 applies it to the removal of scale, and chapter 18 uses it for maps between representations.

Appendix A.6 gives the proofs, the constraints that an evolution carries (I.06.T01), and the data that determine an evolution in each case.


## 7. Field strength and the conservation of its source

*Paper I, chapter 7.*

### 7.1 The conserved source of an antisymmetric field strength

$$J_j=\sum_iD_iF_{ij},\quad F_{ji}=-F_{ij}\ \Longrightarrow\ \sum_jD_jJ_j=0 . \qquad\text{(I.07.T03)}$$

The indices range over a finite set; the $D_i$ are commuting additive maps; $F$ is the field strength, an antisymmetric array with values in an abelian group without 2-torsion; $J$ is its source. Field strengths of this kind are the electromagnetic realization, a choice. One line gives the result:

$$\sum_jD_jJ_j=\sum_{i,j}D_jD_iF_{ij}=0 ,$$

the finite contraction of a symmetric array, $D_jD_i=D_iD_j$, with an antisymmetric one.

A field strength that comes from a potential, $F_{ij}=D_iP_j-D_jP_i$, obeys the homogeneous relations identically (I.07.T03, second part),

$$D_iF_{jk}+D_jF_{ki}+D_kF_{ij}=0 ,$$

the six terms cancelling in pairs by commutation.

In this realization the conservation of the source is a consequence of the antisymmetry of the field strength. At the level of the foundation it remains a hypothesis on the interaction: a reading $Q$ is conserved by an evolution $U_{b,a}$ when $Q\circ U_{b,a}=Q$ (I.07.D02), and a reading can be conserved by a non-zero sum of two interactions and by neither of the two (I.07.X01).

### 7.2 Transformations of the index and of the values

A field is a family $x\mapsto G_x$ on an index set $X$, with $G_x$ in a set of values $M_x$; a source is a second family that enters a relation together with the field, and an interaction is an action with several inputs (I.07.D01). The index is not a position until a realization makes it one (chapter 9). A bijection $\tau$ of the index acts by $(\tau G)_x=G_{\tau^{-1}x}$, a family of maps $g_x$ of the values by $(gG)_x=g_x(G_x)$, and a pair by $(\tau,g)G=g(\tau G)$. With the types of values the same along each orbit of $\tau$, pairs compose as a semidirect product (I.07.T01):

$$(\tau,g)(\tau',g')=(\tau\tau',\ g\,(\tau\cdot g')),\qquad(\tau\cdot g)_x=g_{\tau^{-1}x} ,$$

because $\tau(gG)=(\tau\cdot g)(\tau G)$. A transformation of the values that depends on the index is the abstract form of a gauge transformation.

### 7.3 The sum of two interactions

Two interactions can stand in one relation without commuting. If the evolution of a sum is the product of the two evolutions at all parameters, all three being one-parameter groups in one additive parameter, the two evolutions commute (I.07.T02). When they do not commute, the evolution of the sum is not obtained by composing the separate evolutions, and the sum must be given a meaning of its own. One realization does this. For a closed, non-negative, densely defined form $q$ with self-adjoint operator $H$, $q(v,u)=\langle v,Hu\rangle$ for $v$ in the form domain and $u$ in the domain of $H$, and a bounded non-negative self-adjoint operator $B$, the form $q+\langle\cdot,B\,\cdot\rangle$ is closed on the same domain and its operator is (I.07.C01)

$$\tilde H=H+B$$

on the domain of $H$. No commutation relation between $H$ and $B$ is used; the argument needs one term bounded and does not define the sum of two unbounded terms.

Appendix A.7 gives the proofs, the condition under which transformations of the index and of the values commute (I.07.T01), and the counterexample to conservation by parts (I.07.X01).


## 8. Mass, energy and charge as spectral readings

*Paper I, chapter 8.*

### 8.1 Rest energy, mass and charge of a branch

$$E^{\mathrm{rest}}=a\,\omega(0),\qquad m=\frac{a}{\omega''(0)},\qquad a\,\dot{\mathbf k}=q\,\mathbf E . \qquad\text{(I.08.D03)}$$

$\omega(\mathbf k)$ is the spectral relation of a branch of modes: the frequency $\omega$ and the wave number $\mathbf k$ are the readings paired with time and place in the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$ (chapters 10 and 12). The action constant $a\neq0$ converts a frequency into an energy; $\mathbf E$ is a non-zero field in a stated unit, and $q$ the charge read from the response to it; the response fixes only the product $q\mathbf E$. The relation is taken to depend on $\lvert\mathbf k\rvert$ only and to be twice differentiable at rest, the point $\mathbf k=0$, with $\omega''(0)\neq0$, the primes denoting derivatives in $\lvert\mathbf k\rvert$; the rest energy is fixed up to an additive constant $C$, its free zero: $E^{\mathrm{rest}}=C+a\,\omega(0)$, with $C=0$ in the display. No velocity is a basic quantity, and none of the three readings uses a relation between energy and mass.

The mass is the inertia at rest. A force $\mathbf F$ changes the wave number at the rate $\mathbf F/a$, a rule that is an input for every branch except that of the wave functional of Paper III, where it is derived for the means, and the rate of place of a packet is defined as $\nabla_{\mathbf k}\omega$; hence a packet at rest is accelerated by

$$\omega''(0)\,\frac{\mathbf F}{a}=\frac{\mathbf F}{m} .$$

Rest energy and mass are read from the value and the curvature of the branch at its zero of wave number.

### 8.2 The square-root branch

In the branch $\omega=\sqrt{c^2\lvert\mathbf k\rvert^2+\Omega^2}$ with $\Omega>0$, $c>0$, whose relation is an input of this paper, and with the force rule as input (I.08.C01),

$$\omega''(0)=\frac{c^2}{\Omega},\qquad m=\frac{a\,\Omega}{c^2},\qquad E^{\mathrm{rest}}=C+mc^2 ,$$

and the rate of place $c^2\mathbf k/\omega$ stays below $c$ in size and approaches it at large wave numbers. The relation between rest energy and mass is contained in the input of the square-root relation, in which one constant $c^2$ multiplies $\lvert\mathbf k\rvert^2$ at rest and at large wave numbers alike; $c$ is the bound of the rate of place in this branch. For a mode that is carried from rest by the hyperbolic family of chapter 12, with $\Omega$ its frequency at rest, the relation is derived, with $c=c_*$ (II.02.T05). The proportionality is a property of a branch: in the quadratic branch $a\omega=b\lvert\mathbf k\rvert^2+V$ the inertia is $a^2/(2b)$ whatever the level $V$, so that two species can have different rest energies and the same mass (I.08.X02).

### 8.3 Units and references

A reading with a fixed zero, such as mass, charge or a difference of energies, needs one reference; energy, with a free zero, needs two (I.08.T02):

$$\frac{E-E_0}{E_1-E_0},\qquad E_1\neq E_0 ,$$

depends neither on the zero nor on the unit. Three calibrations are independent: one action constant, one reference for the zero of energy, and one unit of charge with the field. A constant relating two independently calibrated readings is a quantity to be measured, and a prediction only where the theory derives it.

Appendix A.8 gives the proofs, the units, references and degeneracies of the three readings, and the criterion for a response to factor through a reading (I.08.T01).


## 9. One direction of time, three of space, one of scale

*Paper I, chapter 9.*

### 9.1 Three conditions that select the directions

$$\dim E=1;\qquad d=3,\ \ B(u,v)=\gamma\,u\times v;\qquad Z=cI . \qquad\text{(I.09.C01, I.09.C02, I.09.C03)}$$

The two principles select no dimension (I.09.X01). Each of the three conclusions follows from a further condition, a choice added to the two principles.

For time: $E$ is a non-zero real normed space of finite dimension, the readings of history, and its set $C$ of forward increments is closed, pointed, $C\cap(-C)=\{0\}$, and total, $C\cup(-C)=E$. When every two histories can be compared in this way, their readings form a line: there is one direction of accumulation.

For space: $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ is bilinear, with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$; then $d=3$ and $\gamma\neq0$. When two ordinary directions combine, antisymmetrically and equivariantly under rotations, into a third direction of the same kind, there are three such directions.

For scale: $Z$ is a self-adjoint matrix that commutes with every matrix of a set of complex $n\times n$ matrices with no common invariant subspace other than zero and the whole space; $c$ is real. One full matrix block has exactly one self-adjoint central direction, the direction of relative scale: the overall factor, which the normalized state does not see. A direct sum of $k$ full blocks has $k$ such directions.

### 9.2 One system with the three conditions together

In $\mathbb R\times M_2(\mathbb C)$ the three hypotheses hold together (I.09.P02). The real factor carries the forward increments $[0,\infty)$. The traceless self-adjoint matrices $X=\sum_ix_i\sigma_i$, with the Pauli matrices $\sigma_i$, form a real space of dimension three, on which the operation $B(X,Y)=[X,Y]/2i$ is the cross product,

$$[\sigma_i,\sigma_j]/2i=\sum_k\epsilon_{ijk}\sigma_k ,$$

equivariant under conjugation by unitaries of determinant one, which gives every rotation. The three $\sigma_i$ have no common invariant subspace, so the self-adjoint matrices commuting with the block are the real multiples of the identity. The traceless self-adjoint complex matrices of size $n$ form a real space of dimension $n^2-1$, which is three exactly for $n=2$: the local model has $1+3+1$ directions. The direction of history is a separate factor and is not obtained from the matrices. That the traceless directions are positions, the central weight a scale and the real factor a clock are identifications, used in no step of the proofs.

### 9.3 Position and scale in positive matrices

Local vectors $a_j$ have the positive semidefinite aggregate $R=\sum_ja_ja_j^\dagger$, with the readings $r=\sqrt{\mathrm{Tr}\,R^2}$, $Q=R/r$, $s=\ln(r/r_*)$ for $R\neq0$ and a reference $r_*>0$, and $x$ the traceless part of $Q$. The logarithm is, up to a factor, the only continuous additive reading of positive dilations (I.09.T01). For traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$ (I.09.T02),

$$Q(x)=x+\sqrt{\frac{1-\mathrm{Tr}\,x^2}{n}}\;I,\qquad R=r_*e^{s}Q(x) ;$$

$Q(x)$ has $\mathrm{Tr}\,Q^2=1$ and traceless part $x$, so that $(x,s)\mapsto R$ inverts the readings on the aggregates $R\neq0$. The bound on the trace does not ensure that $R$ is an aggregate: $Q(x)$ is positive semidefinite exactly when the least eigenvalue of $x$ is at least $-\sqrt{(1-\mathrm{Tr}\,x^2)/n}$. A common dilation of the vectors changes the scale alone: $a_j\mapsto e^{u/2}a_j$ gives $s\mapsto s+u$ at fixed $Q$.

Appendix A.9 gives the proofs, the limits of the conditions on time and on space (I.09.X02, I.09.X03), and the domain on which $Q(x)$ is positive (I.09.P01).


## The deformation theory and its scale-dependent form

*The two theories whose core forms chapters 10 to 12 use.*

### The spacetime deformation theory (SDGT)

**What it describes.** Spacetime Deformation Geometry Theory (SDGT) describes classical quantities of time and space as *deformations* relative to a baseline: a ratio of two readings of time, and a map of spatial increments. It does not start from a metric of spacetime, from a velocity, from a curvature, or from the invariance of a speed. Velocity, curvature, and invariance of the speed of light are not used as common fundamental premises.

**Its core forms**, in the standard set retained for all its branches:

$$\mathfrak Z=(\mathcal T,\mathcal K,\ldots),\qquad\mathfrak Z_{\rm particle}=(\omega,\mathbf k,\mathbf S,q,\ldots).$$

$$\frac{dt}{\omega}=\frac{dt_0}{\omega_0},\qquad J_t=\frac{dt}{dt_0},\qquad\mathbf F=\mathbf I+\mathbf D.$$

$$\mathbf Q=\mathcal Q(\mathfrak Z;\mathbf D,J_t,\ldots),\qquad\delta\mathcal S=0.$$

**Reading of the symbols.**

- $\mathfrak Z$ is the list of *state descriptors*: temporal and spatial spectral structures, and for a particle its frequency $\omega$, wave number $\mathbf k$, and labels such as $\mathbf S$ and $q$. Frequency and wave number are the basic parameters.
- $dt/\omega=dt_0/\omega_0$ is the *temporal law*: for a process and its matched baseline, the increment of time divided by the characteristic frequency is the same. We call it a candidate conservation law of temporal deformation, for matched processes with an independently identified positive frequency; it is not a claim about every measured frequency. Here $\omega$ is the frequency of the pair $(\omega,\mathbf k)$ of the process in each description, a state descriptor of the process; it is not the rate at which one oscillation is counted by two clocks. In the kinematic family the law holds exactly under the matching condition of chapter 12 (I.12.C03; II.02.C03 in Paper II). Its integrated form holds on every matched subinterval.
- $J_t=dt/dt_0$ is the *temporal deformation*; by the law, $J_t=\omega/\omega_0$.
- $\mathbf F=\mathbf I+\mathbf D$ is the *spatial deformation*: the map of spatial increments from the baseline, with $\mathbf D$ the distortion. To first order in $\mathbf D$ its symmetric part gives the change of volume and the shear, and its antisymmetric part gives a turning (for a finite deformation these are read from $\mathbf F^{\mathsf T}\mathbf F$ and the polar decomposition); where $\mathbf D$ is not a gradient the deformation is incompatible; bending and curvature are derived from $\mathbf D$.
- $\mathbf Q=\mathcal Q(\mathfrak Z;\mathbf D,J_t,\ldots)$ is the *coupling*: a response determined by the state descriptors and the deformations. This is the constitutive relation of the theory.
- $\delta\mathcal S=0$ is the *common variational tool*: the equations of a branch are the conditions of stationarity of a functional chosen for that branch.

**Branches.** Each branch — the kinematics of relative motion, gravitation, electromagnetism, quantum mechanics — keeps these forms and adds one mathematical model of its own, with its conditions. Papers II and III give the models: the collinear family for the kinematics, the energy reading with a clock rate and the null source law for gravitation, the generator functional for electromagnetism, the wave functional for quantum mechanics.

### The scale-dependent form (SSGT)

**What it adds.** The scale-dependent form, Spacetime and Scale Geometry Theory (SSGT), adds one further basic geometric dimension, *scale*, which is independent of time and of ordinary space and whose direction is orthogonal to the ordinary spatial slices of fixed scale. Its coordinate $s$ labels the scale state of a structure; size, frequency, energy, velocity and mass do not define it. A ratio of lengths is a possible reading, and a continuous additive reading of ratios is a multiple of the logarithm; but $s_2-s_1$ need not equal $\ln(\ell_2/\ell_1)$. The reading $s=\ln(r/r_*)$ of chapter 9 is one realization of the coordinate, chosen in the matrix model.

**Its six core forms:**

*C1, dimensions and structure.*
$$\mathcal M=\mathcal T\times\mathcal X\times\mathcal S,\quad Z=(t,\mathbf x,s),\quad G=G(t,\mathbf x,s).$$

*C2, measures and orthogonality.*
$$d\tau=N(t,\mathbf x,s)\,dt,\qquad d\Sigma^2=g_{ij}(t,\mathbf x,s)\,dx^idx^j+h(t,\mathbf x,s)\,ds^2,\qquad N>0,\ h>0,\ g=g^{\mathsf T}>0 .$$

*C3, transformations and correspondence across scales.*
$$Z'=\Phi(Z)=(T,\mathbf X,S),\qquad dZ'=J_5\,dZ.$$

*C4, geometry and dual spectra.*
$$(t,\mathbf x,s)\longleftrightarrow(\omega,\mathbf k,\kappa),\quad d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x-\kappa\,ds=P^{\mathsf T}dZ,\qquad P'=J_5^{-\mathsf T}P.$$

*C5, scale configurations and lower-dimensional readings.*
$$s=f(t,\mathbf x),\quad\iota_f(t,\mathbf x)=(t,\mathbf x,f(t,\mathbf x)),\quad G_{\rm eff}=\iota_f^*G,\qquad G_{\rm eff}=\mathcal P_s[G].$$

*C6, action, variation and constitutive response.*
$$\mathcal G=(N,g,h),\quad\mathcal A=\mathcal A[G,\mathfrak Z,\mathcal G,\Phi,\ldots],\quad\delta\mathcal A=0,\qquad\mathbb Q=\mathcal Q(\mathfrak Z;\mathcal G,\Phi,\ldots).$$

**Reading of the symbols.**

- *C1.* There are one temporal, three spatial and one scale direction. Time and ordinary space are starting structures; a slice of fixed scale is a geometric object.
- *C2.* $d\tau$ is the reading of a designated local clock, with rate $N$. Ordinary space and the scale direction have the measures $g_{ij}dx^idx^j$ and $h\,ds^2$, with no mixed term in an adapted frame. No single metric of spacetime is required at the outset.
- *C3.* A transformation acts on the five increments by its Jacobian $J_5$; correspondences between slices compose.
- *C4.* The dual of $(t,\mathbf x,s)$ is $(\omega,\mathbf k,\kappa)$, with $\kappa$ a scale frequency; a phase-preserving correspondence acts on $P=(\omega,-\mathbf k,-\kappa)$, the vector of $d\theta=P^{\mathsf T}dZ$, by the inverse transpose, where $J_5$ is invertible.
- *C5.* A *configuration* $s=f(t,\mathbf x)$ selects a graph; the effective quantities of the lower-dimensional description are the pullback to it. A general reading $\mathcal P_s$ may be a restriction, a projection, or an aggregation over the scale; these retain different information.
- *C6.* The measures $\mathcal G$ enter an action $\mathcal A$ with its stationarity; the constitutive response is given as a relation, and as a derivative of the action where one is defined.

### How the two are related

The scale-dependent form contains the metric data and the clock rate of the deformation theory as the data read on one configuration at fixed time: restricting to a slice or pulling back to a graph gives a clock rate, an effective metric, and an effective frequency and wave number (chapters 10 and 11); from these $J_t$ and $\mathbf F^{\mathsf T}\mathbf F$ are read, and $\mathbf F$ itself up to an orthogonal factor on the left, which is a rotation when the deformations compared have positive determinant. Conversely, data of the deformation theory can be lifted to data with a scale, and the lift is not unique (I.11.T03).

For the metric data, therefore, the relation shown in this paper is a reduction with a right inverse that is not unique. That the two theories are equivalent as theories — with their dynamics — is not shown and is not claimed.

### What this paper takes from them

This paper takes only what the chapters cite: the block form of the measures (C2) as a selected class; the dual spectra and their transformation (C4); configurations and readings (C5); the temporal law in its matched form. Reciprocity and closure for relative motion are choices of chapter 12 and not core forms of either theory. The dynamics of either theory — a particular action $\mathcal S$ or $\mathcal A$ — is not used in Paper I; the particular functionals are those of Papers II and III.


## 10. Effective geometry on a configuration of scale

*Paper I, chapter 10.*

### 10.1 The metric and the dual vector on a configuration

$$g_{\mathrm{eff}}=g+h\,pp^{\mathsf T},\qquad p=\nabla f . \qquad\text{(I.10.T01)}$$

The measures are those of the block class, $d\Sigma^2=g_{ij}\,dx^idx^j+h\,ds^2$ and $d\tau=N\,dt$, a chosen class: $g$ is the metric of ordinary space, $h$ the coefficient of the scale direction and $N$ the clock rate. A configuration $s=f$ at fixed time selects a graph, and $p$ is the column of the partial derivatives $p_i=\partial_if$. On the graph the increment of scale is $ds=p\cdot dx$, so for every displacement $v$ within it

$$v^{\mathsf T}g\,v+h\,(p\cdot v)^2=v^{\mathsf T}\big(g+h\,pp^{\mathsf T}\big)v .$$

If $g$ is positive on non-zero vectors and $h\ge0$, so is $g_{\mathrm{eff}}$; the clock rate on the graph is $N$ evaluated there. The same substitution, now with $ds=f_t\,dt+\nabla f\cdot dx$, acts on dual vectors:

$$\omega\,dt-k\cdot dx-\kappa\,ds=(\omega-\kappa f_t)\,dt-(k+\kappa\nabla f)\cdot dx .$$

A frequency and a wave number read on a configuration are shifted by the conjugate $\kappa$ of the scale multiplied by the derivatives of the configuration. Frequency and wave number are the basic readings; no velocity enters.

### 10.2 A configuration that changes in time

When the configuration depends on time, the pullback acquires terms with $f_t$. In the positive matrix model (I.09.T02), with $\rho=\ell_*e^{f}$ and $\ell_*$ a reference length, the squared length $\mathrm{Tr}\big((dR)^2\big)$ of a displacement of the state $R=\rho\,Q(x)$ for $\lvert x\rvert^2=\mathrm{Tr}\,x^2<1$ is $\rho^2\,\mathrm{Tr}\big((dQ)^2\big)+d\rho^2$, because $\mathrm{Tr}\,Q^2=1$ gives $\mathrm{Tr}(Q\,dQ)=0$; written out (I.10.T02),

$$\rho^2\Big(\lvert dx\rvert^2+\frac{(x\cdot dx)^2}{1-\lvert x\rvert^2}\Big)+\big(\rho_t\,dt+\nabla\rho\cdot dx\big)^2 .$$

The term that mixes $dt$ and $dx$ is $2\rho_t\,(\nabla\rho\cdot dx)\,dt$, and the temporal direction carries $\rho_t^2\,dt^2$. The metric of section 10.1 is the part that does not contain $dt$; the other terms belong to the history of the configuration and to none of its fixed-time metrics.

### 10.3 Isometry and deformation under a change of scale

For a scale action $F(r)=\sum_kr^kP_k$ with complementary projections (chapter 21, I.21.C01), over an infinite field, and a reference pairing $g_0$, the transported pairing is, for $u$ in the range of $P_i$, $v$ in that of $P_j$ and $r\neq0$ (I.10.T04),

$$u^{\mathsf T}F(r)^{\mathsf T}g_0\,F(r)\,v=r^{\,i+j}\,u^{\mathsf T}g_0\,v .$$

Every $F(r)$ is an isometry of $g_0$ exactly when $g_0$ joins only weight spaces of opposite weights; a pairing that joins weights with $i+j\neq0$ is rescaled, and this is deformation. The pairing is a datum.

Appendix A.10 gives the proofs, the difference between a slice and an average over the scale (I.10.T03), and the average that is independent of the coordinate of scale (I.10.P01).


## 11. Two spacetime geometries from one

*Paper I, chapter 11.*

### 11.1 Two prescribed geometries on two values of the scale

$$(N,g)\big|_{s=s_i}=(N_i,q_i),\qquad i=1,2 . \qquad\text{(I.11.T04)}$$

$(N_1,q_1)$ and $(N_2,q_2)$ are any two pairs of a positive clock rate and a positive definite spatial metric of the deformation theory, on one domain of time and space; $s$ is the coordinate of scale and $s_1\neq s_2$; $(N,g,h)$ are data of the scale-dependent form, a clock rate $N(t,x,s)$, a metric $g_{ij}(t,x,s)$ and a coefficient $h(t,x,s)$ of the scale direction, with no cross terms between the scale and the other directions. This block realization is a choice. One set of data has the first pair as its reduction on the configuration $s=s_1$ and the second on $s=s_2$:

$$w(s)=\frac{(s-s_1)^2}{(s-s_1)^2+(s-s_2)^2},\qquad N=(1-w)N_1+wN_2,\qquad g=(1-w)q_1+wq_2,\qquad h=1 .$$

Since $0\le w\le1$, $w(s_1)=0$ and $w(s_2)=1$, the interpolated $N$ and $g$ are positive. No relation between the two pairs is required. The data depend on the two pairs prescribed. An explicit geometry for the kinematic and the static gravitational branch, one set of data with two configurations, is given in Paper II (II.03.T06 to II.03.T08).

### 11.2 Reduction to a configuration

A configuration is a function $s=f(t,x)$; its graph is the set of states actually occupied (I.11.D01). On the graph at fixed time the length $g_{ij}dx^idx^j+h\,ds^2$ is that of the effective metric of chapter 10, and the clock rate is $N_{\mathrm{eff}}=N|_f$ (I.10.T01, restated as I.11.T02). This is the reduction $\mathcal P$ from the data of the scale-dependent form to data of the deformation theory; it discards the dependence on the scale away from the graph. On a constant configuration the gradient of $f$ vanishes, and the reduction is $(N,g)$ at that value of $s$, as used in section 11.1.

### 11.3 The lift and its freedom

For any positive metric $g_0$ and clock rate $N_0$ of the deformation theory, and any real $a$, $b$, the lift $\mathcal I$, with a positive coefficient $h$ such as $h=1$ (I.11.T03),

$$g(s)=e^{2b(s-s_0)}g_0,\qquad N(s)=e^{a(s-s_0)}N_0$$

returns $g_0$ and $N_0$ on the slice $s=s_0$: $\mathcal P\mathcal I=\mathrm{id}$, and every pair $(g_0,N_0)$ is the reduction of data of the scale-dependent form. Two lifts with different $b$ differ on every other slice when $g_0\neq0$. The deformation theory does not fix the data off the slice, and the lift supplies no dynamics. Since two lifts have one reduction, $\mathcal I\mathcal P$ is not the identity (I.11.X01); the two descriptions are equivalent only if the difference of the lifts is unobservable, a further condition on the readings and on the dynamics.

Appendix A.11 gives the proofs, the gap that decides when the scale is an independent direction (I.11.T01), and the lift on a configuration with gradient (I.11.T03).


## 12. Reciprocal transformations and the field equation

*Paper I, chapter 12.*

### 12.1 The invariant interval

$$c_*^2\,dt'^2-dx'^2=c_*^2\,dt^2-dx^2 . \qquad\text{(I.12.T02)}$$

$(dt,dx)$ and $(dt',dx')$ are the increments between two events in two descriptions, joined by a collinear map $J$, and $c_*$ is the characteristic constant of the family of these maps, in its hyperbolic branch. The form of the family follows from two choices: reciprocity, by which $J^{-1}$ is $J$ with the signs of $dx$ and $dx'$ reversed, and closure under composition. On the branch through the identity reciprocity gives $\det J=1$ and equal diagonal entries; closure, where some member has $c\neq0$, gives one constant $K$ for all members (I.12.C01):

$$J=\begin{pmatrix}a&Kc\\c&a\end{pmatrix},\qquad a^2-Kc^2=1 .$$

The generator of a differentiable one-parameter group of such maps is $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, with $B^2=pq\,I$ (I.12.T01). The sign of $pq$ is a datum; for $p,q>0$ the branch is hyperbolic (I.12.C02), with $K=1/c_*^2$ and $J(\eta)=\exp(\eta B/\sqrt{pq})$:

$$J(\eta)=\begin{pmatrix}\cosh\eta&\sinh\eta/c_*\\c_*\sinh\eta&\cosh\eta\end{pmatrix},\qquad c_*=\sqrt{q/p},\qquad J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2) .$$

These are the Lorentz transformations along one direction, with $c_*$ in the place of the speed of light. They read $c_*dt'\pm dx'=e^{\pm\eta}(c_*dt\pm dx)$, and the same family is obtained from a change of scale that acts on two directions of opposite weight (II.02.T06). The constant belongs to its family: closure selects no value, and it is not asserted that two families of actions share one.

The dual vector $(\omega,-k)$ of frequency and wave number transforms by the inverse transpose, so that the phase $\omega\,dt-k\,dx$ and $\omega^2-c_*^2k^2$ are kept as well. No velocity is taken as basic. The ratio of a time reading to a frequency reading of one process is conserved, $dt_2/\omega_2=dt_1/\omega_1$, for frequencies that are not zero and a parameter $\eta\neq0$, exactly for matched processes, $k=\omega u/c_*^2$ with $u$ the rate of place of the process (I.12.C03); in space the condition is $\mathbf k=\omega\mathbf u/c_*^2$, and the ratio is conserved for every unit vector as the direction of comparison (Appendix M.9).

### 12.2 The field equation of the effective geometry

$$R_{ab}-\tfrac12R\,g_{ab}+\Lambda\,g_{ab}=\kappa\,T_{ab} . \qquad\text{(I.12.C04)}$$

The effective geometry is chosen as a metric $g_{ab}$ with its torsion-free metric connection (I.12.D01). On a configuration of scale that does not change in time it is formed, again by choice, from the clock rate and the spatial metric of chapter 10, $g_{ab}\,dx^adx^b=(g_{\rm eff})_{ij}\,dx^idx^j-c_*^2N_{\rm eff}^2\,dt^2$, with the sign opposite to that of the interval of section 12.1, so that $g_{ab}u^au^b<0$ along a history. Here $R_{ab}$ is its Ricci tensor and $R$ the scalar curvature, $T_{ab}$ a symmetric differentiable tensor, the source, and $\kappa$ a non-zero constant, written $\kappa_{\rm g}$ in the table of basic equations and in Paper II. The equation rests on two inputs: the null source law, $R_{ab}-\kappa T_{ab}=f\,g_{ab}$ for a function $f$ (I.12.I01), which for a metric with one temporal direction is the same as $R_{ab}k^ak^b=\kappa\,T_{ab}k^ak^b$ for every null direction $k$ (II.03.T01), and conservation of the source, $\nabla^aT_{ab}=0$ (I.12.I02). A route to the first from horizons, under further conditions, is in Paper II (II.03.C03). With the contracted identity $\nabla_eR=2\nabla^aR_{ae}$ (I.12.T04), which holds for a metric of class $C^3$, the divergence of the source law gives

$$\nabla^aT_{ab}=0\iff\nabla_b\,(2f-R)=0 ,$$

and on a connected region $2f-R$ is one constant, written $-2\Lambda$. The equation has the form of Einstein's equation with a cosmological constant. Either conservation or the constancy of $\Lambda$ may be assumed, and the other follows; the theory assumes conservation.

### 12.3 Motion of a pressureless source

For $T^{ab}=\mu u^au^b$ with differentiable $\mu$, $u$ and $g(u,u)=-1$, conservation holds exactly when (I.12.C05)

$$\nabla_a(\mu u^a)=0,\qquad\mu\,a^b=0 ,$$

with $a$ the acceleration of $u$: where the density is not zero the lines of $u$ are geodesics. This follows from conservation alone. As an interpretation, no gravitational force appears: the motion is that of the source in the effective geometry, and in the theory gravitation is treated as a phenomenon of the deformation of time and space, not as an independent force.

Appendix A.12 gives the proofs with their conditions, the shear and the circular branch of the generator, and the composition of transports between frames (I.12.T03).


## 13. Statistical moments and fluctuations

*Paper I, chapter 13.*

### 13.1 The mean and the variance of a tilted state

$$B=\varphi_t(X),\qquad B'+B^2=\varphi_t(X^2),\qquad B'=\varphi_t(X^2)-\varphi_t(X)^2 . \qquad\text{(I.13.T03)}$$

A state $\varphi$ is a linear functional on a unital complex algebra with involution, with $\varphi(I)=1$ and $\varphi(X^*X)\ge0$ (I.13.D01); this realization of a state is a choice. For an element $X$, in formal power series in $t$, $M(t)=\varphi(e^{tX})$ is the generating function, $\varphi_t(Y)=\varphi(Ye^{tX})/M(t)$ the tilted functional and $B=M'/M$. The relation is the differentiation of chapter 2 (I.02.T02) with $G=M$ and $D=d/dt$:

$$M'=\varphi(Xe^{tX}),\qquad M''=\varphi(X^2e^{tX}),\qquad B'+B^2=\frac{M''}{M} .$$

The logarithmic derivative of a generating function satisfies the second principle with $K=M''/M$, a source that is computed here from the state. The square of the mean and the variance of a tilted state are the two terms of one relation: for a self-adjoint $X$ in a norm-closed algebra of bounded operators that contains the identity and all adjoints, and real $t$, $\varphi_t$ is a state on the norm-closed commutative algebra generated by $X$ and the identity, and $B'$ is its variance.

### 13.2 Energy and the partition function

For finitely many levels $E_i$ with $Z(\beta)=\sum_ie^{-\beta E_i}$, the same relation for the energy and the parameter $-\beta$ reads (I.13.T06)

$$U=-(\ln Z)',\qquad U'=-\big(\langle E^2\rangle-\langle E\rangle^2\big) ,$$

where $\langle Q\rangle=\sum_ip_iQ_i$ with $p_i=e^{-\beta E_i}/Z$. The mean energy decreases strictly in $\beta$ when the levels are not all equal.

### 13.3 The selection of the Gibbs weights

The relation of section 13.1 holds for every state; it does not say which state describes a system. Aggregation gives the covariance of a sum as the sum of the covariances, with no assumption of independence (I.13.T01), and the variance of the mean of $N$ elements, that sum divided by $N^2$, tends to zero exactly when the sum is $o(N^2)$ (I.13.T02): concentration is a condition on correlations. A further rule selects the weights. Among strictly positive weights $q$ on finitely many levels, with total one and a given mean energy, the entropy $-\sum_iq_i\ln q_i$ is largest at the Gibbs weights and only there (I.13.T05):

$$p_i\propto e^{-\beta E_i} ,$$

by the inequality $\sum_iq_i(\ln q_i-\ln p_i)\ge0$, with equality only for $q=p$; one $\beta$ exists for each mean strictly between the least and the greatest level. The rule of the largest entropy at fixed mean is an input of this selection, and the entropy functional is a selected representation. A second condition gives the same weights: for jumps between the levels with constant positive rates in detailed balance relative to the Gibbs weights of a reservoir, these weights are stationary, and the entropy production is non-negative and vanishes exactly at them (I.13.C01).

Appendix A.13 gives the proofs, the domains of sums, integrals and traces (I.13.T04), and the absence of a trace for a free particle on the whole of space (I.13.P01).


## 14. Amplitudes and joint quantum numbers

*Paper I, chapter 14.*

### 14.1 The inner product of a state

$$\langle[x],[y]\rangle=\varphi(x^*y) . \qquad\text{(I.14.T01)}$$

$\varphi$ is a state on a unital complex algebra with involution (I.13.D01), with no norm assumed; $x\mapsto[x]$ is a linear map of the algebra into a complete complex inner product space $\mathcal H_\varphi$, in which the classes $[x]$ are dense; two elements have one class exactly when $\varphi((x-y)^*(x-y))=0$. The algebra and the state are a selected realization, not derived from the two principles. With $\Omega=[1]$,

$$\lVert\Omega\rVert=1,\qquad\varphi(a)=\langle\Omega,[a]\rangle,\qquad\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle .$$

A state determines its own inner product, and no Hilbert space is postulated beforehand. An amplitude is an inner product $\langle u,v\rangle$ of two vectors of that space (I.14.D01).

### 14.2 Joint labels of commuting operators

A label distinguishes reproducibly readable sectors of a compatible family of actions (I.14.D02); in finite dimension it is a value attached to the range of a projection. Let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$, the $a_i$ pairwise distinct, the $b_j$ pairwise distinct, each family of projections with $P_iP_{i'}=\delta_{ii'}P_i$ and $\sum_iP_i=1$. Then (I.14.T02)

$$AB=BA\iff P_iQ_j=Q_jP_i\ \text{for all } i,j ,$$

since each $P_i$ is a polynomial in $A$ and each $Q_j$ one in $B$. In that case the products $P_iQ_j$ are projections that annihilate one another and add to the identity, and on the range of $P_iQ_j$ the operators have the values $a_i$ and $b_j$. A joint label, or joint quantum number, is a pair $(a_i,b_j)$ with $P_iQ_j\neq0$; the rank of $P_iQ_j$ is its degeneracy. If $A$ and $B$ do not commute, their joint labels do not resolve the whole space (I.14.X01).

### 14.3 Weights of the joint labels

For self-adjoint commuting $A$, $B$ as above and a state given by a density matrix $\rho$, the weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and for every polynomial $p$ (I.14.T03)

$$\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij} ,$$

by inserting $1=\sum_{ij}P_iQ_j$. The mean of a polynomial in the two operators depends on the state only through the weights of the joint labels. A label names a sector; a reading assigns a number to every state, including states that lie in no single sector. An operator $T$ commuting with $A$ and $B$ obeys the selection rule $(P_iQ_j)\,T\,(P_{i'}Q_{j'})=0$ for different joint labels, and an evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ keeps every weight $w_{ij}$.

These statements are proved in finite dimension. For the coordinate on the line, acting by multiplication on the square-integrable functions, no single value has an eigenvector (I.14.T04): weights belong to sets of values, by the cited spectral theorem (I.14.K01). The label of a representation is the class of an isotypic block (I.14.K02).

Appendix A.14 gives the proofs, complete families of labels (I.14.T03), the three spectral types of an energy operator (I.14.T05), and the foundations of composition, fields and exchange.


## 15. Outcome weights and the change of state

*Paper I, chapter 15.*

### 15.1 The weight of an outcome

$$p_j=\mathrm{Tr}(\rho E_j)\ge0,\qquad\sum_jp_j=\mathrm{Tr}\,\rho=1 . \qquad\text{(I.15.T01)}$$

In finite dimension a state is a positive semidefinite matrix $\rho$ of trace one; this trace realization is a choice. An effect is a positive semidefinite self-adjoint matrix $E_j$, and the family is complete, $\sum_jE_j=1$ (I.15.D01). Positivity is one line: with $E=B^\dagger B$,

$$\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)\ge0 .$$

Positivity uses $\rho\ge0$ and $E\ge0$; normalization uses completeness and the trace of $\rho$. Neither uses any interpretation of the weights.

That the weight $p_j$ is read as a probability, the relative frequency of the outcome in repeated trials, is an input (I.15.I01). Without it, the weight concentrates: in the product $\psi^{\otimes N}$ of one normalized vector the part in which the frequency of an outcome differs from its weight $p$ by more than $\delta>0$ has a squared norm of at most $p(1-p)/(N\delta^2)$ (I.15.T02); a rule for small weights must still be assumed in order to pass from weights to observed frequencies.

### 15.2 The update singled out by two conditions

The change of state after an outcome is taken to be an operation, $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. If, for an outcome with projection $P$, the total weight of the operation is $\mathrm{Tr}(P\rho)$ for every state and the operation leaves unchanged every state for which the outcome is certain, $P\rho P=\rho$, then it is (I.15.C01)

$$\rho\ \mapsto\ P\rho P .$$

The weight condition is $\sum_aK_a^\dagger K_a=P$, so that $K_a=K_aP$; the second condition makes every vector of the range of $P$ an eigenvector of $K_a$, hence, for $P\neq0$, $K_aP=c_aP$ with $\sum_a\lvert c_a\rvert^2=1$; for $P=0$ every $K_a$ vanishes. That the change is an operation, and the two conditions, are assumptions proposed here. Where the weight is not zero the normalized update is a state; when the measurement with the same complete family of projections is repeated, a repetition of the same outcome leaves the updated state unchanged and every other outcome is excluded (I.15.T03).

### 15.3 The state of a subsystem

With the partial trace $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$ over the second factor of a product, local expectations are kept for every operator $A$ on the first part (I.15.T05):

$$\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big) .$$

The reduced matrix of a state is a state. Restriction is neither an update nor a reading of weights as probabilities: it uses no outcome and no interpretation.

Appendix A.15 gives the proofs, the properties of the update in full (I.15.T03), the correlations of a composite (I.15.T06), and the criterion of entanglement (I.15.T07).


## 16. Evolution after the removal of scale

*Paper I, chapter 16.*

### 16.1 The condition for a reduced evolution

$$\big(\exists\,V_t:\ P\,U_t=V_t\,P\big)\iff\big(PG_1=PG_2\Rightarrow P\,U_tG_1=P\,U_tG_2\big) . \qquad\text{(I.16.T01)}$$

For every admissible $t$ and all states $G_1$, $G_2$: a reduced evolution $V_t$ of the readings exists exactly when equal readings stay equal. $P$ is the map, onto its image, that removes the scale, and $U_t$ is the full evolution, with $U_{t+s}=U_tU_s$. This is the criterion of I.06.T05 with $P$ the removal of scale: $U_t$ must respect the fibres of $P$. If $V_t$ exists, equal readings evolve to $V_t$ of one reading; conversely $V_t$ is defined on a reading as the reading of the evolved state of any state with that reading, and the condition makes the choice of state immaterial. Then

$$V_{t+s}(PG)=P\,U_t(U_sG)=V_t(P\,U_sG)=V_tV_s(PG) .$$

The reduced evolution is unique on the image of $P$, and its datum is a reading: the criterion is exactly what makes a reading a sufficient datum. The class of admissible states and parameters is part of the statement; on a smaller class of states the condition is weaker.

### 16.2 A scale that cannot be removed

Let a state be a pair $(x,s)$ with $P(x,s)=x$ and (I.16.X01)

$$U(x,s)=(x+s,\,s) .$$

The states $(0,0)$ and $(0,1)$ have the reading $0$; after the evolution their readings are $0$ and $1$. One such pair refutes the reduction (I.16.T02), so no evolution of $x$ alone exists; with $s$ retained, $U$ is a well-defined evolution. Whether a set of readings is complete depends on the readings and on the dynamics together, not on the number of coordinates: under $\dot x=-ax+bs$, $\dot s=-cs$ with $b\neq0$ the reading $x$ fails and the pair $(x,\dot x)$ succeeds, since $s=(\dot x+ax)/b$ (I.16.X02).

### 16.3 A scale action under a linear aggregation

Let $F(r)=\sum_kr^kP_k$ be a scale action with complementary projections (chapter 21, I.21.C01), over an infinite field, and $A$ a linear aggregation. An induced action on the aggregated readings exists exactly when (I.16.T03)

$$P_k(\ker A)\subseteq\ker A\qquad\text{for every }k .$$

The fibres of a linear map are the translates of its kernel, so they are respected exactly when the kernel is kept by every $F(r)$, $r\neq0$. For $v$ in the kernel this is $\sum_kr^kAP_kv=0$ for infinitely many $r$, which makes every $AP_kv$ vanish.

Appendix A.16 gives the proofs, two populations whose equal mean and variance do not determine the later mean (I.16.X03), and a scale action without an induced action (I.16.X04).


## 17. Weighted averages and time averages

*Paper I, chapter 17.*

### 17.1 A time average and the state of largest entropy

$$\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)\ \text{ for every preparation }\rho\iff P_EAP_E=c_EP_E\ \text{ for every }E . \qquad\text{(I.17.C02)}$$

$H$ is a self-adjoint generator on a space of finite dimension, with spectral projections $P_E$; $\bar\rho$ is the average of the state $\rho$ over time, the limit as $T\to\infty$ of the mean of $e^{-itH}\rho\,e^{itH}$ over $0\le t\le T$; $\sigma$ is the state of largest entropy with the same weights $w_E=\mathrm{Tr}(\rho P_E)$ in the sectors; each $c_E$ is a number. The two states are

$$\bar\rho=\sum_EP_E\,\rho\,P_E,\qquad\sigma=\sum_E\frac{w_E}{d_E}\,P_E ,$$

with $d_E$ the dimension of the sector: the first keeps the state inside a sector and the second replaces it by the uniform one, so that they agree in a sector exactly when the state is already uniform there. For every function of the label

$$\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)\,w_E ,$$

which follows from the shared weights alone and does not test the statistical law.

The statement compares the two paths of derivation of the theory (I.17.D01): the analysis path, which starts from given elements and here uses the values of the label and the whole of $\rho$, and the statistics path, which starts from wholes and here uses the principle of largest entropy, an input that is not derived from the two principles. Neither path is the foundation of the other.

### 17.2 The weighted mean and affine laws

For real values, the weighted mean commutes with a change of values applied to every member, for all positive weights, exactly when the change is affine (I.03.P01, restated as I.17.T02). For the square the difference is the variance, for weights $\mu_i$ of total one (I.10.T03):

$$\sum_i\mu_iG_i^2-\Big(\sum_i\mu_iG_i\Big)^2=\sum_i\mu_i\Big(G_i-\sum_j\mu_jG_j\Big)^2 .$$

### 17.3 Aggregation in two steps

Aggregating weights along a map and then along a second map gives the same result as aggregating along the composite (I.17.T03):

$$\mathcal A_{32}\,\mathcal A_{21}=\mathcal A_{31} .$$

For positive weights, averaging inside the cells of a partition and then over the cells, with the totals as weights, likewise gives the average over the whole. The transport of readings through an aggregation is in general not multiplicative: the transported product of two readings is not in general the product of the transported readings.

Appendix A.17 gives the two paths in full (I.17.D01), the proofs, and the agreement of two routes to the correlations of a two-mode model (I.17.C01).


## 18. Maps that keep evolution and readings

*Paper I, chapter 18.*

### 18.1 Compatible maps and equal readings

$$F\,U_t=V_t\,F,\quad O_1=O_2\,F\qquad\Longrightarrow\qquad O_1\,U_t=O_2\,V_t\,F . \qquad\text{(I.18.T01)}$$

$F:Z_1\to Z_2$ is a map between the states of two representations, $U_t$ and $V_t$ are their evolutions, and $O_1$, $O_2$ are their readouts, with values in one set; the two conditions hold for every state of $Z_1$ and every admissible $t$. The first condition is compatibility, the second the preservation of the readout, and nothing else is used:

$$O_1(U_tx)=O_2(F\,U_tx)=O_2(V_t\,Fx) .$$

The converse fails. On pairs of bits, with $F$ and $U$ the identity, $V$ the flip of the second bit and both readouts the first bit, the readings agree after every number of steps while $F\,U\neq V\,F$ (I.18.X01): the evolutions differ in a component that is not read. A compatible map need not be invertible either (I.18.X02). Agreement of readings, compatibility and invertibility are three separate claims, and agreement found in an example does not show that a compatible map exists.

If $F$ is a bijection and both conditions hold, then $F^{-1}V_t=U_tF^{-1}$ and $O_2=O_1F^{-1}$, and the two representations carry the same information for these readouts. A compatible map that is injective and not onto has no two-sided inverse. A map that is onto and identifies states is a quotient when $U_t$ respects its fibres, which is exactly when $V_t$ exists (I.16.T01); when it identifies states that the evolution later separates, information is lost and no compatible $V_t$ exists.

### 18.2 Compression to a subspace

For a unitary $U$ and a closed subspace $K$ with orthogonal projection $P_K$, the compression keeps norms on $K$ in both directions of time exactly when (I.18.T02)

$$P_K\,U=U\,P_K .$$

Otherwise some vector of the subspace leaves it in at least one direction of time: the lost part of a vector $v$ has the norm $\lVert(1-P_K)Uv\rVert$, with $U^{-1}$ in place of $U$ for the backward direction.

Appendix A.18 gives the proofs, the two counterexamples in full (I.18.X01, I.18.X02), the weighted mean as a map (I.18.T03), and an example of each kind of map.


## 19. Errors at finite resolution

*Paper I, chapter 19.*

### 19.1 From sampled points to a domain

Two Lipschitz readings that agree to the tolerance $\varepsilon$ on sampled points satisfy on the whole domain

$$\sup_{z\in D}d\big(O_1(z),\,O_2(Fz)\big)\le\varepsilon+(K_1+K_2)\,\delta . \qquad\text{(I.19.T02)}$$

$O_1$ on $Z_1$ and $O_2$ on $Z_2$ are readings with values in one metric space with distance $d$, $F:Z_1\to Z_2$ is a map, and $D\subseteq Z_1$ is the domain of observation; $Z_1$ carries a distance, in which the Lipschitz constants and $\delta$ are taken; $O_1$ and $O_2\circ F$ are Lipschitz with constants $K_1$, $K_2$ on a set containing $D$ and the sampled points, and every point of $D$ lies within $\delta$ of a sampled point. The readings agree to the tolerance $\varepsilon$ on $D$ when the supremum is at most $\varepsilon$ (I.19.D01); one uniform tolerance is a choice. The bound is the triangle inequality applied twice, through a sampled point $z'$ within $\delta$ of $z$:

$$d\big(O_1(z),O_2(Fz)\big)\le d\big(O_1(z),O_1(z')\big)+d\big(O_1(z'),O_2(Fz')\big)+d\big(O_2(Fz'),O_2(Fz)\big)\le K_1\delta+\varepsilon+K_2\delta .$$

A finite sample tests the sampled points only; without a bound of this kind it gives no information about the points between them. The Lipschitz condition is sufficient, not necessary: with moduli of continuity the same proof gives $\varepsilon+\omega_1(\delta)+\omega_2(\delta)$.

### 19.2 Tolerances under composition and observation

By the same inequality (I.19.T02), tolerances add under composition of comparisons, $\varepsilon_1+\varepsilon_2$, provided the second comparison holds on the image $F(D)$; a change of values with Lipschitz constant $K$ gives $K\varepsilon$; and if observed values lie within $\eta$ of the readings, agreement to $\varepsilon$ gives observed differences at most

$$\varepsilon+2\eta ,$$

while observed differences at most $\varepsilon'$ give agreement to $\varepsilon'+2\eta$.

### 19.3 Exact agreement and equivalence

Exact agreement on $D$ is the case $\varepsilon=0$ (I.19.T01):

$$O_1=O_2\circ F\quad\text{on }D ,$$

with no statement about points outside $D$. A bijection that preserves the readings and intertwines the actions gives exact agreement on every domain, also after the actions; the converse fails. Mathematical equivalence, agreement at finite resolution and empirical support are thus three judgments: the second relates two models to each other on a domain specified beforehand, in common units with a stated calibration, and the third requires compatibility of a model with independent data that have their own bounds, so that two models can agree with one another and both disagree with experiment.

Appendix A.19 gives the proofs, the rule of comparison in full (I.19.D01), and the three judgments.


## 20. Variations at zero reading

*Paper I, chapter 20.*

### 20.1 The comparison of two outcomes and its reading

$$Z=\mathcal E_\lambda(AG,BG),\qquad F=P_\lambda(Z)=0 . \qquad\text{(I.20.D01)}$$

The equality action $\mathcal E_\lambda$ takes the two outcomes $AG$, $BG$ to the comparison data $Z$; the readout rule $P_\lambda$ gives the reading $F$; both may depend on a parameter $\lambda$. Agreement of the two outcomes, in this chapter also called their compatibility, is the vanishing of the reading, and the zero set of $F$ must represent the declared relation faithfully, which is a requirement on each model.

A zero of the reading is not the absence of structure; in this sense it is called a *structured zero*. For $Z=(u-v,\,u+v)$ with only the first component read, the reading is zero for every $t$ along $u=v=t$, while the second component has derivative $2$ (I.20.X01): the comparison data continue to change while the reading stays at zero.

### 20.2 The tangent equation

For $\mathcal E$ and $P$ differentiable, jointly in their arguments and in $\lambda$, along a differentiable path on which the reading vanishes (I.20.T01),

$$0=D_ZP_\lambda[\delta Z]+(\partial_\lambda P_\lambda)[\delta\lambda],\qquad \delta Z=D_1\mathcal E_\lambda[\delta(AG)]+D_2\mathcal E_\lambda[\delta(BG)]+(\partial_\lambda\mathcal E_\lambda)[\delta\lambda].$$

The reading is the constant zero along the path, so its derivative vanishes, and the chain rule for $P_\lambda(\mathcal E_\lambda(AG,BG))$ gives the two equations. The first term is the change of the argument of the rule, the second the change of the rule itself. The equation is a necessary condition on the first-order changes that keep compatibility; stationarity under arbitrary admissible tests is a separate matter, the subject of chapter 5. On any differentiable path over an interval of parameters, with $P$ jointly differentiable, the reading is zero throughout exactly when it is zero at one parameter and the rate on the right of the first equation vanishes at every parameter; on a set of parameters that is not an interval the statement fails (I.20.T02).

### 20.3 Readings of a class

Let a group act on the descriptions, with the class of a description its orbit. A functional $S$ is unchanged by the action exactly when it depends only on the class (I.20.T03):

$$S(g\cdot x)=S(x)\ \text{ for every } g\quad\Longleftrightarrow\quad S \text{ depends only on the class of } x .$$

Along a path that stays in one class, $S$ is then constant and its variation vanishes; no differentiability of the path is used. Invariance along the class does not give stationarity in every direction: on the plane with the vertical lines as classes, $S(a,b)=a^2$ has the horizontal derivative $2a$ (I.20.X03).

Appendix A.20 gives the proofs, the definition of an admissible variation (I.20.D02), and two ways in which a change of argument or rule enlarges the zero set (I.20.X02).


## 21. Discrete and continuous representations

*Paper I, chapter 21.*

### 21.1 Readouts with equal fibres

$$P_c=T\,P_d\ \text{ with } T \text{ a bijection}\quad\iff\quad P_d \text{ and } P_c \text{ have the same fibres} . \qquad\text{(I.21.T01)}$$

$P_d$ and $P_c$ are two readouts of one family onto their images, a discrete and a continuous one; such a $T$ is unique. If an evolution $U$ of the family induces evolutions $U_d$, $U_c$ of both readouts, then

$$T\,U_d=U_c\,T ,$$

which is a case of the relation $D\,T_d=T_c\,D$, in which a map $D$ from discrete to continuous data intertwines a discrete action $T_d$ with a continuous one $T_c$; here $D=T$, $T_d=U_d$ and $T_c=U_c$. It holds whenever both actions are induced from one evolution of common data. Two models are fully equivalent when a correspondence of their states reaches every state on both sides, preserves every reading and is preserved by every action (I.21.D01); this holds exactly when there is a bijection of the operational quotients, the sets of states modulo equality of all readings after every finite sequence of actions, that keeps every reading and intertwines every action. Finite checks do not establish it (I.21.X01).

### 21.2 Integral weights of a scale action

Let $F(r)=\sum_{k\in s}r^kP_k$ be the response of a scale action to the ratio $r$: matrices over a field of characteristic zero, $s$ a finite set of integers, with $F(1)=1$ and $F(rt)=F(r)F(t)$ for all $r$, $t$ of one infinite set of non-zero ratios. This is condition A; it does not follow from the two principles. Then (I.21.C01)

$$P_iP_j=\delta_{ij}P_i,\qquad\sum_kP_k=1,\qquad X=\sum_kk\,P_k ,$$

because $F(r)F(t)=\sum_{i,j}r^it^jP_iP_j$ and $F(rt)=\sum_k(rt)^kP_k$ agree for infinitely many $r$ and $t$, so that the coefficients of $r^it^j$ agree. The generator $X$ is $r\,\frac{d}{dr}F$ at $r=1$; its eigenvalues are the integers $k$ with $P_k\neq0$, the weights, and each projection is the Lagrange polynomial of $X$ at its weight. This is the known weight decomposition of a representation of the multiplicative group. The weights with their projections and the response at all ratios determine each other without any averaging. Composition alone does not give integral weights: $r\mapsto r^{\sqrt2}$ satisfies the law of composition and has none (I.21.X02).

### 21.3 Exponents of primes and the logarithm

For finitely supported families of integers $n=(n_p)$ on the primes (I.21.T04),

$$D(n)=\sum_pn_p\ln p$$

is additive and injective, and its image is dense in the line: it carries the multiplication of positive rational ratios to the addition of logarithms, and factorization inverts it on its image. No single exponent $n_p$ is a continuous function of the ratio, since the ratios $(p^n+1)/p^n$ tend to one while their exponent of $p$ is $-n$.

Appendix A.21 gives the proofs, the binary records with their isometry onto the unit interval (I.21.T03), and, under cited hypotheses, the response on a dense set of scales (I.21.C02).


## 22. The forms, the choices and the inputs

*Paper I, chapter 22.*

### 22.1 The record of forms and choices

The basic forms of the theory, the results of the paper and the choices and inputs on which they rest are collected in one register (I.22.D01), which contains no new proposition. Its first part lists these basic forms, none of which is derived in this paper, each with its local formula and the place where it is stated; the two principles stand first:

$$AG\doteq BG,\quad A\neq B;\qquad\mathcal L(X)+\mathcal R(X^2)=K . \qquad\text{(I.02.F01, I.02.F02)}$$

Its second part gives, for each group of chapters, the local formulas, the premises and choices, the identifiers of the foundational results, and the chapters of Papers II to IV in which each is developed. Its third part lists the principal choices and all inputs of the paper, each with its kind and the results that rest on it; a choice that concerns one chapter only is named in the section of Appendix A for that chapter. A choice is a selection among alternatives that remain possible; an input is assumed and not derived; a condition is a hypothesis of the statements named; data are fixed by the case considered. The inputs are the force rule and the square-root relation without an additive constant, the rule of the largest entropy at fixed mean and the rule of the largest entropy with given weights in the sectors, the weight of an outcome read as a probability, the null source law and conservation of the source.

Definitions that Papers II to IV share stand in this paper: the action, the reading, the state, the evolution, the family, the map between representations, the tolerance. The particular spectral relations, the conditions under which the collinear maps are read as a change of frame, the constitutive choices of each field theory and the particular models of exchange and transport are choices of the branch that uses them.

Appendix A.22 holds the three parts of the register in full.


## From actions to observable motion

Abstract Physics rests on two principles: two distinct actions on one object have equivalent outcomes, $AG\doteq BG$ with $A\neq B$, and an action on an element together with an action on its self-composition equals a source, $\mathcal L(X)+\mathcal R(X^2)=K$. In the product realization one differentiation of a first-order instance of the first principle gives the quadratic expression of the second as a coefficient, with no division (I.02.T02):

$$\nabla G=BG\ \Longrightarrow\ \nabla^2G=(DB+B^2)\,G .$$

A source $K$ given independently of the solution makes $DB+B^2=K$ an equation for the generator $B$. Three general equations connect the two principles with physics. A closed response is locally the differential of an action functional, $d\alpha=0\Rightarrow\alpha=dS$ (I.04.T06), and where, for a non-degenerate symmetric bilinear form, $\mathcal L$ is self-adjoint and the cubic form is invariant under cyclic permutation, the second principle is the stationarity of such a functional, $\delta S_0=0\iff\mathcal L(X)+\mathcal R(X^2)=K$ (I.05.C01). A differentiable two-way evolution of linear maps has a generator, $\partial_bG_b=X_bG_b$ (I.06.T04). An antisymmetric field strength has a conserved source (I.07.T03); rest energy and mass are read from the spectral relation of a branch, and charge from its response to a field (I.08.D03). In the chosen block class a configuration $s=f$ of the scale carries the effective geometry (I.10.T01)

$$g_{\mathrm{eff}}=g+h\,pp^{\mathsf T},\qquad p=\nabla f .$$

Three conditions select one direction of time, three of space and one of scale: a closed, pointed and total set of forward increments of history, a non-zero alternating operation of directions with values among the directions, equivariant under rotations, and one irreducible block (I.09.C01, I.09.C02, I.09.C03). Any two pairs of a positive clock rate and a positive definite spatial metric, prescribed on one domain, are the reductions of one set of data to two values of the scale (I.11.T04). Reciprocity and closure give the transformations that keep $c_*^2\,dt^2-dx^2$ on the hyperbolic branch, which is selected by a sign that is a datum (I.12.T02), and the null source law with conservation of the source, both inputs, gives the field equation (I.12.C04). The logarithmic derivative of the generating function of a state satisfies the second principle (I.13.T03), and the largest entropy at a given mean energy selects the Gibbs weights (I.13.T05). A state determines its inner product, $\langle[x],[y]\rangle=\varphi(x^*y)$ (I.14.T01), and in finite dimension the weights of outcomes, $p_j=\mathrm{Tr}(\rho E_j)$, are non-negative and normalized (I.15.T01); their reading as probabilities is an input. A coarser description has an evolution of its own, $P\,U_t=V_t\,P$, exactly when equal readings stay equal (I.16.T01).

Four questions are open: which classes of objects are admissible as scopes of the first principle (I.01.Q01); the reason for the quadratic form and for the two maps of the product realization (I.02.Q01); a correspondence between a discrete and a continuous description of a system with its evolution (I.21.Q01); and a general specification of the two paths of derivation, with a criterion that decides to which path a derivation belongs (I.17.Q01). Appendix B gives the full account of what is conditional and what is open. Paper II builds on the action, the geometry and the statistical foundations, Paper III on the states, the measurement and the reduction to a configuration of scale, and Paper IV on the three conditions for the directions and the geometry on a configuration, from which its common geometry is built, on the criterion for maps and on the reduction of scale.


## Statements, verification and the role of AI

### The numbered statements

A numbered statement carries the paper, the chapter, a letter for its class (F a basic form of the theory, D a definition, T a theorem, P a proposition, C a conditional theorem, I an input, H a choice, X an example or counterexample, N a numerical result, K a known result, Q an open question) and a number; a number that is missing is not in use. A statement marked *formal* has been verified in Lean 4, in full or, where marked *formal in part*, for the part named. A part described as proved by hand has a conventional written proof that is not formalized. Where a statement marked *formal* gives only the names of declarations, the formal proof is its proof. The Supplemental Material lists every statement with its evidence and the formal declarations.

### The connections made in the paper

Five connections are made; the table states each of them and the chapters in which it is made, and its last row names the register that collects them.

| Connection | What is shown | Chapters |
|---|---|---|
| From action to dynamics | if equivalent objects have equivalent images, the action descends to classes; this one result covers equality transformations, the projection of scale, and evolution across representations | 3 (descent along a map), 6 (evolution on a quotient), 16, 18 |
| From constitutive relations to mechanics and fields | in a differentiable integrable branch the response is $dS$; the second principle is equivalent to stationarity under stated conditions; the original relation is retained where these fail | 4, 5, 7, 8 |
| From geometry to physical actions | readings of time, space and scale; when a parameter represents time, a label a position, a family a change of scale | 6, 7, 9, 10, 11, 12 |
| From quantum action to statistics | amplitudes and the space of a state before composition; restriction to a subsystem; sectors of exchange | 14, 15 |
| Shared classical and quantum statistics | in a shared diagonal basis $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$; changes of weights and of energy structure separated | 13, 15 |
| Register | the forms, the choices and the inputs, with the results that rest on them | 22 |

Chapters 1 and 2 supply the two principles, and chapters 19 and 20 the comparison at finite resolution and the variation at zero reading; they are used by the connections and have no row of their own. Chapters 17 and 21 are partial: each states exactly what is proved and what remains open. Chapter 1 leaves one question open (which classes of objects are admissible as scopes), and chapter 2 leaves one open (I.02.Q01, the reason for the quadratic form).

### Known results

Established theory is used here as a comparison and not as the standard by which a result is admitted. Where a statement of this paper is a known result of mathematics, it is named as known, with its reference: the spectral theorem and the unitary group of a self-adjoint operator (chapters 6 and 14), the theorem on periods of closed one-forms (chapter 4), the decomposition of a completely reducible action (chapter 14), the comparison theorems of arithmetic tensor geometry (chapter 21, cited from a preprint and not verified). The inequality behind the minimum of the free energy is the classical one of Gibbs (1902) and of Klein (1931). The update rule singled out in chapter 15 is the projection rule of Lüders (1951), for non-degenerate outcomes that of von Neumann (1932), here obtained from two conditions on operations; the bound on correlations there is the inequality of Clauser et al. (1969), and the criterion of entanglement for mixed states is the necessary condition of the partial transpose, due to Peres (1996) and Horodecki et al. (1996). The construction of a space from a state in chapter 14 is that of Gelfand and Naimark (1943) and Segal (1947). The transformations of the hyperbolic branch of chapter 12 have the form of the Lorentz transformations along one direction, obtained from reciprocity and closure as in the derivations that go back to von Ignatowsky (1910); the field equation there has the form of Einstein's with a cosmological constant, and the route to it from a relation on horizons, which is in Paper II, is of the kind given by Jacobson (1995). The relation of chapter 2 between a first-order and a second-order equation is, for functions of one variable, the classical passage between a linear equation and its Riccati equation. What is new is not these facts but the place they take: each is obtained or, where so marked, cited inside one language of actions, with the conditions under which it holds stated and tested at their limits.

The original publications are given in Appendix A under *Known results* and in the references. No priority is claimed for the results named as known. Many of the other individual statements are elementary or standard in mathematics (factorization through a quotient, the composition of induced maps, Lagrange multipliers, unique factorization, the identity for a variance, the state without phases between sectors); what is offered here is their arrangement in one language, the conditions of each, and their formal verification.

### Role of AI

The ideas, concepts, names and research direction of this theory are due to the author. The author set them out in brief written form and gave them to an AI system (Claude, Anthropic).

From these texts the AI system developed the detailed derivations under the author's direction and wrote the formal text. The literature was collected by the author and the AI system.

The author reviewed the drafts and requested revisions. The formal statements were checked by the Lean 4 kernel in a build without network access; every program of the computations reproduces its stored output; the paper was reviewed by the AI system that wrote it, by a second model of the same provider, and by a model of another provider (ChatGPT, OpenAI), and each finding was verified before a change was made. The author takes responsibility for the content.


## References

### Literature

- Aczél (1966) — J. Aczél, *Lectures on Functional Equations and Their Applications*, Academic Press, New York, 1966.
- Bell (1964) — J. S. Bell, On the Einstein Podolsky Rosen paradox, *Physics* 1 (1964) 195–200.
- Born (1926) — M. Born, Zur Quantenmechanik der Stoßvorgänge, *Zeitschrift für Physik* 37 (1926) 863–867.
- Cirel'son (1980) — B. S. Cirel'son, Quantum generalizations of Bell's inequality, *Letters in Mathematical Physics* 4 (1980) 93–100.
- Clauser et al. (1969) — J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, Proposed experiment to test local hidden-variable theories, *Physical Review Letters* 23 (1969) 880–884.
- Einstein (1905a) — A. Einstein, Zur Elektrodynamik bewegter Körper, *Annalen der Physik* (4) 17 (1905) 891–921.
- Finkelstein (1963) — D. Finkelstein, The logic of quantum physics, *Transactions of the New York Academy of Sciences* 25 (1963) 621–637.
- Friedrichs (1934) — K. Friedrichs, Spektraltheorie halbbeschränkter Operatoren und Anwendung auf die Spektralzerlegung von Differentialoperatoren, *Mathematische Annalen* 109 (1934) 465–487, 685–713.
- Gelfand and Naimark (1943) — I. Gelfand and M. Neumark, On the imbedding of normed rings into the ring of operators in Hilbert space, *Matematicheskii Sbornik* 12 (54) (1943) 197–217.
- Gibbs (1902) — J. W. Gibbs, *Elementary Principles in Statistical Mechanics*, Charles Scribner's Sons, New York, 1902.
- Hartle (1968) — J. B. Hartle, Quantum mechanics of individual systems, *American Journal of Physics* 36 (1968) 704–712.
- Herbut (1969) — F. Herbut, Derivation of the change of state in measurement from the concept of minimal measurement, *Annals of Physics* 55 (1969) 271–300.
- Horodecki et al. (1996) — M. Horodecki, P. Horodecki and R. Horodecki, Separability of mixed states: necessary and sufficient conditions, *Physics Letters A* 223 (1996) 1–8.
- von Ignatowsky (1910) — W. von Ignatowsky, Einige allgemeine Bemerkungen über das Relativitätsprinzip, *Physikalische Zeitschrift* 11 (1910) 972–976.
- Jacobson (1995) — T. Jacobson, Thermodynamics of spacetime: the Einstein equation of state, *Physical Review Letters* 75 (1995) 1260–1263.
- Jaynes (1957) — E. T. Jaynes, Information theory and statistical mechanics, *Physical Review* 106 (1957) 620–630.
- Kato (1966) — T. Kato, *Perturbation Theory for Linear Operators*, Springer, Berlin, 1966 (2nd ed. 1976).
- Klein (1931) — O. Klein, Zur quantenmechanischen Begründung des zweiten Hauptsatzes der Wärmelehre, *Zeitschrift für Physik* 72 (1931) 767–775.
- Kraus (1983) — K. Kraus, *States, Effects, and Operations*, Lecture Notes in Physics 190, Springer, Berlin, 1983.
- Lang (2002) — S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002.
- Lorentz (1904) — H. A. Lorentz, Electromagnetic phenomena in a system moving with any velocity smaller than that of light, *Proceedings of the Royal Netherlands Academy of Arts and Sciences* 6 (1904) 809–831.
- Lüders (1951) — G. Lüders, Über die Zustandsänderung durch den Meßprozeß, *Annalen der Physik* (6) 8 (1951) 322–328.
- Mac Lane (1998) — S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, New York, 1998.
- The mathlib Community (2020) — The mathlib Community, The Lean mathematical library, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, New York, 2020, pp. 367–381.
- de Moura and Ullrich (2021) — L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science 12699, Springer, Cham, 2021, pp. 625–635.
- von Neumann (1932) — J. von Neumann, *Mathematische Grundlagen der Quantenmechanik*, Springer, Berlin, 1932.
- OpenAI (2026) — OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, OpenAI Math Release preprint, edition of 14 December 2026, identifier OAI:Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026, https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf (preprint; its statements are cited and not verified here).
- Peres (1996) — A. Peres, Separability criterion for density matrices, *Physical Review Letters* 77 (1996) 1413–1415.
- de Rham (1931) — G. de Rham, Sur l'analysis situs des variétés à *n* dimensions, *Journal de Mathématiques Pures et Appliquées* 10 (1931) 115–200.
- Schnakenberg (1976) — J. Schnakenberg, Network theory of microscopic and macroscopic behavior of master equation systems, *Reviews of Modern Physics* 48 (1976) 571–585.
- Segal (1947) — I. E. Segal, Irreducible representations of operator algebras, *Bulletin of the American Mathematical Society* 53 (1947) 73–88.
- Stone (1932) — M. H. Stone, On one-parameter unitary groups in Hilbert space, *Annals of Mathematics* 33 (1932) 643–648.
- Teschl (2009) — G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99, American Mathematical Society, Providence, 2009.


## Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

### A.1 Actions and observable equivalence

**Original forms used.** The first principle of the theory is the Abstract Equivalence Equation, called A0:

$$AG \doteq BG, \qquad A \neq B .$$

Two distinct actions on one object have equivalent outcomes. It is a principle of the theory; it is not derived here and is not a statement to be proved. The second principle, A1, is the subject of chapter 2.

**Proven results taken from other chapters.** This chapter uses no result of another chapter.

**Choices introduced in this chapter.** (i) In the propositions below, actions are binary and single-valued; other arities and multivalued operations are admitted by the theory but are not treated here. (ii) Where the action is partial, an equality $AG=BG$ is read as: both sides are defined and equal. (iii) The precise notion of a map between two structures of actions (statement I.01.D07) is a form proposed here for our notion of a realization.

**Notation.** $S$ is the type of actions, $M$ of objects, $N$ of outcomes. $c:S\times M\rightharpoonup N$ is a partial map. $AG$ stands for $c(A,G)$ where this is defined. We also write $AG=\Phi(A,G)$. $\doteq$ is the abstract equality action (chapter 20): the comparison of the two outcomes gives zero. In this chapter the outcomes themselves are compared, or a declared observation of them (I.01.D03).

#### The action

**I.01.D01 (Definition).** Let $S$, $M$, $N$ be types and let $c:S\times M\rightharpoonup N$ be a possibly partial operation on a specified domain of admissibility. The notation $AG$ means $c(A,G)$; $BG$ means $c(B,G)$. A single carrier with a partial binary operation is an equally valid model, in which $A$, $B$ and $G$ may all be transformations.

An action thus has two *inputs*, an element $A$ of $S$ and an object $G$ of $M$ in the domain of admissibility, and one *output*, the element $AG$ of $N$. The single carrier is the case $S=M=N$.

**What is not presupposed.** Adjacent symbols denote the specified combination or action, not necessarily ordinary multiplication. A0 requires no primitive time, space, derivative, linearity, associativity, commutativity, unit, inverse, or scalar field. The actions $A$ and $B$ are abstract actions or compositions, which may themselves take the place of objects. No split between action and state is therefore built into the definition: one element may stand in the place of an action in one instance and in the place of an object in another.

**I.01.D02 (Definition).** An *instance* of the first principle is a triple $(A,B,G)$ with $A,B\in S$, $G\in M$, such that $AG$ and $BG$ are both defined, $AG=BG$ in $N$, and $A\neq B$. Two undefined outcomes do not form an instance: both combinations must exist. 

#### Composition

The allowed composition separates two things that the notation $AG$ can hide: the *combination* $c$, which need not be associative, and the *composition of the maps of objects* that actions induce, which always is.

**I.01.T01 (Theorem; formal in part).** Let $A$ take objects of $M$ to $N$ and $B$ take objects of $N$ to a third type, each a partial map.

1. The composite of $B$ after $A$ is defined at $G$ exactly when $A$ is defined at $G$ and $B$ is defined at $AG$.
2. Composition of partial maps is associative wherever it is defined.
3. A composite is a partial map of objects. It need not be an element of $S$.

*Proof.* A composite of partial maps is defined at a point exactly when each step is, and associativity is that of composition of relations. As for (3), no closure of $S$ under composition has been assumed. ∎ *(Formal: `pcomp_isSome_iff`, `pcomp_assoc` for one type; `tcomp_isSome_iff`, `tcomp_assoc` for different types of objects and outputs.)*

**I.01.X01 (Example; formal).** The combination itself need not be associative, and coexisting actions need not commute. On the integers with $c(a,g)=a-g$: $(a-b)-g\neq a-(b-g)$ in general, while the maps $g\mapsto a-g$ compose associatively, as every family of maps does. The maps $g\mapsto a-g$ and $g\mapsto b-g$ do not commute for $a\ne b$: the composites are $g\mapsto a-b+g$ and $g\mapsto b-a+g$. *(Formal: `operation_need_not_be_associative`, `subtraction_maps_not_commute`; also `actions_need_not_commute`, for the pair $x\mapsto2x$, $x\mapsto x+1$.)*

Ordinary composition of functions is associative; a combination that is not associative must therefore be modelled as a distinct operation.

#### Readings and equivalence

**I.01.D03 (Definition).** If physical equivalence is weaker than mathematical equality, an equivalence relation or a map of observation is defined explicitly, and equality of the classes or of the outputs is used; exact equality is not silently replaced by approximate agreement.

In symbols, let $\sim$ be an equivalence relation on $N$, or let $o:N\to N'$ be a map of observation. The first principle is then read as $AG\sim BG$, respectively $o(AG)=o(BG)$. With $o$ declared, the triple $(A,B,G)$ is an instance, in the sense of I.01.D02, for the action $o\circ c$. The weaker reading is therefore the same definition applied to another map, and not a second definition. 

**I.01.D04 (Definition).** A *reading* is a map from outcomes to values. Two readings are *equivalent on a set* of outcomes when each is a function of the other on that set; they then identify and separate the same outcomes.

**I.01.D05 (Definition).** Let $K\subseteq M$ be a class of objects. Two actions $A\neq B$ are *equivalent on $K$* when $AG=BG$ for every $G\in K$. 

The content of the principle lies in the class over which the equivalence is asserted. The next theorem says what such an assertion gives and what it excludes.

**I.01.T02 (Theorem; formal).** Let the action be total, and write $A\sim_K B$ when $AG=BG$ for every $G\in K$.

1. $\sim_K$ is an equivalence relation on the actions. Two distinct actions are equivalent on $K$ exactly when they lie in one class.
2. *Replacement.* The classes act on the objects of $K$ by $[A]\,G=AG$, and the original action on $K$ factors through this action of the classes.
3. *The replacement is complete.* The action of the classes is faithful on $K$: two classes with the same outcome on every object of $K$ are equal.
4. *What is excluded.* If $A\sim_K B$, then $o(AG)=o(BG)$ for every object $G$ of $K$ and every map $o$ of the outcomes. No observation of the outcomes on an object of the class distinguishes the two actions.
5. *Strength.* If $K\subseteq K'$ then $A\sim_{K'}B$ implies $A\sim_K B$. The assertion on the larger class is the stronger.

For a partial action the same holds for the actions that are defined on every object of $K$; an action that is equivalent on $K$ to another is necessarily defined on all of $K$.

*Proof.* (1), (2), (4), (5) follow from the definitions. (3): two actions with the same outcomes on all of $K$ are in one class. ∎ *(Formal: `classSetoid`, `equivOn_iff_class`, `classAct`, `classAct_mk`, `classAct_injective`, `equivOn_excludes`, `classSetoid_mono`, `Action.EquivOn.definedOn`; (4) and (5) for partial actions, `partial_equivOn_excludes`, `partial_equivOn_mono`, `partial_classSetoid_mono`.)*

#### Realizations

**I.01.D06 (Definition).** A *realization* of an abstract physical structure consists of a mathematical representation, which preserves the specified operations on their domains, and a physical interpretation, which assigns to the represented objects their observable meaning, units, admissible states and operational tests. Two realizations are *equivalent* when the specified structure and the relevant observables are preserved; similarity of the form of their equations is not sufficient. 

**I.01.D07 (Definition; a form proposed here for the mathematical part of I.01.D06).** Let $\alpha:S\times M\rightharpoonup N$ and $\beta:S'\times M'\rightharpoonup N'$ be two structures of actions. A *map* $f:\alpha\to\beta$ is a triple of maps $f_S$, $f_M$, $f_N$ such that whenever $TG$ is defined with outcome $n$, $f_S(T)\,f_M(G)$ is defined with outcome $f_N(n)$. Maps compose, and the identity is a map. The physical interpretation, which is part of a realization, is not formalized.

**I.01.T03 (Theorem; formal).** Let $f:\alpha\to\beta$ be a map, and write $E(A,B)$ for the set of objects on which $A$ and $B$ are defined and agree.

1. *Agreement is preserved.* If $AG=BG$ then $f_S(A)f_M(G)=f_S(B)f_M(G)$.
2. *Instances are preserved when the actions stay distinct.* If $(A,B,G)$ is an instance and $f_S(A)\neq f_S(B)$, its image is an instance.
3. $f_M\big(E(A,B)\big)\subseteq E(f_SA,f_SB)$; and if $A$, $B$ are equivalent on a class $K$ and their images are distinct, the images are equivalent on $f_M(K)$.
4. *Reflection.* If $f_N$ is injective and $f$ reflects definedness, agreement is reflected. If moreover $f_S$ is injective, $(A,B,G)$ is an instance exactly when its image is.

*Proof.* (1) to (3) follow from the definition. (4): the two outcomes in $\alpha$ exist because definedness is reflected; their images are the common outcome in $\beta$; injectivity of $f_N$ makes them equal. ∎ *(Formal: `image_equalizer`, `agree_reflect`, `isInstance_iff`, `Hom.agree`, `Hom.isInstance`, `Hom.equivOn`.)*

Part (4) singles out the *faithful* realizations: those for which a triple is an instance exactly when its image is.

**I.01.X02 (Example; a preserved and a lost equivalence; formal).** Reduction of the integers modulo 6 is a map of the structures of multiplication. The instance $2\cdot 0=3\cdot 0$ of the integers is carried to an instance. The instance $2\cdot 3=4\cdot 3$ of the integers modulo 6 is not the image of an instance of the integers: a map need not reflect instances. *(Formal: `mod6_does_not_reflect_instances`; that $2$ and $3$ stay distinct modulo 6, so that the first image is an instance, `mod6_image_is_instance`.)* A preserved equivalence is the following: on the integers, congruence modulo 5 (the difference is a multiple of 5) is an equivalence preserved by addition and by multiplication, with $2\doteq7$ *(formal: `mod5_congruence_add_mul`)*; it identifies outcomes that strict equality separates.

#### The equations of chapter 1, with their domains and conditions

| Relation | Domain |
|---|---|
| $AG=c(A,G)$ | the pairs $(A,G)$ in the domain of admissibility of $c$ |
| instance of the first principle: $AG=BG$, $A\ne B$ | $AG$ and $BG$ both defined; equality in $N$, or of the declared observation $o$ |
| equivalence on a class: $AG=BG$ for all $G\in K$ | a class $K\subseteq M$ that is specified independently of the equality |
| composite of $B$ after $A$ at $G$ | $A$ defined at $G$ and $B$ defined at $AG$ |

This chapter contains no evolution, and hence no question of data or uniqueness arises.

#### Conditions and open points of chapter 1

**Conditional results.** I.01.T02 is stated for a total action, and for a partial action on the actions defined on the whole class. I.01.T03 (4) needs injectivity of $f_N$ and reflection of definedness.

**Representability alone.** That a given physical structure *is* a structure of actions in the sense of I.01.D01 is a matter of its realization (I.01.D06), which is specified where the structure is treated. Nothing in this chapter says that a particular class $K$ is admissible as the scope of the principle.

**Missing steps.**
- Which classes $K$ are admissible as scopes, and what gives an assertion of equivalence on a class its content, are open questions. A class obtained from the equality itself gives no content; the scope must be specified independently. *(Open question I.01.Q01.)*
- Actions of higher arity and multivalued operations, which we admit, are not treated in the propositions.
- The theory allows $A$ and $B$ to lie in different types with a declared common embedding, and a typed family of operations; the statements here take one type $S$ and one map $c$, which is the special case.
- The physical interpretation that is part of a realization is not formalized.

### A.2 From first to second order

**Original forms used.** The first and the second principle of the main text are called here A0 and A1; their names are the Abstract Equivalence Equation and the Abstract Generative Equation. (The core forms of the two theories described before chapter 10 are others.) They are two candidate relations of equal standing:

$$\text{A0:}\quad AG\doteq BG,\quad A\neq B; \qquad\qquad \text{A1:}\quad \mathcal L(X)+\mathcal R(X^2)=K .$$

A0 expresses the equivalence of the outcomes of distinct actions or compositions, and A1 expresses the combined contribution of an action on an object and an action on its quadratic composition. Neither is derived here. In A1, $\mathcal L(X)$ is the direct action on the element, $\mathcal R(X^2)$ the action on its self-composition $X^2=X\cdot X$ under a chosen associative product, and $K$ a source or constraint. 

**Proven results taken from other chapters.** This chapter uses the definition of an instance of A0 (I.01.D02).

**Choices introduced in this chapter.** The chapter chooses the *product realization*: an associative algebra $\mathfrak A$ with a map $D$ obeying the product rule, in which $\mathcal L=D$, $\mathcal R$ is the identity and $X=B$. The choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$ is a selected realization; its justification is open (statement I.02.Q01). Everything proved in Appendix A.2 (From the first-order relation to the second-order relation) and after holds in this realization and is not claimed outside it.

**Notation.** $D$ is an additive map of $\mathfrak A$ with $D(ab)=D(a)b+aD(b)$. On a left module $\mathsf M$ of $\mathfrak A$, $\nabla$ is an additive map with $\nabla(aG)=D(a)G+a\nabla G$. For functions of one real variable $D$ is the derivative and is written with a prime.

#### The two principles, separately

**I.02.F01 (Original form A0).** $AG\doteq BG$ with $A\neq B$, as in chapter 1.

**I.02.F02 (Original form A1).** $\mathcal L(X)+\mathcal R(X^2)=K$.

The two principles are related as follows. In the product realization the first-order relation, an instance of the first, leads to the second-order form of the second by the bridge (I.02.T02). The reverse steps need conditions, and with a source given beforehand the two relations can come apart: in the product realization the first-order relation can hold while the second principle with the given source fails (I.02.X03), and the second principle can hold while the first-order relation fails (I.02.X04). In a realization that has only algebraic operations, both can hold on a set of solutions although no rule of generation is present:

**I.02.X01 (Example; formal).** On the real numbers take $A(g)=g$, $B(g)=g^2$, $X=g$, $\mathcal L(X)=X$, $\mathcal R(Y)=-Y$, $K=0$. Both forms select exactly $0$ and $1$. Take instead $A(g)=3g$, $B(g)=g^2+2$, $\mathcal L(X)=3X$, $\mathcal R(Y)=-Y$, $K=2$. Both forms select exactly $1$ and $2$. In the first, every multiplicative bijection fixes $0$ and $1$. These models have distinct actions, solutions and exclusions, but use no scale, no rotation and no continuity (over the field of three elements the same equations have the same solutions): none of scale, rotation and continuum is entailed by the two principles alone. *(Formal: `first_model_solutions`, `second_model_solutions`, `model_solutions_mod_three`, `multiplicative_bijection_fixes`.)*

**I.02.X02 (Example; formal).** A0 has instances in which both actions are invertible. In real two-by-two matrices with the matrix product,

$$G=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad A=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad B=\begin{pmatrix}1&0\\0&2\end{pmatrix}:\qquad AG=BG=G,\quad A\neq B .$$

*(Formal: `matrix_witness`; `matrix_witness_invertible`, that both actions are invertible.)*

**I.02.T01 (Theorem; formal).** Let the action be the product of a monoid. If $G$ is right-cancellable, that is, if $TG=T'G$ implies $T=T'$, then A0, read with equality of the products (I.01.D02), has no instance at $G$. In particular it has none at a $G$ with a right inverse.

*Proof.* If $G$ is right-cancellable and $AG=BG$ then $A=B$ by definition. If $GG'=I$ then $T=T(GG')=(TG)G'=(T'G)G'=T'$. ∎ *(Formal: `no_instance_of_right_cancel`, `right_cancel_of_right_inverse`.)*

So instances of A0 under a product occur at objects that cannot be cancelled. The obstruction concerns the object and not the actions, as I.02.X02 shows.

#### From the first-order relation to the second-order relation

The central proposition of the chapter is the following; for functions of one real variable it is written $G'=XG\Rightarrow G''=(X'+X^2)G$.

**I.02.T02 (Theorem, the bridge; formal).** Let $\nabla G=BG$ for some $B\in\mathfrak A$ and $G\in\mathsf M$. Then

$$\nabla^2G=(DB+B^2)\,G .$$

In particular, if $DB+B^2=K$ then $\nabla^2G=KG$. No inverse of $G$ is used.

*Proof.* $\nabla^2G=\nabla(BG)=D(B)\,G+B\,\nabla G=D(B)\,G+B(BG)=(DB+B^2)\,G$: the rule for $\nabla$ with $a=B$, then $\nabla G=BG$, then associativity of the module action. No division occurs at any step. ∎ *(Formal: `bridge`; in the algebra acting on itself, `second_derivative_of_first_order`.)*

*How the two principles meet here.* The relation $\nabla G=BG$ is an instance of A0 when the two actions on $G$, the map $\nabla$ and left multiplication by $B$, both additive maps of $\mathsf M$, are distinct. (If $\nabla$ is itself left multiplication by $B$, the relation holds for every $G$ and is no instance.) The relation $DB+B^2=K$ is A1 in the product realization, with $X=B$. In this setting the object $X$ of the second principle is the second action of the first. A0 alone does not imply this bridge for an arbitrary composition or an arbitrary action.

#### The first reverse step: cancelling $G$

From $\nabla^2G=KG$ and $\nabla G=BG$ the bridge gives $(DB+B^2-K)\,G=0$. To conclude $DB+B^2=K$ one must cancel $G$ on the right.

**I.02.T03 (Theorem; formal).** In the algebra acting on itself, let $DG=BG$ and let $G$ be invertible. Then $DB+B^2=K$ holds exactly when $D^2G=KG$.

*Proof.* One direction is I.02.T02. For the other, $(DB+B^2-K)G=0$, and multiplication on the right by $G^{-1}$ gives the claim. ∎ *(Formal: `riccati_iff_second_order`.)*

**I.02.X03 (Counterexample; formal).** Cancellation fails when $G$ is not right-cancellable. In real two-by-two matrices depending on $t$, let

$$X=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad G(t)=\begin{pmatrix}e^{t}&0\\0&0\end{pmatrix},\qquad K=\begin{pmatrix}1&0\\0&2\end{pmatrix}.$$

Then $G'=XG$, and $X'+X^2=X$. So $G''=XG=KG$, because $(X-K)G=0$; but $X'+X^2=X\neq K$. The second-order relation holds with a source $K$ that does not satisfy the second principle. *(Formal: `not_cancellable`, the algebra; `not_cancellable_derivatives`, the derivatives $G'=XG$ and $(XG)'=KG$, entry by entry.)*

#### The second reverse step: recovering the first-order relation

**I.02.T04 (Theorem; formal).** For real functions with $X$ differentiable, let $G''=(X'+X^2)G$ and put $Y=G'-XG$, the *defect*. Then $Y'=-XY$. On the line, with $X$ continuous, if $Y(t_0)=0$ at one $t_0$, then $Y=0$ for all $t$.

*Proof.* $Y'=G''-X'G-XG'=(X'+X^2)G-X'G-XG'=-X(G'-XG)$. With $P$ a primitive of the continuous $X$, $(e^{P}Y)'=0$, so $e^PY$ is constant and vanishes at $t_0$. ∎ *(Formal, on the line: `defect_equation`, `defect_vanishes_diff`. On an interval the same argument applies; by hand.)*

*Remark (a factorization, proved by hand).* In every product realization, ${(\nabla+B)(\nabla-B)G}=\nabla^2G-(DB+B^2)G$, since $\nabla(BG)=(DB)G+B\,\nabla G$. So with the defect $Y=\nabla G-BG$ the second-order relation $\nabla^2G=(DB+B^2)G$ holds exactly when $\nabla Y=-BY$. The bridge I.02.T02 is the case $Y=0$, and the equation of the defect in I.02.T04 holds in every such realization; only the step from a zero at one parameter to a zero throughout uses the real line.

If the first-order relation holds at one parameter, it therefore holds throughout. The derivation uses that $X$ is differentiable and $G$ twice differentiable; the uniqueness step uses only the continuity of $X$.

**I.02.X04 (Counterexample; formal).** Without the condition at one parameter the second-order relation does not select a first-order relation. With $B=0$, $K=0$ and $G(t)=t$: $DB+B^2=K$ and $D^2G=KG$, while $DG=1\neq0=BG$. *(Formal: `no_converse` in real polynomials; `second_order_extra_solution` for real functions.)*

#### The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| A0: $AG\doteq BG$, $A\ne B$ | chapter 1 |
| A1: $\mathcal L(X)+\mathcal R(X^2)=K$ | $X$ in a set with an associative product; $\mathcal L$, $\mathcal R$ maps from it into one commutative group, written additively; $K$ an element of that group, a source, not necessarily constant |
| product realization of A1: $DB+B^2=K$ | an associative algebra with a map $D$ obeying the product rule |
| bridge: $\nabla G=BG\Rightarrow\nabla^2G=(DB+B^2)G$ | any $G$, invertible or not |
| $DB+B^2=K\Leftrightarrow D^2G=KG$, given $DG=BG$ | the algebra acting on itself; $G$ invertible |
| $G''=(X'+X^2)G$ and $Y(t_0)=0\Rightarrow G'=XG$ | real functions on an interval; $X$ differentiable |

The data of the first-order relation $G'=XG$ on an interval are a value $G(t_0)$; existence and uniqueness for continuous $X$ are those of a linear equation of first order. The second-order relation needs two data, $G(t_0)$ and $G'(t_0)$; it agrees with the first-order relation exactly on the data with $G'(t_0)=X(t_0)G(t_0)$ (I.02.T04).

#### Conditions and open points of chapter 2

**Conditional results.** The statements I.02.T02, I.02.T03, I.02.X03, I.02.T04 and I.02.X04 hold in the product realization. I.02.T03 assumes $G$ invertible, which suffices for the cancellation (what the proof uses is that $aG=0$ implies $a=0$); I.02.T04 holds for real functions on an interval, with $X$ differentiable.

**Representability alone.** That A1 takes the form $DB+B^2=K$ is a substitution, true for every map $D$; its content lies in the choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$. That a given $K$ is an independent source and not one defined from the solution is a condition on the use of the form: a $K$ that is defined only after $G$ has been chosen supplies no prediction.

**Missing steps.**
- The reason for the quadratic form and for the choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$ in the product realization. *(Open question I.02.Q01.)*
- The two principles are not shown to imply one another in general, and I.02.X01 shows that no generation, scale or rotation follows from them alone.

### A.3 Composition and aggregation

**Original forms used.** The chapter uses the action of chapter 1 (I.01.D01), with two remarks: an action may stand in the place of an object when roles and types permit, and a decomposition may be multivalued or undefined.

**Proven results taken from other chapters.** This chapter uses the condition for a composite of partial maps to be defined, and its associativity (I.01.T01); and the bridge of chapter 2 (I.02.T02), which is generalized here.

**Choices introduced in this chapter.** (i) In Appendix A.3 (Actions on wholes) a whole is represented as a weight on a set of elements. This is one representation, chosen here; it presupposes the set of elements, which the statistics path (chapter 17) does not require. (ii) The aggregation that carries a weight is an example. The theory imposes no aggregation.

**Notation.** A family is $(G_i)_{i\in I}$ with $I$ finite. $f_*w$ is the image of the weight $w$ under a map $f$ of the elements. $\kappa$ is a map from the objects of one level to those of another.

#### Composition

**I.03.T01 (Theorem; formal).**

1. $T_2\circ T_1$ exists at $G$ exactly when $T_1$ is defined at $G$ and $T_2$ at $T_1G$, and composition is associative wherever defined (I.01.T01).
2. An action has a left inverse on its range exactly when it is injective on its domain.
3. Two coexisting actions need not commute.

*Proof.* (1) is I.01.T01. (2): a left inverse on the range sends $T G$ back to $G$, which is well defined exactly when $TG=TG'$ implies $G=G'$. (3) follows from the example of I.01.X01. ∎ *(Formal: `pcomp_assoc`, `actions_need_not_commute`, `pcomp_isSome_iff`, `left_inverse_iff_injective`; for a partial action, `partial_left_inverse_iff_injective`.)*

#### Local, collective, self and cross-scale actions

**I.03.D01 (Definitions).**

- A *local* action changes one member of a family by a map of that member alone.
- A *collective* action changes every member.
- A *self-action* is $G\mapsto c(G,G)$, defined where the object is admissible as an action.
- A *cross-scale* action is given with a map $\kappa$ from the objects of one level to those of another. An action $T_1$ on the first level *descends* to an action $T_2$ on the second when $\kappa\circ T_1=T_2\circ\kappa$.

**I.03.T02 (Theorem; formal).**

1. Two local actions on different members commute. On the same member they need not. A change of one member that depends on another member need not commute with a change of that other member.
2. If $T_1$ descends to $T_2$ along $\kappa$, objects with the same image under $\kappa$ keep the same image after the action.

*Proof.* (1): the two changes act on different coordinates of the family. (2): $\kappa(T_1g)=T_2(\kappa g)$ depends on $g$ through $\kappa g$ only. ∎ *(Formal: `local_actions_commute`, `localAct_comm`, `cross_scale_descends`; the two failures of commutation, with the maps of Appendix M.9, `local_actions_same_member_fail`, `dependent_change_fails_to_commute`.)*

The condition of (2) is the first appearance of a criterion that returns in chapters 16 and 18: an action descends to a coarser description exactly when it respects the fibres of the map to that description. For a partial action this includes that the action is defined either on a whole fibre or nowhere on it.

#### Actions on wholes

In the representation of a whole as a finitely supported real weight on a set of elements (signed weights allowed), an action on elements is a map $f$ of the set, and the action that it induces on wholes sends a weight to its image under that map.

**I.03.T03 (Theorem; formal).** $(g\circ f)_*=g_*\circ f_*$ and $\mathrm{id}_*=\mathrm{id}$. Every rule of composition of actions on elements, a second iterate $f\circ f$ and a succession of local actions among them, therefore holds for the induced actions on wholes. The total weight is kept.

*Proof.* The weight of an element after $g_*f_*$ is the sum of the weights of the elements that $g\circ f$ sends to it. ∎ *(Formal: `whole_action_comp`, `whole_action_id`, `whole_action_total`.)*

**I.03.X01 (Example; formal).** Not every action on weights is carried over from one map of the set: no map of two elements sends the whole "all on the first" to the whole "half on each". This is a fact about the representation. It gives no criterion for separating the two paths of chapter 17, because a mixing is itself a weighted combination of maps of elements, and with a second factor the same mixing is induced by a map of an enlarged set. *(Formal: `mixing_not_from_elements`, `mixing_from_elements_of_a_larger_set`, `induced_keeps_concentration`.)*

#### Aggregation

**I.03.D02 (Definition).** An *aggregation* is an operation from finite families to objects. It is in general partial: it exists on a declared domain of families, and that domain is part of its definition. Its laws (associativity, commutativity, invertibility) are to be stated for each choice.

**I.03.X02 (Example; formal).** The mean of two values is not associative. The aggregation that carries a weight,

$$(w_1,x_1)\oplus(w_2,x_2)=\Big(w_1+w_2,\ \frac{w_1x_1+w_2x_2}{w_1+w_2}\Big),$$

exists when the total weight is not zero. For positive weights it is associative and commutative, and it gives the weighted mean of a family in every bracketing. It is not invertible: a decomposition of an aggregate is not unique. *(Formal: `mean_not_associative`; over every ordered field, in particular over the real numbers, `waggIn_assoc_comm`, associativity and commutativity, `bracketing_aggregate`, the weighted mean of a family of any size in every bracketing, and `waggIn_not_injective`; over the rational numbers also `wagg_assoc`, `wagg_comm`, `wagg_fold`, `wagg_not_injective`.)*

**I.03.P01 (Proposition; formal).** A change of values $\varphi$ that is applied to every member and keeps the weights commutes with the weighted aggregation for all positive weights and all families of values exactly when $\varphi$ is affine on the convex set of values. A family of equal values shows that the map of the aggregates can only be $\varphi$ itself. The weighted mean is thus a cross-scale map under which, among the collective actions that apply one change of values to every member, exactly the affine ones descend. *(Formal, for a law on a convex set of values in a real vector space: `mean_commutes_on_convex_set_iff_affine`; that the map of the aggregates can only be $\varphi$, `aggregate_map_eq_law_on_set`; that one exists exactly for an affine $\varphi$, `mean_descends_on_convex_set_iff_affine`. For real values: `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`, `aggregate_map_eq_law`, `mean_descends_iff_affine`; on a convex set of the line, `mean_commutes_on_convex_iff_affine`, `mean_descends_on_convex_iff_affine`.)*

*Proof.* If $\varphi$ commutes for all positive weights, then $\varphi(\lambda x+(1-\lambda)y)=\lambda\varphi(x)+(1-\lambda)\varphi(y)$ for every $\lambda$ between $0$ and $1$, which is affinity. The converse is direct. ∎ 

This is the precise sense in which acting before aggregation and acting after it differ: for a collective action that is not affine, the aggregate of the changed members is not in general the change of the aggregate.

#### The second-order form from composition alone

The bridge of chapter 2 used a product rule. Part of that bridge needs composition only.

**I.03.T04 (Theorem; formal).** Let $T$, $b$, $b'$ be maps of the objects that satisfy the rule of exchange $T\circ b=b'\circ T$. If $TG=bG$ then $T(TG)=b'(bG)$. If $T$ commutes with $b$ the second-order coefficient is exactly $b$ applied twice.

*Proof.* $T(TG)=T(bG)=b'(TG)=b'(bG)$. ∎ *(Formal: `second_order_from_composition`, `second_order_commuting`.)*

**I.03.T05 (Theorem; formal).** Let $D$ be additive on a ring with the twisted product rule $D(xy)=D(x)\,y+\sigma(x)\,D(y)$. If $DG=BG$ then

$$D^2G=\big(DB+\sigma(B)\,B\big)\,G .$$

With $\sigma$ the identity this is the bridge I.02.T02. With $D$ the difference of a sequence and $\sigma$ the shift it is the discrete identity: for the one-step generation $G_{n+1}=(1+B_n)G_n$ the quadratic term is $B_{n+1}B_n$.

*Proof.* $D^2G=D(BG)=D(B)G+\sigma(B)D(G)=D(B)G+\sigma(B)BG$. ∎ *(Formal: `twisted_generator_identity`, `discrete_generator_identity`, `discrete_minus_differentiable`; `difference_shift_twisted`, that the difference with the shift satisfies the twisted rule, and `discrete_identity_from_twisted`, the discrete identity derived from the twisted one.)*

One identity therefore covers the differentiable and the discrete product rule. The discrete case is limited to this one bridge; it is not a rule for discrete realizations in general.

#### Coexisting actions

**I.03.T06 (Theorem; formal).** Let $U$, $V$ be one-parameter groups in a group. If their product $t\mapsto U(t)V(t)$ is again a one-parameter group, then $U(t)$ and $V(s)$ commute for all $s$, $t$.

*Proof.* $U(s+t)V(s+t)$ equals $U(s)V(s)U(t)V(t)$ by hypothesis and $U(s)U(t)V(s)V(t)$ by the two group laws; cancel $U(s)$ on the left and $V(t)$ on the right. ∎ *(Formal: `product_group_forces_commuting`.)*

Read in the other direction: where two actions do not commute, the product of their evolutions is not a one-parameter group, and an evolution generated by their sum, which has to be constructed separately (I.07.C01), is not that product. A realization in which a local and a collective action coexist without commuting is given in Paper III (bosonic fields, III.07.C03).

#### The ratio of a reading under a family of actions

**I.03.T07 (Theorem; formal).** Let a monoid of actions act on a non-empty set of states and let $h$ be a positive reading. If $h(gy)=r(g)\,h(y)$ with $r(g)$ the same for all states, then $r(gk)=r(g)\,r(k)$ and $r(1)=1$. If the ratio depends on the state, $r(g,y)=h(gy)/h(y)$ satisfies $r(gk,y)=r(g,ky)\,r(k,y)$ and need not define a global factor (I.03.X03).

*Proof.* $h(gky)=r(g)\,h(ky)=r(g)\,r(k)\,h(y)$, with $r(g,ky)\,r(k,y)$ in place of $r(g)\,r(k)$ in the second case, and $h(y)>0$. ∎ *(Formal: `reading_ratio_multiplicative`, `reading_ratio_cocycle`; `no_global_factor` for the example.)*

**I.03.X03 (Example; formal).** For $h(y)=y^2+1$ under multiplication the ratio for $g=2$ is $5/2$ at $y=1$ and $37/10$ at $y=3$, so there is no global factor. *(Formal: `ratio_depends_on_state`, the two values; `no_global_factor`, that no constant factor exists.)*

#### The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $T_2\circ T_1$ at $G$ | $T_1$ defined at $G$, $T_2$ defined at $T_1G$ |
| descent: $\kappa\circ T_1=T_2\circ\kappa$ | a map $\kappa$ between two levels |
| $(g\circ f)_*=g_*\circ f_*$ | wholes as finitely supported weights on a set |
| $(w_1,x_1)\oplus(w_2,x_2)$ | total weight not zero; associative and commutative for positive weights |
| $D^2G=(DB+\sigma(B)B)G$ | a ring with an additive $D$ obeying the twisted product rule; $DG=BG$ |
| $r(gk)=r(g)r(k)$ | a monoid acting on states; a positive reading whose ratio does not depend on the state |

#### Conditions and open points of chapter 3

**Conditional results.** I.03.T03 and I.03.X01 hold in the representation of wholes as weights on a set. I.03.P01 holds for the weighted aggregation with positive weights. I.03.T05 in its discrete reading applies to the bridge by one-step generation.

**Representability alone.** The weighted aggregation is an example of an aggregation with a declared domain. No aggregation is imposed by the theory, and no theorem is stated about aggregations in general.

**Missing steps.**
- Wholes that are not weights on a set of elements are not treated.
- Results on cross-scale actions in particular realizations are in chapters 9 to 12 and 16; self-actions are defined and not developed.
- The realization of non-commuting coexisting actions is developed in Paper III, not here.

### A.4 Closed responses and action functionals

**Original forms used.** The chapter uses the two principles (chapter 2), each read as a relation on the objects.

**Proven results taken from other chapters.** This chapter uses the theorem on what a map of structures preserves and reflects (I.01.T03).

**Choices introduced in this chapter.** A relation is rendered as a subset of the objects. The statements on integrability are for a one-form of class $C^1$; the cited theorem on periods (I.04.K01) is used on a connected open domain of a finite-dimensional space. Histories are treated directly in I.05.T06 and I.05.T07; forms on spaces of field histories are not treated.

**Notation.** $R_i$ are relations on the set of objects, $S=\bigcap_iR_i$ their common solution set. $\alpha$ is a one-form; $\oint\alpha$ its integral over a closed curve.

**Known results.** The relation between closed forms, their periods and integrability used in this chapter is the theorem of de Rham (1931) in degree one.

#### The common solution set

**I.04.D01 (Definitions).** For relations $R_i$ on the objects:

- the *common solution set* is $S=\bigcap_iR_i$;
- *existence of each*: $R_i\neq\emptyset$ for every $i$;
- *joint compatibility*: $S\neq\emptyset$;
- *closure* under a set of operations: each operation maps $S$ into $S$;
- a map $\sigma$ *preserves* the relations when $R_i(g)\Leftrightarrow R_i(\sigma g)$ for every $i$.

**I.04.T01 (Theorem; formal).**

1. Joint compatibility can fail although every relation has solutions, and joint compatibility does not imply closure.
2. A preserving map satisfies $g\in S\Leftrightarrow\sigma g\in S$. So $\sigma^{-1}(S)=S$, and $\sigma(S)=S$ if $\sigma$ is onto.
3. Preserving maps are closed under composition, and the invertible ones form a group. A preserving map need not be invertible.

*Proof.* (2): an intersection is preserved when each member is. (3): a composite of maps preserving a relation in both directions preserves it; so does the inverse of a bijective one. The map of $\{0,1,2,3\}$ sending $0,1$ to $0$ and $2,3$ to $2$ preserves $\{0,1\}$ in both directions and is not invertible. (1) follows from I.04.X01. ∎ *(Formal: `common_solutions_preserved`, `existence_without_closure`, `modulo_seven_example`; `preserving_map_set_equalities`, the two equalities of (2); `preserving_maps_closed`, `preserving_map_not_invertible` for (3).)*

**I.04.X01 (Example; formal).** Modulo seven, the relations $g\equiv1$ and $g\equiv2$ each have solutions but have none in common. The set $\{g:g^2\equiv1\}$ is closed under multiplication and not under addition. *(Elementary; a program tests examples of the same kind, Appendix R.)* *(Formal: `modulo_seven_example`.)*

For the two principles the statement becomes the following theorem.

**I.04.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $A$, $B$ be maps of the objects and $P$ a further relation. A bijection $\sigma$ that commutes with $A$ and with $B$ and preserves $P$ in both directions sends joint solutions of $Ag=Bg$ and $P$ to joint solutions. *(Formal: `commuting_maps_joint_solutions`.)*

The group of such maps may act trivially on the solutions: in the first countermodel of chapter 2 (I.02.X01) every multiplicative bijection fixes both solutions.

#### Preservation under a realization

**I.04.T03 (Theorem; formal).** Let $f$ be a map of structures of actions (I.01.D07) and $E(A,B)$ the set where $A$ and $B$ agree. Then $f_M(E(A,B))\subseteq E(f_SA,f_SB)$, and when $f$ is faithful a triple $(A,B,G)$ is an instance exactly when its image is (I.01.T03). For the second principle: let $h$ be a homomorphism of algebras and $\psi$ linear with $\psi\circ\mathcal L=\mathcal L'\circ h$ and $\psi\circ\mathcal R=\mathcal R'\circ h$. Then

$$\mathcal L'(hX)+\mathcal R'\big((hX)^2\big)-\psi K=\psi\big(\mathcal L(X)+\mathcal R(X^2)-K\big),$$

so a solution $X$ for the source $K$ is carried to a solution $hX$ for the source $\psi K$; and if $\psi$ is injective, $X$ is a solution exactly when $hX$ is.

*Proof.* Use $h(X^2)=(hX)^2$ and the two intertwining relations. ∎ *(Formal: `image_equalizer`, `agree_reflect`, `residual_map`, `solution_map`, `solution_reflect`, `Hom.isInstance_iff`.)*

A realization therefore transports the operations, the two maps and the source together, and then transports the equation.

#### The solution set of the second principle

**I.04.T04 (Theorem; formal).** For $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ with $\mathcal L$, $\mathcal R$ linear:

1. $F(X+H)-F(X)=\mathcal L(H)+\mathcal R(XH+HX+H^2)$; the source cancels.
2. If $X$ is a solution for $K$, then $X+H$ is a solution for the same source exactly when $\mathcal L(H)+\mathcal R(XH+HX+H^2)=0$.
3. In the product realization, if $DB_1+B_1^2=K=DB_2+B_2^2$ then $E=B_1-B_2$ satisfies the linear equation $DE+B_1E+EB_2=0$.
4. If $X$ is a solution for $K$ and for $K'$, then $K=K'$.

*Proof.* (1): $(X+H)^2=X^2+XH+HX+H^2$. (3): $B_1^2-B_2^2=B_1(B_1-B_2)+(B_1-B_2)B_2$. (4): $K=\mathcal L(X)+\mathcal R(X^2)=K'$. ∎ *(Formal: `residual_difference`, `solution_iff_difference`, `riccati_difference`, `source_unique`.)*

Part (4) says that a solution determines its source. Where the source is defined afterwards, as $\mathcal L(X)+\mathcal R(X^2)$ of the solution chosen, the second principle is an identity and restricts nothing; it can have content only when the source, or a law for the source, is given independently of the solution.

#### An obstruction for two first-order relations

**I.04.T05 (Theorem; formal).** Let $D_1$, $D_2$ be two maps of a commutative ring with the product rule and $B_1$, $B_2$ two coefficients with $D_1B_2\neq D_2B_1$. Then no invertible $G$ satisfies both $D_1G=B_1G$ and $D_2G=B_2G$ with $D_1D_2G=D_2D_1G$.

*Proof.* From the two relations, $D_1D_2G=(D_1B_2+B_2B_1)G$ and $D_2D_1G=(D_2B_1+B_1B_2)G$. Their equality and the invertibility of $G$ give $D_1B_2=D_2B_1$. ∎ *(Formal: `row_system_obstruction`.)*

Each of the two relations may have invertible solutions separately. Their joint compatibility, for an invertible common solution on which the two derivations commute, needs the condition $D_1B_2=D_2B_1$, which is the closedness of the pair $(B_1,B_2)$. This connects the first half of the chapter with the second.

#### Integrability of a response

A *response* is a one-form $\alpha$ on a space of configurations: $\alpha_c(v)$ is the response at $c$ in the direction $v$. An *action* for it is a function $S$ with $dS=\alpha$.

**I.04.T06 (Theorem; the local statement; formal).** *(Proof: Appendix M.1.)* Let $\alpha$ be of class $C^1$ and closed. Then on every open region that is star-shaped about a point $c_0$ the radial integral

$$S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau$$

is an action for it, unique up to a constant.

*(Formal, on an open region of any real normed space and for a differentiable form whose derivative is symmetric: `radial_integral_is_action`; the uniqueness, `action_unique_up_to_constant`. For the response of the theory on a linear space of histories: `response_symmetric`, `action_radial_integral`, `action_variation_is_response`; see chapter 5.)*

**I.04.K01 (Known result; cited).** On a connected open domain, $d\alpha=0$ is necessary for $\alpha=dS$. It is sufficient on a simply connected domain. In general a closed form is exact exactly when its periods over generators of the first homology vanish. *(The standard theorem of de Rham in degree one; cited, not proved here.)*

**I.04.X02 (Counterexample, a closed form without a primitive; formal).** On the plane without the origin,

$$\alpha=\frac{-y\,dx+x\,dy}{x^2+y^2}$$

is closed, and its period round the origin is $2\pi$. Hence no single-valued action exists. The angle is an action on the plane cut along a half-line, and it jumps by the period across the cut. *(Formal: `angle_form_closed`, `angle_form_no_primitive`, `angle_form_period`, on the unit circle; the plane cut along the half-line of the non-positive $x$, `angle_is_action_on_cut_plane`, `angle_jumps_by_period_across_cut`.)*

**What the periods do not obstruct.** The condition $\alpha_c=0$ is meaningful whether or not the periods vanish, and on every simply connected part it is the stationarity of an action there. Existence of solutions, closure of the solution set and integrability of the response are three different questions.

#### The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $S=\bigcap_iR_i$ | relations on one set of objects |
| $g\in S\Leftrightarrow\sigma g\in S$ | $\sigma$ preserves every $R_i$ in both directions |
| $D_1B_2=D_2B_1$ | necessary for a common invertible solution of two first-order relations with commuting $D_1$, $D_2$ |
| $d\alpha=0$ | necessary for $\alpha=dS$; sufficient on a simply connected domain |
| $\oint\alpha=0$ over generators of the first homology | necessary and sufficient, with $d\alpha=0$, on a connected open domain |

#### Conditions and open points of chapter 4

**Conditional results.** I.04.T05 holds for a commutative ring and an invertible $G$. I.04.T06 is local. The global statement is the cited theorem I.04.K01.

**Representability alone.** Rendering a relation as a subset, and a response as a one-form, are representations chosen for these statements.

**Missing steps.**
- Integrability is treated for a one-form only; the theorem on periods is cited and not proved here.
- Periods of responses on spaces of field histories are not claimed.

### A.5 Stationarity of the quadratic equation

**Original forms used.** The chapter uses the second principle with its residual $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ (chapter 2). One caution applies to every variational step: stationarity under arbitrary admissible tests requires a separate check.

**Proven results taken from other chapters.** This chapter uses the local statement on closed responses (I.04.T06), the cited theorem on periods (I.04.K01), and the difference of two solutions of the second principle (I.04.T04).

**Choices introduced in this chapter.** (i) We choose a bilinear pairing $p$ between the space $V$ in which the residual takes its values and a space of multipliers. (ii) Appendix A.5 (An action in the original variables) assumes a symmetric bilinear form $g$ and symmetry conditions on $\mathcal L$ and $\mathcal R$; where these conditions fail the original relation is retained. (iii) In Appendix A.5 (The response on a linear space of histories) the histories have values in a complex inner product space, with a symmetric generator.

**Notation.** $\alpha_c(v)$ is the response at $c$ in the direction $v$. $S$ is an action. $F$ is a residual, and $D_x$ its first variation at $x$.

#### The exact variation of the residual

**I.05.T01 (Theorem; formal).** Let $\mathcal L$, $\mathcal R$ be linear and $\epsilon$ a central scalar. Then, exactly,

$$F(X+\epsilon Y)=F(X)+\epsilon\big[\mathcal L(Y)+\mathcal R(XY+YX)\big]+\epsilon^2\,\mathcal R(Y^2).$$

*Proof.* $(X+\epsilon Y)^2=X^2+\epsilon(XY+YX)+\epsilon^2Y^2$, with $XY$ and $YX$ kept apart, and linearity. ∎ *(Formal: `residual_variation`.)*

This is a polynomial identity; no topology and no limit is used.

#### The multiplier form

**I.05.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* Let the pairing $p$ separate the points of $V$. Then $F(X)=0$ exactly when $p(F(X),Y)=0$ for every $Y$. The function $S[X,Y]=p(F(X),Y)$ is affine in $Y$, and it is stationary in $Y$ in every direction exactly when $F(X)=0$.

*(Formal: `residual_eq_zero_iff_weak`, `multiplier_variation`, `multiplier_stationary_iff`.)*

We now show that the stationary pairs of the multiplier action project onto the solutions. A pair $(x,y)$ is *stationary* when $p(F(x),y')=0$ for every $y'$ and $p(D_xh,y)=0$ for every $h$.

**I.05.T03 (Theorem; formal).**

1. *Projection.* If the pairing separates the points of $V$, the set of first members of stationary pairs is exactly the set of solutions of $F(x)=0$.
2. *Existence.* Over every solution the multiplier $y=0$ satisfies the second equation.
3. *Uniqueness.* If $D_x$ is onto and the pairing separates the multipliers, $y=0$ is the only multiplier.

*Proof.* (1): the first condition is $F(x)=0$ by I.05.T02, and (2) supplies a second member. (3): $p(D_xh,y)=0$ for all $h$ with $D_x$ onto gives $p(v,y)=0$ for all $v$. ∎ *(Formal: `multiplier_projection`, `multiplier_zero_stationary`, `multiplier_unique`.)*

**I.05.X01 (Counterexample; formal).** Where the first variation is not onto, the multiplier need not be unique: for $F(x)=x^2$ at $x=0$, $y\,x^2$ is stationary in $x$ for every $y$. Without separation the projection can be larger than the solution set: for the zero pairing it is the whole space. *(Formal: `multiplier_not_unique_example`, for the first sentence; `zero_pairing_projection_is_everything` and `zero_pairing_projection_larger`, for the second.)*

"Existence" and "uniqueness" refer here to the multiplier over a given solution, not to the solutions. Integrability in the original variables is a separate matter (Appendix A.5 (An action in the original variables)).

#### Why the squared residual is not a substitute

**I.05.X02 (Counterexample; formal).** The squared residual of $y^2-1$, that is $\tfrac12(y^2-1)^2$, is stationary at $y=0$, where the residual is $-1$. A stationary point of a squared residual need not be a solution. *(Formal: `residual_counterexample`, `squared_residual_and_hessian`.)*

**I.05.T04 (Theorem; formal).** For a *linear* residual $R_0(G)=MG$ with a real matrix $M$ the stationary points of $\tfrac12\lVert MG\rVert^2$ are exactly the solutions: $M^{\mathsf T}MG=0$ exactly when $MG=0$.

*Proof.* $\langle G,M^{\mathsf T}MG\rangle=\lVert MG\rVert^2$. ∎ *(Formal: `linear_residual_stationary_iff`; `squared_residual_first_variation`, that the derivative in a direction $H$ is the pairing of $H$ with $M^{\mathsf T}MG$. That its vanishing in every direction means $M^{\mathsf T}MG=0$, and so $MG=0$: `pairing_with_every_direction_zero_iff`, `squared_residual_stationary_iff`.)*

The failure in I.05.X02 thus comes from the non-linearity. On a constraint set that is not a linear space, or for a residual $MG-b$, the statement does not hold in this form.

#### An action in the original variables

**I.05.C01 (Conditional theorem; formal).** Let the residual take its values in the algebra itself, let $g$ be a symmetric bilinear form on it, let $\mathcal L$ and $\mathcal R$ be linear and $\mathcal L$ self-adjoint for $g$, and let $t(U,V,W)=g(\mathcal R(UV+VU),W)$ be invariant under cyclic permutation. Let $2\neq0$ and $3\neq0$ in the field of scalars. For

$$S_0[X]=\tfrac12\,g(X,\mathcal LX)+\tfrac16\,t(X,X,X)-g(K,X)$$

one has exactly

$$S_0[X+\epsilon Y]=S_0[X]+\epsilon\,g(F(X),Y)+\epsilon^2\big[\tfrac12g(Y,\mathcal LY)+\tfrac12t(X,Y,Y)\big]+\tfrac16\epsilon^3\,t(Y,Y,Y).$$

Hence the first variation is $g(F(X),Y)$, and if $g$ is non-degenerate, stationarity of $S_0$ at $X$ is equivalent to $F(X)=0$.

*Proof.* Expand the quadratic and the cubic term by bilinearity and trilinearity; self-adjointness makes the linear coefficient of the first $2g(\mathcal LX,Y)$; $t$ is symmetric in its first two arguments by definition, so cyclic invariance makes it fully symmetric, and this makes the linear coefficient of the second $3t(X,X,Y)=6g(\mathcal R(X^2),Y)$. ∎ *(Formal: `intrinsicAction_expansion`, `intrinsic_stationary_iff`, `first_variation_quadratic_residual`.)*

In this setting the conditions express the symmetry of the response. Over the real numbers, where the self-adjointness of $\mathcal L$ or the cyclic invariance of $t$ fails, no functional has the first variation $g(F(X),Y)$. On a subspace of finite dimension such a functional would have polynomial derivatives, so that its second derivative would be symmetric; this requires the derivative $g(\mathcal LH+\mathcal R(XH+HX),Y)$ to be symmetric in $H$ and $Y$; at $X=0$ this is the self-adjointness of $\mathcal L$, and the rest is the symmetry of $t$. *(This converse is by hand.)* The original relation is then retained, and the multiplier form of Appendix A.5 (The multiplier form) is always available.

*An instance.* The first model of I.02.X01 satisfies the conditions: on the real numbers with $g(x,y)=xy$, $\mathcal L=\mathrm{id}$, $\mathcal R(Y)=-Y$ and $K=0$, $t(U,V,W)=-2UVW$ is cyclic, $S_0=\tfrac12X^2-\tfrac13X^3$, and $\delta S_0=0$ is $X-X^2=0$, with exactly the solutions $0$ and $1$. *(By hand.)*

*The product realization is generally outside this theorem.* For a derivation $D$ and a pairing that is invariant under it, such as the integrated trace of histories that are periodic or vanish at the ends, $g(DX,Y)=-g(X,DY)$: $D$ is skew, and for a non-degenerate $g$ a skew $D\ne0$ is not self-adjoint *(by hand)*. The theorem therefore gives no action functional in the original variable for $DB+B^2=K$, the main realization of the second principle in chapter 2; for this relation we give the multiplier form.

#### Stationarity under reduction

**I.05.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $\hat A$ be an action on an ambient space and $A=\hat A\circ I$ its reduction along a map $I$.

1. If $I$ is differentiable at $u$ and $\hat A$ at $I(u)$, a stationary point $I(u)$ of $\hat A$ gives a stationary point $u$ of $A$.
2. If the omitted equations $D_w\hat A(u,w_*(u))=0$ are solved differentiably first and $A_{\mathrm{eff}}(u)=\hat A(u,w_*(u))$, with $\hat A$ differentiable, then $DA_{\mathrm{eff}}=D_u\hat A$, and stationarity holds in both directions on that branch.

*(Formal: `reduced_stationarity`, `two_way_stationarity_condition`.)*

**I.05.X03 (Counterexample; formal).** The converse of (1) fails. For $\hat A(u,w)=u^2+w$ restricted to $w=0$, the reduced action is stationary at $u=0$ while the derivative in $w$ is one everywhere: there is no stationary point in the ambient space. *(Formal: `reduction_counterexample`, `reduced_stationary_counterexample`.)*

#### The response on a linear space of histories

**I.05.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* Let the histories be of class $C^1$ with compact support in time, with values in a complex inner product space, let $\hbar$ be a real constant, and let $T$ be a bounded symmetric operator; $\alpha_c(v)=2\,\mathrm{Re}\int\langle v,\,i\hbar\dot c-Tc\rangle\,dt$.

1. The response is linear in the history over the real numbers, and its derivative is symmetric: $\alpha_u(v)=\alpha_v(u)$.
2. The radial integral gives the action, $S[c]=\int_0^1\alpha_{\tau c}(c)\,d\tau=\mathrm{Re}\int\langle c,\,i\hbar\dot c-Tc\rangle\,dt$, and $DS[c](h)=\alpha_c(h)$.
3. If $\alpha_c(v)=0$ for all smooth tests $v$ supported in an open set of times, then $i\hbar\dot c=Tc$ there. The history itself needs no compact support.

*(Formal: `response_linear_in_history`, `response_symmetric`, `action_radial_integral`, `action_variation_is_response`, `interior_tests_recover_equation`.)*

Compact support is what removes the boundary term $2\,\mathrm{Re}\,[i\hbar\langle v,u\rangle]$ from the symmetry of statement 1. For fixed endpoints that are not zero the action is reconstructed relative to a reference history with the same endpoints, the differences having vanishing ends; this case, and an unbounded $T$ with its domain, are not proved here. Here the response is linear in the history, so $\alpha_{\tau c}(c)=\tau\,\alpha_c(c)$ and the radial integral gives the action directly, with $dS=\alpha$ by the symmetry of statement 1; and stationarity under interior tests is the original equation.

#### A response with a non-zero period

**I.05.T07 (Theorem; formal).** *(Proof: Appendix M.2.)* Consider a particle on a circle with a force $f(q)$ of class $C^1$ and period $2\pi$, and closed histories of duration $T>0$, of class $C^2$ and periodic together with their rate, with variations of the same class. The response $\alpha_q(v)=\int_0^T(f(q)-m\ddot q)\,v\,dt$ is closed. Round the loop of histories $q+s$, $0\le s\le2\pi$, its period is $T\oint f\,dq$. A single-valued action exists exactly when $\oint f=0$: if $\oint f=0$ the primitive $F$ of $f$ has period $2\pi$ and $S[q]=\int_0^T\big(F(q)+\tfrac12m\dot q^2\big)dt$ has $dS=\alpha$; conversely the integral of $dS$ round a loop is zero. (This direct argument is used because the theorem on periods I.04.K01 is cited in finite dimension only.) Otherwise the local action is many-valued and jumps by $T\oint f$ round the loop, and the condition $\alpha_q=0$ is still the equation $m\ddot q=f(q)$.

*(Formal: the period, `response_period_of_force`; that $F$ has the period $2\pi$ exactly when $\oint f=0$, `force_primitive_periodic_iff`; the jump of the local action, `local_action_jump_round_loop`; that a single-valued action forces $\oint f=0$, `single_valued_action_zero_period`; the closedness of the response, as the symmetry of its derivative in two directions, `circle_response_closed`; $dS=\alpha$ for the action displayed, along every periodic variation, `circle_action_differential`; that $\alpha_q=0$ is the equation of motion, `circle_stationarity_iff_equation`.)*

**I.05.X04 (Example; uniqueness is not presumed; formal).** On a circle the histories with given ends fall into classes by the winding number $w$, counted from chosen lifts of the two ends to the line, and each class is contractible. The response fixes the action up to one constant for each class: two histories of one class differ by a variation that vanishes at both ends, and along the straight line between them the difference of two actions with the same response has derivative zero. The constants of different classes are independent: $S$ and $S+\varphi(w)$ have the same response for any function $\varphi$ of the integer $w$. A term $a(q)\,\dot q$ with a differentiable periodic $a$ added to the Lagrangian has Euler–Lagrange expression zero, and adds to the action $w\oint a$ along a history that advances by $w$ periods. *(Formal: `added_action_of_winding`, `closed_term_euler_lagrange`; that every continuous history on the circle is given by one function on the line, which determines $w$, `circle_history_has_lift`; for these functions, that each class is convex and kept by variations vanishing at the ends, and that $S+\varphi(w)$ changes as $S$ does, `winding_classes_and_constants`; that the class of the continuous histories on the circle with given ends and winding number (`circleHistoryClass`), with the topology of uniform convergence, is contractible, `circle_history_class_contractible`; the one constant for each class, for actions on any real vector space of histories that have only a derivative along each straight line, `one_constant_from_directional_derivatives`, for actions differentiable in a norm, `one_constant_for_each_class`, and on an open star-shaped region `action_unique_up_to_constant`.)*

#### The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $F(X)=0\Leftrightarrow p(F(X),Y)=0$ for all $Y$ | the pairing separates the points of $V$ |
| stationary pairs of $p(F(x),y)$ project onto $\{F=0\}$ | the same; the multiplier is unique if $D_x$ is onto and the pairing separates the multipliers |
| $\delta S_0[X;Y]=g(F(X),Y)$ | $g$ symmetric; $\mathcal L$ self-adjoint; $t$ cyclic; $2,3\ne0$ |
| $S[c]=\int_0^1\alpha_{\tau c}(c)\,d\tau$ | a closed response of class $C^1$ on an open region star-shaped about zero |
| stationarity under interior tests $\Leftrightarrow$ the equation of motion | histories of class $C^1$; tests supported in the interior |
| a single-valued action exists | all periods of the closed response vanish |

**Boundary and variation conditions.** Tests vanish at the ends of the interval of time, or have compact support in its interior; in Appendix A.5 (A response with a non-zero period) the histories and the tests are periodic together with their rates, and the boundary terms cancel. With free ends, boundary terms appear; they are not treated here. We add a caution, which is not proved here: a varying scale or a varying equality rule does not by itself become a stationary field; a free variation needs a compatible response in that direction on all branches of solutions.

#### Conditions and open points of chapter 5

**Conditional results.** An action in the original variables exists under the symmetry conditions of I.05.C01. Two-way stationarity under reduction is guaranteed when the omitted equations are solved first (I.05.T05 (2)). A single-valued action for a closed response needs vanishing periods (I.05.T07).

**Representability alone.** That an equation *can* be written as the stationarity of some functional says little: the multiplier form does it for every residual. The content lies in which action is selected and why; the response does not fix it (I.05.X04).

**Missing steps.**
- Periods of responses on spaces of field histories are not claimed.
- Free ends and their boundary terms are not treated.

### A.6 Evolution and its generator

**Original forms used.** The first-order relation $\nabla G=BG$ of chapter 2 is used as the form of a generated evolution, together with the bridge to the second-order relation (I.02.T02).

**Proven results taken from other chapters.** This chapter uses the composition of maps (I.01.T01) and the criterion of descent along a map (I.03.T02), which becomes here the criterion for an evolution on a quotient.

**Choices introduced in this chapter.** The parameters form an ordered set; in the statements on generators they are real numbers and the maps are linear. A family of maps with two indices is one representation of an evolution; a single map with an additive parameter, $U_{t+s}=U_t\circ U_s$ with $U_0$ the identity, is the special case in which the maps depend only on the difference.

**Notation.** $U_{b,a}$ takes the object at parameter $a$ to the object at parameter $b$. $C_a$ is the set of admissible objects at $a$. $V_a$ is a family of invertible maps (a *frame*).

#### Composable evolution, ordered and two-way

**I.06.D01 (Definitions).**

- An *ordered* evolution is a family of maps $U_{b,a}$ for $a\le b$ with $U_{a,a}$ the identity and $U_{c,b}U_{b,a}=U_{c,a}$ for $a\le b\le c$.
- A *two-way* evolution has $U_{b,a}$ for all pairs, with $U_{a,a}$ the identity and the law of composition for all triples.
- *Constraints* are subsets $C_a$ of admissible objects, one for each parameter. An evolution *carries* a constraint when $U_{b,a}(C_a)\subseteq C_b$.

**I.06.T01 (Theorem; formal).**

1. A two-way evolution is invertible, $U_{a,b}U_{b,a}=\mathrm{id}$, and factors through any reference parameter, $U_{b,a}=U_{b,o}U_{o,a}$.
2. It is exactly of the form $U_{b,a}=V_bV_a^{-1}$ for a family of invertible maps $V_a$, determined up to one common factor on the right.
3. An ordered evolution need not be invertible.
4. If each step carries a constraint, so do composites. One composable evolution can carry some constraints and not others.
5. A family depending on two parameters need not be composable.

*Proof.* (1): $U_{a,b}U_{b,a}=U_{a,a}$ and $U_{b,o}U_{o,a}=U_{b,a}$. (2): with $V_a=U_{a,o}$, $U_{b,a}=V_bV_a^{-1}$; another choice of $o$ multiplies every $V_a$ by one map on the right, and if $V_bV_a^{-1}=V'_bV_a'^{-1}$ for all $a$, $b$, then $V_a'^{-1}V_a$ does not depend on $a$. Conversely $V_cV_b^{-1}V_bV_a^{-1}=V_cV_a^{-1}$. (3): the family equal to $(x,y)\mapsto(x,0)$ for $a<b$ and to the identity for $a=b$ satisfies the law and is not injective. ∎ *(Formal: `propagator_of_frames`, `propagator_of_frames_id`, `propagator_inverse`, `propagator_factor`, `ordered_evolution_composes`, `ordered_evolution_not_injective`, `constraint_transported`, `non_composable_example`, `propagator_is_ratio_of_frames`, `frames_unique_up_to_right_factor`. The equivalence of (2) with the freedom of the frames, `two_way_iff_ratio_of_frames`; the second sentence of (4), `evolution_carries_one_constraint_not_other`.)*

The ordered case is the form of an irreversible evolution. It is defined here and developed only in the realizations (Paper II, chapter 8; Paper III, chapter 9).

**The law on one history is not the law on all objects.** The relation $G_b=U_{b,a}G_a$ for one history gives the law of composition on that history only. The law for all objects is a condition on the family. On a single object the coefficients compose with a twist:

**I.06.T02 (Theorem, the cocycle on an object; formal).** *(Proof: $T_s(b(t)G)=\sigma_s(b(t))\,b(s)\,G$.)* Let $T_s$ be maps of a module with $T_{s+t}=T_s\circ T_t$ and $T_s(ax)=\sigma_s(a)\,T_s(x)$. If $T_sG=b(s)\,G$ for every $s$, then

$$b(s+t)\,G=\big(\sigma_s(b(t))\,b(s)\big)\,G .$$

*(Formal: `cocycle_on_object`.)*

**I.06.T03 (Theorem; formal).** A positive factor $\varphi(b,a)$ with two indices composes, $\varphi(c,a)=\varphi(c,b)\,\varphi(b,a)$, exactly when it is a ratio $g(b)/g(a)$ of values of one function.

*Proof.* Put $g(b)=\varphi(b,o)$ for a fixed $o$; the converse is direct. ∎ *(Formal: `cocycle_is_ratio`, `ratio_is_cocycle`.)*

This is the scalar case of I.06.T01 (2).

#### Generators are a further condition

**I.06.T04 (Theorem; formal).**

1. Composability does not imply differentiability: $U_{b,a}x=(f(b)/f(a))\,x$ is composable for every function $f$ without zeros, differentiable or not.
2. For a two-way family of linear maps of a normed space that is differentiable, in the norm or only on each vector, the generator $X_b=(\partial_bU_{b,a})\,U_{b,a}^{-1}$ does not depend on the start $a$.

*Proof.* (2): $(\partial_bU_{b,a})U_{b,a}^{-1}=(\partial_bV_b)V_a^{-1}V_aV_b^{-1}=(\partial_bV_b)V_b^{-1}$. ∎ *(Formal: for (1), `composable_ratio` and `composable_not_differentiable`, with $f(b)=\lvert b\rvert+1$; for (2), `propagator_derivative`, the first equality, and `generator_independent_of_start`, the second as an identity of matrices with the derivatives as symbols; the two joined, `generator_of_frames_independent_of_start`, and for every two-way family, `generator_of_two_way_family_independent_of_start`, in a normed algebra with the derivative taken in the norm; for linear maps of a normed space, not assumed bounded, that are differentiable on each vector, `generator_on_vectors_independent_of_start`. Maps that are defined only on a part of the space are not two-way families in the sense of I.06.D01 and are not treated.)*

Where a generator exists the evolution satisfies the first-order relation $\partial_bG_b=X_bG_b$, and, where the product rule holds for $X_bG_b$ (for example for bounded maps $X_b$ that are differentiable in the operator norm), it satisfies by the bridge the second-order relation $\partial_b^2G_b=(\partial_bX_b+X_b^2)\,G_b$ (I.02.T02). *(Formal, the first-order relation for $G_b=U_{b,a}G_a$ with $G_a$ an element of the normed algebra, `evolution_first_order_relation`, and with $G_a$ a vector, `evolution_first_order_relation_on_vectors`; the application of the second-order relation to $G_b$ is by hand.)* The second principle then reads $\partial_bX_b+X_b^2=K_b$ for an independently given source $K_b$.

**I.06.K01 (Known result; cited).** For a self-adjoint operator $H$ on a Hilbert space and a constant $\hbar>0$, $U(t)=\exp(-itH/\hbar)$ is a strongly continuous one-parameter unitary group; the limit of $(U(t)\psi-\psi)/t$ at zero exists exactly for $\psi$ in the domain of $H$, and $U(t)$ maps that domain to itself. *(Teschl (2009), Theorems 3.7 and 5.1.)*

An existence theorem for an evolution from a given generator is thus a matter of the realization. None is given at the level of the foundation.

#### Evolution on a quotient

**I.06.T05 (Theorem; formal).** Let $P$ be a readout and $\hat U$ a map of the full objects. A map $U$ on the readings with $U(PG)=P\hat UG$ exists exactly when $PG_1=PG_2$ implies $P\hat UG_1=P\hat UG_2$. For a family $\hat U_t$ with $\hat U_{t+s}=\hat U_t\hat U_s$ the criterion is applied for each $t$, and on the image of $P$ (in the formal statement, for $P$ onto) the reduced maps then compose in the same way.

*Proof.* Define $U$ on a reading by the reading of the evolved object; the hypothesis makes this independent of the object chosen. Then $U_{t+s}(PG)=P\hat U_{t+s}G=U_t(P\hat U_sG)=U_tU_s(PG)$. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes`.)*

In other words, if $G\sim H$ implies $TG\sim TH$, then $[G]\mapsto[TG]$ does not depend on the representative. The same result applies to the projection that removes scale (chapter 16) and to maps between representations (chapter 18).

#### The parameter

**I.06.T06 (Theorem, for a real parameter; formal).** *(Proof: Appendix M.9.)* If $U$ composes additively, $U_{a+b}=U_a\circ U_b$, then so does the relabelled family $a\mapsto U_{ca}$ for every constant $c$. *(Formal: `relabelled_composition`.)*

Composition alone does not fix the unit of the parameter, and nothing above uses the assumption that the parameter is time. The parameter is read as time only in a realization that supplies a clock reading (chapter 9); it is read as scale in chapter 16, where the same law of composition holds for the maps between scales.

#### The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $G_b=U_{b,a}G_a$ | $a\le b$ for an ordered evolution; all pairs for a two-way evolution |
| $U_{c,b}U_{b,a}=U_{c,a}$ | a condition on the family; it is not implied by its validity on one history |
| $U_{b,a}=V_bV_a^{-1}$ | exactly the two-way evolutions |
| $X_b=(\partial_bU_{b,a})U_{b,a}^{-1}$ | linear, two-way, differentiable; independent of $a$ |
| $U(PG)=P\hat UG$ | exactly when $\hat U$ respects the fibres of $P$ |

**Data and uniqueness.** For an evolution given as a composable family, the datum is the object at one parameter, and the evolved object is determined. For an evolution given by a generator, existence and uniqueness are those of the realization: for continuous coefficients in finite dimension they are those of a linear equation of first order; for a self-adjoint generator they follow from I.06.K01.

#### Conditions and open points of chapter 6

**Conditional results.** The generator needs differentiability and linearity. The unitary group of a self-adjoint generator is the cited theorem I.06.K01.

**Representability alone.** Writing an evolution as $G_b=U_{b,a}G_a$ for one history is always possible and says nothing about composition.

**Missing steps.**
- No existence theorem for an evolution from a given generator is given at this level.
- Ordered evolutions are defined and not developed.
- The parameter is not interpreted here.

### A.7 Field strength and the conservation of its source

**Original forms used.** We use the following vocabulary: an action involving several objects is an *interaction*, and its number of inputs is its *arity*; a *collective structure* is an object formed of many objects and considered as a whole. An illustrative decomposition is $H=H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$.

**Proven results taken from other chapters.** This chapter uses the preservation of a relation and of its solution set (I.04.T01), composable evolution and its generator (I.06.T01, I.06.T04), and the theorem that a product of one-parameter groups which is again a one-parameter group forces commutation (I.03.T06).

**Choices introduced in this chapter.** (i) A relation is a subset; a conservation hypothesis is rendered as $Q\circ U_{b,a}=Q$. (ii) The additive realization of Appendix A.7 (Coexistence is not commutation) is for bosonic fields under the conditions of III.07.C03 (a bounded non-negative self-adjoint term in each sector); it is one realization, and the theory does not require it. (iii) The field strengths of Appendix A.7 (Sources and their conservation in one realization) are antisymmetric arrays built from commuting additive maps, the electromagnetic realization.

**Notation.** $X$ is an index set; $M_x$ the set of values at the index $x$. $G=(G_x)$ is a family, $J=(J_x)$ a source. $\tau$ is a bijection of the index, $g=(g_x)$ a family of maps of the values.

**Known results.** The passage from a closed semibounded form to its self-adjoint operator (I.07.C01) is the representation theorem for such forms (Friedrichs (1934); Kato (1966), chapter VI).

#### Families, sources, interaction

**I.07.D01 (Definitions).**

- A *family* is a map $x\mapsto G_x$ on an index set $X$ with $G_x\in M_x$; the sets $M_x$ are its *domain*.
- A *source* is a second family $J_x$ that enters the relation. A transformation acts on the pair $(G,J)$.
- An *interaction* is an action with several inputs; its number of inputs is its arity. Whether its inputs sit at one index (a contact term) or at several (a non-local or collective term) is a separate distinction; so is the question whether a term with several inputs splits into terms with one input.

The index is not interpreted as a position until a realization supplies that interpretation (chapter 9), just as the parameter of chapter 6 is not interpreted as time.

#### Transformations and their composition

A bijection $\tau$ of the index acts on a family by $(\tau G)_x=G_{\tau^{-1}x}$. A family of maps $g_x$ of the values acts by $(gG)_x=g_x(G_x)$.

**I.07.T01 (Theorem; formal).** Let the types of values be the same along each orbit of $\tau$, so that $(\tau G)_x=G_{\tau^{-1}x}$ is again a family, and let a pair act by $(\tau,g)G=g(\tau G)$.

1. $\tau(gG)=(\tau\cdot g)(\tau G)$ with $(\tau\cdot g)_x=g_{\tau^{-1}x}$.
2. Pairs therefore compose as $(\tau,g)(\tau',g')=(\tau\tau',\ g\,(\tau\cdot g'))$: a semidirect product.
3. When every coordinate takes at least one value, $\tau$ and $g$ commute on every family exactly when $g$ is constant along the orbits of $\tau$.

*Proof.* $(\tau(gG))_x=g_{\tau^{-1}x}(G_{\tau^{-1}x})=((\tau\cdot g)(\tau G))_x$. The two commute on all families exactly when $g_{\tau^{-1}x}=g_x$ for every $x$. ∎ *(Formal, for types of values that are the same along each orbit and may differ from one orbit to another: (1), `index_fibre_exchange_types`; (2), `index_fibre_semidirect_types`; (3), `index_fibre_commute_iff_types`. For one type of values at all indices: `index_fibre_exchange`, `index_fibre_commute`, `index_fibre_need_not_commute`, `index_fibre_semidirect`, `index_fibre_commute_iff`.)*

A transformation of the values that depends on the index is the abstract form of a gauge transformation. It is treated in selected branches in Paper III.

#### Compatibility and conservation

**I.07.D02 (Definition).** A transformation is *compatible* with a relation when it preserves the relation in both directions; it then carries solutions to solutions (I.04.T01). A reading $Q$ is *conserved* by an evolution $U_{b,a}$ when $Q\circ U_{b,a}=Q$. For a continuous linear reading and a bounded linear generator $H$ this is $Q(Hv)=0$ for every $v$. *(Formal, the last sentence, on a complete normed space: `conserved_iff_generator`.)*

**I.07.X01 (Counterexample; formal).** Conservation is a hypothesis on the interaction and not a consequence of the form. For $Q(v)=v_1+v_2$, $H_1v=(v_2,0)$ and $H_2v=(0,-v_2)$: $Q((H_1+H_2)v)=0$, while $Q(H_1v)=v_2$ and $Q(H_2v)=-v_2$. A reading can be conserved by a non-zero sum of two interactions and by neither of the two. *(Formal: `conserved_by_sum_not_by_parts`.)*

#### Coexistence is not commutation

Two interactions can occur in one relation, as in $H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$, without commuting.

**I.07.T02 (Theorem; formal).** If the three evolutions are one-parameter groups in one additive parameter and the evolution of a sum is the product of the two evolutions at all parameters, the two evolutions commute, and for bounded terms the two terms commute, by differentiating the commutation of the two groups at zero (for unbounded terms that step needs their domains and is not made here). *(Formal: `product_group_forces_commuting`, `factorization_forces_commuting`; I.03.T06.)*

So when the two evolutions do not commute (for bounded terms: when the terms do not commute), the evolution of the sum is not obtained by composing the separate evolutions, and the sum must be given a meaning of its own. The following theorem gives one realization in which this is done.

**I.07.C01 (Conditional theorem; formal in part).** *(Proof: Appendix M.9.)* Let $q$ be a closed, non-negative, densely defined form with form domain $V$, and $B$ a bounded non-negative self-adjoint operator. Then:

1. *The operator of a form.* There is a unique self-adjoint operator $H$ with $q(v,u)=\langle v,Hu\rangle$ for $v\in V$ and $u$ in its domain; it is obtained from the identity $q(v,Rf)+\langle v,Rf\rangle=\langle v,f\rangle$ with $R=jj^*$ for the inclusion $j$ of $V$.
2. *The operator of the sum.* The form $\tilde q=q+\langle\cdot,B\,\cdot\rangle$ is closed on the same domain, with an equivalent form norm, and its operator is $\tilde H=H+B$ on the domain of $H$.
3. No commutation relation between $H$ and $B$ is used.

*(Formal: `form_identity`, `operator_unique`, `operator_of_sum`, `H_selfadjoint`, `form_norms_equivalent`; for the bounded non-negative term, the equivalence of the two form norms, `form_norms_comparable`, the completeness of the new form space, `new_form_space_complete`, and $\tilde H=H+B$ on the domain of $H$, `ham_of_sum_nonneg`. That a closed form is given by a continuous map with dense range from a complete space is by hand. The spectral theorem and the unitary group are the cited I.06.K01.)*

The additive decomposition is illustrative. It is available here because one term is bounded; for two unbounded terms the sum is not defined by this argument.

#### Sources and their conservation in one realization

**I.07.T03 (Theorem; formal).** Let the indices range over a finite set, let $D_i$ be commuting additive maps and $F$ an antisymmetric array, $F_{ji}=-F_{ij}$.

1. *The source is conserved identically.* With $J_j=\sum_iD_iF_{ij}$: $\sum_jD_jJ_j=0$, in an abelian group without 2-torsion.
2. *A potential gives the homogeneous relations identically.* For $F_{ij}=D_iP_j-D_jP_i$: $D_iF_{jk}+D_jF_{ki}+D_kF_{ij}=0$.

*Proof.* (1): $\sum_{i,j}D_jD_iF_{ij}$ is the finite contraction of a symmetric with an antisymmetric array. (2): the six terms cancel in pairs by commutation. ∎ *(Formal: `source_conserved`, `potential_closed`, in the module of field identities.)*

In this realization the conservation of the source is a consequence of the antisymmetry of the field strength and is not a separate hypothesis. This is the electromagnetic realization; at the level of the foundation conservation remains a hypothesis (I.07.X01).

#### The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $(\tau G)_x=G_{\tau^{-1}x}$, $(gG)_x=g_x(G_x)$ | $\tau$ a bijection of the index; $g_x$ a map of $M_x$ |
| $(\tau,g)(\tau',g')=(\tau\tau',g(\tau\cdot g'))$ | all such pairs, the types of values being the same along each orbit |
| $Q\circ U_{b,a}=Q$ | a hypothesis on the interaction |
| $\tilde H=H+B$ | $q$ closed, non-negative, densely defined; $B$ bounded, non-negative, self-adjoint |
| $\sum_jD_jJ_j=0$ for $J_j=\sum_iD_iF_{ij}$ | $D_i$ commuting and additive; $F$ antisymmetric; no 2-torsion |

**Data and uniqueness.** For the evolution generated by $\tilde H$ the datum is a vector of the Hilbert space; existence and uniqueness are those of the unitary group of a self-adjoint operator (I.06.K01).

#### Conditions and open points of chapter 7

**Conditional results.** The operator of a sum of a closed form and a bounded term is determined under the conditions of I.07.C01.

**Representability alone.** The additive decomposition $H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$ represents coexisting actions in one realization, for bosonic fields. It does not follow from the two principles, which fix no support, no law of composition and no generator.

**Missing steps.**
- No conservation law is derived at the level of the foundation; it is shown in the electromagnetic realization only.
- Sources and coupling are defined, not studied here. Their development is in Paper II, chapters 6 and 7.

### A.8 Mass, energy and charge as spectral readings

**Original forms used.** The first principle is read as an *abstract constitutive relation*: intrinsic response parameters constrain the outcome of an action. Different structures may share the same charge or mass.

**Proven results taken from other chapters.** This chapter uses the definition of a reading and of equivalent readings (I.01.D04).

**Choices introduced in this chapter.** (i) The readings of Appendix A.8 (Three readings: rest energy, mass, charge) are taken on a branch of modes with a spectral relation $\omega(\mathbf k)$ that depends on $\lvert\mathbf k\rvert$ only and is twice differentiable at rest with $\omega''(0)\neq0$. (ii) The rule that a force changes $a\mathbf k$ at its own rate is an input for every branch except that of the wave functional (Paper III), where it is derived for the means. (iii) Two spectral relations are used: the square-root relation, which is an input, and the quadratic relation, a chosen example.

**Notation.** $G$ is a structure, $J$ a response. $C(G,J)=0$ is a constitutive relation; $q_a=O_a(G,J)$ a reading on its solutions. $a$ is the action constant of a branch, $\omega(\mathbf k)$ its spectral relation. The frequency and the wave number are the pair of the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$ (chapters 10 and 12). The *rate of place* of a packet is defined as $\nabla_{\mathbf k}\omega$. No velocity is taken as a basic quantity.

#### Constitutive relation and reading

**I.08.D01 (Definition).** A *constitutive relation* is a relation $C(G,J)=0$ between a structure and a response. The abstract constitutive relation $AG=BG$, with $A$ independently defined as a response or measurement map and $B$ a fixed parameter, is the case $C(G,J)=J-BG$ with $J=AG$. A *reading* is a map $q_a=O_a(G,J)$ on the solutions. 

An example is scalar elasticity, where $G$ is a strain, $A$ assigns to a strain the stress measured, and $B$ is multiplication by the modulus; $AG=BG$ is the law of the material.

**I.08.T01 (Theorem; formal).** Let the set of values of the response be non-empty. A response factors through a reading $r$, that is, there is a map $Q$ with $\mathrm{resp}(x)=Q(r(x))$ for every state, exactly when states with the same value of $r$ give the same response.

*Proof.* If the response factors, equal readings give equal responses. Conversely define $Q$ on the values of $r$ by the response of any state with that value; the hypothesis makes this well defined. ∎ *(Formal: `response_factors_iff`.)*

**I.08.X01 (Example; formal).** A reading need not be one-to-one: two different pairs of integers have the same sum. Distinct structures may share a reading, and a further reading may separate them. *(Formal: `reading_not_injective`.)*

#### Units and calibration

**I.08.D02 (Definition).** A *unit* of a reading is a positive factor by which its value is divided. Fixing it by setting the reading to one on a reference solution on which it is positive is its *calibration*.

**I.08.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. For *a reading with a fixed zero* (mass, charge, a difference of energies), the ratio to a non-zero reference does not depend on the unit.
2. For *a reading with a free zero* (energy), the ratio of two different values depends on the zero. The ratio of differences $(E-E_0)/(E_1-E_0)$, with $E_1\ne E_0$, depends neither on the zero nor on the unit. Two references are therefore needed.
3. A power law $q_1=k\,q_2^{\,p}$ between positive readings keeps its form under changes of the two units, with the constant multiplied by $u_2^{\,p}/u_1$: the constant carries units.
4. If $q_1=k_{12}q_2$ and $q_2=k_{23}q_3$ hold on a class of solutions, then $q_1=k_{12}k_{23}\,q_3$.

*(Formal: `calibrated_reading_unit_free`, `ratio_depends_on_zero`, `ratio_not_shift_invariant`, `affine_reading_invariant`, `power_law_constant`, `power_law_constant_rpow`, `conversion_constants_compose`. That among measurable relations with one multiplicative constant exactly the power laws keep their form under every change of units is a standard result on functional equations; it is cited from Aczél (1966) and is not formalized.)*

When two readings are calibrated independently, the value of a constant relating them is a quantity to be measured. It is a prediction only where the theory derives it.

<!-- keep: 9 -->

#### Three readings: rest energy, mass, charge

For a branch with spectral relation $\omega(\mathbf k)$ and action constant $a\neq0$:

**I.08.D03 (Definitions; none uses a relation between energy and mass).**

- The *rest energy* is $E^{\mathrm{rest}}=a\,\omega(0)$, up to an additive constant $C$.
- The *inertia at rest*, or mass, is $m=a/\omega''(0)$: a force $\mathbf F$ changes the wave number at the rate $\mathbf F/a$, and the rate of place of a packet is $\nabla_{\mathbf k}\omega$; hence a packet at rest is accelerated by $\omega''(0)\,\mathbf F/a$ *(formal: `packet_acceleration`, the chain rule; `packet_acceleration_at_rest`, with the second derivative at rest taken as $\omega''(0)$ times the identity, which follows from the dependence on $\lvert\mathbf k\rvert$ only: for the rate of place $f'(\lvert\mathbf k\rvert)\,\mathbf k/\lvert\mathbf k\rvert$ with $f'(0)=0$ and $f''(0)=\omega''(0)$, `radial_rate_derivative_at_rest`, `packet_acceleration_at_rest_radial`; that this rate is the gradient of $f(\lvert\mathbf k\rvert)$, `radial_relation_gradient`; that $f'(0)=0$ follows because $\omega$ is differentiable at $\mathbf k=0$ as a function of the vector, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable`)*. *At rest* names the point $\mathbf k=0$ of the branch. The two readings are the value and the curvature of the branch there; the curvature is fixed by the branch on every neighbourhood of that point, so that the readings describe the structure of the branch at its zero of wave number (I.20.X01) and do not assume a mode or a packet whose wave number or rate of place is exactly zero.
- The *charge* $q$ is read from the response to a field: $a\,\dot{\mathbf k}=q\,\mathbf E$.

| Reading | What fixes its unit | Reference | Degeneracy |
|---|---|---|---|
| rest energy | the units of $a$ and of frequency | a zero and a unit: fixed up to the additive constant $C$ | two species with one rest level and different inertia have one rest energy and different masses |
| mass | the units of $a$, frequency and length | a unit only; it does not depend on $C$ | branches with equal action constant and equal $\omega''(0)$ have equal mass and may differ in charge |
| charge | only the product $q\mathbf E$ is read: the unit of charge is fixed together with that of the field | a unit only; signed; a neutral solution cannot be the reference | equal charge with different mass or rest energy is not excluded |



Three calibrations are independent: one action constant, one reference for the zero of energy, and one unit of charge with the field.

**I.08.C01 (Conditional theorem; formal).** *(Proof: Appendix M.9.)* In the square-root branch $\omega=\sqrt{c^2\lvert\mathbf k\rvert^2+\Omega^2}$ with $\Omega>0$, the frequency at rest, $c>0$, and with the force rule as input:

1. the rate of place is $c^2\mathbf k/\omega$; it stays below $c$ in size, and $c$ is the bound it approaches at large wave numbers;
2. $\omega''(0)=c^2/\Omega$, hence $m=a\,\Omega/c^2$ and $E^{\mathrm{rest}}=C+mc^2$;
3. for two such branches with one $a$, one $c$ and one reference $C$: $m_1-m_2=a(\Omega_1-\Omega_2)/c^2$, and the masses differ exactly when the rest energies differ.

*(Formal: `inertia_at_rest`, `rate_gap`, `mass_difference_from_readings`, `rate_of_place`, `rate_below`, `rate_gap_tends_to_zero`, `rest_energy_with_reference`, `mass_difference_preserved`, `rate_of_place_space`, `rate_gap_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit`; in any dimension the derivative $c^2/\Omega$ of the rate of place at rest, `sqrt_branch_rate_derivative_at_rest`, the mass and the rest energy, `sqrt_branch_mass`, and that the size of the rate of place tends to $c$ at large wave numbers, `sqrt_branch_rate_norm_tends_to_bound`, and stays below $c$, `sqrt_branch_rate_norm_lt`.)*

In this paper the square-root relation is an input; its derivation from a scalar action, under a condition on the action, is not given here. In the hyperbolic branch of chapter 12 the relation is derived: $\omega^2-c_*^2k^2$ is kept (I.12.T02), so a mode with the frequency $\Omega$ at rest has $\omega^2=\Omega^2+c_*^2k^2$ in every other description of the family (II.02.T05), and $c$ is then the constant $c_*$ of the family. The absence of an additive constant in the frequency is an input: neither the inertia nor the bound depends on such a constant. The square-root relation, multiplied by the action constant, has the form of the relativistic relation between energy and momentum, when $a\omega$ and $a\mathbf k$ are read as these: the relation between rest energy and mass is contained in that input, and the theorem makes it explicit. It expresses that one constant $c^2$ multiplies $\lvert\mathbf k\rvert^2$ in the relation, at rest and at large wave numbers alike. Since a reading of energy has a free zero (I.08.T02), the rest energy is meaningful relative to the reference in which the relation has no additive constant. The constant $c$ is the bound of the rate of place *in this branch*. No universal bound is asserted.

**I.08.X02 (Counterexample, a rest level that carries no mass; formal).** For the branch $a\omega=b\lvert\mathbf k\rvert^2+V$ with $a\ne0$, $b\ne0$, the inertia is $a^2/(2b)$ whatever the level $V$. Two species with one action constant $a$, one $b$, a common reference of energy and different $V$ have different rest energies and the same mass. *(Formal in any dimension: `quadratic_branch_any_dimension`; along one direction of the wave number, with the value $V/a$ at rest: `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`; that $a\omega$ at rest is $V$, and that different levels give different rest energies with one reference, `quadratic_branch_rest_energy_levels`.)*

A proportionality between rest energy and mass is thus a property of a branch and is not assumed: it holds in the square-root branch with reference $C=0$ and fails in the quadratic branch. The conversion of differences of energy into differences of mass therefore requires independently calibrated rest branches.

#### The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $C(G,J)=0$; $q_a=O_a(G,J)$ | the solutions of the relation |
| $\mathrm{resp}=Q\circ r$ | exactly when equal readings give equal responses |
| $(E-E_0)/(E_1-E_0)$ | invariant under change of zero and of unit; $E_1\ne E_0$ |
| $m=a/\omega''(0)$ | a branch twice differentiable at rest with $\omega''(0)\ne0$; the force rule |
| $E^{\mathrm{rest}}=C+mc^2$ | shown for the square-root branch; not a relation between rest energy and mass in the quadratic branch, where species with different $V$ and one $b$ have one mass (I.08.X02) |
| $a\,\dot{\mathbf k}=q\,\mathbf E$ | the response of a branch to a field; fixes the product $q\mathbf E$ |

#### Conditions and open points of chapter 8

**Conditional results.** The relation between rest energy and mass, and the statement that the masses differ exactly when the rest energies differ, hold in the square-root branch with one action constant, one bound and one reference (I.08.C01).

**Representability alone.** Writing a law as $AG=BG$ with $B$ fixed represents it as a constitutive relation; it does not derive the law. The value of a constant that carries a unit is a quantity to be measured, except where the theory derives it.

**Missing steps.**
- Reading phase, charge and mass together in one branch is not done here, and it is open in Paper IV as well (chapter 1).
- For charge against mass or energy no proportionality is stated.
- The table of Appendix A.8 (Three readings: rest energy, mass, charge) is assembled by hand from the formal statements cited; it is not itself a formal statement.

### A.9 One direction of time, three of space, one of scale

**Starting point.** The two principles do not select a dimension. The chapter gives three selection results and one matrix realization. The count of directions prescribes neither $n=2$ nor a number of dimensions; the selections are choices added to the two principles.

**Proven results taken from other chapters.** This chapter uses the two principles and their countermodels (I.02.X01), which show that no geometry follows from the two principles alone; composable evolution (I.06.T01); and the ratio of a reading (I.03.T07).

**Choices introduced in this chapter.** Each of the following is a choice added to the two principles, and none is derived:

1. histories are totally comparable: the forward increments form a closed, pointed, total set in a real space of finite dimension;
2. the ordinary directions carry a non-zero alternating bilinear operation with values among the directions, equivariant under all rotations;
3. the actions generate one full complex matrix block;
4. the traceless directions of that block are read as positions, and its central weight is independently measurable.

**Notation.** $E$ is a real space of history readings and $C\subseteq E$ its set of forward increments. $a_j$ are local vectors; $R=\sum_ja_ja_j^\dagger$ their aggregate; $r=\sqrt{\mathrm{Tr}(R^2)}$; $Q=R/r$; $s=\ln(r/r_*)$ with $r_*$ a reference; $x$ the traceless part of $Q$.

**Known results.** That a continuous additive function is of first degree (behind I.09.T01, and behind the power laws of chapter 8) is the classical result on Cauchy's functional equation (Aczél (1966)). Theorem S (I.09.C03) is Schur's lemma for a self-adjoint element that commutes with an irreducible set (Lang (2002)). That a rotation-equivariant alternating product of directions exists only in three dimensions and is there a multiple of the cross product (I.09.C02) is a classical fact. The last two are used here, each under its stated condition, to select a number of directions; the first fixes the form of the reading of scale.

#### The forms alone select no dimension

**I.09.X01 (Example; formal).** For every $m$ the pair $A=I$, $B=\mathrm{diag}(1,\dots,1,2)$ of size $m+1$, acting on column vectors, has a solution space of $AG=BG$ of dimension $m$, and its projector satisfies the second principle with $\mathcal L=I$, $\mathcal R=-I$, $K=0$. The two principles do not select a dimension. *(Formal, the solution space and its dimension: `no_dimension_selected`, `no_dimension_selected_dim`; the projector, `solution_projector_second_form`.)*

Whatever selects a dimension must therefore be a further condition. The three conditional theorems below name three such conditions.

#### Time: complete comparability

**I.09.C01 (Conditional theorem T; formal).** *(Proof: Appendix M.3.)* Let $E$ be a non-zero real normed space of finite dimension with a closed set $C$ such that $C\cap(-C)=\{0\}$ and $C\cup(-C)=E$. Then $E$ has dimension exactly one.

*(Formal: `theorem_T_finrank`.)*

*Reading.* If every two histories can be compared, one being a forward increment of the other, and the forward increments form a closed pointed set, then the readings of history form a line: there is one direction of accumulation. This is the sense in which time is *temporal accumulation*.

**I.09.X02 (Counterexamples; the limits of the condition; formal).** Without closedness the lexicographic order of the plane is a counterexample: a total pointed set of forward increments in dimension two. If the order is only partial, the forward set need not be total: an orthant of dimension two or more is closed and pointed. *(Formal: `lexicographic_cone`; the orthant, `orthant_closed_pointed_not_total`.)*

**I.09.T01 (Theorem; formal).** *(Proof: Appendix M.6.)* A continuous additive reading of positive dilations is a multiple of the logarithm: if $f(rq)=f(r)+f(q)$ on the positive numbers and $f$ is continuous, then $f(r)=c\ln r$. Two continuous additive strictly increasing calibrations of one history direction differ by a positive factor. *(Formal: `additive_reading_is_log`, `calibration_unique_up_to_scale`.)*

Along the one direction of accumulation the reading is thus fixed up to its unit. A clock rate that depends on position has no potential that is independent of position, and the elapsed reading between the same endpoints depends on the path. *Proof, for a rate $N(t,\mathbf x)$ of class $C^1$ and histories that admit local spatial variations with fixed endpoints.* For $\mathbf x_\epsilon=\mathbf x+\epsilon\mathbf v$, with $\mathbf v$ zero at the endpoints, the derivative of $\int N(t,\mathbf x_\epsilon)\,dt$ at $\epsilon=0$ is $\int\nabla N\cdot\mathbf v\,dt$, which is positive for a history that passes at an interior time a place where $\nabla N\ne0$, with $\mathbf v=\chi(t)\nabla N$ and a function $\chi\ge0$, not identically zero, supported near that time. ∎ *(By hand.)*

#### Space: an equivariant alternating operation

**I.09.C02 (Conditional theorem X; formal).** *(Proof: Appendix M.4.)* Let $d$ be any natural number and $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ bilinear, with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$. Then $d=3$, and there is $\gamma\neq0$ with $B(u,v)=\gamma\,u\times v$. Conversely the cross product satisfies the conditions.

*(Formal: `theorem_X`; the converse, `cross_equivariant`, `cross_alternating_nonzero`, the cross product being bilinear by its definition.)*

*Reading.* If two ordinary directions combine, antisymmetrically and equivariantly under rotations, into a third direction of the same kind, there are three such directions.

**I.09.X03 (Example, the limits of the condition; formal).** If the output is a bivector, such operations exist in every dimension at least two. If reflections are admitted and the output is polar, the operation vanishes. The number three is selected by the requirement that the output be again a direction, with equivariance under proper rotations. *(Formal: the bivector $uv^{\mathsf T}-vu^{\mathsf T}$, `bivector_operation_exists`; with reflections admitted, `equivariant_under_reflections_is_zero`; that an odd bilinear map is zero, `odd_bilinear_is_zero`; the number three is I.09.C02.)*

Of all rotations, the proof of I.09.C02 uses only the diagonal matrices with two entries $-1$ and one cyclic permutation of the axes; the conclusion holds already when equivariance is required for these alone. *(By hand; the formal statement assumes equivariance under all rotations.)*

#### Scale: one central direction

**I.09.C03 (Conditional theorem S; formal).** *(Proof: Appendix M.5.)* Let $S$ be a set of complex $n\times n$ matrices, $n\ge1$, with no common invariant subspace other than zero and the whole space. A self-adjoint matrix that commutes with every matrix of $S$ is a real multiple of the identity.

*(Formal: `theorem_S_irreducible`.)*

*Reading.* In one full matrix block there is exactly one self-adjoint central direction. It is the direction of *relative scale*: the overall factor, which the normalized state does not see. When the actions generate a direct sum of $k$ full matrix blocks, the centre has $k$ such directions, so that one independent scale is the case of a single block.

#### One realization: positive matrices

**I.09.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. *Positivity of the aggregate.* For local vectors forming the columns of $V$, the aggregate $R=VV^{\mathsf T}$ is positive semidefinite, and positive definite exactly when the columns span. Conversely every positive semidefinite real matrix is such an aggregate. The same holds for complex vectors and complex positive semidefinite matrices, with the conjugate transpose in place of the transpose; so do statements 2 and 3.
2. *The reading of scale and its inverse.* With $r=\sqrt{\mathrm{Tr}\,R^2}$, $Q=R/r$, $s=\ln(r/r_*)$ and $x$ the traceless part of $Q$: for traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$,
$$Q(x)=x+\sqrt{\frac{1-\mathrm{Tr}\,x^2}{n}}\;I$$
has $\mathrm{Tr}\,Q^2=1$ and traceless part $x$. So $(x,s)\mapsto R=r_*e^{s}Q(x)$ inverts the readings on the aggregates $R\ne0$: the central part of $R/r$ is positive because its trace is, which fixes the sign of the root, and $Q(x)$ is positive semidefinite exactly when the least eigenvalue of $x$ is at least $-\sqrt{(1-\mathrm{Tr}\,x^2)/n}$ (for $n=2$ and $x=\mathrm{diag}(0.6,-0.6)$ the bound on the trace holds and positivity fails).
3. *The scale acts alone.* $a_j\mapsto e^{u/2}a_j$ gives $s\mapsto s+u$ at fixed $Q$.

*(Formal, for real matrices: `aggregate_positive_iff`, `aggregate_factor_exists`, `model_inverse`, `aggregate_posSemidef`; `transpose_kernel_trivial_iff_columns_span`, `aggregate_positive_iff_columns_span` for the columns; `model_readings_inverted` for the sign of the root and the inversion; `model_reading_not_positive` for the example; `shifted_posSemidef_iff_eigenvalues` for the criterion by the least eigenvalue of $x$; `scale_acts_alone` for (3). For complex matrices: `complex_aggregate_posSemidef`, `complex_aggregate_posDef_iff_columns_span`, `complex_aggregate_factor_exists` for (1); `model_form_complex`, `model_readings_inverted_complex`, `shifted_posSemidef_iff_eigenvalues_general` for (2); `scale_acts_alone_complex` for (3).)*

**I.09.P01 (Proposition; the domain of the inverse; formal).** *(Proof: Appendix M.9.)* For traceless self-adjoint $x$ put $\lvert x\rvert^2=\mathrm{Tr}\,x^2$. For $n=2$ the eigenvalues of $Q(x)$ are $(w\pm\lvert x\rvert)/\sqrt2$ with $w=\sqrt{1-\lvert x\rvert^2}$, and $Q(x)$ is positive definite exactly for $\lvert x\rvert^2<\tfrac12$ and positive semidefinite exactly for $\lvert x\rvert^2\le\tfrac12$: the domain of the inverse on the aggregates is the closed ball, a rank-one aggregate lying on its boundary. For $n=3$ the domain is not a ball: for $x=\mathrm{diag}(2,-1,-1)/\sqrt{10}$, with $|x|^2=\tfrac35$, the added multiple of the identity is $\sqrt{2/15}$, which lies between $1/\sqrt{10}$ and $2/\sqrt{10}$, so $Q(x)$ is positive definite and $Q(-x)$ has a negative eigenvalue. *(Formal, for two components: the eigenvalues for real symmetric $x$, `model_eigenvalues_two`, and for complex self-adjoint $x$, `model_eigenvalues_two_complex`, `traceless_selfAdjoint_two_form`; for both, the definite and the semidefinite case as statements on the matrix, and the aggregate of one vector on the boundary, `model_domain_two_matrix`, with the criterion `shifted_posDef_iff_eigenvalues_general`; also `model_domain_two`, `model_posSemidef_two_iff`. For three components: the example, `model_domain_three_not_ball`; that the domain is not a ball about any centre, closed or open, among real symmetric $x$, `model_domain_three_not_any_ball`, and among complex self-adjoint $x$, `model_domain_three_not_any_complex_ball`.)*

The figure shows the two eigenvalues for two components.

<!-- figure: positivity_domain -->

**The count.** The count is made for *complex* self-adjoint matrices, the block of condition 3: the traceless self-adjoint complex matrices of size $n$ form a real space of dimension $n^2-1$, which is three exactly for $n=2$. (Real symmetric traceless matrices of size two form a space of dimension only two; the real case of I.09.T02 does not give the count.) For $n=2$ they obey the relations of the cross product and are fully equivariant; for $n=3$ there are eight directions without full equivariance. With one direction of history (I.09.C01), three traceless directions and one central direction, the local model has $1+3+1$ directions. *(Formal, for $n=2$: the dimension three, `directions_dimension_three`; the bracket, `dirMatrix_bracket`, `bracket_operation_on_directions`; its equivariance, `bracket_operation_equivariant`. By hand: the dimension $n^2-1$ for other $n$, and the statement on $n=3$.)*

**I.09.P02 (Proposition, one system that meets the three hypotheses together; formal).** Take as the system the pairs of a real number and a complex matrix of size two, $\mathbb R\times M_2(\mathbb C)$, with the following structures.

1. *History.* The reading space is $\mathbb R$ with the forward increments $[0,\infty)$, a closed, pointed and total set. The hypothesis of Theorem T (I.09.C01) holds, and its conclusion, dimension one, is seen directly.
2. *Directions.* The traceless self-adjoint matrices, $X=\sum_ix_i\sigma_i$ with real $x$ and $\sigma_1,\sigma_2,\sigma_3$ the Pauli matrices, form a real space of dimension three with the inner product $\tfrac12\mathrm{Tr}(XY)$; since $\mathrm{Tr}\,X^2=2\sum_ix_i^2$, the bound $\mathrm{Tr}\,x^2\le\tfrac12$ of I.09.P01 is $\sum_ix_i^2\le\tfrac14$ in these coordinates. The operation $B(X,Y)=[X,Y]/2i$ takes values in the same space, is bilinear and alternating, is not zero, and satisfies $B(UXU^\dagger,UYU^\dagger)=U\,B(X,Y)\,U^\dagger$ for every unitary $U$ of determinant one; conjugation by such $U$ gives every rotation of the three coordinates (the rotation by the angle $\theta$ about a unit vector $n$ is that of $U=\cos\tfrac\theta2-i\sin\tfrac\theta2\,n\cdot\sigma$). The hypothesis of Theorem X (I.09.C02) holds. In coordinates $B$ is the cross product: $[\sigma_i,\sigma_j]/2i=\epsilon_{ijk}\sigma_k$.
3. *One block.* The three matrices $\sigma_i$ have no common invariant subspace other than zero and the whole space: a common invariant line would be spanned by a common eigenvector of $\sigma_1$ and $\sigma_3$, and there is none. The hypothesis of Theorem S (I.09.C03) holds; its conclusion is that the self-adjoint matrices commuting with the block are the real multiples of the identity, which form one central direction.
4. *Readings.* A positive form $Q$ of the block with $\mathrm{Tr}\,Q^2=1$ has the traceless part $x$ and is recovered from it by the inverse reading of I.09.T02; the size $r$ of an aggregate gives $s=\ln(r/r_*)$.

In this one system the three hypotheses thus hold together, with one direction of history, three traceless directions and one central direction. The direction of history is a separate factor: it is not obtained from the matrices, and nothing in the block relates it to them. That the traceless directions are positions, the central weight a scale and the real factor a clock are identifications; they are used in no step of the three proofs. *(Formal. Item 1: `history_half_line`. Item 2: that the $U$ displayed is unitary of determinant one and gives the rotation by $\theta$ about $n$, `axis_angle_conjugation_is_rotation`; that every rotation of three coordinates has an axis and an angle, `rotation_has_axis`, `rotation_has_axis_and_angle`, and so is given by such a conjugation, `every_rotation_is_conjugation`; the other clauses, `dirMatrix_selfAdjoint_traceless`, `traceless_selfAdjoint_is_direction`, `directions_dimension_three`, `directions_inner_product`, `bracket_operation_on_directions`, `bracket_operation_equivariant`, `cross_product_meets_hypothesis_X`, from `cross_equivariant`, `dirMatrix_bracket`. Item 3: `direction_matrices_irreducible`, `block_central_direction`, from `theorem_S_irreducible`, `central_element_is_scalar`, `central_selfadjoint_real`. Item 4: `block_reading_recovered`.)*

**I.09.T03 (Theorem; the four conclusions joined; formal).** *(Proof: this is the conjunction of I.09.C01, I.09.C02, I.09.C03 and I.09.T02 (2).)* The four conclusions are joined in one statement. A non-zero space of history readings (real, normed, of finite dimension) with a closed pointed total set of forward increments has dimension one; a non-zero alternating bilinear operation on $\mathbb R^d$, equivariant under rotations, forces $d=3$ and the cross product; a self-adjoint central element of an irreducible set of matrices is a real multiple of the identity; a real traceless reading $x$ with $\mathrm{Tr}\,x^2\le1$ in a block of size $m$ is the traceless part of the form $Q(x)=x+\sqrt{(1-\mathrm{Tr}\,x^2)/m}\cdot1$, which has $\mathrm{Tr}\,Q^2=1$ (the form with the opposite sign of the central part has the same two properties; where $Q(x)$ is positive is the separate statement I.09.P01). The four spaces and sizes are not related in this statement: it is a conjunction of four theorems, and it does not assert that one system meets the four hypotheses together. *(Formal: `common_generation`. The logarithmic reading of dilations is the separate statement I.09.T01.)*

That one system, the block together with a real factor for history (I.09.P02), satisfies the hypotheses of the three selection theorems together is formal item by item; this is not part of the formal statement I.09.T03.

#### The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dim E=1$ | $E\ne0$ of finite dimension; forward increments closed, pointed, total |
| $d=3$, $B=\gamma\,u\times v$ | $B$ bilinear, alternating, non-zero, equivariant under all rotations, with values in $\mathbb R^d$ |
| $Z=cI$, $c$ real | $Z$ self-adjoint, commuting with an irreducible set of matrices |
| $R=\sum_ja_ja_j^\dagger$; $r=\sqrt{\mathrm{Tr}\,R^2}$; $s=\ln(r/r_*)$ | $R\ne0$ positive semidefinite; a reference $r_*>0$ |
| $Q(x)=x+\sqrt{(1-\mathrm{Tr}\,x^2)/n}\,I$ | traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$; for $n=2$ positive semidefinite exactly for $\lvert x\rvert^2\le\tfrac12$, definite for $\lvert x\rvert^2<\tfrac12$ |

#### Conditions and open points of chapter 9

**Conditional results.** One direction of time follows from complete comparability (I.09.C01), three ordinary directions follow from an equivariant alternating operation with values among the directions (I.09.C02), and one direction of scale follows from a single irreducible block (I.09.C03). Each condition is a choice added to the two principles; none is a consequence of the two principles (I.09.X01).

**Representability alone.** The positive matrix realization gives the readings of position and of scale in one block; the direction of history is not in the matrices, and I.09.T03 joins four theorems on spaces that it does not relate. One system that meets the hypotheses of the three selection theorems together is given in I.09.P02; it is formal item by item.

**Missing steps.**
- No reason for the three conditions is given; the theorems state what follows from them.
- Other dimensions remain possible under other conditions (I.09.X02, I.09.X03).

### A.10 Effective geometry on a configuration of scale

**Starting point.** The chapter uses the block form of the metric and the clock rate, and the reading on a configuration (C2 and C5 of the scale-dependent form). Restriction, averaging and normalization are three different operations and are treated separately.

**Proven results taken from other chapters.** This chapter uses, in Appendix A.10 (Along a history), the matrix model (I.09.T02) and, in Appendix A.10 (Isometry against deformation under a scale action), the scale action with its integral weights (I.21.C01).

**Choices introduced in this chapter.** The chapter chooses the block class of metrics, which chapter 11 uses as well. In the matrix model the squared length of an increment is chosen as $\mathrm{Tr}\,\big((dR)^2\big)$. In Appendix A.10 (Along a history) the statement for a configuration that depends on time is made in the positive matrix model of chapter 9.

**Notation.** $p=\nabla f$ is the gradient of the configuration. $\mathcal P$ with weights $\mu_i$ summing to one denotes an average. A *scale action* is a family of linear maps $F(r)$, indexed by ratios $r\neq0$, with $F(1)=1$ and $F(rt)=F(r)F(t)$; its form $\sum_kr^kP_k$ is that of condition A (I.21.C01). In the matrix model the dilation $a_j\mapsto e^{u/2}a_j$ acts on the aggregates as $R\mapsto rR$ with $r=e^u$, a scale action with the single weight one. $g_0$ is a reference pairing.

#### The pullback at fixed time

**I.10.T01 (Theorem; formal).** For every displacement $v$ within the graph of a configuration, with scale increment $p\cdot v$:

$$v^{\mathsf T}g\,v+h\,(p\cdot v)^2=v^{\mathsf T}\big(g+h\,pp^{\mathsf T}\big)v .$$

If $g$ is positive on non-zero vectors and $h\ge0$, so is $g+h\,pp^{\mathsf T}$ (formal: `reduced_metric`). The clock rate on the graph is $N$ evaluated there.

*Proof.* Substitute $ds=p\cdot dx$. ∎ *(Formal: `effective_metric_on_graph`, `reduced_metric`.)*

The same substitution acts on dual vectors: on a graph with $ds=f_t\,dt+\nabla f\cdot dx$,

$$\omega\,dt-k\cdot dx-\kappa\,ds=(\omega-\kappa f_t)\,dt-(k+\kappa\nabla f)\cdot dx .$$

*(Formal: `effective_dual_vector_on_graph`.)* A frequency and a wave number read on a configuration are therefore shifted by the conjugate of the scale. Frequency and wave number are the basic readings here; no velocity enters.

#### Along a history

When the configuration depends on time, $ds=f_t\,dt+\nabla f\cdot dx$, and the pullback acquires terms with $f_t$.

**I.10.T02 (Theorem; in the matrix model; formal).** *(Proof: Appendix M.9.)* In the positive matrix model with $\rho=\ell_*e^{f}$, $\ell_*$ a reference length (written $r_*$ in chapter 9), the squared length of a displacement of the state, for $\lvert x\rvert<1$, is

$$\rho^2\Big(\lvert dx\rvert^2+\frac{(x\cdot dx)^2}{1-\lvert x\rvert^2}\Big)+\big(\rho_t\,dt+\nabla\rho\cdot dx\big)^2 ,$$

so the term that mixes $dt$ and $dx$ is $2\rho_t\,(\nabla\rho\cdot dx)\,dt$, and there is a term $\rho_t^2\,dt^2$ in the temporal direction.

*(Formal: the identity for the squared length, `time_dependent_configuration`; that the displacement of the state has the components used in it, `displacement_components`; that the squared length $\mathrm{Tr}(dR^2)$ is the sum of the parts of the traceless and of the central component, `trace_sq_traceless_plus_central`; also tested exactly.)*

The fixed-time pullback of I.10.T01 is thus the part of the full pullback that does not contain $dt$. The terms that contain $dt$ belong to the history of the configuration and are not part of any of its fixed-time metrics.

#### Slicing is not averaging, and not normalization

**I.10.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* For real $G_i$ and weights $\mu_i$ summing to one,

$$\sum_i\mu_iG_i^2-\Big(\sum_i\mu_iG_i\Big)^2=\sum_i\mu_i\Big(G_i-\sum_j\mu_jG_j\Big)^2 .$$

With positive weights the average of the squares equals the square of the average exactly when all $G_i$ are equal.

*(Formal: `restriction_is_not_average`, `average_equals_restriction_iff`.)*

**I.10.X01 (Example; formal).** At a fixed position the average of the metric of the matrix model over a distribution of scales is the metric of the slice with $e^{2\bar s}=\mathcal P(e^{2s})$. When the scale varies, this is neither the slice at the mean of $e^s$ nor the slice at the mean of $s$: for $e^s=1,3$ with equal weights, the three give $e^{2s}=5$, $4$ and $3$. *(Lengths $1$ and $3$ have mean $2$ and root mean square $\sqrt5$.)* *(Formal: the average as a slice, for finitely many scales with non-negative weights of total one, `average_of_slices_is_slice`; the three values, `three_slices`.)*

The three operations are:

- *Slicing* (restriction) evaluates the data on one slice or graph. It uses no weights.
- *Averaging* integrates the data against weights over the scale. It depends on the weights, and by I.10.T03 the average of the square of a scalar agrees with the square of its average only when the scalar does not vary over the support of the weights. An average may still be the value on some other slice (I.10.X01).
- *Normalization* divides by a total, as in $Q=R/r$ of chapter 9. It removes the overall factor and changes no ratio.

**I.10.P01 (Proposition; formal).** *(Proof: Appendix M.9.)* A measure on the scale of the form $\mu(ds)=Z^{-1}\rho\sqrt h\,ds$, with $0<Z=\int\rho\sqrt h\,ds<\infty$, is unchanged under a change of the coordinate of scale, with $\rho$ and the readout treated as scalars. An average taken with the bare $ds$ is not. For $h=(1+s)^2$, $\rho=1$ and the reading $s$ on $[0,1]$, the invariant average is $5/9$ against $1/2$ for uniform $ds$ (and $1/3$ for uniform $du$ in the coordinate $u$ with $s=u^2$). *(Formal: the invariance for every density and reading, without continuity, under every injective differentiable change of coordinate on a measurable set, `scale_measure_invariant_general`; for a continuous integrand, under an increasing change of coordinate, `scale_measure_invariant`, and a decreasing one, `scale_measure_invariant_decreasing`; the numbers, `scale_average_numbers`, and the first with the measure written as $\sqrt h\,ds$, `scale_average_invariant_value`, by `sqrt_scale_coefficient`.)*

#### Isometry against deformation under a scale action

**I.10.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $F(r)=\sum_kr^kP_k$ be a scale action over an infinite field, with complementary projections, and $g_0$ a reference pairing. Then between the weight spaces $i$ and $j$ the transported pairing $F(r)^{\mathsf T}g_0F(r)$ is $r^{\,i+j}$ times the reference pairing. Hence every scale is an isometry of $g_0$ exactly when $g_0$ joins only weight spaces of opposite weights.

*(Formal: `pairing_scales`, `isometry_of_opposite_weights`, `opposite_weights_of_isometry`, `opposite_weights_of_isometry_on`.)*

Whether a change of scale *deforms* the measures or leaves them unchanged is thus decided by the relation of the pairing to the weights. A pairing that joins weights $i$ and $j$ with $i+j\neq0$ is rescaled; this is deformation. The pairing itself is a datum, and the question which pairing is physical is not decided here.

#### The equations of chapter 10, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $d\Sigma^2=g_{ij}dx^idx^j+h\,ds^2$, $d\tau=N\,dt$ | the block class |
| $g_{\mathrm{eff}}=g+h\,pp^{\mathsf T}$ | a configuration at fixed time |
| mixed term $2\rho_t(\nabla\rho\cdot dx)\,dt$ | a configuration depending on time; the matrix model |
| $\mathcal P(G^2)-(\mathcal PG)^2=\sum_i\mu_i(G_i-\mathcal PG)^2$ | weights summing to one |
| $F(r)^{\mathsf T}g_0F(r)=g_0$ for all $r$ | exactly when $g_0$ joins only opposite weights |

#### Conditions and open points of chapter 10

**Conditional results.** I.10.T02 holds in the positive matrix model. I.10.T04 holds for a scale action with complementary projections over an infinite field.

**Representability alone.** The block form of the metric is a class chosen for the statements.

**Missing steps.**
- The time-dependent pullback is formal in the matrix model only.

### A.11 Two spacetime geometries from one

**The two theories.** Their core forms are stated in the part *The deformation theory and its scale-dependent form*, which precedes chapter 10.



**Original forms used.** The definitions and premises of the two theories are used, each kept unchanged. The lift from the smaller description to the larger is a right inverse that is not unique, within the general metric class of the scale-dependent theory.

**Proven results taken from other chapters.** This chapter uses the local model with one temporal, three spatial and one scale direction, under its conditions (I.09.C01 to I.09.C03, I.09.T02); the descent of an action along a map (I.03.T02); the criterion for an evolution on a quotient (I.06.T05); and the pullback to a configuration (I.10.T01).

**Choices introduced in this chapter.** The chapter chooses the *block realization*: metric data $g_{ij}(t,x,s)$, a clock rate $N(t,x,s)$ and a coefficient $h(t,x,s)$ of the scale direction, with no cross terms between the scale and the other directions. It is one class of metrics; the theory does not require it.

**Notation.** $s$ is the coordinate of scale. A *slice* is a set $s=s_0$. A *configuration* is a function $s=f(t,x)$; its graph is the set of states actually occupied. $\mathcal P$ is the restriction to a slice or a graph and $\mathcal I$ a lift in the other direction.

#### Three places for the scale

**I.11.D01 (Definitions).**

1. *Independent scale.* The scale is a coordinate of its own: the data $g$, $N$, $h$ depend on $(t,x,s)$. This is the scale-dependent description.
2. *Fixed slice.* The scale is held at a value $s_0$: the data are $g(t,x,s_0)$, $N(t,x,s_0)$.
3. *Configuration.* The scale is a function of place and time, $s=f(t,x)$; the data are read on the graph of $f$.

**I.11.T01 (Theorem; when the scale counts as an independent direction; formal).** *(Proof: Appendix M.9.)* In a complete real inner product space of readings (a Hilbert space, or finite dimension), let $K$ be the closed span of the responses already present and $b$ a candidate direction. The *gap* $\Delta=\lVert b-P_Kb\rVert^2$ equals $\langle b,\,b-P_Kb\rangle$, is non-negative, and vanishes exactly when $b$ lies in $K$.

*(Formal: `direction_gap`. In a complex Hilbert space, with $K$ a closed complex subspace, the same proof applies; by hand.)*

A positive gap thus indicates one further independent local direction; at zero gap the candidate lies in the closed linear span of the directions already present. The inner product is defined on the space of readings and carries no information about a signature.

#### Reduction: from the larger description to the smaller

**I.11.T02 (Theorem; formal).** *(Proof: by substitution, as for I.10.T01.)* On the graph of a configuration at fixed time, where $ds=\partial_if\,dx^i$, the length $g_{ij}dx^idx^j+h\,ds^2$ is that of the *effective metric*

$$(g_{\mathrm{eff}})_{ij}=g_{ij}\big|_f+h\big|_f\,\partial_if\,\partial_jf,\qquad N_{\mathrm{eff}}=N\big|_f .$$

If $g$ is positive and $h\ge0$, so is $g_{\mathrm{eff}}$ (formal: `reduced_metric`).

*(Formal: `effective_metric_on_graph`, `reduced_metric`. The details and the case of a configuration that depends on time are in chapter 10.)*

Reduction is thus a map $\mathcal P$ from the data of the scale-dependent description to data of the deformation theory. In the block class, at fixed time, this map always exists. It discards the dependence on the scale away from the graph.

#### Lift: from the smaller description to the larger

**I.11.T03 (Theorem, a right inverse that is not unique; formal).** *(Proof: Appendix M.9.)* For any prescribed positive metric $g_0$ and clock rate $N_0$ of the deformation theory, and any $a$, $b$, the lift

$$g(s)=e^{2b(s-s_0)}g_0,\qquad N(s)=e^{a(s-s_0)}N_0$$

returns $g_0$ and $N_0$ on the slice $s=s_0$. Two lifts with different $b$ differ on every other slice when $g_0\neq0$. More generally: let $q_0$ be the effective metric of the deformation theory on a configuration $s=f$ with gradient $p=\nabla f$, let $h_0>0$ be the coefficient of the scale direction, and suppose $g_*=q_0-h_0\,pp^{\mathsf T}$ is positive definite. For an invertible $S$ with $S^{\mathsf T}S=g_*$ and any smooth family of invertible matrices $E(\sigma)$ with $E(0)=1$, the data $g(s)=S^{\mathsf T}E(s-f)^{\mathsf T}E(s-f)S$, $h=h_0$, $N(s)=e^{a(s-f)}N_0$ reduce at $s=f$ to $q_0$ and $N_0$ by I.10.T01. Distinct families $E^{\mathsf T}E$ give distinct extensions, $S$ being invertible.

*(Formal: `right_inverse_of_lift` and `lifts_differ_off_the_slice` for the scalar form of the first lift; `lift_recovers_metric_any_root` for the general lift with any $S$, $S^{\mathsf T}S=g_*$, of which the first lift is the case $p=0$, $E(\sigma)=e^{b\sigma}I$; `lift_recovers_metric` for a symmetric root $S$; `distinct_families_distinct_lifts` for distinct families, and `lift_not_unique` for one pair of them, $E=1$ and $E^{\mathsf T}E=e^{\sigma}$.)*

Hence $\mathcal P\mathcal I=\mathrm{id}$: every pair $(g_0,N_0)$ of the deformation theory is the reduction of a state of the scale-dependent form. The lift is not determined: the deformation theory does not fix what happens off the slice. The construction does not place every lift in the matrix family of chapter 9, and it supplies no dynamics.

**I.11.T04 (Theorem, simultaneous realization; formal).** Let $(N_1,q_1)$ and $(N_2,q_2)$ be two positive clock rates and positive definite spatial metrics of the deformation theory on one domain of time and space, and let $s_1\ne s_2$. Then there is one set of data $(N,g,h)$ of the scale-dependent form whose reduction on the configuration $s=s_1$ is the first pair and on $s=s_2$ the second. No relation between the two pairs is required.

*Proof.* Put

$$w(s)=\frac{(s-s_1)^2}{(s-s_1)^2+(s-s_2)^2},\qquad N=(1-w)N_1+wN_2,\qquad g=(1-w)q_1+wq_2,\qquad h=1 .$$

The denominator is positive because $s_1\ne s_2$; $0\le w\le1$, $w(s_1)=0$ and $w(s_2)=1$. For a non-zero spatial vector $v$, $g(v,v)=(1-w)\,q_1(v,v)+w\,q_2(v,v)>0$, and $N>0$ in the same way. On a constant configuration the gradient of $f$ vanishes, so I.11.T02 gives $(N,g)$ at that value of $s$. ∎ *(Formal: `interpolation_weight`, `interpolation_positive`, `interpolation_slices`, for the clock rate; `interpolated_metric_positive`, for the metric at each point: symmetry, positivity on every non-zero vector, and the two slices; `effective_metric_on_graph` with gradient zero for the reduction.)*

The statement is: for every two prescribed pairs there is one set of data. It does not say that one set of data fixed beforehand realizes every pair. An explicit geometry for the kinematic and the gravitational branch of the deformation theory, constructed differently (one set of data, the slice $s=0$ and a graph over it), is given in II.03.T06 to II.03.T08.

#### Existence, reduction and two-way equivalence

Existence, reduction and two-way equivalence are three statements of different strength.

1. *Existence.* There is one realization in which both descriptions are obtained from the same actions: the positive matrix realization of chapter 9, read on a configuration. The squared length of an increment of the matrix is chosen as $\mathrm{Tr}\,(dR)^2$; with $\rho=r_*e^s$ and orthonormal coordinates $x_i$ of the traceless part this is $\rho^2\big(|dx|^2+(x\cdot dx)^2/(1-|x|^2)+ds^2\big)$, a member of the block class with $g_{ij}=\rho^2\big(\delta_{ij}+x_ix_j/(1-|x|^2)\big)$ and $h=\rho^2$ on the positive definite interior (Appendix M.9, I.10.T02). This holds for the metric data, under the conditions of chapter 9; the direction of history is not in that realization (Appendix A.9 (Conditions and open points of chapter 9)).
2. *Reduction.* The map $\mathcal P$ exists, and a reduced evolution on its image exists exactly when the full evolution respects the fibres of $\mathcal P$ (I.06.T05; chapter 16).
3. *Two-way equivalence.* This requires more, namely three conditions: that $\mathcal P\mathcal I=\mathrm{id}$, that $\mathcal I\mathcal P\simeq\mathrm{id}$, and that the readout of the larger description factors through $\mathcal P$. In the second condition, equivalence allows only a redundancy that is declared unobservable.

**I.11.X01 (Counterexample; the lift is not an inverse; formal).** By I.11.T03 two different lifts have the same reduction. Hence $\mathcal I\mathcal P$ is not the identity on the data of the scale-dependent description, and the two descriptions are equivalent only if the difference of the lifts is unobservable, which is a further condition on the readings and on the dynamics. *(Formal: `lifts_differ_off_the_slice`, `right_inverse_of_lift`.)*

No two-way equivalence of the two theories is claimed.

#### The equations of chapter 11, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| data $g(t,x,s)$, $N(t,x,s)$, $h(t,x,s)$ | the block class; $g$ positive, $h\ge0$ for the effective metric on a graph; $h>0$ for the line element with the scale direction to be positive on every non-zero increment |
| $(g_{\mathrm{eff}})_{ij}=g_{ij}\vert_f+h\vert_f\partial_if\partial_jf$, $N_{\mathrm{eff}}=N\vert_f$ | a configuration $s=f$ at fixed time |
| $g(s)=e^{2b(s-s_0)}g_0$, $N(s)=e^{a(s-s_0)}N_0$ | any $a$, $b$; a right inverse of the restriction to $s=s_0$ |
| $\mathcal P\mathcal I=\mathrm{id}$ | holds for every such lift |
| $\mathcal I\mathcal P\simeq\mathrm{id}$ | not implied; needed for two-way equivalence |

#### Conditions and open points of chapter 11

**Conditional results.** The common realization exists, for the metric data and without the direction of history, under the conditions of chapter 9.

**Representability alone.** That the deformation theory can be *written* as a slice of the scale-dependent form does not make the two equivalent, and does not supply dynamics off the slice.

**Missing steps.**
- A two-way equivalence is not shown and is not claimed; the condition for it is named.
- The dynamics of the scale is not prescribed by the lift.

### A.12 Reciprocal transformations and the field equation

**Starting point.** The chapter uses the collinear transformations of the kinematics. The geometric dynamics has two inputs, which are named as such: the *null source law* and *conservation of the source*.

**Proven results taken from other chapters.** This chapter uses the one temporal and three spatial directions under their conditions (I.09.C01, I.09.C02); the effective metric and the clock rate on a configuration (I.10.T01), for the metric of I.12.D01; and composable evolution and its generator (I.06.T01, I.06.T04).

**Choices introduced in this chapter.** (i) *Reciprocity*: the transformation from the second description to the first is the reflection of the transformation from the first to the second, $J^{-1}=RJR$. (ii) *Closure*: the collinear transformations form a family closed under composition. (iii) The geometric dynamics takes a metric with its torsion-free connection as the effective geometry, the null source law, and conservation of the source. Each of these is a choice or an input. Alternatives are listed in Appendix A.12 (Conditions and open points of chapter 12).

**Standing rule.** The transformations are written by their matrix entries and by frequency and wave number. No velocity is taken as basic, and no universal bound of speed is asserted.

**Notation.** $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ maps the increments $(dt_1,dx_1)$ of one description to those of another. $K$ is the constant of a closed family. In a product with $J$, $R=\mathrm{diag}(1,-1)$ is the reflection. $(\omega,k)$ are frequency and wave number. $R_{ab}$, $R$ are the Ricci tensor and the scalar curvature of a metric $g_{ab}$; $T_{ab}$ is a source; $\kappa$ a coupling constant.

**Known results.** The derivation of a one-parameter family of kinematic maps from reciprocity and closure follows the route of von Ignatowsky (1910); the hyperbolic members are the transformations of Lorentz (1904) and Einstein (1905a). The route from horizons to a field equation is that of Jacobson (1995). The contracted identity of I.12.T04 is the contracted Bianchi identity, and the motion of a conserved pressureless source on geodesics (I.12.C05) is a standard consequence of conservation.

#### Families of transformations

**I.12.C01 (Conditional theorem, under reciprocity and closure; formal).** *(Proof: Appendix M.9.)*

1. *Reciprocity.* If the inverse of $J$ is its reflection, $(RJR)\,J=1$ with $R=\mathrm{diag}(1,-1)$, then $(\det J)^2=1$. On the branch through the identity $\det J=1$ and $d=a$; where $a\ne0$, the ratio of the two readings of a clock at rest in the first description, $\varrho_t=a$, times the ratio of the two readings of a rod at rest there, taken at one instant of the second, $\varrho_x=\det J/a$, is one.
2. *Closure.* In a family of such maps with $\det J=1$ closed under composition, the equality of the diagonal entries of a product gives $b_2c_1=c_2b_1$. If some member has $c\neq0$, there is one constant $K$ with $b=Kc$ for every member.
3. The members are then $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$ with $a^2-Kc^2=1$, and they compose by $a_3=a_2a_1+Kc_2c_1$, $c_3=c_2a_1+a_2c_1$.

*(Formal: `reciprocity_gives_unit_product`, `closure_gives_K`, `collinear_group`, `reciprocity_gives_equal_diagonal`; the form of the members in (3), `collinear_member_form`.)*

**I.12.T01 (Theorem, the generator; formal).** For a one-parameter group of such maps, differentiable in the parameter, the generator $B$ satisfies $RBR=-B$ (differentiate $RJ(\eta)R=J(-\eta)$ at zero), which holds exactly when its diagonal vanishes: $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$. Then $B^2=pq\cdot I$.

*(Formal: `generator_form`, `generator_square`; $RJ(\eta)R=J(-\eta)$ and $RBR=-B$, `reflection_is_opposite_parameter`, `generator_odd_under_reflection`.)*

The relation $B^2=pq\cdot I$ is the second principle with $\mathcal L=0$, $\mathcal R=\mathrm{id}$ and the source $pq\cdot I$. The sign of $pq$ is a datum. It distinguishes three branches of the family:

| $pq$ | Branch | Members |
|---|---|---|
| positive | hyperbolic | $a=\cosh\eta$, $c=c_*\sinh\eta$ with $c_*=\sqrt{q/p}$, $K=1/c_*^2$ |
| zero | shear | $a=1$ |
| negative | circular | $a=\cos\theta$, not positive for all parameters |

The members of the hyperbolic branch are given in I.12.C02. The entries of the table for the shear and the circular branch follow from the exponential series of $B$. *(Formal: `shear_branch_members`, `circular_branch_members`, with $a=-1$ at $\theta=\pi$; that the group with the generator $B$ consists of the exponentials, `one_parameter_group_eq_exp`.)*

**I.12.C02 (Conditional theorem; the hyperbolic branch; formal).** *(Proof: Appendix M.9.)* For $p,q>0$ (for $p,q<0$ the family is the same with $\eta$ replaced by $-\eta$), with $\lambda=\sqrt{pq}$ and $c_*=\sqrt{q/p}$: $p/\lambda=1/c_*$ and $q/\lambda=c_*$, and the members are $J(\eta)=\begin{pmatrix}\cosh\eta&\sinh\eta/c_*\\c_*\sinh\eta&\cosh\eta\end{pmatrix}$ with $J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2)$. These are the Lorentz transformations along one direction, with $c_*$ in the place of the speed of light. *(Formal: `characteristic_constant`, `hyp_add`; $\exp(\eta B/\lambda)=J(\eta)$ by the matrix exponential, `hyperbolic_members_are_exponentials`, from `exp_neg_smul_mul_of_sq_eq_one`, `exp_smul_of_sq_eq_one`. That the group with the generator $B$ is that of the exponentials, `one_parameter_group_eq_exp`, and so has these members, `hyperbolic_group_members`; the case $p,q<0$, `hyperbolic_members_negative_entries`.)* All statements from here to the end of Appendix A.12 (Readings of clock and frequency) assume this sign of $pq$. The case $c=0$ for every member with some $b\ne0$ is not of the form of I.12.C01 (3); it is the second shear.

The constant $c_*$ is the *characteristic constant of this family*. It is one constant of the whole family by composition, and its value is that of any member with a non-zero parameter; closure alone selects no value. Nothing here says that two different families of actions have the same constant, and no common bound on rates is asserted.

#### Readings of clock and frequency

**I.12.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* In the hyperbolic branch:

1. *Events.* $c_*^2\,dt'^2-dx'^2=c_*^2\,dt^2-dx^2$.
2. *Frequency and wave number*: the dual vector $(\omega,-k)$ transforms by the inverse transpose, and $\omega'^2-c_*^2k'^2=\omega^2-c_*^2k^2$. The phase is kept: $\omega'\,dt'-k'\,dx'=\omega\,dt-k\,dx$.

*(Formal: `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `hyperbolic_phase_kept`.)*

*Why these invariants.* The phase is kept because it is the pairing of an event increment with a dual vector, and a dual vector transforms by the inverse transpose of an invertible map of increments (core form C4 of the scale-dependent form). The quadratic invariants are then not chosen: they are what the closed family keeps.

**I.12.C03 (Conditional theorem, the matching condition; formal).** *(Proof: Appendix M.9.)* The ratio of two clock readings, $dt_2/dt_1$, and the ratio of two frequency readings, $\omega_2/\omega_1$, of one process, where the readings in the denominators are not zero (otherwise in the form $\omega_1dt_2=\omega_2dt_1$, with $dt_1\ne0$), agree for every direction of comparison and a parameter $\eta\ne0$ exactly when $k=\omega u/c_*^2$, with $u$ the rate of place of the process. *(Formal: `conservation_iff_matching`, `temporal_law_matched_modes`, `time_frequency_difference`; in the form $\omega_1dt_2=\omega_2dt_1$, with $\omega_1=0$ included, `matching_cross_multiplied`; in the same form with $dt_2$ and $\omega_2$ taken from the map and with unit vectors as directions of comparison, `matching_from_map_iff`, from `matching_readings_from_map`, `matching_unit_directions`; for the two ratios themselves, with denominators that are not zero, `matching_ratios_from_map_iff`, by `matching_ratio_form`.)*

So the conservation of the ratio of a time reading to a frequency reading of one process, $dt_2/\omega_2=dt_1/\omega_1$ for frequencies that are not zero, is a statement about *matched* processes; it is the temporal law of the deformation theory. It holds for a mode at rest and on a free branch with $\omega^2-c_*^2k^2$ constant, at its own rate of place; it is not a property of every pair of readings.

#### Transport

**I.12.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* For frames $F_a$ at the labels of a discrete family, the transports $F_bF_a^{-1}$ compose, $(F_cF_b^{-1})(F_bF_a^{-1})=F_cF_a^{-1}$, and transports along two paths with the same first and last label agree. *(Formal: `transport_compose`, `transport_compatible`.)*

This is the two-way evolution of I.06.T01 read with the label as a scale or a place. It is exact for discrete labels; no limit is used.

#### Effective geometry, sources, coupling, compatibility

**I.12.D01 (Definition; a selected realization).** The *effective geometry* is a metric $g_{ab}$ with its torsion-free metric connection (the Levi-Civita connection). On a configuration of scale that does not change in time it is formed from the clock rate and the spatial metric of I.10.T01,

$$g_{ab}\,dx^adx^b=(g_{\rm eff})_{ij}\,dx^idx^j-c_*^2N_{\rm eff}^2\,dt^2 ,$$

with the characteristic constant $c_*$ converting a reading of time into a length; that the two readings are joined in this way is part of the choice. The sign is opposite to that of the interval in I.12.T02, so that a history has a direction $u$ with $g(u,u)<0$. An example is the static family of II.03.T06; with the other sign this form is the $G_f$ of IV.01.T06. A *source* is a symmetric tensor $T_{ab}$. The *coupling* is a relation between the curvature of the geometry and the source.

**I.12.I01 (Input).** The *null source law*: $R_{ab}-\kappa T_{ab}=f\,g_{ab}$ for a function $f$. For a metric with one temporal direction this is equivalent to $R_{ab}k^ak^b=\kappa\,T_{ab}k^ak^b$ for every null direction $k$ at every point (II.03.T01), hence the name. A derivation from horizons to leading order, which is not given in this paper, supplies the origin of this law under further conditions of its own; here the law is taken as an input.

**I.12.I02 (Input).** *Conservation of the source* means that the divergence of $T_{ab}$ vanishes.

**I.12.T04 (Theorem, the contracted identity; formal in part).** *(Proof: Appendix M.7.)* For a metric of class $C^3$, of any signature and dimension, $\nabla_eR=2\nabla^aR_{ae}$. The proof rests on the existence, at each point, of coordinates in which the first derivatives of the metric vanish, and on the symmetry of third derivatives. *(Formal: `contracted_bianchi`, `second_bianchi_normal`, `contracted_bianchi_normal`, for the cyclic identity and the contraction; the existence of the coordinates, the expression of $\nabla_eR_{abcd}$ in them, and that contraction commutes with the covariant derivative are not formalized.)*

**I.12.C04 (Conditional theorem, compatibility; formal in part).** *(Proof: Appendix M.7.)* Given the null source law and the contracted identity, with $T$ symmetric and differentiable and $\kappa$ a non-zero constant: the source is conserved exactly when $2f-R$ has gradient zero. On a connected region $2f-R$ is then one constant, written $-2\Lambda$, and

$$R_{ab}-\tfrac12R\,g_{ab}+\Lambda\,g_{ab}=\kappa\,T_{ab} .$$

This has the form of Einstein's equation with a cosmological constant. The null source law already contains its trace-free part; the step to the constant by the contracted identity is known, and the derivation from a relation on horizons is of the kind given by Jacobson.

*(Formal: `conservation_iff_constant`, `constant_on_preconnected`, `field_equation`; that a vanishing gradient gives a locally constant function, `zero_gradient_locally_constant`. In `conservation_iff_constant` the rule $\nabla^a(h\,g_{ab})=\nabla_bh$ is a hypothesis; that it follows from the product rule and $\nabla g=0$ is, as algebra at a point, `contraction_of_scalar_times_metric`; that the covariant derivative has these two properties is by hand.)*

Either conservation of the source or constancy of $\Lambda$ may be assumed; the other then follows. The theory assumes conservation.

**I.12.C05 (Conditional theorem, motion of a pressureless source; formal in part).** *(Proof: Appendix M.9.)* For $T^{ab}=\mu u^au^b$ with differentiable $\mu$, $u$ and $g(u,u)=-1$, conservation holds exactly when the flux $\mu u$ is conserved and $\mu a=0$ with $a$ the acceleration of $u$. Where the density is not zero the lines of $u$ are geodesics. *(Formal: $g(u,a)=0$ from the normalization and the compatibility of the derivative along $u$ with $g$, which is a hypothesis, `normalized_velocity_orthogonal`; `dust_motion`, `dust_motion_iff`, from the identity $\nabla_a(\mu u^au^b)=(\nabla_a\mu u^a)u^b+\mu a^b$, which is proved by hand.)*

This result follows from conservation alone; the field equation adds nothing to it. It can be read as follows (this is an interpretation, not a consequence of the theorem): no gravitational force appears, and the motion is that of the source in the effective geometry. In the theory gravitation is treated as a phenomenon of the deformation of time and space, not as an independent force.

#### The equations of chapter 12, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| members $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$, $a^2-Kc^2=1$ | reciprocity; closure; one direction; determinant one; some member with $c\ne0$ |
| $B^2=pq\,I$; three branches by the sign of $pq$ | a differentiable one-parameter group with reflection |
| $c_*=\sqrt{q/p}$ | the hyperbolic branch, $p,q>0$; a constant of the family |
| $\omega'^2-c_*^2k'^2=\omega^2-c_*^2k^2$; phase kept | the hyperbolic branch |
| $dt_2/\omega_2=dt_1/\omega_1$ | matched processes only: $k=\omega u/c_*^2$ |
| $R_{ab}-\tfrac12Rg_{ab}+\Lambda g_{ab}=\kappa T_{ab}$ | the null source law and conservation; a connected region |

**Data and uniqueness.** These belong to Paper II, chapter 3: the field equation is a system for the metric given a source, and its data and conditions of uniqueness are those of the realization. They are not treated at the level of the foundation.

#### Conditions and open points of chapter 12

**Conditional results.** The conditional results are the form of a closed reciprocal family of determinant one with some member with $c\ne0$ (I.12.C01); the characteristic constant of the hyperbolic branch (I.12.C02); the matching condition for the conservation of the ratio of time to frequency (I.12.C03); the field equation with one constant, from the null source law and conservation (I.12.C04); and the geodesic motion of a pressureless source (I.12.C05).

**Representability alone.** The effective geometry is a selected realization (I.12.D01).

**Alternatives retained.**
- The shear and the circular branches of the generator remain admissible; which occurs is data (the sign of $pq$).
- A characteristic constant belongs to its family of actions. Whether two families share one is a matter of observation; none is imposed.
- The null source law is one source law. Other couplings between curvature and source are not excluded.
- A geometry that is not a metric with its torsion-free connection is not treated.

**Missing steps.**
- The null source law is not derived here. A route to it from horizons, to leading order and under further conditions, is in Paper II (II.03.C03).
- A body of finite size, a source with pressure, and the limit of a concentrated source are not treated.
- The existence of the coordinates used in the contracted identity, and the expression of $\nabla_eR_{abcd}$ in them, are not formalized.

### A.13 Statistical moments and fluctuations

**Original forms used.** We use the following vocabulary: an *evaluation* assigns to an object, in particular to a whole, a value; a *state* is a normalized evaluation. The second principle is used in its statistical realization (I.13.T03 below).

**Proven results taken from other chapters.** This chapter uses aggregation as a partial operation with a declared domain (I.03.D02), and the product realization of the second principle with the bridge (I.02.T02).

**Choices introduced in this chapter.** (i) A state is realized as a positive normalized linear functional on a unital complex algebra with an involution; for finitely many levels it is a list of weights $p_i$. (ii) The entropy functionals $-\sum p_i\ln p_i$ and $-\int\rho\ln\rho$ are *selected* representations of entropy. (iii) The rule that selects weights in Appendix A.13 (Aggregation, selection of weights, ensembles, exchange), the largest entropy at fixed mean energy, is a further rule; it does not follow from aggregation.

**Notation.** $\varphi$ is a state on an algebra $\mathfrak A$; $X_c=X-\varphi(X)I$; $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ the covariance. For levels $i$ with weights $w_i\ge0$: $p_i=w_i/Z$, $Z=\sum_kw_k$, $\langle Q\rangle=\sum_ip_iQ_i$.

**Known results.** The entropy functional and the weights selected by its maximum are those of Gibbs (1902) and Jaynes (1957); the inequality behind I.13.T05 is that of Gibbs and of Klein (1931); the statements on exchange rules in detailed balance are standard for master equations (Schnakenberg 1976).

#### States, means, covariance

**I.13.D01 (Definition).** A *state* on a unital complex algebra with involution is a linear functional $\varphi$ with $\varphi(I)=1$ and $\varphi(X^*X)\ge0$. The *covariance* is $\Gamma(X,Y)=\varphi(X_c^*Y_c)$. For finitely many levels with non-negative weights $w_i$ of finite non-zero total, the state is $p_i=w_i/\sum_kw_k$ and $\langle Q\rangle=\sum_ip_iQ_i$. 

**I.13.T01 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. A state is Hermitian, $\varphi(X^*)=\overline{\varphi(X)}$; the form $\varphi(X^*Y)$ is Hermitian and positive semidefinite.
2. *Aggregation of the covariance.* For finite families, $\Gamma\big(\sum_iX_i,\sum_jY_j\big)=\sum_{i,j}\Gamma(X_i,Y_j)$, with no assumption of independence. Every matrix $[\Gamma(X_i,X_j)]$ is positive semidefinite.
3. *Variance of a mean.* If $\Gamma(X_i,X_j)=\sigma^2\delta_{ij}$, the mean of $N$ of them has variance $\sigma^2/N$. If all $X_i$ are the same element, the mean has variance $\Gamma(X,X)$ for every $N$: perfectly correlated copies with $\Gamma(X,X)\neq0$ do not concentrate.

*(Formal: `map_star`, `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `cov_mean_identical`, `State.core`, `cov_conj`, `cov_self_im`.)*

**I.13.T02 (Theorem, the criterion of concentration; formal).** *(Proof: Appendix M.9.)* Let $C_N=\sum_{i,j<N}\Gamma(X_i,X_j)$ and $Z_N$ the centred mean of the first $N$ elements. Then $\varphi(Z_N^*Z_N)=C_N/N^2$, which tends to zero exactly when $C_N=o(N^2)$. *(Formal: `centred_mean_tendsto_iff`, `centred_mean_sq`, `centred_mean_sq_re`.)*

Concentration of a mean is thus a condition on correlations. Aggregation alone gives the identity of I.13.T01 (2); it gives neither independence nor concentration.

#### The statistical realization of the second principle

**I.13.T03 (Theorem; formal).** For a state $\varphi$ and an element $X$, in formal power series in $t$, put $M(t)=\varphi(e^{tX})$, $\varphi_t(Y)=\varphi(Ye^{tX})/M(t)$ and $B=M'/M$. Then

$$B=\varphi_t(X),\qquad B'+B^2=\varphi_t(X^2),\qquad B'=\varphi_t(X^2)-\varphi_t(X)^2 .$$

*Proof.* Term by term in the series, $M'=\varphi(Xe^{tX})$ and $M''=\varphi(X^2e^{tX})$, so $B=M'/M=\varphi_t(X)$ and $M''/M=\varphi_t(X^2)$. By the bridge (I.02.T02) with $G=M$: $B'+B^2=M''/M$. ∎ *(Formal: `statistical_generation`, `derivative_tilt`.)*

This is the bridge of chapter 2 with the scalar generator $G=M$, $D=d/dt$ and $K=M''/M$: the logarithmic derivative of a generating function satisfies the second principle, and for a self-adjoint $X$ its rate is a variance. The variance and the square of the mean of a tilted state are the two terms of one relation. (Let $X$ be self-adjoint in a norm-closed algebra of bounded operators that contains the identity and all adjoints, and let $t$ be real. On the norm-closed commutative algebra generated by $X$ and the identity the tilted functional $Y\mapsto\varphi(Ye^{tX})/M(t)$ is a state and $B'$ its variance, because there $\varphi(Y^*Ye^{tX})=\varphi\big((Ye^{tX/2})^*Ye^{tX/2}\big)\ge0$ and $M(t)>0$; on the whole algebra it is only a normalized functional. This remark is by hand.)

#### Domains

This section states the domains of sums, integrals and traces.

**I.13.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* On a set with a measure, let a *weight* be a non-negative measurable function $w$, and let the readings be measurable functions.

1. A weight defines a state, the normalized weight $w/Z$ with $Z=\int w$, exactly when it is integrable with $Z>0$.
2. A reading $Q$ has a mean in that state when $Qw$ is integrable; it has a variance when $Q^2w$ is integrable; two readings with variances have a covariance.
3. *A coordinate with a quadratic energy.* For Lebesgue measure on the line the weight $e^{-bx^2}$ is integrable exactly for $b>0$.
4. *A free coordinate.* For Lebesgue measure a non-zero constant weight on the line is not integrable; on a closed bounded box every continuous weight is.
5. *A state without a mean.* The weight $1/(1+x^2)$ is integrable on the line and the reading $x^2$ has no mean in it.

*(Formal: (1), `normalized_weight_state_iff`, `normalized_weight_integral`; (2), that for measurable readings with variances the means and the covariance exist, `covariance_exists_of_measurable`, from `correlation_integrable`; (3), `gaussian_weight_integrable_iff`; (4), `constant_weight_not_integrable`, `continuous_weight_integrable_on_box`, and for a box of any dimension `continuous_weight_integrable_on_closed_box`; (5), `mean_may_not_exist`.)*

**I.13.X01 (Example; the domain of an entropy; formal).** The entropy $-\int\rho\ln\rho$ of a normalized weight is subject to a condition of its own, namely that $\rho\ln\rho$ be integrable, which does not follow from the integrability of $\rho$: $\rho=1/(x\ln^2x)$ on $(0,1/e)$ has integral one and an entropy integral without finite value (with $u=-\ln x$ the integrals of $\rho$ and of $\rho\ln\rho$ are $\int_1^\infty u^{-2}du=1$ and $\int_1^\infty(u-2\ln u)\,u^{-2}du=\infty$). Its value is relative to the measure chosen: the uniform density on a box of length $L$ has entropy $\ln L$, which changes with the unit of length and is negative for $L<1$. *(Formal: the first example, that $\rho$ is positive with integral one on $(0,1/e)$ and that $\rho\ln\rho$ is not integrable there, `density_without_finite_entropy`, proved in the variable $x$, the substitution $u=-\ln x$ being the written calculation; the uniform density, `entropy_uniform_box`.)*

For sums over levels the condition is convergence. For $\beta>0$ and a mode with level spacing $\epsilon>0$ the sum over occupations converges; with spacing zero or negative it diverges. For infinitely many modes, each with $\epsilon_j>0$, the product of the one-mode sums is finite when the one-particle sum $\sum_je^{-\beta\epsilon_j}$ is (formal, for ratios bounded away from one), and only then (proved by hand, Appendix M.9). *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `infinite_modes_multipliable`.)*

**I.13.P01 (Proposition; formal in part).** *(Proof: Appendix M.9.)* *No trace for a free particle on the whole of space.* For one particle with $h_0=\epsilon+\kappa(-\Delta)^s$, $\kappa>0$, $s>0$, on the whole of $\mathbb R^d$, $d\ge1$, and $\beta>0$, the operator $e^{-\beta h_0}$ has no trace: in the frequency variables it is a multiplication operator without eigenvalues, and it is not compact. (This excludes the Gibbs state of the free particle on the whole of space, not states in general: every normalized wave still defines a state.) On a periodic box the trace is finite, and the quantity that has a limit as the box grows is the density per volume. The statement concerns this free operator only: for a harmonic oscillator on the whole of space the trace is finite, although confinement alone does not suffice (for $V=c\ln(1+\lvert x\rvert)$, $c>0$, there is no trace for $\beta\le d/c$). *(Formal: that the multiplication by $e^{-\beta(\epsilon+\kappa|k|^{2s})}$ has no eigenfunction, `boltzmann_multiplier_no_eigenfunction`, because its level sets are null, `boltzmann_multiplier_level_set_null`; from `multiplication_no_eigenfunction_of_null_levels` and `dispersion_level_set_null`. By hand: the Fourier transform, that the operator is not compact and has no trace, the periodic box, and the remarks on confined particles.)*

#### Aggregation, selection of weights, ensembles, exchange

**Aggregation does not select the weights.** The identities of Appendix A.13 (States, means, covariance) hold for every state. Which state describes a system is a further question. The following theorem gives one rule that selects it.

**I.13.T05 (Theorem; formal).** Among strictly positive weights $q$ on finitely many levels with total one and a given mean energy, the Gibbs weights $p_i\propto e^{-\beta E_i}$ with that mean have the largest entropy $-\sum_iq_i\ln q_i$, and they are the only maximizer. Gibbs weights with a prescribed mean exist, with one $\beta$, exactly when the mean lies strictly between the least and the greatest level (the levels not all equal). (The mean $U(\beta)$ decreases strictly, $U'=-\mathrm{Var}(E)<0$, from the greatest level as $\beta\to-\infty$ to the least as $\beta\to+\infty$.) The same inequality shows, for $T=1/\beta>0$, that among all states the Gibbs state minimizes the free energy $\sum_ip_iE_i+T\sum_ip_i\ln p_i$, whose value there is $-T\ln Z$ (by substitution).

*Proof.* For $p_i>0$ and $q_i\ge0$ with equal totals (with $0\ln0=0$), $\sum_iq_i(\ln q_i-\ln p_i)\ge0$ with equality only for $q=p$; insert $\ln p_i=-\beta E_i-\ln Z$ and the equality of the mean energies. ∎ *(Formal: `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`, `gibbs_minimizes_general`; the maximum among weights with zeros, `reservoir_gibbs_inequality`; `mean_energy_strictAnti`, `beta_of_mean_energy`, `finite_levels_assembled`; the value $-T\ln Z$, `gibbs_free_energy_at_weights`; uniqueness among weights with zeros, `gibbs_maximizer_unique_with_zeros`; one $\beta$ for every mean strictly between the least and the greatest level, `existsUnique_beta_of_mean_energy`; that the mean of Gibbs weights lies strictly between these levels, `mean_energy_strictly_between`, and has them as its limits, `mean_energy_tendsto_least`, `mean_energy_tendsto_greatest`.)*

The rule of the largest entropy at fixed mean is an input of this selection. Elsewhere in the paper a rule of largest entropy is used only in I.17.C02, where it is named, and where equilibrium weights are used they are named as such.

**I.13.T06 (Theorem; formal).** For finitely many levels with $Z(\beta)=\sum_ie^{-\beta E_i}$: $Z'=-\sum_iE_ie^{-\beta E_i}$, the mean energy is $U=-(\ln Z)'$, and $U'=-(\langle E^2\rangle-\langle E\rangle^2)$. *(Formal: `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy`, `moment_deriv`, `finite_levels_assembled`, `log_partition_second_derivative`.)*

This is I.13.T03 for the energy and the parameter $-\beta$.

**Ensembles and rules of exchange** are again separate. An ensemble fixes what is exchanged with a reservoir: energy, or energy and quanta. A rule of exchange specifies how it is exchanged. For the models used here the following holds.

**I.13.C01 (Conditional theorem; formal).** *(Proof: Appendix M.9.)* Let a system with finitely many levels exchange energy with a reservoir by jumps whose rates, constant in time, satisfy detailed balance relative to the Gibbs weights at the reservoir's $\beta$, all rates being positive. Then the Gibbs weights are stationary (for each pair of levels the two opposite jumps balance), and, with $S=-\sum_ip_i\ln p_i$, $\dot S-\beta\dot Q\ge0$ along every solution with positive weights (with all rates positive, a solution that starts from non-negative weights with total one has positive weights for every $t>0$), with equality exactly at the Gibbs weights; here $\dot Q=\sum_i\dot p_iE_i$ is the heat taken up by the system per unit time. With rates that leave a level isolated there are further points of equality. If system and reservoir take a joint step with a symmetric kernel that keeps the total energy and the total number, the reservoir being in the weights proportional to $e^{-\beta(E_R-\mu N_R)}$ and uncorrelated with the system before the step, the kernel of the system is in detailed balance for the weights $e^{-\beta(E-\mu N)}$.

*(Formal: `entropy_production_nonneg`, `reduced_kernel_detailed_balance`, `entropy_production_eq_zero_iff`, `reduced_kernel_grand_balance`; the balance along a solution, `entropy_heat_balance_rate`, `entropy_heat_balance_nonneg`, from `entropy_rate` and `split`, with the form of the sum displayed in the proof, `entropy_production_displayed_form`; the Gibbs weights, `gibbs_ratio`, `gibbs_weights_brackets_vanish`, `production_zero_iff_gibbs`; the logarithmic form of the balance, in which these declarations take it, `detailed_balance_log_form`; the bound from below for one weight, `positivity_kept_forward`; that the weights stay non-negative and are positive for $t>0$, `weights_stay_nonneg`, `weights_positive_after_start`; the case of an isolated level, `isolated_level_further_equality`.)*

Detailed balance is the condition here; irreversibility is its consequence in the model, and the statement that the entropy of the reservoir changes by $-\beta\dot Q$ is an identification that is introduced as an assumption. The processes themselves belong to Paper II, chapters 8 and 10, and Paper III, chapters 8 and 9.

#### The equations of chapter 13, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $p_i=w_i/\sum_kw_k$; $\langle Q\rangle=\sum_ip_iQ_i$ | non-negative weights with finite non-zero total |
| $\rho=w/\int w$ | $w$ integrable with non-zero integral |
| $\Gamma(\sum X_i,\sum Y_j)=\sum\Gamma(X_i,Y_j)$ | every state; no independence assumed |
| $-\sum p_i\ln p_i$, with $0\ln0=0$, the limit of $x\ln x$ as $x$ tends to zero (the derivative of the term is unbounded there) | finitely many levels; for infinitely many, convergence |
| $-\int\rho\ln\rho$ | $\rho\ln\rho$ integrable; the value is relative to the measure |
| the trace of $e^{-\beta H}$ | finite dimension; in infinite dimension when $H$ has a complete orthonormal system of eigenvectors and the sum of $e^{-\beta E}$ over it converges; none for a free particle on the whole of space |
| Gibbs weights | the selection rule of I.13.T05, or detailed balance with a reservoir (I.13.C01) |

#### Conditions and open points of chapter 13

**Conditional results.** Gibbs weights are selected by the largest entropy at fixed mean (I.13.T05); they are the stationary weights when the rates are positive and in detailed balance relative to them (I.13.C01). Neither condition is derived here.

**Representability alone.** The entropy functionals are selected representations. That a system is described by a state of the Gibbs form is not a consequence of aggregation.

**Missing steps.**
- Phase spaces of many coordinates are not treated beyond the examples.
- The statement that a free particle on the whole of space has no trace is proved by hand, apart from the absence of eigenfunctions (I.13.P01).
- Equilibrium and irreversibility are not derived at the level of the foundation; they appear in models, each with its condition.

### A.14 Amplitudes and joint quantum numbers

**Original forms used.** An *abstract quantum characteristic* of a quantum structure is a discrete spectral label, a continuous spectral parameter, a representation label or an invariant. Such labels need not belong to particles alone: they may characterize general abstract objects, fields and structures of action. Note that $Q u=q u$ covers eigenvectors only.

**Proven results taken from other chapters.** This chapter uses states and covariance (I.13.D01, I.13.T01), readings (I.01.D04, I.08.D01), and the preservation of a solution set by commuting maps (I.04.T02).

**Choices introduced in this chapter.** The algebra and the state are a selected realization; they are not derived from the two principles. Propositions on joint labels are proved in finite dimension; beyond it the spectral theorem is cited. An amplitude is defined here as an inner product of two vectors of the space of a state.

**Notation.** $\varphi$ is a state on an algebra $\mathfrak A$ with involution, $\mathcal H_\varphi$ its space, $[x]$ the class of $x$, and $\Omega=[1]$. $P_i$, $Q_j$ are projections. $E(B)$ is the spectral projection of a set $B$ of values.

**Known results.** The construction of an inner product space from a state is that of Gelfand and Naimark (1943) and Segal (1947). The spectral theorem and the unitary group of a self-adjoint operator are cited from Teschl (2009); that every strongly continuous unitary group has a self-adjoint generator is the theorem of Stone (1932), and the direct statement used here is in Teschl (2009). The decomposition into blocks and Schur's lemma are in Lang (2002).

#### The inner product space of a state; amplitudes

**I.14.T01 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $\varphi$ be a state on a unital complex algebra with involution; no norm is assumed. There are a complete complex inner product space $\mathcal H_\varphi$ and a linear map $x\mapsto[x]$ of the algebra into it such that

1. $\langle[x],[y]\rangle=\varphi(x^*y)$;
2. with $\Omega=[1]$: $\lVert\Omega\rVert=1$ and $\varphi(a)=\langle\Omega,[a]\rangle$;
3. the classes $[x]$ are dense;
4. $\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle$.

*(Formal: `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left`, with the statements of the same module.)*

A state thus determines its own inner product, and no Hilbert space is postulated beforehand. Amplitudes and operator domains are therefore defined before composition.

**I.14.D01 (Definition).** An *amplitude* is an inner product $\langle u,v\rangle$ of two vectors of that space.

#### Labels and readings

**I.14.D02 (Definition).** A *label* distinguishes reproducibly readable sectors of a specified compatible family of actions. It may be a discrete spectral label, a continuous spectral parameter, a representation label or an invariant. A *reading* is a map $q_a=O_a(G,J)$ on the solutions of a relation (I.08.D01).

In finite dimension a label is a value attached to the range of a projection, and the mean $\mathrm{Tr}(\rho A)$ is one reading. The two are different in kind: a label names a sector, whereas a reading assigns a number to every state, including states that lie in no single sector.

#### Joint labels of commuting operators

**I.14.T02 (Theorem; formal).** Let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ with the $a_i$ pairwise distinct, the $b_j$ pairwise distinct, and each family of projections satisfying $P_iP_{i'}=\delta_{ii'}P_i$ and $\sum_iP_i=1$.

1. Every $P_i$ commutes with every $Q_j$ exactly when $A$ and $B$ commute.
2. In that case the products $P_iQ_j$ are projections, annihilate one another and add to the identity; on the range of $P_iQ_j$ the operators have the values $a_i$ and $b_j$.

A *joint label* is a pair $(a_i,b_j)$ with $P_iQ_j\neq0$; the rank of $P_iQ_j$ is its *degeneracy*.

*Proof.* (1) Each $P_i$ is a polynomial in $A$, the Lagrange polynomial at $a_i$, and each $Q_j$ one in $B$; polynomials in commuting operators commute. Conversely, $A$ and $B$ are linear combinations of the projections. (2) $P_iQ_jP_{i'}Q_{j'}=P_iP_{i'}Q_jQ_{j'}$, and $\sum_{ij}P_iQ_j=1$; on the range of $P_iQ_j$, $A=a_i$ and $B=b_j$. ∎ *(Formal: `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, with the commutation of the projections as hypothesis; that hypothesis is (1), `projections_commute_iff_operators_commute`, from `commutes_with_projections`.)*

**I.14.T03 (Theorem; formal).** For self-adjoint commuting $A$, $B$ as above and a state $\rho$:

1. *Dependence on the weights.* The weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and for every polynomial $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij}$. The mean of such a polynomial depends on the state only through the weights of the joint labels.
2. *Sharp readings.* A state carried by one joint projection reads $a_i$ and $b_j$ without spread.
3. *Selection rule.* An operator $T$ commuting with $A$ and $B$ satisfies $(P_iQ_j)\,T\,(P_{i'}Q_{j'})=0$ for different joint labels.
4. *Conservation.* An evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ keeps every weight $w_{ij}$.
5. *Completeness.* The family is complete when every non-zero $P_iQ_j$ has rank one; then the joint label names the state up to a phase.

*Proof.* (1) Insert $1=\sum_{ij}P_iQ_j$; $\mathrm{Tr}(\rho P)\ge0$ for a projection $P$ and a state $\rho$. (2) In such a state one weight equals one and the others vanish. (3) $T$ commutes with the polynomials $P_i$, $Q_j$, so $P_iQ_jTP_{i'}Q_{j'}=TP_iQ_jP_{i'}Q_{j'}=0$. (4) $\mathrm{Tr}(U\rho U^{-1}P_iQ_j)=\mathrm{Tr}(\rho\,U^{-1}P_iQ_jU)$. (5) Two unit vectors of a range of dimension one differ by a phase. ∎ *(Formal: `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `joint_projection_reads_first`, `joint_projection_reads_second`, `outcome_weight_nonneg`; the step from commutation with $A$, $B$ to commutation with the projections, `commutes_with_projections`. That the weights add to one, `joint_weights_sum`; a general polynomial, `joint_weights_read_polynomials`; the absence of spread, `sharp_reading_no_spread`; that an operator commuting with every $P_i$ and $Q_j$ commutes with $P_iQ_j$ (used in (4)), `commutes_with_joint_projection`; that $P_iQ_j$ is self-adjoint (used in (1)), `joint_projection_selfadjoint`; that a vector has the values $a_i$, $b_j$ exactly when $P_iQ_j$ leaves it unchanged, `joint_eigenspace_is_range`, so that `complete_label_names_state_up_to_phase` applies in (5) to the operator $P_iQ_j$ with the value one, whose eigenspace is the range of $P_iQ_j$ (`joint_projection_idem`).)*

**I.14.X01 (Counterexample; formal).** *(Proof: Appendix M.9.)* If $A$ and $B$ do not commute, the joint labels do not resolve the whole space. Common eigenvectors may still exist on a proper subspace; for the two readings of one two-component system along directions that are neither parallel nor opposite there are none. *(Formal: that maps whose common eigenvectors span the space commute, `commute_of_common_eigenvectors_span`; the shared eigenvector, `noncommuting_with_joint_label`; the two directions, `no_common_eigenvector_of_directions`.)*

#### Continuous and mixed spectra

**I.14.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* On the square-integrable functions of the line, the operator of multiplication by the coordinate has no non-zero eigenvector. What is read is a set of values. For a unit vector $\psi$ the weight of a measurable set $B$ is $\int_B\lvert\psi\rvert^2$; it is additive over disjoint measurable sets and equals one for the whole line, and every single value has weight zero.

*(Formal: `multiplication_no_eigenfunction`, `multiplication_ae`; the weights of measurable sets, `weights_of_sets`.)*

This makes precise the remark that $Qu=qu$ covers eigenvectors only.

**I.14.X02 (Example, a mixed spectrum; formal in part).** The operator of multiplication by $\min(x,0)$ has the value zero with the weight $\int_{x>0}\lvert\psi\rvert^2$; this value has eigenvectors, and its multiplicity is infinite. Below zero the values are continuous. *(Formal, the eigenfunctions of the value zero and that no other value has one: `min_zero_eigenfunction`, `min_zero_eigen_support`, `min_zero_no_other_value`; infinitely many eigenfunctions of the value zero, linearly independent as functions, `min_zero_infinite_multiplicity`, and as elements of the space, where functions equal almost everywhere are identified, `min_zero_multiplicity_in_L2`; the weight $\int_{x>0}\lvert\psi\rvert^2$ as that of the projection on the closed span of the eigenvectors, `min_zero_weight_of_level_zero`. By hand, from the cited spectral theorem I.14.K01: that this is the spectral projection of the value zero, and the continuous values.)*

**I.14.K01 (Known result; cited).** A self-adjoint operator has a projection $E(B)$ for every measurable set $B$ of values. The weight of $B$ in the state $\psi$ is $\lVert E(B)\psi\rVert^2$; it is additive over disjoint sets and equals one for the whole line. A single value $\lambda$ has eigenvectors exactly when $E(\{\lambda\})\neq0$, and its multiplicity is the rank of that projection. *(The spectral theorem: Teschl (2009), Theorem 3.7.)* For two self-adjoint operators that commute strongly there is one projection-valued measure on the plane; the weights of measurable sets of joint values and the calculus of bounded functions are those of I.14.T03 with sums replaced by integrals; expectations of unbounded functions need integrability, and multiplicity in a continuous spectrum needs a separate theorem. *(Cited; not proved here.)*

**I.14.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* For a unit vector $\psi$ and a self-adjoint energy, with $K$ the closed span of the eigenvectors and $P_K$ its projection: the weight on levels is $\lVert P_K\psi\rVert^2$; the state is of *pure point* type when it is one, *continuous* when it is zero, *mixed* otherwise. An energy is of pure point type when the orthogonal complement of $K$ is zero, of continuous type when $K$ is zero, and mixed otherwise; equivalently, when every unit vector has weight one, when every one has weight zero, or when some unit vector has a weight strictly between. A scale action that commutes with the energy leaves the type open: on one space on which the scale action is a multiple of the identity there are energies of all three types.

*(Formal: the three criteria for $K$ the closed span of the eigenvectors of an operator with any domain, `energy_type_criteria`; for a closed subspace, `mixed_iff_partial_weight`, `all_weight_iff`, `no_weight_iff`; `atomic_weights_le` for an operator defined on the whole space. Of the last statement: `zero_energy_pure_point`, `scalar_scale_action_commutes`; for the multiplications by $x$ and by $\min(x,0)$ on the square-integrable functions of the line, with their domains (`multiplicationDomain`, `multiplicationOperator`), that the first is of continuous type, `multiplication_by_coordinate_continuous_type`, from `no_eigenvector_continuous_type`, and the second of mixed type, `multiplication_by_min_zero_mixed_type`; that the multiplication by any real measurable function, with this domain (`multiplicationPMap`), is densely defined and self-adjoint, `multiplication_domain_dense`, `multiplication_isSelfAdjoint`, and so are the three energies, `coordinate_and_min_zero_multiplications_selfAdjoint`.)*

#### Symmetry and labels of representations

**I.14.K02 (Known result; cited).** Let a family of operators on a complex space of finite dimension be closed under adjoints. Then the space is the orthogonal sum of isotypic blocks $V_\lambda\otimes M_\lambda$, one for each class $\lambda$ of irreducible action that occurs. The *label of a representation* is the class $\lambda$; $\dim V_\lambda$ is the size of the carrier and $\dim M_\lambda$ the multiplicity. The family acts on $V_\lambda$, and the operators commuting with the family act on $M_\lambda$ alone. *(The decomposition of a completely reducible action and Schur's lemma; cited, not proved here.)*

**I.14.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* If $P$ is a projection commuting with every operator of a family and $CP=cP$, then every operator of the family maps the range of $P$ into itself and $C$ keeps the value $c$ there. The value $c$ labels the whole range of $P$, of whatever dimension; for $P$ the projection on an isotypic block this is the whole block. *(Formal: `label_of_block`.)*

**I.14.X03 (Example; formal in part).** *(Proof: Appendix M.9.)* The value of an invariant is a label of the representation only as far as it separates the blocks, and an invariant built from the action itself, such as the quadratic invariant, never separates the copies inside one block. For three two-component systems the quadratic invariant has the value $\tfrac{15}{4}$ on a block of dimension four and $\tfrac34$ on a block of dimension four made of two copies; a further operator that commutes with the whole action separates the two copies. *(Formal: the first sentence, for a block $V\otimes M$ of finite dimension on which the action is by operators $A\otimes1$, `built_from_action_acts_on_carrier`, `invariant_does_not_separate_copies`; $s_i\cdot s_j=\tfrac12P_{ij}-\tfrac14$, `spin_product_is_exchange`, and the invariant of three systems (`siteSpin`, `totalSpin`), `total_spin_square_is_quadInv`; the two values, `quadInv_symmetric`, `quadInv_mixed`; that every permutation of the systems commutes with the whole action, `total_spin_commutes_with_permutations`, and with the invariant, `exchange_commutes_with_quadInv`; that where the invariant is $\tfrac34$ the block is the direct sum of the parts on which one exchange is $1$ and $-1$, each kept by the action and not zero, `mixed_block_is_two_copies`, `exchange_separates_copies`; the dimension four of the two blocks (`invariantBlock`), `symmetric_block_dimension`, `mixed_block_dimension`, confirmed also by program; the dimension two of each part (`mixedPart`), `mixed_part_plus_dimension`, `mixed_part_minus_dimension`; that the two parts carry the same action, `copies_carry_same_action`; that no line in the block with the value $\tfrac34$ is kept by the action, `no_line_kept_in_mixed_block`. By hand: that each part, having dimension two, is therefore irreducible, and that the action on the block with the value $\tfrac{15}4$ is irreducible.)*

#### Foundations for composition, many bodies, fields and exchange

The following foundations are named here and developed where they are used.

- *Composition.* For two systems the product space, the additive generator on it, and the restriction to a subsystem are the subject of chapter 15. If $Q_1u=q_1u$ and $Q_2v=q_2v$ then $(Q_1\otimes I+I\otimes Q_2)(u\otimes v)=(q_1+q_2)\,u\otimes v$.
- *Exchange.* A state of $n$ identical systems is a function of $n$ labels. If it changes sign under the exchange of two arguments it vanishes whenever those labels are equal: in the antisymmetric sector no mode is occupied twice. In the symmetric sector there is no such restriction. Which sector holds is a choice between the two and is not derived here; sectors other than these two are not considered. *(Formal: `exchange_sector`.)*
- *Operators of the two sectors.* The lowering and raising operators of one mode satisfy $[a,a^\dagger]=1$ in the symmetric sector, and for two modes of the antisymmetric sector the anticommutation relations hold. *(Formal: `ccr_same`, `car_two_modes`.)*
- *Fields.* A field of operators is an indexed family (chapter 7) of such operators; its domains are those of the realizations (Paper III, chapters 6, 7 and 10).

#### The equations of chapter 14, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$ | any state on an algebra with involution |
| $Qu=qu$ | eigenvectors only; a continuous label has none |
| weight of a set $B$: $\lVert E(B)\psi\rVert^2$ | a self-adjoint operator (cited spectral theorem) |
| joint labels $(a_i,b_j)$ with $P_iQ_j\ne0$ | commuting diagonalizable operators with distinct values; finite dimension |
| $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)w_{ij}$ | self-adjoint commuting $A$, $B$; a state $\rho$ |
| $(P_iQ_j)T(P_{i'}Q_{j'})=0$ for different labels | $T$ commuting with $A$ and $B$ |

#### Conditions and open points of chapter 14

**Conditional results.** The statements on joint labels hold in finite dimension. Beyond it they rest on the cited spectral theorem (I.14.K01). The decomposition into blocks is the cited I.14.K02.

**Representability alone.** The choice of the algebra and of the state is a selected realization. Nothing here derives that a physical system is described by a state on an algebra of operators.

**Missing steps.**
- Joint continuous spectra are cited only.
- Operator domains are specified in the realizations (Paper III, chapters 2 and 7), not here.
- Which of the two sectors of exchange holds is a choice and is not derived.
- Which quantum labels of matter, of spacetime and of their coupling exist, and how many are independent, are not fixed in advance by the theory and are not determined here.

### A.15 Outcome weights and the change of state

**Original forms used.** Events are represented by self-adjoint idempotents, or by effects; probabilities are additive on orthogonal alternatives and independent of the context. This is an input of the theory and is not derived. In the trace realization chosen below, additivity and independence of the context hold by the form $\mathrm{Tr}(\rho E)$ of the weights; what remains as an input there is the reading of a weight as a probability (I.15.I01).

**Proven results taken from other chapters.** This chapter uses the definition of a state as a positive normalized functional (I.13.D01, I.13.T01), the inner product space of a state (I.14.T01), and the absence of a trace for a free particle on the whole of space (I.13.P01).

**Choices introduced in this chapter.** The chapter chooses the trace realization in finite dimension: a state is a positive semidefinite matrix $\rho$ of trace one, and $\omega(Q)=\mathrm{Tr}(\rho Q)$. All theorems of this chapter are stated in finite dimension, except I.15.T06, which is for a state on a unital complex algebra with an involution (I.13.D01).

**Notation.** $\omega$ is a positive normalized functional; $\rho$ its density matrix. $E_j$ are effects, $P_a$ projections, $K_a$ the operators of an operation. $\mathrm{tr}_2$ is the partial trace over the second factor of a product.

**Known results.** The correspondence of weights and frequencies is that of Born (1926); the argument of I.15.T02, by an operator of relative frequency on many copies, is that of Finkelstein (1963) and Hartle (1968), and the statement is not claimed as new; the characterization of the projection update by conditions on operations (I.15.C01) is close to results of the literature on measurement, for example Herbut (1969), and is likewise not claimed as new; the projection update is that of Lüders (1951), which for non-degenerate outcomes agrees with that of von Neumann (1932); operations are treated in Kraus (1983). The bound for commuting readings is that of Clauser et al. (1969), after Bell (1964), and the bound $2\sqrt2$ is that of Cirel'son (1980); the criterion of the partial transpose is due to Peres (1996) and Horodecki et al. (1996).

#### Weights of outcomes

**I.15.D01 (Definition).** An *effect* is a positive semidefinite self-adjoint matrix $E$; in a complete family each effect is at most the identity. In the trace realization $\omega(Q)=\mathrm{Tr}(\rho Q)$, and the weight of an effect $E_j$ is $p_j=\omega(E_j)$. A family of effects is *complete* when $\sum_jE_j=1$ (a resolution of the identity). *(Formal, that in a complete family each effect is at most the identity: `effect_le_one`.)*

**I.15.T01 (Theorem; formal).** *(Proof: Appendix M.9.)* For a state $\rho$ on a space of finite dimension:

1. *Positivity.* For an effect $E\ge0$, $\mathrm{Tr}(\rho E)\ge0$; with $E=B^\dagger B$ it equals $\mathrm{Tr}(B\rho B^\dagger)$.
2. *Normalization.* The weights of a complete family add to $\mathrm{Tr}\,\rho=1$.
3. Self-adjoint projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\neq a$; this is a consequence, not a further condition.

*(Formal: `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `complete_projections_orthogonal`, `effect_weight_cyclic`.)*

The three conditions are separate. Positivity uses $\rho\ge0$ and $E\ge0$. Normalization uses completeness and the trace of $\rho$. Neither uses any interpretation of the weights.

#### The probability reading is an input

**I.15.I01 (Input).** That the weight $p_j$ of an effect of a complete family is read as a probability, that is, as the relative frequency of the outcome in repeated trials, is the correspondence of weight and probability. It is an input of the theory and is not part of I.15.T01.

Without this input the following can be stated.

**I.15.T02 (Theorem; formal).** Take $N$ copies of one normalized state $\psi$ and an outcome with projection $P$, $p=\lVert P\psi\rVert^2$. Let $F_N$ be the mean of the $N$ projections, each acting on one copy. Then

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N},$$

and the squared norm of the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than $\delta>0$ is at most $p(1-p)/(N\delta^2)$. No reading of the weight as a probability is used.

*Proof.* The copies are independent, so the variance of the mean frequency is $p(1-p)/N$; the second statement is the inequality of Chebyshev. ∎

*(Formal: `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, for the sums; as norms in the product state, for every self-adjoint projection $P$, `frequency_deviation_norm` and `wrong_frequency_part_norm`, with $p=\lVert P\psi\rVert^2$, `projection_parts`, and with the parts of $\psi^{\otimes N}$ of definite frequency, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`; the same with the components written in an orthonormal basis in which $P$ is diagonal, `frequency_operator_norm_sq`, `wrong_frequency_part_norm_sq`.)*

For $0<p<1$ the part with a wrong frequency has, at fixed tolerance, a squared norm that tends to zero with $N$ and is in general not zero at finite $N$. What must still be assumed is therefore a rule for small weights, in the following asymptotic sense: for every fixed tolerance the frequency found lies within the tolerance of $p$ for all sufficiently large $N$, that is, the part with a wrong frequency, whose squared norm tends to zero, is not found in the limit. The rule is not assumed for every part of small weight, since each single sequence of outcomes also has a weight that tends to zero (for $0<p<1$), and one of them is found. For these preparations the assumption is the correspondence of weight and frequency in another form, and it is stronger than the rule for the weight zero. What is proved without it is the concentration of the weight; the input is separated from it and not removed. Moreover, the $N$ copies are prepared, not produced by the dynamics.

#### The update after an outcome

**I.15.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $P_a$ be self-adjoint projections with $\sum_aP_a=1$.

1. Each $P_a\rho P_a$ is positive semidefinite with trace $\mathrm{Tr}(P_a\rho)$. So $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ is a state, where the weight is not zero.
2. A repetition of the same outcome changes nothing: $P_a\rho_aP_a=\rho_a$.
3. Another outcome is excluded: $P_b\rho_aP_b=0$ for $b\neq a$.
4. The mixture of the updates with their weights, $\sum_aP_a\rho P_a$, keeps positivity and trace; it is called the non-selective update.

*(Formal: `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes`.)*

**I.15.C01 (Conditional theorem; on two conditions proposed here; formal).** An *operation* $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ keeps positive semidefiniteness for any matrices $K_a$, and keeps the trace when $\sum_aK_a^\dagger K_a=1$. Let an outcome with projection $P$ be described by such an operation. If its total weight is $\mathrm{Tr}(P\rho)$ for every state, and it leaves unchanged every state for which the outcome is certain (that is, $P\rho P=\rho$; formal with the two conditions asked of states only, `update_unique_of_states`), then it is $\rho\mapsto P\rho P$.

*Proof.* The weight condition for every state is $\sum_aK_a^\dagger K_a=P$. If $P=0$, every $K_a=0$ and the claim holds. Otherwise $K_a^\dagger K_a\le P$ and $K_a=K_aP$. A vector state $\psi$ in the range of $P$ is left unchanged, $\sum_aK_a\psi\psi^\dagger K_a^\dagger=\psi\psi^\dagger$, so each $K_a\psi$ is a multiple of $\psi$; a linear map that has every vector of a subspace as an eigenvector is a multiple of the identity there, so $K_aP=c_aP$, with $\sum_a|c_a|^2=1$ from the weight. ∎

This is the projection rule of Lüders, which agrees with that of von Neumann for projections of rank one. The second condition is close to the rule itself: it requires that an outcome which is certain change nothing.

*(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`.)*

The update is thus derived from two conditions on operations. For a projection of rank at least two, repeatability and exclusion alone do not single it out, since other operations with the same weights also have these properties; for rank one they do (exclusion puts the output in the range of the projection, which for rank one is the projection itself). *(These two remarks are by hand.)* The conditions of the result are the statement that the change after an outcome *is* an operation and the two conditions on it; they are proposed here and not derived.

#### Restriction to a subsystem

**I.15.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* With $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$:

1. *Local expectations are kept.* $\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big)$ for every operator $A$ on the first part.
2. $\mathrm{Tr}(\mathrm{tr}_2\rho)=\mathrm{Tr}\,\rho$, and the reduced matrix of a positive semidefinite matrix is positive semidefinite. The reduced matrix of a state is a state.
3. For a product, $\mathrm{tr}_2(A\otimes B)=\mathrm{Tr}(B)\,A$; the product of two states is a state.
4. The reduction of a joint unitary evolution of a product state is a state; it gives the reduced dynamics of a part in contact with another.

*(Formal: `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`, `reduced_dynamics_state`.)*

Restriction is neither an update nor a reading of weights as probabilities: it uses no outcome and no interpretation.

**I.15.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* *Product states have uncorrelated parts.* If $\varphi(X^*Y)=\overline{\varphi(X)}\,\varphi(Y)$ then $\Gamma(X,Y)=0$; in a product vector state, elements of the two parts have zero covariance. *Correlations of a composite can exceed the bound of classical models.* For self-adjoint $A_i$, $B_j$ with $A_i^2=B_j^2=I$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$: $C^2=4I-[A_1,A_2][B_1,B_2]$. $C$ is self-adjoint. If the $A_i$ commute, $C^2=4I$ and every state has $\lvert\varphi(C)\rvert\le2$, because $\varphi(C)^2\le\varphi(C^2)$. Without commutation, $\lvert\varphi(C)\rvert\le2\sqrt2$ for every state: the sum of squares $(\sqrt2A_1-(B_1+B_2))^2+(\sqrt2A_2-(B_1-B_2))^2=8-2\sqrt2\,C$ (formal: `two_pairs_sharp_identity`) has a non-negative mean, and so has the one with $-A_i$ in the place of $A_i$. In a $C^*$-algebra, moreover, $\lVert[A_1,A_2]\rVert\le2$ and $\lVert[B_1,B_2]\rVert\le2$ give $C^2\le8$. (Without self-adjointness the bound fails: for $A_1=A_2=\begin{pmatrix}1&4\\0&-1\end{pmatrix}$, $B_1=B_2=I$ and the state of the vector $(1,1)/\sqrt2$, $\varphi(C)=4$.) There is a state of two two-component systems with $\varphi(C)=14/5$: the vector $(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$ with $A_1=\sigma_z$, $A_2=\sigma_x$, $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$, for which $\varphi(A_1B_j)=4/5$ and $\varphi(A_2B_{1,2})=\pm3/5$. This is the inequality of Clauser, Horne, Shimony and Holt and its violation.

*(Formal: the first sentence, `cov_eq`; `prodState_cov`, `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`; `chsh_selfAdjoint`; the bound $2\sqrt2$ in every state from the identity of the two squares, `state_selfAdjoint_im`, `chsh_expectation_le`, `chsh_quantum_bound`. In a $C^*$-algebra, the norms of the commutators, `commutator_norm_le_two`, and $C^2\le8$, `chsh_square_le_eight`; the value $14/5$, `chsh_value_fourteen_fifths`, and with the properties of the $A_i$ and $B_j$, `chsh_state_value_exceeds_two`. The separate values of $\varphi(A_iB_j)$, `chsh_separate_values`; the example without self-adjointness, `chsh_bound_fails_without_selfadjointness`.)*

**I.15.T07 (Theorem; formal).** *(Proof: Appendix M.9.)* *A criterion of entanglement.* A pure state of two parts with coefficients $\psi_{ij}$ is a product exactly when all its two-by-two minors vanish, $\psi_{ij}\psi_{kl}=\psi_{il}\psi_{kj}$. For mixed states there is a necessary condition: a sum of products of positive matrices remains positive under transposition of one part. *(Formal: `product_iff_minors`, `separable_partialTranspose`.)*

#### The shared part of classical and quantum statistics

**I.15.T08 (Theorem; formal).** *(Proof: Appendix M.9.)* If $Q$ and $\rho$ are diagonal in one orthonormal basis, with entries $q_i$ and $p_i$, then $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$. *(Formal: `shared_basis_expectation`.)*

**I.15.X01 (Counterexample; formal).** For the state $\mathrm{diag}(1,0)$ and the quantity with rows $(0,1)$ and $(1,0)$, which do not commute: $\mathrm{Tr}(\rho Q^2)=\sum_ip_i(Q^2)_{ii}=1$, while $\sum_ip_iQ_{ii}^2=0$: the diagonal entries of $Q$ in the eigenbasis of the state cannot be used as its values. (The weights of the eigenvalues of $Q$ itself, $\mathrm{Tr}(\rho E_q)$ with $E_q$ the spectral projection of $Q$ at the value $q$, do give every function of $Q$.) *(Formal: `noncommuting_expectation_example`; the remark in parentheses for polynomial functions of $Q$, `spectral_weights_read_polynomials`, and for every function of $Q$, which on the finitely many values of $Q$ agrees with a polynomial, `spectral_weights_read_functions`.)*

With $U=\omega(H)$ one has $dU=(d\omega)(H)+\omega(dH)$: the change of the weights and the change of the energy structure are separate terms. Reading them as heat and work needs further conditions, which are those of Paper II, chapters 9 and 10.

#### The equations of chapter 15, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\omega(Q)=\mathrm{Tr}(\rho Q)$ | $\rho\ge0$, $\mathrm{Tr}\,\rho=1$; finite dimension |
| $p_j=\omega(E_j)\ge0$, $\sum_jp_j=1$ | $E_j\ge0$, $\sum_jE_j=1$ |
| $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | only where $\mathrm{Tr}(P_a\rho)>0$ |
| $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ keeps the trace | $\sum_aK_a^\dagger K_a=1$ |
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$ | a product of two spaces of finite dimension |
| $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$ | $\rho$ and $Q$ diagonal in one basis |

**Trace conditions.** In finite dimension every trace exists. In infinite dimension $e^{-\beta H}$ has a trace when $H$ has a complete orthonormal system of eigenvectors and the sum of $e^{-\beta E}$ over it converges; for a free particle on the whole of space it has none (I.13.P01). The Gibbs state of that particle is then not given by a density matrix, whereas other states, such as a normalized wave, are.

#### Conditions and open points of chapter 15

**Conditional results.** The update is singled out under two conditions on operations (I.15.C01). Frequencies in repeated preparation follow from the product structure together with a rule for small weights (I.15.T02).

**Representability alone.** The trace realization represents a positive normalized functional in finite dimension. That weights are probabilities is an input (I.15.I01).

**Missing steps.**
- All statements are for finite dimension, apart from I.15.T06, which is for a state on an algebra with an involution.
- The correspondence of weight and probability is not derived. Frequencies are not derived from the dynamics alone.
- The two conditions that single out the update are proposals.

### A.16 Evolution after the removal of scale

**Original forms used.** The chapter uses the following criterion: a reduced evolution $V_t$ with $P\,U_t=V_t\,P$ exists exactly when $PG_1=PG_2$ implies $P\,U_tG_1=P\,U_tG_2$ for all admissible $t$. Completeness depends on observations and dynamics, beyond the number of coordinates.

**Proven results taken from other chapters.** This chapter uses the same criterion for one map (I.06.T05) and for the descent of an action (I.03.T02), the scale action with its projections (I.21.C01), and the criterion for a response to factor through a reading (I.08.T01).

**Choices introduced in this chapter.** The class of admissible initial states and of admissible parameters $t$ is part of the statement: the criterion refers to *every admissible* $t$. On a smaller class of states the condition is weaker.

**Notation.** $P$ is the projection that removes scale, onto its image. $U_t$ is the full evolution, $V_t$ the reduced one. A state is written $(x,s)$ where a model is given.

#### Necessity and sufficiency

**I.16.T01 (Theorem; formal).** Let $P$ be a map onto its image and $U$ a map of the full states.

1. A map $V$ of the readings with $V(PG)=P\,UG$ for every $G$ exists exactly when $PG_1=PG_2$ implies $P\,UG_1=P\,UG_2$.
2. For a family with $U_{t+s}=U_t\circ U_s$: a reduced family $V_t$ with $P\circ U_t=V_t\circ P$ exists exactly when the condition of (1) holds for every admissible $t$; and then $V_{t+s}=V_t\circ V_s$.

*Proof.* *Necessity.* If $V$ exists and $PG_1=PG_2$, then $P\,UG_1=V(PG_1)=V(PG_2)=P\,UG_2$. *Sufficiency.* Define $V$ on a reading as the reading of the evolved state of any state with that reading; the condition makes this independent of the state chosen. *Composition.* $V_{t+s}(PG)=P\,U_{t+s}G=P\,U_t(U_sG)=V_t(P\,U_sG)=V_tV_s(PG)$. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes`.)*

The condition says that $U$ respects the fibres of $P$. It is the same statement as I.06.T05; here $P$ is the removal of scale.

**I.16.T02 (Theorem; formal).** If two states have the same reading and their evolved states have different readings, then no map $V$ of the readings satisfies $P\,U=V\,P$ on both. *(Formal: `no_reduced_evolution_of_distinguishing_pair`.)*

This is the contrapositive of necessity, in the form in which it is used: one distinguishing pair refutes the reduction.

#### A counterexample with lost scale information

**I.16.X01 (Counterexample; formal).** Let a state be a pair $(x,s)$, let $P(x,s)=x$, and let $U(x,s)=(x+s,\,s)$. The states $(0,0)$ and $(0,1)$ have the same reading $x=0$. After the evolution their readings are $0$ and $1$. So no evolution of $x$ alone exists. The lost information is $s$: when it is retained, $U$ is a well-defined evolution. *(Formal: `no_induced_evolution`.)*

**I.16.X02 (Counterexample with decay; formal).** Under $\dot x=-ax+bs$, $\dot s=-cs$, two states with the same initial $x$ have

$$x_1(t)-x_2(t)=b\,(s_1-s_2)\,\frac{e^{-ct}-e^{-at}}{a-c},$$

or $b(s_1-s_2)\,t\,e^{-at}$ at $a=c$. With $b\neq0$ and distinct initial scales, $x$ alone fails the criterion. Adding the reading $\dot x$ recovers the scale, $s=(\dot x+ax)/b$. *(Formal: `decaying_pair_solution` and `decaying_pair_separates`, for $a\ne c$; `decaying_pair_equal_rates`, for $a=c$; `scale_from_two_readings`; that the solution with given initial values is unique, `decaying_pair_unique`; the displayed difference of two solutions, `decaying_pair_difference` for $a\ne c$ and `decaying_pair_difference_equal_rates` for $a=c$.)*

In the second example the reduction fails for the reading $x$ and succeeds for the pair of readings $(x,\dot x)$. Whether a set of readings is complete therefore depends on the readings and on the dynamics together, and not on the number of coordinates.

**I.16.X03 (Counterexample at two scales; formal).** Two populations at two scales with the same initial mean and the same population variance evolve to different means: for $\dot x_1=-(a+b)x_1$, $\dot x_2=-(a-b)x_2$ with $a=2$, $b=1$ and $t=\ln2$, the initial pairs $(2,0)$ and $(0,2)$, both of mean $m_0=1$, give the means $1/8$ and $1/2$. The mean and the variance together are still not a complete reading. *(Formal: `two_scale_distinguishing_pair`, `two_scale_model_closed_form`.)*

#### Reduction of a scale action under aggregation

**I.16.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $F(r)=\sum_kr^kP_k$ be a scale action with complementary projections and $A$ a linear aggregation. The kernel of $A$ is kept by $F(r)$ for every non-zero $r$ of an infinite field (infinitely many ratios suffice) exactly when it is kept by every projection $P_k$. In that case, and only then, an induced action on the aggregated readings exists (I.06.T05 applied to each $F(r)$). The formal statements are over an infinite field.

*(Formal, for matrices: `kernel_invariant_iff_projections`; an infinite set of ratios, `kernel_invariant_on_infinite_ratios`; the induced action, `induced_scale_action_iff_projections`; for linear maps in any dimension, `kernel_invariant_iff_projections_linear`, `induced_action_on_readings_iff`, and for an infinite set of ratios `laurent_module_coefficients_zero_on`.)*

**I.16.X04 (Counterexample; formal).** For the reciprocal block $\mathrm{diag}(r,r^{-1})$ and the aggregation that adds the two components, no function of the sum gives the sum of the transformed vector, unless $r$ is its own inverse. *(Formal: `no_quotient_action`.)*

I.16.T03 is I.16.T01 for a linear $P$ and a linear family: the fibres of a linear map are the translates of its kernel, so the fibres are respected exactly when the kernel is kept.

#### A response through a reading

**I.16.T04 (Theorem; formal).** *(Proof: this is I.08.T01.)* A response with a non-empty set of values factors through the reading without scale exactly when states with the same reading give the same response (I.08.T01). *(Formal: `response_factors_iff`.)*

The question whether a measured response depends on the scale is thus the same question, posed for a response instead of an evolution.

#### The equations of chapter 16, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $V_t(PG)=P\,U_tG$ | on the image of $P$; exists exactly when $PG_1=PG_2\Rightarrow P\,U_tG_1=P\,U_tG_2$ for every admissible $t$ |
| $V_{t+s}=V_tV_s$ | follows when $U_{t+s}=U_tU_s$ |
| kernel of $A$ kept by every $P_k$ | necessary and sufficient for an induced scale action on $A$-readings |

**Data and uniqueness.** When the reduced evolution exists it is unique on the image of $P$: it is determined by the full evolution. The datum of the reduced problem is a reading, and the criterion is exactly what makes a reading a sufficient datum.

#### Conditions and open points of chapter 16

**Conditional results.** There are none beyond the hypotheses stated, namely that $P$ is onto its image and, for statement 2 of I.16.T01, that the family composes. I.16.T03 is stated for a linear aggregation and a scale action with complementary projections over an infinite field.

**Representability alone.** Any evolution can be *written* in terms of readings together with enough further data. The content of the criterion is whether the readings chosen suffice.

**Missing steps.**
- Recovery in both directions, that is, reconstructing the full state from the readings, is a separate question and is not claimed. Exact reconstruction requires that $P$ be injective on the admissible states; the two-way equivalence of chapter 11 gives recovery only up to differences that are unobservable (I.11.X01).
- Where the reduction fails, the statistical treatment of the lost variable is the subject of chapter 17 and of Paper IV, chapter 7.

### A.17 Weighted averages and time averages

**Original forms used.** The theory names two paths of derivation from its common forms. The analysis path starts from given abstract elements and studies their properties, relations, interactions, transformations and compositions. The statistics path starts from abstract wholes and their statistical or aggregation properties. Neither is tied to particular mathematical tools, and a collective interaction alone does not define the statistics path.

**Proven results taken from other chapters.** This chapter uses actions on wholes and their composition (I.03.T03); the theorem that exactly the affine actions descend along the weighted mean (I.03.P01); the comparison of a restriction with an average (I.10.T03); the criterion of reduction (I.16.T01, I.16.T03); and states, weights and the selection of weights (I.13.T05).

**Choices introduced in this chapter.** The comparisons are made in specified models, each named where it is used: wholes as weights on a set; finite partitions with weights; finite-dimensional states with a self-adjoint generator; the two-mode model of Paper III. Neither path is identified with, or prescribes, specific mathematical tools.

**Notation.** $\mathcal A$ is an aggregation; $T$ an action on members; $\bar T$ an action on aggregates. *Acting first* is $\mathcal A\circ T$; *aggregating first* is $\bar T\circ\mathcal A$.

#### The two paths

**I.17.D01 (Definition).** The *Abstract Analysis Path* starts from given abstract elements or subelements and studies their intrinsic properties, direct relations, interactions, transformations and possible compositions. It requires no explicit operation of decomposition or composition and no collective statistical quantity as a foundation. The *Abstract Statistics Path* starts from abstract wholes and their statistical or aggregation properties, and studies how collective modes, statistical properties and laws arise through differentiation across scales, structural characteristics and types of aggregation. It does not require the internal structure of subelements to be given in advance, and it is not restricted to conventional probability, averaging or entropy. 

The paths classify ways of derivation; they do not classify physical disciplines, symbols or mathematical tools, and both principles belong to both paths. A theory need not be derived on both; where both reach a law, the two results may be compared. 

**The two are treated equally.** Neither is taken as the foundation of the other in any statement below. In particular a statistical law is not treated as an approximation to an analytic one, nor the reverse.

#### When the order can be changed: exact cases

**I.17.T01 (Theorem; composition is inherited; formal).** *(Proof: this is I.03.T03.)* In the representation of wholes as weights on a set, an action on elements induces an action on wholes, and $(g\circ f)_*=g_*\circ f_*$ (I.03.T03). Acting on elements and then forming the whole equals forming the whole and then acting with the induced action. Here the order can always be changed, because the induced action is defined so that it can. *(Formal: `whole_action_comp`; the exchange of acting and forming the whole, `whole_of_acted_elements`.)*

**I.17.T02 (Theorem; the mean and a law; formal).** *(Proof: this is I.03.P01.)* The weighted mean commutes with a change of values applied to every member, for all positive weights, exactly when the change is affine (I.03.P01). For a law that is not affine the mean of the transformed members is not in general the transform of the mean. *(Formal, for real values and every finite family: `mean_commutes_iff_affine`, `weighted_mean_affine`, `weighted_mean_not_square`, `mean_commutes_all_families_iff_affine`; for a law on a convex set of the line, `mean_commutes_on_convex_iff_affine`.)*

**I.17.T03 (Theorem; aggregation along two paths is consistent; formal).** *(Proof: Appendix M.9.)*

1. *Tower property.* Aggregating weights along a map and then along a second map gives the same result as aggregating along the composite.
2. *Path consistency.* For positive weights, averaging first inside the cells of a partition and then over the cells, with the totals of the weights as weights, gives the average over the whole.

*(Formal: `tower_property`, `aggregation_path_consistent`.)*

Two successive aggregations thus agree with one direct aggregation. It does not follow that a *reading transported* through an aggregation is multiplicative: in general the transported product of two readings is not the product of the transported readings.

**I.17.T04 (Theorem; an average against a restriction; formal).** *(Proof: this is I.10.T03.)* For positive weights $\mu_i$ summing to one, the average of $G^2$ equals the square of the average of $G$, $\sum_i\mu_iG_i^2=(\sum_i\mu_iG_i)^2$, exactly when $G$ does not vary over the support (I.10.T03). Forming the square before averaging thus gives the square of the average exactly for data that are constant on the support. An average may be the value on *some* slice (I.10.X01); whether it is the value on the slice at the mean scale depends on the function of the scale, and in general it is not. *(Formal: `average_equals_restriction_iff`.)*

**I.17.T05 (Theorem; a scale action and an aggregation; formal).** *(Proof: this is I.16.T03.)* For a linear aggregation, an induced scale action on the aggregate exists exactly when the kernel of the aggregation is kept by every weight projection (I.16.T03). *(Formal, over an infinite field: `induced_scale_action_iff_projections`, from `kernel_invariant_iff_projections`, and for linear maps in any dimension `induced_action_on_readings_iff`; that the induced maps are linear and form a scale action, `induced_scale_action`; an infinite set of ratios, `kernel_invariant_on_infinite_ratios`; `no_quotient_action`, an example in which no induced action exists.)*

#### The two paths compared in specified models

**I.17.C01 (Conditional theorem; in one shared model; formal).** *(Proof: Appendix M.9.)* In the two-mode model with energies $E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$ of the states with $n$ quanta in the first mode and $m$ in the second, with lowering and raising operators $a_j$, $a_j^\dagger$ of the two modes, $[a_j,a_k^\dagger]=\delta_{jk}$, prepared in the state without quanta, the correlation functions $C_j=\langle a_j(t)a_j^\dagger\rangle$ and $D=\langle a_1(t)a_2(t)a_2^\dagger a_1^\dagger\rangle$ computed by the direct route (ordered products of evolved operators) and by the route of spectral sums agree: $C_j=e^{-i\theta\epsilon_j}$ and $D=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, with $\theta=t/\hbar$. For a diagonal mixture with weights $p_{nm}$ both routes give the same series, summable for the two-point functions when the mean occupations are finite and for the function $D$ when $\sum p_{nm}(n+1)(m+1)$ is finite; finite mean occupations alone do not suffice for $D$ (weights proportional to $j^{-3}$ on $n=m=j$ have finite means and a series that is not absolutely summable; it diverges at $\theta=0$ and whenever $g\theta$ is a multiple of $\pi$).

*(Formal: `two_point_value`, `four_point_value`, `mixture_two_point`, `two_routes`, `mixture_summable`, `two_point_value₂`; the direct-route terms for the second mode and for $D$ in every occupation state, `mixture_two_point_second`, `mixture_four_point`; the summability for $D$, `mixture_four_point_summable`; the summability for the second mode, `mixture_two_point_second_summable`; the counterexample at $\theta=0$, `mixture_four_point_counterexample`; when $g\theta$ is a multiple of $\pi$, that its series is not absolutely summable, `mixture_four_point_diverges`, and that its partial sums have no limit, `mixture_four_point_partial_sums_diverge`; the route by spectral sums from any occupation state (`sectorsFrom`) and its agreement with the direct route, `mixture_term_two_routes`; that for a diagonal mixture both routes give the same series for $C_1$, $C_2$ and $D$, `mixture_correlations_two_routes`, the correlation in the mixture being by definition the sum of those in the occupation states with the weights $p_{nm}$, `mixtureValue`.)*

The agreement holds within one shared model: the preparation, the evolution and the order of the insertions are common inputs. It is not a comparison of two independent theories.

**I.17.X01 (Counterexample; what the marginals do not fix; formal).** The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ have the same single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ by $e^{-i\theta\epsilon_1}(e^{-ig\theta}-1)/2$, which vanishes exactly when $g\theta$ is a multiple of $2\pi$, in particular for $g=0$, where the modes do not interact. Statistical data of the parts do not determine the reading of the whole. *(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`.)*

**I.17.C02 (Conditional theorem; a statistical state against a time average; formal).** *(Proof: Appendix M.9.)* Let $H$ be a self-adjoint generator on a space of finite dimension, with spectral projections $P_E$, $\rho$ a state, $\bar\rho$ its average over time, that is, the limit as $T\to\infty$ of the mean of $e^{-itH}\rho\,e^{itH}$ over $0\le t\le T$, and $\sigma$ the state of largest entropy with the same weights $w_E=\mathrm{Tr}(\rho P_E)$ in the sectors.

1. For every function of the label, $\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)w_E$. This follows from the shared weights alone and does not test the statistical law.
2. $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for every preparation exactly when every compression $P_EAP_E$ is a multiple of $P_E$.

*(Formal: the limit of the mean square over long times of a finite sum of oscillations with distinct frequencies, `tendsto_mean_square`; for the matrices $\sum_EP_E\rho P_E$ and $\sum_E(w_E/d_E)P_E$, with $\sum_Ef(E)P_E$ in the place of $f(H)$, statement 1, `state_reads_functions`, `dephase_reads_functions`, `statState_reads_functions`, and the two directions of statement 2, `agree_on_scalar_compressions`, `scalar_compressions_of_agree`; the largest entropy of equal weights on one sector, `entropy_max_uniform`. That $\bar\rho$ is the first matrix, entry by entry with the evolution in its spectral form, `time_average_tendsto_dephase`, and in the norm of matrices with the exponentials of $H$, `time_average_tends_to_dephase`, `spectral_exponential`; that $f(H)=\sum_Ef(E)P_E$, `spectral_weights_read_functions`. That $\sigma$ is the second matrix: this matrix is positive, `statState_posSemidef`, no state with the weights $w_E$ has a larger entropy, `entropy_le_statState`, and no other has the same, `statState_unique_largest_entropy`. Statement 2 as one equivalence, `agree_iff_scalar_compressions`.)*

*What is shared and what is added.* The two sides share the sectors of the generator, the trace, the observables, and the weights of the preparation in the sectors. Only the analytic side uses the values of the label and the whole of $\rho$. Only the statistical side uses the principle of largest entropy, which is not derived from the two principles. Both the removal of phases between sectors, $\rho\mapsto\bar\rho$, and the map to the uniform state in each sector, $\rho\mapsto\sigma$, commute with the evolution; inside a repeated sector the first keeps the state and the second replaces it by the uniform one (for $H=0$ on two dimensions they give $\rho$ and $\tfrac12$). *(Formal: that both maps commute with the evolution, `dephase_statState_commute_with_evolution`; that they differ for $H=0$, for $\rho=\mathrm{diag}(1,0)$, `dephase_ne_statState_example`.)*

#### What does not define the statistical path

A collective interaction, that is, a term of a generator that involves many members at once, belongs to an analytic derivation as much as any other term: it is an action with several inputs (I.07.D01). The statistical path is characterized by its starting point, wholes and their properties of aggregation, and not by the presence of such a term. Nor is it characterized by the use of weights: in the representation of I.03.X01 a mixing is itself a weighted combination of maps of elements, and a derivation that uses it can also start from elements.

#### The equations of chapter 17, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $(g\circ f)_*=g_*\circ f_*$ | wholes as weights on a set |
| mean of $\varphi(x_i)$ equals $\varphi$ of the mean | for all positive weights exactly when $\varphi$ is affine |
| $\mathcal A_{32}\mathcal A_{21}=\mathcal A_{31}$ | aggregation of weights along composable maps |
| $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for all preparations | exactly when each compression $P_EAP_E$ is a multiple of $P_E$ |
| two routes to a correlation agree | one shared model: preparation, evolution, order of insertions |

#### Conditions and open points of chapter 17

**Conditional results.** The two routes to the correlations agree in one shared model (I.17.C01). A time average agrees with the state of largest entropy on a stated class of readings (I.17.C02).

**Representability alone.** That a derivation uses weights, or a collective term, does not place it on one path. An assignment of a derivation to a path records its starting point.

**Missing steps.**
- A general specification of the two paths, with their inputs, the order of operations and the common readings, and a criterion that decides to which path a derivation belongs. *(Open question I.17.Q01.)*
- Wholes that are not weights on a set of elements are not treated.
- The conditions for changing the order are given in the cases above, not in general.
- No statistical law with content of its own is confirmed by the analytic route beyond the class of readings of I.17.C02.

### A.18 Maps that keep evolution and readings

**Original forms used.** The notion of a realization and of equivalent realizations is that of I.01.D06.

**Proven results taken from other chapters.** This chapter uses maps of structures of actions (I.01.T03), the criterion of reduction (I.06.T05, I.16.T01), the criteria of full equivalence (I.21.T01), the exact inverse of the matrix reading (I.09.T02), and the actions that descend along the weighted mean (I.03.P01).

**Choices introduced in this chapter.** There are none beyond the two conditions. The criterion is a method for examining a proposed map; it is not an axiom of the theory.

**Notation.** $F:Z_1\to Z_2$ is a map between the states of two representations, $U_t$, $V_t$ are their evolutions, and $O_1$, $O_2$ are their readouts, with values in one set.

#### The criterion

**I.18.T01 (Theorem; formal).** If $F\,U_t=V_t\,F$ for every $t$ and $O_1=O_2\,F$, then

$$O_1\,U_t=O_2\,V_t\,F\qquad\text{for every }t .$$

For a single step iterated $n$ times, $O_1(U^nx)=O_2(V^nFx)$ for every $n$.

*Proof.* $O_1(U_tx)=O_2(F\,U_tx)=O_2(V_t\,Fx)$; the first equality is the preservation of the readout, the second is the compatibility. ∎ *(Formal: `readings_agree_of_compatible`, `readings_agree_iterate`.)*

**I.18.X01 (Counterexample; the converse fails; formal).** There are maps $F$, evolutions $U$, $V$ and readouts $O_1$, $O_2$ on a set of four states such that the readouts agree, $O_1=O_2F$, and the readings agree after every number of steps, while $F\,U\neq V\,F$. The two evolutions differ in a component that is not read. For instance, let the states be pairs of bits, let $F$ and $U$ be the identity, let $V$ flip the second bit, and let both readouts read the first bit. *(Formal: `compatible_not_of_readings_agree`.)*

**I.18.X02 (Counterexample; equal readings do not make the map invertible; formal).** A map of two states onto one preserves a constant readout and is not injective. *(Formal: `equal_readings_not_injective`.)*

Agreement of readings is thus weaker than compatibility together with preservation of the readout, and a compatible map need not be invertible. Each of the three is a separate claim.

#### Four kinds of map

<!-- caption: Kinds of map between two representations, with what holds for each and an example -->

| Kind | What holds | Example |
|---|---|---|
| invertible | $F$ is a bijection; its inverse is then again compatible; the two representations carry the same information for these readouts | the reading $(x,s)$ of a positive matrix and its inverse (I.09.T02; formal: `model_inverse`); the bijection $T$ between two readouts with the same fibres (I.21.T01; formal: `conjugacy_of_common_classes`) |
| one-way | $F$ is injective and not onto; there is no two-sided inverse | the map of a point of a finite set of at least two points to its weights: one-to-one, not onto the normalized weights (formal: `point_injective`, `mixture_not_point`) |
| quotient | $F$ is onto and identifies states, and $U_t$ respects the fibres of $F$, which is exactly when $V_t$ exists | the projected evolution of chapter 16 (formal: `reduced_evolution_iff`) |
| information-losing | $F$ identifies states that the evolution later separates; no compatible $V_t$ exists | the reading $x$ of $(x,s)$ under $(x,s)\mapsto(x+s,s)$ (I.16.X01); for a group of unitary evolutions in both directions of the parameter, a compression to a subspace that the group does not keep (by hand) |

**I.18.T02 (Theorem; a compression that keeps the evolution; formal).** *(Proof: Appendix M.9.)* Let $K$ be a closed subspace with orthogonal projection $P_K$ and let $U$ be unitary. The compression keeps norms on $K$ in both directions of time exactly when $P_K$ commutes with $U$. *(Formal: `compression_iff_commutes`.)*

When the projection does not commute with the evolution, some vector of the subspace leaves it in at least one direction of time: the lost part of a vector $v$ has the norm $\lVert(1-P_K)Uv\rVert$ (with $U^{-1}$ for the backward direction).

**I.18.T03 (Theorem; the mean as a map; formal).** *(Proof: this is I.03.P01.)* As a map from a family to a value, the weighted mean is compatible, for all families and all positive weights, with a law applied to every member exactly when the law is affine (I.03.P01). For every other law the mean is an information-losing map with respect to that law. *(Formal, for real values and a law on the line: `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`; with an arbitrary map of the means, `aggregate_map_eq_law`, `mean_descends_iff_affine`; for a law on a convex set of the line, `mean_commutes_on_convex_iff_affine`.)*

#### How the criterion is used

To examine a proposed relation between two descriptions, four items are stated for the map: its domain; what it preserves; whether it is invertible; and what it loses, with an example. The maps between the branches of the theory are examined in this way in Paper IV. The criterion gives a conclusion only *from* a compatible map; it does not produce one, and by I.18.X01 agreement of readings found in an example does not show that a compatible map exists.

#### The equations of chapter 18, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $F\,U_t=V_t\,F$ | every admissible $t$; every state of $Z_1$ |
| $O_1=O_2\,F$ | every state of $Z_1$ |
| $O_1\,U_t=O_2\,V_t\,F$ | follows from the two above |
| $P_KU=UP_K$ | exactly when the compression to $K$ keeps norms in both directions |

#### Conditions and open points of chapter 18

**Conditional results.** No condition is used beyond the two stated.

**Representability alone.** Equal readings in examples, or even at every step, do not establish a compatible map (I.18.X01), and a compatible map need not be invertible (I.18.X02).

**Missing steps.** The maps between the branches of the theory are tabulated and examined in Paper IV, chapters 1 to 8; none is examined here.

### A.19 Errors at finite resolution

**Starting point.** The chapter uses three separate judgments and the rule of comparison of I.19.D01: mathematical equivalence requires a structure-preserving correspondence; observational equivalence compares outputs under common arrangements; empirical support requires in addition compatibility with independent data. The inequality of agreement is $\sup_{z\in D}d(O_1(z),O_2(Fz))\le\varepsilon$.

**Proven results taken from other chapters.** This chapter uses maps between representations and the criterion of chapter 18 (I.18.T01), and readings with units and calibration (I.08.D02, I.08.T02).

**Choices introduced in this chapter.** One uniform tolerance $\varepsilon$ is used in the propositions; the rule of comparison allows a tolerance for each reading and each point. The readings take values in one metric space.

**Notation.** $O_1$ on $Z_1$ and $O_2$ on $Z_2$ are readings with values in a metric space with distance $d$; $F:Z_1\to Z_2$ is a map; $D\subseteq Z_1$ is the domain of observation. In I.19.T02 (3) $Z_1$ carries a distance as well, in which the Lipschitz constants and $\delta$ are taken.

#### The definition

**I.19.D01 (Definition).** *Comparable readings* are two readings with values in one metric space, together with a map $F$ between the two sets of states. They *agree to the tolerance $\varepsilon$ on $D$* when

$$\sup_{z\in D}d\big(O_1(z),\,O_2(Fz)\big)\le\varepsilon .$$

The rule of comparison in full requires: a domain $D$ specified beforehand; variables mapped to readings in common units with a stated calibration; calibration data kept apart from independent tests; and the inequality for each reading and each point. Finite samples test sampled points only; a claim over a whole domain needs an error bound.

For a finite non-empty domain the supremum is a maximum, and a least tolerance exists.

#### Exact agreement is not mathematical equivalence

**I.19.T01 (Theorem; formal).**

1. *Exact agreement on $D$* is the case $\varepsilon=0$: $O_1=O_2\circ F$ on $D$, with no statement about points outside $D$.
2. A bijection that preserves the readings and intertwines the actions gives exact agreement on every domain, also after the actions.
3. The converse fails: exact agreement on a domain does not give such a bijection.

*Proof.* (2): if $e$ is a bijection with $O_1=O_2\circ e$ and $e\circ T_1=T_2\circ e$, then $O_1(T_1z)=O_2(e\,T_1z)=O_2(T_2\,ez)$. ∎ *(Formal: `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `exact_agreement_no_bijection`.)*

#### How tolerances behave

**I.19.T02 (Theorem; formal).**

1. *Composition.* Tolerances add under composition of comparisons, provided the second comparison holds on the image $F(D)$.
2. *Change of the scale of values.* A change with Lipschitz constant $K$ changes the tolerance to $K\varepsilon$.
3. *From samples to a domain.* Let $Z_1$ be a metric space. If $O_1$ and $O_2\circ F$ are Lipschitz with constants $K_1$, $K_2$ on a set containing $D$ and the sampled points, and every point of $D$ lies within $\delta$ of a sampled point, then agreement to $\varepsilon$ on the samples gives agreement to $\varepsilon+(K_1+K_2)\,\delta$ on $D$.
4. *Observed values.* If observed values lie within $\eta$ of the readings, agreement to $\varepsilon$ gives observed differences at most $\varepsilon+2\eta$; and observed differences at most $\varepsilon'$ give agreement to $\varepsilon'+2\eta$.

*Proof.* Apply the triangle inequality once for (1), through the intermediate reading, and twice for (3) and for (4), with the Lipschitz bounds on the two outer segments. The Lipschitz condition is sufficient, not necessary: with moduli of continuity $\omega_1$, $\omega_2$ the same proof gives $\varepsilon+\omega_1(\delta)+\omega_2(\delta)$. ∎ *(Formal: `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `agree_observed`, `agree_of_observed`. Part (3) as worded, for a general $F$ and with the bounds on a set containing $D$ and the sampled points, is `agree_of_net_general`; the version with non-decreasing moduli of continuity is `agree_of_net_moduli`.)*

Part (3) is the error bound that the rule of comparison requires: without a bound of this kind a finite sample gives no information about the points between the samples.

#### Three judgments

1. *Mathematical equivalence*: a structure-preserving correspondence. It implies exact agreement on every domain (I.19.T01).
2. *Agreement at finite resolution*: the inequality of I.19.D01 on a stated domain with a stated tolerance. It relates two models to each other.
3. *Empirical support*: compatibility of a model with independent data, with their own bounds. Two models can agree with one another and both disagree with experiment.

Part (4) of I.19.T02 relates the two models through observed values. It is not empirical support, which requires a comparison of each model with independent data that have their own bounds. No data are used in this paper and no empirical claim is made.

#### The equations of chapter 19, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\sup_{z\in D}d\big(O_1(z),$ $O_2(Fz)\big)\le\varepsilon$ | a domain $D$ fixed beforehand; readings in one metric space; a stated calibration |
| tolerance of a composite $\le\varepsilon_1+\varepsilon_2$ | the second comparison holds on $F(D)$ |
| $\varepsilon+(K_1+K_2)\delta$ on $D$ | Lipschitz readings; a sample that is $\delta$-dense in $D$ |

#### Conditions and open points of chapter 19

**Conditional results.** The passage from samples to a domain uses Lipschitz bounds (or a modulus of continuity) and a dense sample.

**Representability alone.** Agreement within a tolerance on a domain is a relation between two models. It carries no information outside the domain (formal: `agree_says_nothing_outside`).

**Missing steps.** Calibration in the full sense (units, bandwidth, resolution, calibration data apart from tests) and empirical support against independent data are defined and not carried out here, since no data are used.

### A.20 Variations at zero reading

**Original forms used.** The comparison has the following form. Let $Z=\mathcal E_\lambda(AG,BG)$ retain the internal comparison data, and let $F=P_\lambda(Z)$ read out the compatibility. The zero set of $F$ must represent the declared relation faithfully. One may vary $G$, the actions $A,B$, the correspondence, or these together. A finite transformation needs a source, a target and an admissible transition.

**Proven results taken from other chapters.** This chapter uses the declared equivalence of chapter 1 (I.01.D03).

**Choices introduced in this chapter.** (i) The propositions of Appendix A.20 (Conditions for the reading to stay zero) use one real parameter for the rule. (ii) In I.20.T03 the class of an object is its orbit under a group; other notions of class are possible.

**Notation.** $\mathcal E_\lambda$ is the *equality action*: it takes the two outcomes $AG$, $BG$ to the comparison data $Z$. $P_\lambda$ is the *readout rule*; $F=P_\lambda(Z)$ is the *reading*. $\lambda$ is a parameter on which both may depend. $\delta$ denotes a first variation along a differentiable path, that is, a path along which the outcomes $AG$, $BG$, the comparison $Z$ and the parameter $\lambda$ are differentiable.

#### The equality action and its reading

**I.20.D01 (Definition).** The comparison of two outcomes is the element $Z=\mathcal E_\lambda(AG,BG)$. Compatibility is the vanishing of the reading $F=P_\lambda(Z)$. The zero set of $F$ must represent the declared relation faithfully.

The last sentence is a requirement on the model, not something proved about it: a readout whose zero set is larger or smaller than the declared relation describes another relation.

**I.20.X01 (Example, the structured zero; formal).** Let $Z=(u-v,\,u+v)$ and let only the first component be read. Along $u=v=t$ the reading is zero for every $t$, while the second component has derivative $2$. *(Formal: `structured_zero`.)*

A zero of the reading is therefore not the absence of structure: the comparison data continue to change while the reading stays at zero. This is the meaning of the word *structured*. A second example is the moving origin: on the real line with origin $z$, addition is $x+_zy=x+y-z$ and the neutral element is $0_z=z$. As $z$ moves, the coordinate of zero changes while $x+_z0_z$ does not. The origin and the addition rule compensate each other. *(Formal: `moving_origin_derivatives`.)*

**Equality and the zero action.** Where the actions can be subtracted, the comparison is their difference, and $AG=BG$ holds exactly when $(A-B)\,G=0\,G$, where $0$ is the zero action, which sends every object to the origin. The objects on which $A$ and $B$ agree, their equalizer, form the kernel of $A-B$; and the kernel of an action $F$ is the set of objects on which $F$ agrees with the zero action. The equality of two outcomes and agreement with the zero action are thus one relation, in which zero is an action and not a fixed number (Mac Lane (1998), chapter VIII). Where no subtraction is given, the comparison is the equality action $\mathcal E_\lambda$ of I.20.D01. *(Formal, for linear actions: `agree_iff_difference_eq_zero_action`, `agreement_eq_kernel_of_difference`, `kernel_eq_agreement_with_zero_action`.)*

#### Admissible variations and the tangent equation

**I.20.D02 (Definition).** An *admissible variation* is a change of $G$, of the actions $A$, $B$, of the correspondence, or of these together, that has a source, a target and an admissible transition, and under which $AG$, $BG$, $\mathcal E_\lambda$ and $P_\lambda$ stay defined. A derivative requires smooth structure in addition.

**I.20.T01 (Theorem, the tangent equation; formal).** Let $\mathcal E$ and $P$ be differentiable, jointly in their arguments and in $\lambda$. Along a differentiable path on which the reading vanishes,

$$0=D_ZP_\lambda[\delta Z]+(\partial_\lambda P_\lambda)[\delta\lambda],\qquad \delta Z=D_1\mathcal E_\lambda[\delta(AG)]+D_2\mathcal E_\lambda[\delta(BG)]+(\partial_\lambda\mathcal E_\lambda)[\delta\lambda].$$

The first term is the change of the argument of the rule; the second is the change of the rule itself.

*Proof.* The reading is the constant zero along the path, so its derivative vanishes; the chain rule for $P_\lambda(\mathcal E_\lambda(AG,BG))$ gives the two displayed equations. ∎ *(Formal: `tangent_parts_general` for two spaces of outcomes and a space of parameters, the reading vanishing near the point; `compatible_tangent_parts` for a real parameter.)*

**The limit of the tangent equation.** The tangent equation is a necessary condition on the first-order changes that keep compatibility. It does not assert stationarity: stationarity under arbitrary admissible tests requires a separate check and is the subject of chapter 5.

In the matrix realization $X=UY$ of a correspondence the same split reads $\delta X=U\,\delta Y+(\delta U)\,Y$, and the variation of the residual $AG-UBG$ is $(A-UB)\,\delta G+(\delta A-U\,\delta B)\,G-(\delta U)\,BG$: the three terms are the changes of the object, of the actions and of the correspondence. *(Formal: `first_variation_product`, `tangent_condition`.)*

#### Conditions for the reading to stay zero

**I.20.T02 (Theorem; formal).**

1. Along a differentiable path over an interval of parameters, with $P$ jointly differentiable, the reading stays zero exactly when it is zero at one parameter and the rate of I.20.T01 vanishes at every parameter. The condition at one parameter alone is necessary and not sufficient. On a set of parameters that is not an interval the statement fails.
2. If a change of argument $\varphi$ and a changed rule $P'$ satisfy $P'\circ\varphi=\psi\circ P$ with $\psi(r)=0$ exactly when $r=0$, then $z$ is a zero of $P$ exactly when $\varphi(z)$ is a zero of $P'$. If $\varphi$ is onto, the zero set of $P'$ is the image of that of $P$; otherwise $P'$ may have further zeros outside the image of $\varphi$.

*Proof.* (1) A differentiable function on an interval with vanishing derivative is constant. On $(0,1)\cup(2,3)$ the function equal to $0$ on the first part and $1$ on the second has vanishing derivative. (2) $P'(\varphi z)=\psi(Pz)$ vanishes exactly when $Pz$ does. ∎ *(Formal: for (1), `reading_stays_zero_iff` for a real function on the whole line, `reading_stays_zero_on_interval` for a real function on any convex set of parameters with any base parameter, `reading_zero_negative_clauses` for the two negative clauses; for (2), `zero_set_invariant`, `zero_set_image_of_surjective`, and `zero_set_grows` for further zeros. For the reading along a path, with a jointly differentiable $P$ and values in any normed space, that it is differentiable with the rate of I.20.T01 as its derivative, and the equivalence of (1) on an interval with interior points, `composite_reading_stays_zero_iff`.)*

**I.20.X02 (Counterexample; formal).** Two ways in which the zero set grows. (a) *A change of argument that is not onto.* For $P(z)=z$, $\varphi=\exp$ and $\psi(r)=e^{2r}-1$, which vanishes only at $0$, the changed rule is $P'(w)=w^2-1$: it has the zero $-1$ outside the image of $\varphi$. (b) *A $\psi$ with a further zero.* For $P=\varphi=\mathrm{id}$ and $\psi(r)=r(r-1)$, $P'(w)=w(w-1)$ vanishes at $1$, where $P$ does not. *(Formal: `zero_set_grows`.)*

#### Readings that depend only on the class

**I.20.T03 (Theorem; formal).** Let a group act on the descriptions, and call two descriptions equivalent when one is carried to the other by the action.

1. A functional is unchanged by the action exactly when it depends only on the class.
2. If $S$ depends only on the class and the path $G_s$ stays in the class of $G_0$, then $S(G_s)=S(G_0)$ for every $s$ and the variation of $S$ along the path vanishes. No differentiability of the path is used.

*Proof.* (1) is the definition of an orbit, read in both directions. (2): $S$ is constant on a class. ∎ *(Formal: `orbit_invariant_respects`, `orbit_invariant_respects_converse`, `class_invariant_stationary`.)*

**I.20.X03 (Counterexample at the limit of the condition; formal).** Invariance along the class does not give stationarity in every direction. On the plane with the classes the vertical lines, $S(a,b)=a^2$ is invariant under every vertical translation; its derivative in the horizontal direction is $2a$, which is not zero for $a\neq0$. *(Formal: `class_invariance_counterexample`.)*

For a differentiable $S$, full stationarity follows from class invariance if the class directions span the admissible tangent space; where they do not, full stationarity is a further condition. *(By hand.)*

#### The equations of chapter 20, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $Z=\mathcal E_\lambda(AG,BG)$, $F=P_\lambda(Z)$ | $AG$, $BG$ defined; the zero set of $F$ represents the declared relation |
| tangent equation (I.20.T01) | $\mathcal E$, $P$ differentiable; a differentiable path on which the reading vanishes |
| the reading stays zero (I.20.T02 (1)) | an interval of parameters |
| $P'\circ\varphi=\psi\circ P$ (I.20.T02 (2)) | $\psi$ vanishing only at zero |
| $S(g\cdot x)=S(x)$ exactly when $S$ depends only on the class | the classes are the orbits of a group |

#### Conditions and open points of chapter 20

**Conditional results.** I.20.T01 needs differentiability. I.20.T02 (1) needs an interval, a differentiable path and $P$ jointly differentiable. I.20.T03 holds for classes that are orbits of a group.

**Representability alone.** That the zero set of a reading represents the declared relation faithfully is a requirement on each model. It is not derived here.

**Missing steps.**
- Stationarity under arbitrary admissible tests is not a consequence of anything in this chapter (I.20.X03).

### A.21 Discrete and continuous representations

**No universal equivalence is presumed or claimed.** Each correspondence below holds for one model, one family or one branch, under its own condition.

**Original forms used.** The chapter uses the model of binary records, the reading by relative rank and the criteria of full equivalence, and scale actions with their condition A.

**Proven results taken from other chapters.** This chapter uses readings and their equivalence (I.01.D04), the criterion for an evolution on a quotient (I.06.T05), and the ratio of a reading (I.03.T07).

**Choices introduced in this chapter.** (i) The binary model with its order and the reading by relative rank are choices. (ii) *Condition A* for scale actions requires finite dimension over a field of characteristic zero; entries that are finite Laurent polynomials in the ratio; and identity at ratio one and composition. It is a condition and not a consequence of the two principles. (iii) Arithmetic tensor geometry is used in two ways that are kept apart: as a source of ideas, and through theorems cited with their hypotheses. The cited theorems are taken from a preprint and are not verified here.

**Notation.** A *record* is an infinite binary string $\omega$; $r_n(\omega)$ is the relative rank of its first $n$ symbols and $R(\omega)$ its total reading. $F(r)$ is the response of a scale action to the ratio $r$. $D$ denotes a map from discrete to continuous data.

**Known results.** The decomposition of I.21.C01 is the weight decomposition of a representation of the multiplicative group. It is a known result and is used here to supply the discrete data of a scale action.

#### Criteria of full equivalence

**I.21.D01 (Definition).** Two models with common names of actions and tests are *fully equivalent*, for these tests and all continuations, when there is a correspondence between their states that reaches every state on both sides, preserves every reading and is preserved by every action; for partial actions this includes that an action is defined on a state exactly when it is defined on the corresponding states. The *operational quotient* of a model is its set of states modulo indistinguishability: two states are indistinguishable when every test after every finite sequence of actions, the empty one included, agrees on them and, for partial actions, every such sequence is defined at both or at neither.

**I.21.T01 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. A full equivalence exists exactly when there is a bijection of the operational quotients that keeps every reading and intertwines every action.
2. *Common generating data.* For two readouts $P_d$, $P_c$ of one family onto their images, a bijection $T$ with $P_c=T\,P_d$ exists exactly when the two readouts have the same fibres. Such a $T$ is unique.
3. *Conjugacy.* If an evolution $U$ of the family induces evolutions of both readouts, then $T\,U_d=U_c\,T$ for the $T$ of (2).

*(Formal: `fullEquivalence_iff_quotient_bijection` for actions defined on every state; `partialFullEquivalence_iff_quotient_bijection` for partial actions, with the clause of I.21.D01 on definedness, from `partialIndist_iff`, `partial_correspondence_matches_records`, `partialIndist_act`; the two agree for actions defined on every state, `partialIndist_total_iff`, `partialFullEquivalence_total_iff`; `bijective_factor_iff_fibers`, `factor_unique`, `conjugacy_of_common_classes`.)*

Part (3) is the relation $D\,T_d=T_c\,D$ with $D=T$, $T_d=U_d$ and $T_c=U_c$: it holds whenever both actions are induced from one evolution of common data.

**I.21.X01 (Counterexample; the limits of finite checks; formal).** The strings that are eventually zero and all strings give the same records for every finite list of tests, each of which reads one coordinate, and differ in the complete records: finite checks match closures, not images. Two pairs of fair bits, $(B,B)$ and $(B,1-B)$, have the same law of each coordinate and different joint laws. *(Formal: `eventually_zero_strings_match_finite_checks`, `equal_marginals_not_joint`.)*

#### One model in which the map is written

In the binary model a word $w$ of length $n$ has the rank $k(w)=\sum_jb_j2^{n-j}$ and the relative rank $r_n=k/2^n$.

**I.21.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. *The discrete action and the continuous one are intertwined.* Prepending a symbol $i$ to a word of length $n$ adds $i\,2^n$ to its rank. In relative ranks, prepending acts on readings as $R\mapsto(i+R)/2$.
2. *The total reading.* The relative ranks $r_n$ of an infinite string form a Cauchy sequence with limit $R=\sum_jb_j2^{-j}$, and $0\le R-r_n\le2^{-n}$.
3. *Continuity.* Two records that agree on their first $n$ symbols have readings within $2^{-n}$.

*(Formal: (1), `prefix_action_intertwines`, on relative ranks `prefix_action_relative_rank`, and on the readings of infinite records `prefix_action_on_reading`; (2), `partial_readings_tendsto`, with `partial_reading_eq_relative_rank`, and `reading_bound`; (3), `reading_close`. Statement (2) uses the completeness of the real numbers.)*

**I.21.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* The distance $d_*(\omega,\eta)=\lvert R(\omega)-R(\eta)\rvert$ is zero exactly when the strings are equal or form a pair $(w0111\ldots,\ w1000\ldots)$. On the quotient by this relation the reading is a bijection onto the unit interval and an isometry. *(Formal: the first sentence, `reading_eq_iff_equal_or_boundary`; the second, `reading_on_quotient_bijective_isometry`, with `reading_surjective_on_unit_interval`; at finite levels, `boundary_pair_adjacent`, `neighbours_iff_boundary`; also `boundary_pair_same_reading`, `reading_mem`.)*

In this model the map $D=R$ thus has a stated domain (records modulo boundary pairs), a stated invariant (the distance), and an inverse (the binary expansion). The map loses exactly the distinction between the two members of a boundary pair, and it is one-to-one once these members are identified.

#### A scale action: integral weights against the continuous response

**I.21.C01 (Conditional theorem, under condition A; formal).** Let $F(r)=\sum_{k\in s}r^kP_k$ be a family of matrices over a field of characteristic zero, with $s$ a finite set of integers, and let $F(rt)=F(r)F(t)$ for all $r$, $t$ of an infinite set of non-zero ratios, with $F(1)=1$. Then:

1. the coefficients are complementary projections: $P_iP_j=\delta_{ij}P_i$ and $\sum_kP_k=1$;
2. the generator is $X=\sum_kk\,P_k$, and its eigenvalues are the integers $k$ with $P_k\ne0$, the *weights*;
3. *inversion.* Each projection is recovered from the generator as the Lagrange polynomial of $X$ at its weight.

*Proof.* $F(r)F(t)=\sum_{i,j}r^it^jP_iP_j$ and $F(rt)=\sum_k(rt)^kP_k$ agree for infinitely many $r$ and $t$, so the coefficients of $r^it^j$ agree: $P_iP_j=\delta_{ij}P_i$; $F(1)=1$ is $\sum_kP_k=1$. The generator is the formal derivative $r\,\frac{d}{dr}F$ of the Laurent polynomial $F$ at $r=1$. On the range of $P_k$ the polynomial $\prod_{j\ne k}(X-j)/(k-j)$ is one and on the range of every other $P_j$ it is zero. ∎ *(Formal: `projections_of_composition_on`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`, `sum_projections_of_unit`; the eigenvalues of the generator, `scaleGenerator_eigenvalues`; the generator as the derivative, for real matrices, `scaleGenerator_is_derivative`, and as the formal derivative over any field, `scaleGenerator_is_formal_derivative`, where the exponents are first shifted to natural numbers.)*

Here the discrete data are the weights with their projections, and the other datum is the response $F(r)$ for all ratios, which is continuous in the ratio when the ratios are positive real numbers. Each determines the other without any averaging. The correspondence respects composition; it relates the parameters of one action, and it involves no evolution of a system.

**I.21.X02 (Counterexample; the condition is not a consequence of composition; formal).** The response $r\mapsto r^{\sqrt2}$ satisfies the law of composition and has no integral weight. Integral weights follow from condition A as a whole (I.21.C01), in particular from the entries being finite Laurent polynomials, and not from composition alone. *(Formal: `sqrt_two_response`; against the form that condition A gives in one dimension by I.21.C01 (1), a finite sum $\sum_kc_kr^k$ with complementary idempotent coefficients, `sqrt_two_not_laurent`.)*

#### A ratio: exponents against the logarithm

**I.21.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* For finitely supported families of integers $n=(n_p)$ on the primes, put $D(n)=\sum_pn_p\ln p$.

1. $D$ is additive: it carries the multiplication of positive rational ratios to the addition of logarithms.
2. $D$ is injective: $D(n)=0$ only for $n=0$.
3. Its image is dense in the line.
4. No single exponent extends continuously: the exponent of two is not a continuous function of the ratio, and likewise for every prime $p$, since the ratios $(p^n+1)/p^n$ tend to one while their exponent of $p$ is $-n$.

*(Formal: `coordinate_map_additive`, `coordinate_map_injective`, `log_group_dense`, `valuation_not_continuous`, `log_rationals_dense`; that the image is the set of the logarithms of the positive rationals, `coordinate_map_value`, `coordinate_map_onto_log_rationals`; every prime, and the discontinuity at one, `valuation_not_continuous_prime`, `valuation_discontinuous_at_one`.)*

On the branch of positive rational ratios the map $D$ has a domain (finitely supported integer families), an invariant (the group law), and an inverse on its image (factorization). The relation $D\,T_d=T_c\,D$ holds with $T_d$ the addition of exponents and $T_c$ the addition of logarithms. The topology of the exponents is lost: ratios arbitrarily close to one another have exponents that differ by whole numbers. The map extends to all positive ratios by completion in the distance $\lvert D(n)-D(m)\rvert$ of the logarithms, and on the completion the exponents are no longer defined.

#### What is taken from arithmetic tensor geometry

**I.21.K01 (Known results; cited from a preprint, not verified).** OpenAI (2026), Theorem 1.3 and Corollary 2.2. For a non-zero tensor with algebraic-integer entries whose indices are placed at points of the plane, in the sense defined there, and its *loss* $L(\lambda)$ at a positive scale $\lambda$ (the difference between a geometric value of the tensor and its local value at a prime at that scale): the loss is non-negative, and the sum over the primes of its expected values is at most $\lambda$ times a constant of the tensor, called there its archimedean height (Theorem 1.3); the loss does not decrease with the scale, and $L(\lambda)/\lambda$ does not increase (Corollary 2.2). These statements are the hypotheses (H1) to (H3) below; only these statements are used.

**I.21.C02 (Conditional theorem, on the hypotheses of I.21.K01; formal).** Let a loss $L(\lambda)$, a family of measurable functions on a measure space indexed by the positive scales, satisfy: (H1) $L\ge0$ and non-decreasing in the scale; (H2) $L(\lambda)/\lambda$ non-increasing; (H3) $\int L(\lambda)\le\lambda h$ with a constant $h\ge0$, the integral of a non-negative function being taken with values in $[0,\infty]$, so that (H3) contains the integrability of $L(\lambda)$. Then for $0<a<b$,

$$0\le L(b)-L(a)\le\frac{b-a}{a}\,L(a)\ \text{ at every point},\qquad \int\lvert L(b)-L(a)\rvert\le(b-a)\,h .$$

The response is thus a Lipschitz map from the positive scales into the space of integrable functions, with constant $h$. Its restriction to a dense set of sample scales determines it, with an explicit error bound, and the restriction intertwines those dilations of the scale that keep the set of sample scales.

*Proof.* (H2) gives $L(b)\le(b/a)L(a)$, and (H1) the lower bound; integrate and use (H3). ∎

*(The hypotheses (H1) to (H3) are those of the cited theorem.)*

This is a correspondence between a response sampled on a dense set of scales and the response on all scales. The sample set is dense, not discrete. The result is therefore not a correspondence between a discrete and a continuous description of a system. *(Formal: the two bounds, `pointwise_scale_change`, `mean_scale_change`; that (H3) gives the integrability, `loss_integrable_of_mean_bound`; that the response is a map into the space of integrable functions, with the integral of the second bound as distance, and is Lipschitz with constant $h$, `loss_response_lipschitz_into_L1`; for maps of the scales into a metric space, `lipschitz_of_mean_bound`, `agree_on_dense_scales`, `extension_exists`, `extension_keeps_bound`; the restriction and the dilations, `sample_restriction_intertwines_dilation`; the positive rational scales as an example of a set of samples, `positive_rational_scales_dense`.)*

#### The equations of chapter 21, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $P_c=T\,P_d$ with $T$ a bijection | exactly when the two readouts have the same fibres |
| $T\,U_d=U_c\,T$ | both evolutions induced from one evolution of common data; $P_c=T\,P_d$ |
| $R(\omega)=\sum_jb_j2^{-j}$; $0\le R-r_n\le2^{-n}$ | binary records; a bijection on the quotient by boundary pairs |
| $F(r)=\sum_kr^kP_k$ with $P_iP_j=\delta_{ij}P_i$ | condition A |
| $D(n)=\sum_pn_p\ln p$ | finitely supported integer families on the primes; injective, with dense image |
| $\int\lvert L(b)-L(a)\rvert\le(b-a)h$ | (H1) to (H3), from a cited theorem |

#### Conditions and open points of chapter 21

**Conditional results.** Integral weights with their projections and the response of a scale action determine each other under condition A (I.21.C01). The response on dense sample scales determines the response on all scales under the hypotheses of a cited theorem (I.21.C02).

**Representability alone.** That a continuous description can be *written* over a discrete one, or the reverse, in one model does not make the two equivalent in general. Finite checks do not establish full equivalence (I.21.X01).

**Missing steps.**
- The external theorems of arithmetic tensor geometry are cited from a preprint and are not verified here.
- No correspondence between a discrete and a continuous description *of a system with its evolution* is shown. *(Open question I.21.Q01.)* The correspondences of Appendix A.21 (A scale action: integral weights against the continuous response) and Appendix A.21 (A ratio: exponents against the logarithm) concern the parameters of one action and the applied ratio.

### A.22 The forms, the choices and the inputs

**Choices introduced in this chapter.** This chapter introduces no choice.

**Notation.** Identifiers are those of the table of statements: `I.nn.Xnn`.

This chapter contains no new proposition. It contains three registers, which together are the statement I.22.D01.

#### The original forms

These are the basic forms of the theory. None is derived in this paper.

| Original form | Local formula | Where stated |
|---|---|---|
| A0, the Abstract Equivalence Equation | $AG\doteq BG$, $A\ne B$ | I.02.F01; chapter 1 |
| A1, the Abstract Generative Equation | $\mathcal L(X)+\mathcal R(X^2)=K$ | I.02.F02 |
| the action as a typed partial operation | $c:S\times M\rightharpoonup N$, $AG=c(A,G)$ | I.01.D01 |
| declared equivalence weaker than equality | $o(AG)=o(BG)$ | I.01.D03 |
| realization and equivalence of realizations | preserved operations and observables | I.01.D06 |
| the equality action and its reading | $Z=\mathcal E_\lambda(AG,BG)$, $F=P_\lambda(Z)$ | I.20.D01 |
| admissible variation | change of $G$, of $A$, $B$, of the correspondence | I.20.D02 |
| abstract constitutive relation | $C(G,J)=0$; $q_a=O_a(G,J)$ | I.08.D01 |
| vocabulary: interaction, collective structure, evaluation, state | — | Appendix A.7 and Appendix A.13; I.07.D01, I.13.D01 |
| quantum characteristic: label, parameter, representation label, invariant | — | Appendix A.14; I.14.D02 |
| events and their weights | effects; additivity on orthogonal alternatives | Appendix A.15; I.15.D01, I.15.I01 |
| the two paths | Abstract Analysis Path; Abstract Statistics Path | I.17.D01 |
| the three judgments of comparison | equivalence; agreement; empirical support | I.19.D01; Appendix A.19 (Three judgments) |
| the null source law; conservation of the source | $R_{ab}-\kappa T_{ab}=f\,g_{ab}$; $\nabla^aT_{ab}=0$ | I.12.I01, I.12.I02 |

#### The register by group of chapters

Each row gives the local formulas, the premises and the identifiers of the propositions, and then refers to the specialist treatments.

**(A) Chapters 1 to 5 and 20: actions, compatibility, variation.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $AG=c(A,G)$; instance $AG=BG$, $A\ne B$ | binary single-valued actions in the propositions; equality read as "both defined and equal" | I.01.T01 (composition), I.01.T02 (replacement by one structure), I.01.T03 (what a map preserves) | II.1; III.1; IV.2 |
| $\nabla G=BG\Rightarrow\nabla^2G=(DB+B^2)G$ | the product realization, $\mathcal L=D$, $\mathcal R=\mathrm{id}$ | I.02.T02 (bridge), I.02.T03, I.02.T04 (the two reverse steps), I.02.X03, I.02.X04 | II.5, II.4; III.2 |
| $T_2\circ T_1$; $\mathcal A(G_i)$; $D^2G=(DB+\sigma(B)B)G$ | aggregation with a declared domain; wholes as weights on a set | I.03.T03, I.03.P01, I.03.T05, I.03.T06 | II.8; III.5; IV.4, IV.7 |
| $0=D_ZP_\lambda[\delta Z]+(\partial_\lambda P_\lambda)[\delta\lambda]$ | differentiability; an interval of parameters | I.20.T01, I.20.T02, I.20.T03 | II.4; III.2 |
| $S=\bigcap_iR_i$; $d\alpha=0$; $\oint\alpha$ | relations as subsets; a one-form of class $C^1$, for the theorem on periods on a finite-dimensional domain | I.04.T01, I.04.T04, I.04.T05, I.04.T06, I.04.X02 | II.4, II.6; IV.2 |
| $dS=\alpha$; $\delta S_0[X;Y]=g(F(X),Y)$ | a separating pairing; the symmetry conditions of I.05.C01 | I.05.T03 (multiplier), I.05.C01, I.05.T06, I.05.T07 | II.4; III.2, III.7 |

**(B) Chapters 6 to 8: constitutive relations, dynamics, fields.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $C(G,J)=0$; $q_a=O_a(G,J)$; $m=a/\omega''(0)$ | a branch with a spectral relation; the force rule as input | I.08.T01, I.08.T02, I.08.C01, I.08.X02 | II.1, II.7; III.1; IV.1 |
| $G_b=U_{b,a}G_a$; $U_{b,a}=V_bV_a^{-1}$; $X_b=(\partial_bU_{b,a})U_{b,a}^{-1}$ | ordered or two-way family; linearity and differentiability for the generator | I.06.T01, I.06.T04, I.06.T05 | II.5; III.2, III.9; IV.3 |
| $x\mapsto G_x$; $(\tau,g)(\tau',g')=(\tau\tau',g(\tau\cdot g'))$; $\tilde H=H+B$ | a closed form with a bounded term (bosonic fields); antisymmetric field strength | I.07.T01, I.07.C01, I.07.T03 | II.6, II.7; III.6, III.7, III.10; IV.6 |

**(C) Chapters 13 and 15: statistics, measurement, thermodynamics.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $p_i=w_i/\sum_kw_k$; $\langle Q\rangle=\sum_ip_iQ_i$; $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ | a positive normalized functional; integrable weights | I.13.T01, I.13.T02, I.13.T03, I.13.T04 | II.8; III.3, III.8; IV.4 |
| Gibbs weights; $U=-(\ln Z)'$ | largest entropy at fixed mean, or detailed balance | I.13.T05, I.13.T06, I.13.C01 | II.8, II.9, II.10; III.8, III.9; IV.5 |
| $\omega(Q)=\mathrm{Tr}(\rho Q)$; $p_j=\omega(E_j)$; $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | finite dimension; the weight read as a probability (input) | I.15.T01, I.15.T03, I.15.C01, I.15.T05, I.15.T08 | III.3, III.4; IV.4, IV.3 |

**(D) Chapters 14 and 15: quantum structures, spectra, composition.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$; joint labels $(a_i,b_j)$ | the algebra and the state as a selected realization; finite dimension for joint labels | I.14.T01, I.14.T02, I.14.T03, I.14.T04, I.14.T06 | II: classical readings only; III.1 to III.9; IV.3, IV.1 |
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$; exchange sectors | the sector of exchange as a choice between two | I.15.T05, I.15.T06, I.15.T07 | III.4, III.5 |

**(E) Chapters 9 to 12 and 16: spacetime, scale and deformation.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $\dim E=1$; $d=3$, $B=\gamma\,u\times v$; $Z=cI$ | complete comparability; an equivariant alternating operation; one irreducible block | I.09.C01, I.09.C02, I.09.C03 | II.2; III.2, III.6; IV.1 |
| $R=\sum_ja_ja_j^\dagger$, $r=\sqrt{\mathrm{Tr}\,R^2}$, $s=\ln(r/r_*)$ | the positive matrix realization | I.09.T02 | IV.2 |
| $g_{\mathrm{eff}}=g+h\,\nabla f\nabla f^{\mathsf T}$, $N_{\mathrm{eff}}=N\vert_f$ | the block class of metrics | I.11.T02, I.11.T03, I.11.T04, I.10.T01, I.10.T02, I.10.T03 | II.3; III.6; IV.1, IV.2, IV.9 |
| $u^{\mathsf T}F(r)^{\mathsf T}g_0F(r)v=r^{\,i+j}u^{\mathsf T}g_0v$ | a scale action with complementary projections; a reference pairing | I.10.T04 | II.2, II.3 |
| members $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$; $\omega^2-c_*^2k^2$; $R_{ab}-\tfrac12Rg_{ab}+\Lambda g_{ab}=\kappa T_{ab}$ | reciprocity, closure; the null source law, conservation | I.12.C01 to I.12.C05, I.12.T02, I.12.T04 | II.2, II.3; IV.5, IV.6 |
| $V_t(PG)=P\,U_tG$ | the class of admissible states and parameters | I.16.T01, I.16.T03 | II.9; III.4; IV.2, IV.7 |

**(F) Chapters 17 to 19, 21 and 22: discrete and continuous forms, maps, unity.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $D\,T_d=T_c\,D$; $F(r)=\sum_kr^kP_k$; $D(n)=\sum_pn_p\ln p$ | the binary model; condition A; the rational branch | I.21.T01, I.21.T02, I.21.C01, I.21.T04 | III.1; IV.8 |
| acting first against aggregating first | specified models | I.17.T02, I.17.T03, I.17.C01, I.17.C02 | III.10, III.8, III.9; IV.4 |
| $F\,U_t=V_t\,F$, $O_1=O_2F\Rightarrow O_1U_t=O_2V_tF$ | none | I.18.T01, I.18.X01 | IV.2 to IV.8 |
| $\sup_{z\in D}d\big(O_1(z),$ $O_2(Fz)\big)\le\varepsilon$ | a uniform tolerance; one metric space | I.19.T01, I.19.T02 | IV.2, IV.9 |

#### The register of choices and inputs

The table lists the principal choices and all inputs of the paper; a choice that concerns one chapter only is named at the head of the section of that chapter, under *Choices introduced in this chapter*. A choice is a selection among alternatives that remain possible, and a *chosen* or *selected realization* is a choice in this sense; an input is assumed and not derived; a condition is a hypothesis of the statements named; data are fixed by the case considered; cited marks a hypothesis taken from the literature. The last column names the results that rest on each.

| Choice or input | Kind | Chapter | Results that rest on it |
|---|---|---|---|
| binary, single-valued actions | choice | 1 | the propositions of chapters 1 and 3 |
| the product realization, $\mathcal L=D$, $\mathcal R=\mathrm{id}$ | choice | 2 | the bridge and both reverse steps |
| wholes as weights on a set of elements | choice | 3, 17 | I.03.T03, I.03.X01, I.17.T01 |
| the symmetry conditions for an action in the original variables | condition | 5 | I.05.C01 |
| one-forms on a region of finite dimension, for the cited theorem on periods | choice | 4 | I.04.K01; histories are treated directly in I.05.T06, I.05.T07 |
| a pairing of the residual with variations | choice | 5 | the multiplier form, I.05.T02, I.05.T03 |
| the force rule (a force changes $a\mathbf k$ at its own rate) | input | 8 | the reading of mass, I.08.C01 |
| the square-root relation without an additive constant | input | 8 | the relation of rest energy and mass |
| a spectral relation that depends on $\lvert\mathbf k\rvert$ only and is twice differentiable at rest with $\omega''(0)\neq0$ | choice | 8 | the readings of I.08.D03 |
| a closed form with a bounded non-negative term | choice | 7 | I.07.C01 |
| an antisymmetric field strength | choice | 7 | I.07.T03 |
| the entropy functional and its reference measure | choice | 13 | I.13.T05, I.13.X01 |
| the largest entropy at fixed mean | input | 13 | Gibbs weights by I.13.T05 |
| the largest entropy with given weights in the sectors | input | 17 | I.17.C02 |
| detailed balance with a reservoir | condition | 13 | I.13.C01 |
| the algebra and the state | choice | 13 | I.13.T01 to I.13.T03; all of chapters 14 and 15 |
| finite dimension | choice | 14, 15 | joint labels; measurement; restriction |
| the weight of an outcome read as a probability | input | 15 | the reading of weights as observed relative frequencies of outcomes |
| the sector of exchange | choice | 14 | occupancy rules (Paper III) |
| operations of the form $\sum_aK_a\rho K_a^\dagger$ and the two conditions on an outcome | condition | 15 | the update, I.15.C01 |
| the binary model of records; the hypotheses (H1) to (H3) of a cited theorem | choice; cited | 21 | I.21.T02, I.21.T03; I.21.C02 |
| condition A for a scale action | condition | 10, 16, 21 | integral weights; the pairing of weight spaces; reduction under aggregation |
| complete comparability of histories | choice | 9 | one direction of time |
| an equivariant alternating operation with values among the directions | choice | 9 | three directions |
| one irreducible block; an independently measurable central weight | choice | 9 | one direction of scale |
| the traceless directions of the block read as positions | choice | 9 | the readings $(x,s)$ of I.09.T02 |
| the squared length $\mathrm{Tr}\big((dR)^2\big)$ of an increment of the positive matrix | choice | 10, 11 | I.10.T02, I.10.X01 |
| the block class of metrics | choice | 10, 11 | the effective metric; the lift |
| reciprocity and closure of the transformations | choice | 12 | the collinear family and its constant |
| a metric with its torsion-free connection as the effective geometry, formed on a configuration from the clock rate and the spatial metric | choice | 12 | I.12.T04, I.12.C04, I.12.C05 |
| the hyperbolic sign of the generator | data | 12 | I.12.C02 and all that follows it in Appendix A.12 (Readings of clock and frequency) |
| the null source law | input | 12 | the field equation |
| conservation of the source | input | 12 | the constant; geodesic motion |
| a uniform tolerance; readings in one metric space | choice | 19 | the propositions on agreement |

#### What is supplied here and what is left to a branch

A definition that Papers II to IV share is in this paper: the action, the reading, the state, the evolution, the family, the map between representations, the tolerance. The following are not in this paper, and each is a choice of the branch that uses it:

- the particular spectral relations of matter and of light (Paper II, chapters 2 and 6; Paper III, chapters 2 and 6);
- the conditions, stated there, under which the collinear maps are read as a change of frame and a static exterior family is compared with clocks and orbits (Paper II, chapters 2, 3 and 5);
- the constitutive choices of each field theory (Paper II, chapter 6; Paper III, chapters 6, 7 and 10);
- the particular models of exchange and transport (Paper II, chapters 8 and 10; Paper III, chapter 9).

#### The equations of chapter 22, with their domains and conditions

The equations of the paper, each with its domain, are those of the table *The equations of chapter n* in each section of Appendix A. The register of Appendix A.22 (The register by group of chapters) lists the principal ones.

#### Conditions and open points of chapter 22

**Conditions.** Appendix A.22 (The register of choices and inputs) lists the choices and inputs on which the results rest; the further hypotheses of a statement are given in the statement itself.

**Representability alone.** The register records where a result is developed. It does not show that the development in a specialist paper is complete: that is checked chapter by chapter in each paper.


## Appendix B: what is established, what is conditional and what is open

This appendix records, for the whole paper, what has been established, on what each result rests, what is not shown, and what the other papers take from this one.

### What has been established

The paper set out to say how abstract actions accommodate spacetime and scale, classical dynamics, fields, quantum theory, statistics and correspondences in one mathematical language. The answer has three layers.

**One language.** An action is an element of one set that is applied to an object of another, by an operation that may be partial. A reading is a map of outcomes. A relation between two descriptions is a map that is, or is not, compatible with their evolutions and readings. Every construction of the paper is stated in these terms, and the same criterion appears wherever something is discarded: an action, an evolution or a response survives the passage to a coarser description exactly when it respects the fibres of that passage (chapters 3, 6, 16, 18).

**Two forms and one bridge.** In a realization with a product rule the first-order relation, an instance of the first principle when the two actions are distinct, gives the second-order form of the second (the bridge). With a source given beforehand the two relations can come apart: in the product realization the first-order relation can hold while the second principle with that source fails, and the second principle can hold while the first-order relation fails (I.02.X03, I.02.X04); and models exist in which both hold and nothing geometric follows (I.02.X01). No division is used in the bridge; each reverse step has its condition and its counterexample. The same identity covers the differentiable and the discrete rule of products (chapter 3) and the statistical generation of a mean and, for a self-adjoint element, its variance (chapter 13). In the last case the source is defined from the generating function, so by the theory's own test (chapter 2) the relation is in this case an organizing identity and supplies no prediction by itself.

**Selected realizations, each with its conditions.** Time, space and scale are selected by three conditions, each by its own theorem; position and scale are realized together in positive matrices, and one system that meets the three conditions together is exhibited, with the direction of history as a separate factor; this is formal item by item (I.09.P02). The metric data of the deformation theory can be written as a slice of those of its scale-dependent form, with a lift that is not unique, and two prescribed pairs of a clock rate and a spatial metric are the reductions of one set of data on two configurations (I.11.T04); this does not make the two theories equivalent, and their dynamics is not compared (chapter 11). The form of a collinear family of determinant one, in which some member has a lower off-diagonal entry that is not zero, follows from reciprocity and closure; on the hyperbolic branch, which is selected by a sign that is a datum, it has a characteristic constant that belongs to the family (chapter 12). The field equation follows from the null source law and conservation, both inputs (chapter 12). States are defined on a general algebra; joint labels, measurement and restriction are treated in finite dimension, and beyond it the spectral theorem is cited for labels (chapters 13 to 15).

### What is conditional

The choices and inputs behind the conditional results are listed in Appendix A.22 (The register of choices and inputs). The principal ones are the following:

- the product realization for the bridge;
- complete comparability, an equivariant alternating operation, and one irreducible block for the count $1+3+1$;
- reciprocity and closure for the kinematics;
- the null source law and conservation for the field equation;
- the largest entropy at fixed mean, or detailed balance, for equilibrium weights;
- the reading of a weight as a probability, for every comparison of a weight with an observed relative frequency;
- condition A for the integral weights of a scale action.

### What is not shown

- **A general specification of the two paths** with their inputs, order and common readings, and a criterion that assigns a derivation to a path (chapter 17).
- **A correspondence between a discrete and a continuous description of a system with its evolution.** Three correspondences are written, for one model, one family and one branch; the external theorems used are cited and not verified (chapter 21).
- **Which classes of objects are admissible as scopes** of the first principle, and what gives an assertion on a class its content (chapter 1).
- **The reason for the quadratic form** and for the choice of its two maps in the product realization (chapter 2).
- **Two-way equivalence** of the deformation theory and its scale-dependent form (chapter 11).
- **The origin of the null source law**, which is an input here (chapter 12).
- **Infinite dimension** for joint labels, measurement and restriction, beyond the cited spectral theorem (chapters 14, 15).
- **Any comparison with observation.** No empirical claim is made in this paper.

### What the later papers take from this one

Chapter 22 gives the register. In summary, Paper II takes the action, the response and its action, the geometry and the statistical foundations, and uses no quantum statistics. Paper III takes the abstract structure, the quantum structures and measurement, the conserved source of an antisymmetric field strength (I.07.T03) and the reduction to a configuration (I.11.T02). Paper IV takes the three conditions for the directions (I.09.C01 to I.09.C03) and the geometry on a configuration (I.10.T01) for its common geometry, the criterion for maps, the agreement at finite resolution, the two paths and the scale reduction, and examines the maps between the branches one by one.


## Appendix L: formal verification

This appendix states what the formal proofs in Lean 4 cover, what they do not cover, on what they rest, and how they are reproduced. The proof assistant is Lean 4 (de Moura and Ullrich (2021)), with the library Mathlib (The mathlib Community (2020)).

### L.1 Scope

**Covered.** The table of statements gives for each of the 197 statements of this paper its state of formal verification. The map of formal statements gives, for each claim that has one, the module and the full name of every declaration.

| State | Meaning | Statements |
|---|---|---|
| L3 | the whole claim is a formal statement, or a conjunction of formal statements named in the claim | 147 |
| L2 | selected lemmas or cases are formal; the gap to the claim is stated in the table of statements (Supplemental Material) | 8 |
| L0 | not formalized | 0 |
| NA | outside formal proof: an original form, a definition, an input, a cited result, an open question | 42 |

**The meaning of an L3 entry.** An entry L3 means that the cited declarations cover the whole statement. An entry is marked L3 only when the declarations it cites, read with their types, hypotheses and definitions, state the claim; where they state less the entry is L2 and the gap is named. The package in the folder `lean/` of the repository of this work (see Data and code availability), which holds the modules that the papers name, was built with the network unavailable.

**Excluded.** Physical interpretations: that a parameter is time, a label a position, a central weight a scale; that a weight is a probability. Observational claims: there are none in this paper. The cited theorems (spectral theorem, unitary group, periods of closed forms, isotypic decomposition, the facts on compact operators and operators with a trace in I.13.P01, the functional equation behind the power laws in I.08.T02, and the statements on arithmetic tensor geometry of I.21.K01) are used and not proved. Derivations in the running text that carry no identifier are by hand unless a declaration is cited at their place.

### L.2 Representation

The table shows how the notation of the paper corresponds to Lean, and the restrictions that the formal statements carry.

| In the paper | In Lean | Restriction |
|---|---|---|
| a partial action $c:S\times M\rightharpoonup N$ | a structure whose operation has values in the type `Part` of partial values; an instance is a predicate on a triple | binary, single-valued |
| composition of partial maps | composition in the option monad (`pcomp`, `tcomp`) | — |
| an algebra with a map $D$ obeying the product rule | a ring with an additive map and the rule as a hypothesis | the rule is a hypothesis of each statement, not a typeclass |
| a state | a structure: a linear functional with positivity and normalization on an algebra with involution | no norm is assumed |
| density matrices, effects, projections | complex matrices over a finite index type, with positive semidefiniteness from Mathlib | finite dimension |
| relations, solution sets | predicates and sets | — |
| a response and its action on histories | functions of a real variable with values in an inner product space, of class $C^1$ with compact support | a linear response; a symmetric bounded generator |
| the reading of scale and its inverse | real symmetric and complex self-adjoint matrices of size $n$ | every $n\ge1$; positivity is formal by the least eigenvalue; for $n=2$ the domain is formal for both; for $n=3$ that it is not a ball is formal for both |
| Theorems T, X, S | a normed space of finite dimension with a set; a bilinear map on functions from a finite type to the reals; complex matrices | Theorem X is for all natural $d$, with rotations as real matrices with $R^{\mathsf T}R=1$, $\det R=1$ |
| transformations between descriptions | real two-by-two matrices written by their entries | one direction; three dimensions where stated |
| the contracted identity | arrays indexed by a finite type, with the symmetries and the cyclic identity as hypotheses | the existence of the coordinates in which the hypotheses hold is not formalized |
| a scale action | a finite set of integers and a family of matrices over a field | characteristic zero where the inversion is used |

**Statements whose hypotheses carry part of the work.** In the following statements the analytic step is a hypothesis, and the formal statement is the algebra that follows from it:

- `generator_independent_of_start`: an identity of matrices with the derivatives as symbols; the derivative of the propagator is `propagator_derivative`;
- `variance_from_mean_energy`: the derivatives of the two sums are hypotheses, supplied by `partition_deriv` and `moment_deriv`;
- `contracted_bianchi`: the cyclic identity of the derivative of the curvature is a hypothesis; `second_bianchi_normal` proves it for the expression of $\nabla_eR_{abcd}$ in third derivatives, and that the covariant derivative has this expression, and commutes with contraction, is by hand;
- `conservation_iff_constant`: the contracted identity, the null source law, and the rule $\nabla^a(h\,g_{ab})=\nabla_bh$ are hypotheses;
- `normalized_velocity_orthogonal`: the compatibility of the derivative along $u$ with the metric is a hypothesis;
- `joint_projection_*`: the commutation of the two families of projections is a hypothesis, supplied by `projections_commute_iff_operators_commute`;
- `atomic_weights_le`: for an operator defined on the whole space;
- `dust_motion`: the divergence of $\mu u\otimes u$ is the hypothesis;
- `closure_gives_K`: the equality of the diagonal entries of a product is the hypothesis;
- `conservation_iff_matching`, `matching_cross_multiplied`: the difference of the two ratios, or the two readings after the map, are taken as the given expressions;
- `multiplier_projection`: the map $D$ is arbitrary and not tied to the residual;
- `right_inverse_of_lift`: the scalar identity at the slice.

None of these has a hypothesis that is the conclusion in another form.

### L.3 Theorem map

The map of formal statements in the Supplemental Material has one line for each pair of a claim and a declaration. Where two declarations are both meant (a statement for total actions and the same for partial ones), both are listed. Fourteen declarations are cited in the running text for remarks that carry no identifier and are therefore not in the map: `evolution_first_order_relation`, `evolution_first_order_relation_on_vectors` (chapter 6); `free_mode_partition`, `partition_diverges_of_nonpos`, `infinite_modes_multipliable` (chapter 13); `exchange_sector`, `ccr_same`, `car_two_modes` (chapter 14); `shear_branch_members`, `circular_branch_members` (chapter 12); `dephase_statState_commute_with_evolution`, `dephase_ne_statState_example` (chapter 17); `point_injective`, `mixture_not_point` (chapter 18).

### L.4 Assumptions and trust

- **Axioms.** The axioms of each declaration are checked by a program through a generated file in which `#print axioms` is run for it, with the result recorded. For the declarations cited in the papers of this work, the test is part of the repository of this work and runs without further input: `checks/check_lean_axioms.py` (2763 declarations in 247 modules, no failure; where a cited name is borne by more than one declaration, each of them is tested, so the number is above that of the cited names; the result is in `papers/common/lean_axioms.tsv`). That every statement has a formal state, that every cited declaration is in the sources and is reached by the build, and that no source holds a placeholder is checked by `checks/check_formal_coverage.py`, which also writes the list of the statements that are not formal as worded (`papers/common/formal_coverage.md`). The only axioms that occur are the three of Lean's standard library with Mathlib: `propext`, `Classical.choice`, `Quot.sound`. No statement depends on `sorryAx`.
- **Unfinished proofs.** The sources contain no `sorry` and no `admit`; this is checked by a program.
- **Added axioms.** None.
- **Inputs that are not proved.** They are the inputs of Appendix A.22 (The register of choices and inputs), and the cited theorems. None of them is an axiom in Lean: a statement that rests on one has it as a hypothesis.
- **Does a hypothesis encode the conclusion?** The statements listed under L.2 were examined for this; in each of them the hypothesis is an independent fact.

### L.5 Reproduction

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `v4.37.0-rc1` (revision 31ce06eaad) |
| build | `lake build`, with the network unavailable, on the pinned packages |
| axioms | `checks/check_lean_axioms.py`, which prints the axioms of every declaration cited |

The formal sources are part of the repository of this work (see Data and code availability); `lake build` in its folder `lean/`, with the pinned packages present, builds them all.

### L.6 Results and limits

- **Counts.** L3: 147; L2: 8; L0: 0; NA: 42; of 197 statements. Lemmas and tests are not counted as claims. A claim shared with a later paper is counted here once. Eight claims of this paper restate another claim of the paper in the setting of a later chapter and are marked so in the table; they are counted, but each should be read as one result together with the claim that it restates. The two declarations on which I.11.T02 rests are also cited for I.10.T01, which has one more, for the dual vector.
- **Not formal (L0):** none. Every statement with something to prove has a formal part; what remains by hand is named in the row of each statement marked L2.
- **Written proof complete, formalization partial (L2):** listed in the table with the part that is proved by hand.
- **Warnings.** The builds give linter warnings (deprecated names of Mathlib, unused variables) and no error.


## Appendix M: mathematics

This appendix contains the proofs that are too long for the chapters; the text refers to them. Short proofs are given at the statement or in section M.9. This appendix gives the proofs and counterexamples of the reconstruction of an action, the selection of dimensions, the geometric maps and the projection of scale; the last two are short and stand in section M.9.

### M.1 A closed response has an action on a star-shaped region (I.04.T06)

Let $\alpha$ be a one-form of class $C^1$ on an open region star-shaped about $c_0$, with $D\alpha_c[u](v)=D\alpha_c[v](u)$ for all $u$, $v$ (closedness). Put $h=c-c_0$ and

$$S[c]=\int_0^1\alpha_{c_0+\tau h}(h)\,d\tau .$$

*Claim.* $dS_c(v)=\alpha_c(v)$.

*Proof.* Vary $c$ in the direction $v$; then $h$ varies by $v$ and the base point $c_0+\tau h$ by $\tau v$:

$$dS_c(v)=\int_0^1\Big(\alpha_{c_0+\tau h}(v)+\tau\,D\alpha_{c_0+\tau h}[v](h)\Big)\,d\tau .$$

By closedness $D\alpha[v](h)=D\alpha[h](v)$, so the integrand is

$$\alpha_{c_0+\tau h}(v)+\tau\,D\alpha_{c_0+\tau h}[h](v)=\frac{d}{d\tau}\Big[\tau\,\alpha_{c_0+\tau h}(v)\Big].$$

Integrating from $0$ to $1$ gives $\alpha_{c_0+h}(v)=\alpha_c(v)$. ∎

*Uniqueness up to a constant.* If $dS=dS'$ on a connected region then $S-S'$ has differential zero and is constant.

*Periods.* For two homotopic closed curves the difference of the integrals of $\alpha$ is the integral of $d\alpha=0$ over the surface between them. If all periods vanish, $S(c)=\int_{c_0}^c\alpha$ does not depend on the path; conversely $\oint dS=0$.

*The angle form (I.04.X02).* $\partial_x\big(x/(x^2+y^2)\big)=(y^2-x^2)/(x^2+y^2)^2=\partial_y\big(-y/(x^2+y^2)\big)$, so the form is closed. On the unit circle $(\cos t,\sin t)$ it is $(\sin^2t+\cos^2t)\,dt=dt$, with integral $2\pi$.

### M.2 The period of the response of a particle on a circle (I.05.T07)

For $u$, $v$ periodic together with their rates: $D\alpha_q[u](v)=\int_0^T\big(f'(q)\,uv+m\,\dot u\dot v\big)\,dt$ after one integration by parts; this is symmetric, so the response is closed. Along the loop $q+s$ the direction is $v=1$, and $\int_0^Tm\ddot q\,dt=0$ for a closed history. The period is

$$\int_0^{2\pi}\!\!\int_0^Tf(q(t)+s)\,dt\,ds=T\oint f .$$

With $F'=f$ on the line, $F(q+2\pi)-F(q)=\oint f$: the local action jumps by $T\oint f$ round the loop. One integration by parts, with $v$ and $\dot q$ periodic, gives $dS_q(v)=\int_0^T\big(f(q)\,v+m\,\dot q\,\dot v\big)\,dt=\alpha_q(v)$ for the local action, whatever the value of $\oint f$; the condition $\oint f=0$ serves only to make $S$ single-valued on the circle. If $\alpha_q(v)=0$ for every $v$, periodic variations $v\ge0$ of small support give $m\ddot q=f(q)$ at every time.

### M.3 Theorem T (I.09.C01)

*Statement.* Let $E$ be a non-zero real normed space of finite dimension and $C\subseteq E$ closed with $C\cap(-C)=\{0\}$ and $C\cup(-C)=E$. Then $\dim E=1$.

*Proof.* Suppose two vectors $u$, $w$ are linearly independent. For an angle $\theta$ put $v(\theta)=\cos\theta\,u+\sin\theta\,w$, which is never zero, and let $A=\{\theta:\ v(\theta)\in C\}$, a subset of the circle. $A$ is closed, because $C$ is closed and $v$ is continuous. Since $v(\theta+\pi)=-v(\theta)$, the set $A+\pi$ is $\{\theta:\ v(\theta)\in-C\}$. Totality gives $A\cup(A+\pi)=$ the whole circle; pointedness and $v\neq0$ give $A\cap(A+\pi)=\emptyset$. Neither set is empty, since each is the translate of the other. So the circle is the disjoint union of two non-empty closed sets, which contradicts its connectedness. Hence any two vectors are dependent, and the dimension is at most one; it is at least one because $E\neq0$. ∎

*Where closedness is used.* Closedness is used only to show that $A$ is closed. For the lexicographic order of the plane the corresponding set is a half-open arc, and the argument fails, as it must (I.09.X02).

### M.4 Theorem X (I.09.C02)

*Statement.* Let $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ be bilinear with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$. Then $d=3$ and $B=\gamma\,u\times v$ with $\gamma\neq0$.

*Proof.* Write $e_i$ for the basis vectors and $s_{ab}$ for the diagonal matrix with $-1$ at the two places $a\neq b$ and $1$ elsewhere; this matrix is a rotation. Equivariance on the pair $(e_i,e_j)$, in the component $k$, reads

$$s_{ab}(i)\,s_{ab}(j)\,B(e_i,e_j)_k=s_{ab}(k)\,B(e_i,e_j)_k .$$

Let $i\neq j$.

(a) Take $(a,b)=(i,j)$ and $k=i$ or $k=j$: the left side is $B(e_i,e_j)_k$ and the right side is its negative. So $B(e_i,e_j)$ has no component in the plane of the pair.

(b) For $k\notin\{i,j\}$ and $d\ge4$, choose $l\notin\{i,j,k\}$ and $(a,b)=(k,l)$: the left side is $B(e_i,e_j)_k$ and the right side its negative. So for $d\ge4$ every $B(e_i,e_j)$ vanishes, and $B=0$ by bilinearity, which is excluded. For $d\le2$ there is no $k$ outside the pair, so (a) alone gives $B=0$. Hence $d=3$.

(c) In three dimensions (a) gives $B(e_0,e_1)=\gamma\,e_2$. The cyclic permutation $e_0\to e_1\to e_2\to e_0$ is a rotation, and equivariance gives $B(e_1,e_2)=\gamma\,e_0$ and $B(e_2,e_0)=\gamma\,e_1$. From $B(u+v,u+v)=0$ follows $B(v,u)=-B(u,v)$. These nine values are those of $\gamma\,(e_i\times e_j)$, and two bilinear maps that agree on a basis are equal. If $\gamma=0$ then $B=0$, which is excluded. ∎

*Existence.* For a rotation $R$ of three dimensions, $R\,\mathrm{adj}\,R=\det R\cdot1=1$ and $R^{\mathsf T}R=1$ give $R^{\mathsf T}=\mathrm{adj}\,R$: each entry of $R$ is its own cofactor. The components of $(Ru)\times(Rv)$ are $\sum_k\mathrm{cof}(R)_{ik}(u\times v)_k$ identically, which is $\sum_kR_{ik}(u\times v)_k$.

*What the proof uses.* Of all rotations, the proof uses only the diagonal matrices with two entries $-1$ and one cyclic permutation. With the diagonal matrices alone, three dimensions admit a three-parameter family, one constant for each cyclic position; the cyclic permutation reduces it to one.

### M.5 Theorem S (I.09.C03)

*Statement.* Let $S$ be a set of complex $n\times n$ matrices, $n\ge1$, with no common invariant subspace other than zero and the whole space, and let $Z$ be self-adjoint and commute with every matrix of $S$. Then $Z=c\,I$ with $c$ real.

*Proof.* A complex matrix of size at least one has an eigenvalue $\mu$; its eigenspace $W$ is not zero. For $A\in S$ and $w\in W$: $Z(Aw)=A(Zw)=\mu\,Aw$, so $W$ is invariant under $S$. By hypothesis $W$ is the whole space, so $Z=\mu I$. Self-adjointness gives $\bar\mu=\mu$. ∎

The proof does not use that $S$ is closed under adjoints or is an algebra; self-adjointness of $Z$ is used only for the coefficient to be real.

### M.6 A continuous additive reading of dilations is a logarithm (I.09.T01)

Put $b(v)=f(e^v)$. Then $b$ is additive and continuous on the line. Additivity gives $b(nv)=n\,b(v)$ for integers and then $b(qv)=q\,b(v)$ for rational $q$; continuity and the density of the rationals give $b(v)=v\,b(1)$. With $v=\ln r$: $f(r)=b(1)\ln r$. For two strictly increasing calibrations $t_1$, $t_2$ of one direction, $t_i(x)=x\,t_i(1)$ with $t_i(1)>0$, so $t_2=(t_2(1)/t_1(1))\,t_1$.

### M.7 The contracted identity (I.12.T04)

At a point choose coordinates in which the first derivatives of the metric vanish there. Then the covariant derivative of the curvature at that point is

$$\nabla_eR_{abcd}=\tfrac12\big(\partial_e\partial_b\partial_cg_{ad}+\partial_e\partial_a\partial_dg_{bc}-\partial_e\partial_b\partial_dg_{ac}-\partial_e\partial_a\partial_cg_{bd}\big),$$

and the cyclic sum $\nabla_eR_{abcd}+\nabla_cR_{abde}+\nabla_dR_{abec}$ vanishes, because third derivatives are symmetric: the twelve terms cancel in six pairs. Contract with $g^{ac}g^{bd}$ and use the antisymmetry of the curvature in each pair of indices:

$$\nabla_eR-\nabla^aR_{ae}-\nabla^bR_{be}=0,\qquad\text{that is}\qquad\nabla_eR=2\,\nabla^aR_{ae}.$$

This holds in any dimension and signature. The contraction is the formal statement `contracted_bianchi`; the existence of the coordinates is a standard fact, which is used without a formal proof.

*From the null source law to the constant.* From $R_{ab}-\kappa T_{ab}=f\,g_{ab}$ it follows that $\kappa\,\nabla^aT_{ab}=\nabla^aR_{ab}-\nabla_bf=\tfrac12\nabla_bR-\nabla_bf=-\tfrac12\nabla_b(2f-R)$. Hence, for $\kappa\neq0$, the source is conserved exactly when $2f-R$ has gradient zero (I.12.C04).

### M.8 Where each longer argument of the paper stands

| Subject | Statement | Proof |
|---|---|---|
| replacement of equivalent actions by one structure | I.01.T02 | A.1 |
| the bridge and its two reverse steps | I.02.T02 to I.02.T04 | A.2 |
| the second-order form for a twisted product rule | I.03.T05 | A.3 |
| the tangent equation | I.20.T01 | A.20 |
| reconstruction of an action: multiplier, original variables, reduction | I.05.T02 to I.05.T07, I.05.C01 | A.5 (T03, T04, C01); M.2 (T07); M.9 (T02, T05, T06) |
| statistical generation | I.13.T03 | A.13 |
| the largest entropy at fixed mean | I.13.T05 | A.13 |
| joint labels of commuting operators | I.14.T02, I.14.T03 | A.14 |
| the update singled out by two conditions | I.15.C01 | A.15 |
| integral weights of a scale action under condition A | I.21.C01 | A.21 |
| selection of dimensions | I.09.C01 to I.09.C03 | M.3 to M.5 |
| the lift and its failure to be unique | I.11.T03 | M.9; formal statements |
| the pullback, at fixed time and along a history | I.10.T01, I.10.T02 | by substitution, A.10 (T01); M.9 (T02); formal statements |
| the contracted identity and the constant | I.12.T04, I.12.C04 | M.7 |
| the criterion of reduction | I.16.T01 | A.16 |

### M.9 Short proofs of statements given in Appendix A with their formal names only

**I.03.T02, the two failures.** On one member: for integers, $g\mapsto g+1$ followed by $g\mapsto2g$ gives $2g+2$, and in the other order $2g+1$. On two members: $(g_1,g_2)\mapsto(g_1+g_2,g_2)$ followed by $(g_1,g_2)\mapsto(g_1,g_2+1)$ gives $(g_1+g_2,g_2+1)$, and in the other order $(g_1+g_2+1,g_2+1)$. ∎

**I.03.X02.** By induction on the number of members: if the first $n$ aggregate to $(W,\,W^{-1}\sum_{i\le n}w_ix_i)$ with $W=\sum_{i\le n}w_i$, then adding $(w,x)$ gives the total $W+w$ and the value $(\sum_{i\le n}w_ix_i+wx)/(W+w)$; associativity makes every bracketing equal to this one. The aggregate does not determine its members: $(1,0)\oplus(1,2)=(2,1)=(1,1)\oplus(1,1)$. ∎

**I.04.T02.** If $Ag=Bg$ and $P(g)$, then $A\sigma g=\sigma Ag=\sigma Bg=B\sigma g$ and $P(\sigma g)$. ∎

**I.05.T02.** If $p(F(X),Y)=0$ for every $Y$ then $F(X)=0$, because $p$ separates points; the converse is clear. $S[X,Y]=p(F(X),Y)$ is affine in $Y$ because $p$ is linear in its second argument, and its variation in a direction $Y'$ is $p(F(X),Y')$. ∎

**I.05.T05.** (1) $DA(u)=D\hat A(I(u))\circ DI(u)$, which vanishes when $D\hat A(I(u))=0$. (2) $DA_{\rm eff}(u)=D_u\hat A+D_w\hat A\cdot Dw_*(u)$ and the second term vanishes on the branch; so $A_{\rm eff}$ is stationary at $u$ exactly when $\hat A$ is stationary at $(u,w_*(u))$. ∎

**I.05.T06.** (1) Integration by parts, with no boundary term and with $\hbar$ real, gives $\int\langle v,i\hbar\dot u\rangle dt=\int\langle i\hbar\dot v,u\rangle dt$; with the symmetry of $T$ and the real part, $\alpha_u(v)=\alpha_v(u)$. (2) $\alpha_{\tau c}(c)=\tau\,\alpha_c(c)$ and $\int_0^1\tau\,d\tau=\tfrac12$; the derivative of $\tfrac12\alpha_c(c)$ in the direction $h$ is $\tfrac12(\alpha_h(c)+\alpha_c(h))=\alpha_c(h)$. (3) Put $w=i\hbar\dot c-Tc$, a continuous function. If $w(t_0)\ne0$ at a time of the open set, take $v=\chi\,w(t_0)$ with a smooth $\chi\ge0$, $\chi(t_0)>0$, supported where $\mathrm{Re}\langle w(t_0),w(t)\rangle>0$; then $\alpha_c(v)>0$. ∎

**I.08.T02.** (1) A change of unit multiplies both readings by one factor, which cancels. (2) $(E+C)/(E_1+C)$ varies with $C$ when $E\ne E_1$; in $(E-E_0)/(E_1-E_0)$ an additive constant cancels in each difference and a unit in the ratio. (3) With $q_i=u_i\hat q_i$, $\hat q_1=k\,(u_2^{\,p}/u_1)\,\hat q_2^{\,p}$. (4) Substitute. ∎

**I.08.C01.** (1) $\nabla_{\mathbf k}\omega=c^2\mathbf k/\omega$, and $c^2|\mathbf k|/\omega=c\,\big(1+\Omega^2/c^2|\mathbf k|^2\big)^{-1/2}<c$ for $\mathbf k\ne0$, with limit $c$ as $|\mathbf k|\to\infty$. (2) Along a direction $\omega''=c^2/\omega-c^4k^2/\omega^3$, which is $c^2/\Omega$ at $k=0$; the readings of I.08.D03 give $m=a/\omega''(0)$ and $E^{\rm rest}=C+a\Omega=C+mc^2$. (3) Subtract. ∎

**I.06.T06.** $U_{c(a+b)}=U_{ca+cb}=U_{ca}\circ U_{cb}$. ∎

**I.07.C01.** $V$ with $\langle u,v\rangle_V=\langle u,v\rangle+q(u,v)$ is complete; for $f$ in the space, $v\mapsto\langle v,f\rangle$ is bounded on $V$, so there is a unique $Rf$ in $V$ with $\langle v,Rf\rangle_V=\langle v,f\rangle$; $R$ is bounded, self-adjoint, injective, $0\le R\le1$, and $H=R^{-1}-1$ on the range of $R$ is the operator. For the sum, $q(u,u)\le\tilde q(u,u)\le q(u,u)+\lVert B\rVert\lVert u\rVert^2$ gives equivalent norms, and $x=\tilde Rf$ exactly when $x=R(f-Bx)$, so the domain is unchanged and $\tilde H=H+B$. Commutation of $H$ and $B$ is nowhere used. ∎

**I.13.T01.** (1) Expand $\varphi((X+\lambda)^*(X+\lambda))\ge0$ for $\lambda=1$ and $\lambda=i$: the imaginary parts give $\varphi(X^*)=\overline{\varphi(X)}$. Then $\varphi(X^*Y)$ is Hermitian, and positive by the definition of a state. (2) $\Gamma(X,Y)=\varphi(X^*Y)-\overline{\varphi(X)}\varphi(Y)$ is additive in each argument; and $\sum_{ij}\bar c_ic_j\Gamma(X_i,X_j)=\Gamma(Z,Z)=\varphi((Z-\varphi(Z))^*(Z-\varphi(Z)))\ge0$ with $Z=\sum_ic_iX_i$. (3) By (2), the mean of $N$ elements has variance $N^{-2}\sum_{ij}\Gamma(X_i,X_j)$, which is $\sigma^2/N$ in the first case and $\Gamma(X,X)$ in the second. ∎

**I.13.T02.** $Z_N=N^{-1}\sum_{i<N}(X_i-\varphi(X_i))$, so $\varphi(Z_N^*Z_N)=N^{-2}\sum_{i,j<N}\Gamma(X_i,X_j)$. ∎

**I.13.P01.** After the Fourier transform $e^{-\beta h_0}$ is the multiplication by the continuous function $g(k)=e^{-\beta(\epsilon+\kappa|k|^{2s})}$, whose level sets are spheres and so null: it has no eigenvector. A compact self-adjoint operator that is not zero has one, and an operator with a trace is compact; so there is no trace. On a periodic box of side $L$ the trace is $\sum_kg(k)$ over a lattice of spacing $2\pi/L$, which is finite, and divided by $L^d$ it tends to $(2\pi)^{-d}\int g$. For $H=h_0+c\ln(1+|x|)$ take a smooth unit vector $\psi$ supported in the open unit cube and its translates $\psi_n$, $n\in\mathbb Z^d$, which are orthonormal. Then $\langle\psi_n,H\psi_n\rangle\le C+c\ln(1+|n|)$ with $C$ independent of $n$, and by convexity $\mathrm{Tr}\,e^{-\beta H}\ge\sum_ne^{-\beta\langle\psi_n,H\psi_n\rangle}\ge e^{-\beta C}\sum_n(1+|n|)^{-\beta c}$, which diverges for $\beta c\le d$. ∎

**I.13.T04.** (1) $w/Z$ is non-negative with integral one exactly when $0<Z<\infty$. (2) With $Q$, $Q'$ and $w$ measurable, the products are measurable, and $|QQ'|w\le\tfrac12(Q^2+Q'^2)w$; the means exist because $|Q|w\le\tfrac12(Q^2+1)w$. (3) $\int e^{-bx^2}dx=\sqrt{\pi/b}$ for $b>0$ and is infinite for $b\le0$. (4) A constant has infinite integral over the line; a continuous function is bounded on a closed box. (5) $\int dx/(1+x^2)=\pi$, while $x^2/(1+x^2)\to1$ at infinity. ∎

**I.13.C01.** With $J_{ij}=W_{ij}p_j-W_{ji}p_i$ and $\dot p_i=\sum_jJ_{ij}$: $\dot S=-\sum_i\dot p_i\ln p_i$ and $\beta\dot Q=\beta\sum_i\dot p_iE_i$, so by antisymmetry of $J$ and detailed balance $\dot S-\beta\dot Q=\tfrac12\sum_{ij}J_{ij}\ln\frac{W_{ij}p_j}{W_{ji}p_i}$. Each term is of the form $(x-y)\ln(x/y)\ge0$, zero exactly when $x=y$. With all rates positive, $J=0$ for every pair is $p_i/p_j=W_{ij}/W_{ji}=e^{-\beta(E_i-E_j)}$: the Gibbs weights, at which every bracket vanishes. That the weights are positive for $t>0$: the total is kept by the antisymmetry of $J$. Put $a_i=\min(p_i,0)$ and $\lambda_i=\sum_jW_{ji}$. Since $a_ip_i=a_i^2$ and $a_ip_j\le a_ia_j$, the function $\sum_ia_i^2$ has the derivative $2\sum_ia_i\dot p_i\le2\sum_{ij}W_{ij}a_ia_j\le2\big(\sum_{ij}W_{ij}\big)\sum_ia_i^2$; it is zero at the start and so remains zero, and the weights stay non-negative. With total one, and with the sums taken over all $j$, the term $j=i$ with a positive $W_{ii}$ included (it cancels in the equation), $\frac{d}{dt}\big(p_ie^{\lambda_it}\big)=e^{\lambda_it}\sum_jW_{ij}p_j>0$, so $p_i(t)>0$ for $t>0$. If no jump leads into or out of a level $k$, the weights $p_i=ce^{-\beta E_i}$ for $i\ne k$ with any $p_k$ also make every bracket vanish. For the joint step: on the support of a symmetric kernel that keeps the total energy and number, the weight of the reservoir before, times the weight of the system, is the same read in both directions; sum over the states of the reservoir. ∎

**I.13.X01, the product over modes stated after it.** With $q_j=e^{-\beta\epsilon_j}<1$: $\prod_j(1-q_j)^{-1}\ge\prod_j(1+q_j)\ge1+\sum_jq_j$, so a finite product gives a finite sum. ∎

**I.14.T01.** The elements with $\varphi(x^*x)=0$ form a subspace by the inequality $|\varphi(x^*y)|^2\le\varphi(x^*x)\varphi(y^*y)$; on the quotient $\langle[x],[y]\rangle=\varphi(x^*y)$ is an inner product, and $\mathcal H_\varphi$ is the completion. (2) $\lVert[1]\rVert^2=\varphi(1)=1$ and $\langle[1],[a]\rangle=\varphi(a)$. (3) holds by construction. (4) $\varphi(x^*ay)=\varphi((a^*x)^*y)$. ∎

**I.14.T04.** If $x\,\psi(x)=c\,\psi(x)$ almost everywhere, then $\psi=0$ where $x\ne c$, that is, almost everywhere. ∎

**I.14.T05.** If $K$ and its orthogonal complement are both not zero, $(e+f)/\sqrt2$ with unit vectors $e\in K$, $f\in K^\perp$ has the weight $\tfrac12$; conversely a unit vector with a weight strictly between zero and one has non-zero parts in both. For the last statement take the square-integrable functions of the line with the scale action $S(r)=r\cdot1$: the zero operator is of pure point type, multiplication by $x$ of continuous type (I.14.T04), and multiplication by $\min(x,0)$ mixed, its level zero having the eigenspace of the functions that vanish for $x<0$ and the rest having no eigenvector. All three are self-adjoint, the multiplications by real functions on their maximal domains, and commute with the scale action. ∎

**I.14.X01.** If the joint labels resolve the space there is a common basis of eigenvectors, and then the operators commute; two readings of a two-component system along directions that are not collinear have no common eigenvector, since an eigenvector of $n\cdot\sigma$ with $|n|=1$ has the means $\langle\sigma\rangle=\pm n$ and so determines $n$ up to its sign. ∎

**I.14.X03.** For two components $s_i\cdot s_j=\tfrac12P_{ij}-\tfrac14$ with the exchange $P_{ij}$, so the invariant is $\tfrac34+\sum_{i<j}P_{ij}$: $\tfrac{15}4$ on the symmetric block, where every $P_{ij}=1$, and $\tfrac34$ on the mixed block, where the sum is zero. The symmetric block is irreducible: on it the component $S_3$ of the whole action has the four distinct values $\pm\tfrac32$, $\pm\tfrac12$, and $S_1\pm iS_2$ join the vectors of neighbouring values. (On the mixed block the sum commutes with all permutations, so it is a multiple of the identity on the irreducible two-dimensional action, in which each exchange has trace zero.) One exchange $P_{ij}$ commutes with the whole action. Its trace is four on the whole space and four on the symmetric block, so zero on the mixed block, where it therefore has the values $1$ and $-1$, each on a subspace of dimension two kept by the action. These two subspaces are the two copies that it separates; another exchange separates the block into another pair, since the division of a block into copies is not unique. ∎

**I.14.T06.** For $A$ in the family $APv=PAv$ lies in the range of $P$; and $Cv=CPv=cPv=cv$ for $v=Pv$. ∎

**I.15.T01.** (1) $\mathrm{Tr}(\rho B^\dagger B)=\mathrm{Tr}(B\rho B^\dagger)$, and $B\rho B^\dagger\ge0$. (3) $P_b=P_b\big(\sum_aP_a\big)P_b=P_b+\sum_{a\ne b}P_bP_aP_b$; each term of the sum is positive semidefinite, so each is zero, and $P_bP_aP_b=(P_aP_b)^\dagger(P_aP_b)$. ∎

**I.15.T03.** (1) $P_a\rho P_a=(\rho^{1/2}P_a)^*(\rho^{1/2}P_a)\ge0$, and its trace is $\mathrm{Tr}(P_a\rho)$ by $P_a^2=P_a$. (2) $P_a^2=P_a$. (3) Projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\ne a$: from $P_a=P_a\sum_bP_bP_a$ one gets $\sum_{b\ne a}(P_bP_a)^*(P_bP_a)=0$, a sum of positive terms. (4) A sum of positive matrices is positive, and $\sum_a\mathrm{Tr}(P_a\rho)=\mathrm{Tr}\,\rho$. ∎

**I.15.T05.** For (1) and for the trace, write out the sums over indices. For the positivity, let $v$ be a vector; then $\langle v,(\mathrm{tr}_2\rho)v\rangle=\sum_k\langle v\otimes e_k,\rho\,(v\otimes e_k)\rangle\ge0$. (3) follows by writing out the indices; a product of positive matrices on the two parts is positive, and its trace is the product of the traces. (4) Conjugation by a unitary keeps positivity and trace; then apply (2). ∎

**I.15.T06.** The first sentence is the definition of $\Gamma$; in a product vector state $\varphi(XY)=\varphi(X)\varphi(Y)$ for elements of the two parts. For the example without self-adjointness, $C=2A_1$ and $\varphi(A_1)=\tfrac12(1+4-1)=2$. For $C^2$: expand, using $A_i^2=B_j^2=1$ and that the two parts commute; the squares give $4$ and the cross terms $-[A_1,A_2][B_1,B_2]$. If $[A_1,A_2]=0$, $C$ is self-adjoint with $C^2=4$, and $\varphi(C)^2\le\varphi(C^2)$ by I.13.T01. For the vector named, $\varphi(\sigma_z\otimes\sigma_z)=\varphi(\sigma_x\otimes\sigma_x)=1$ and $\varphi(\sigma_z\otimes\sigma_x)=0$, so $\varphi(C)=\tfrac45+\tfrac45+\tfrac35+\tfrac35=\tfrac{14}5$. ∎

**I.15.T07.** If $\psi_{ij}=a_ib_j$ the minors vanish. Conversely, choose $(k,l)$ with $\psi_{kl}\ne0$ and put $a_i=\psi_{il}$, $b_j=\psi_{kj}/\psi_{kl}$; the vanishing minors give $\psi_{ij}=a_ib_j$. For a sum of products $\sum_m\rho_m\otimes\tau_m$ of positive matrices, the transpose of one part is $\sum_m\rho_m\otimes\tau_m^{\mathsf T}$, and $\tau_m^{\mathsf T}$ is positive. ∎

**I.15.T08.** In the common basis $\rho Q$ is diagonal with the entries $p_iq_i$. ∎

**I.21.T01.** Call two states indistinguishable when every test after every finite sequence of actions, the empty one included, agrees on them, and, for partial actions, every such sequence is defined at both or at neither. States related to one state are indistinguishable, so a full equivalence induces a bijection of the quotients, and conversely; a map $T$ with $P_c=TP_d$ exists exactly when each fibre of $P_d$ lies in a fibre of $P_c$, is one-to-one exactly when the fibres agree, and is unique because $P_d$ is onto; and $TU_dP_d=TP_dU=P_cU=U_cP_c=U_cTP_d$. ∎

**I.21.T02.** (1) The rank of a word $b_1\dots b_n$ is $\sum_jb_j2^{n-j}$; prepending $i$ adds $i\,2^n$. The relative rank is the rank divided by $2^{\text{length}}$, so it becomes $(i\,2^n+\text{rank})/2^{n+1}=(i+R)/2$. (2) $r_n=\sum_{j\le n}b_j2^{-j}$ is non-decreasing and $R-r_n=\sum_{j>n}b_j2^{-j}\le2^{-n}$. (3) Two records with the same first $n$ symbols have the same $r_n$, and both readings lie in $[r_n,r_n+2^{-n}]$. ∎

**I.21.T03.** Let two different strings first differ at position $n$, say with symbols $0$ and $1$; then $R(\eta)-R(\omega)=2^{-n}+\sum_{j>n}(\eta_j-\omega_j)2^{-j}\ge2^{-n}-2^{-n}=0$, with equality exactly when $\omega_j=1$ and $\eta_j=0$ for all $j>n$. Every number of the unit interval has a binary expansion, so the reading is onto; on the quotient it is one-to-one by the first part, and it keeps the distance by the definition of $d_*$. ∎

**I.21.T04.** Additivity is the rule of exponents; $D(n)=0$ means $\prod_pp^{n_p}=1$, so $n=0$ by unique factorization; the image is the set of logarithms of the positive rationals, dense in the line; and the ratios $(2^n+1)/2^n$ tend to one while their exponent of two is $-n$. ∎

**I.09.P01.** A traceless self-adjoint $x$ of size two has the eigenvalues $\pm|x|/\sqrt2$, and $Q(x)=x+(w/\sqrt2)\,1$. The smaller eigenvalue is positive exactly when $w>|x|$, that is $|x|^2<\tfrac12$, and zero at equality, where the rank is one. For size three $Q(x)=x+\sqrt{(1-|x|^2)/3}\;1$; for the $x$ named, $|x|^2=\tfrac6{10}$ and the multiple is $\sqrt{2/15}$. The eigenvalues of $x$ are $2/\sqrt{10}$ and twice $-1/\sqrt{10}$, those of $-x$ are $-2/\sqrt{10}$ and twice $1/\sqrt{10}$; since $1/\sqrt{10}<\sqrt{2/15}<2/\sqrt{10}$, the first sum is positive definite and the second is not. The set of admissible $x$ is unchanged by every unitary conjugation, and among real symmetric $x$ by every orthogonal conjugation; if it were a ball, its centre, which a ball determines, would commute with every unitary matrix, or in the real case with every orthogonal matrix, and, being traceless, would be zero, and the ball would contain $-x$ with $x$. ∎

**I.09.T02.** (1) $\langle u,VV^{\mathsf T}u\rangle=\lVert V^{\mathsf T}u\rVert^2\ge0$, zero exactly when $u$ is orthogonal to every column. Conversely a positive semidefinite $R$ is $VV^{\mathsf T}$ with $V=R^{1/2}$. (2) $\mathrm{Tr}\,Q(x)^2=\mathrm{Tr}\,x^2+n\cdot\frac{1-\mathrm{Tr}\,x^2}{n}=1$, the cross term vanishing because $x$ is traceless; the traceless part of $Q(x)$ is $x$. (3) $R\mapsto e^uR$, so $r\mapsto e^ur$ and $Q$ is unchanged. ∎

**I.11.T01.** $b-P_Kb$ is orthogonal to $K$, so $\langle b,b-P_Kb\rangle=\langle b-P_Kb,b-P_Kb\rangle\ge0$, zero exactly when $b=P_Kb$. ∎

**I.11.T03.** At $s=s_0$ the exponentials are one. For $b\ne b'$ and $s\ne s_0$, $e^{2b(s-s_0)}\ne e^{2b'(s-s_0)}$. In the general construction, at $s=f$: $g=S^{\mathsf T}S=g_*$, and the pullback of I.10.T01 adds $h_0\,pp^{\mathsf T}$, which gives $q_0$. If $E_1^{\mathsf T}E_1\ne E_2^{\mathsf T}E_2$ at some $\sigma$, the two $g$ differ there because $S$ is invertible. ∎

**I.10.P01.** Under $s=s(u)$ the entry $h$ becomes $h\,s'(u)^2$, whose root is $\sqrt h\,\lvert s'(u)\rvert$, so the measure $\sqrt h\,\lvert ds\rvert$ is kept, also for a decreasing $s(u)$, and $\rho$ and the reading are scalars. In the example $\int_0^1(1+s)\,ds=\tfrac32$ and $\int_0^1s(1+s)\,ds=\tfrac56$, with ratio $\tfrac59$; $\int_0^1s\,ds=\tfrac12$ and $\int_0^1u^2\,du=\tfrac13$. ∎

**I.10.T02.** In the model $R=\rho\,Q(x)$ up to the fixed factor, and the squared length of a displacement is $\mathrm{Tr}(dR^2)=\rho^2\,\mathrm{Tr}(dQ^2)+d\rho^2$, the cross term vanishing because $\mathrm{Tr}(Q\,dQ)=\tfrac12d\,\mathrm{Tr}\,Q^2=0$. With $Q=x+w\cdot1/\sqrt n$, $w=\sqrt{1-|x|^2}$: $\mathrm{Tr}(dQ^2)=|dx|^2+dw^2=|dx|^2+(x\cdot dx)^2/(1-|x|^2)$. Finally $d\rho=\rho_t\,dt+\nabla\rho\cdot dx$ along a history. ∎

**I.10.T03.** Expand the square on the right and use $\sum_i\mu_i=1$. ∎

**I.10.T04.** $P_i^{\mathsf T}F(r)^{\mathsf T}g_0F(r)P_j=r^{i+j}P_i^{\mathsf T}g_0P_j$, because $F(r)P_j=r^jP_j$. If $g_0$ joins only opposite weights, every block has $i+j=0$ and is kept. Conversely, if $F(r)^{\mathsf T}g_0F(r)=g_0$ for infinitely many $r$, then $(r^{i+j}-1)P_i^{\mathsf T}g_0P_j=0$ for those $r$, and for $i+j\ne0$ only finitely many $r$ have $r^{i+j}=1$. ∎

**I.12.C01.** (1) $(RJR)J=\begin{pmatrix}a^2-bc&b(a-d)\\c(d-a)&d^2-bc\end{pmatrix}=1$ gives $a^2=d^2=1+bc$ and $b(a-d)=c(a-d)=0$; so $(\det J)^2=1$, and if $a\ne d$ then $b=c=0$, $a=-d=\pm1$, $\det J=-1$. On the branch with $\det J=1$: $d=a$ and $a^2-bc=1$. (2) The diagonal entries of $J_2J_1$ are $a_2a_1+b_2c_1$ and $c_2b_1+a_2a_1$; they are equal by (1) for the product. With one member having $c_0\ne0$, put $K=b_0/c_0$; then $b=Kc$ for every member. (3) Multiply two members. ∎

**I.12.C02.** $J(\eta)=\exp(\eta\,B/\lambda)$ (the parameter $\eta$ is $\lambda$ times the parameter in which $B$ is the derivative at zero) with $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, since $B^2=pq\cdot1=\lambda^2$: the series gives $\cosh\eta+(B/\lambda)\sinh\eta$, and $p/\lambda=1/c_*$, $q/\lambda=c_*$. The law of composition is that of the exponential. ∎

**I.12.T02.** Insert the entries of $J(\eta)$ and use $\cosh^2\eta-\sinh^2\eta=1$. For (2), $\omega'\,dt'-k'\,dx'$ is the pairing of $J^{-\mathsf T}$ of the dual vector with $J$ of the increment. ∎

**I.12.T03.** $F_b^{-1}F_b=1$ in the middle; transports along either order are $F_{\rm end}F_{\rm start}^{-1}$. ∎

**I.12.C03.** With $dx=u\,dt$: $dt_2=dt_1(\cosh\eta+(u/c_*)\sinh\eta)$ and $\omega_2=\omega_1\cosh\eta+c_*k\sinh\eta$ (the dual vector $(\omega,-k)$ transforms by the inverse transpose, so the pair $(\omega,k)$ transforms by the transpose of the map). Hence $\omega_1\,dt_2-\omega_2\,dt_1=dt_1\,(\sinh\eta/c_*)\,(\omega_1u-c_*^2k)$, which for $\eta\ne0$ and $dt_1\ne0$ vanishes exactly when $k=\omega_1u/c_*^2$; this includes $\omega_1=0$. In three dimensions a direction of comparison is a unit vector $\mathbf n$, along which the map acts while the components across it are kept: $dt_2=dt_1\big(\cosh\eta+(\mathbf n\cdot\mathbf u/c_*)\sinh\eta\big)$ and $\omega_2=\omega_1\cosh\eta+c_*(\mathbf n\cdot\mathbf k)\sinh\eta$, hence $\omega_1\,dt_2-\omega_2\,dt_1=dt_1\,(\sinh\eta/c_*)\,\mathbf n\cdot(\omega_1\mathbf u-c_*^2\mathbf k)$, which vanishes for every $\mathbf n$ exactly when $\mathbf k=\omega_1\mathbf u/c_*^2$. ∎

**I.12.C05.** By the product rule $\nabla_c(\mu u^cu^b)=\big(\nabla_c(\mu u^c)\big)u^b+\mu a^b$ with $a^b=u^c\nabla_cu^b$, and compatibility with the metric gives $g(u,a)=\tfrac12u^c\nabla_cg(u,u)=0$. If the divergence vanishes, the pairing with $u$ gives $-\nabla_c(\mu u^c)=0$, and then $\mu a=0$. Conversely, if both vanish, so does the divergence. Where $\mu\ne0$, $a=0$: the lines of $u$ are geodesics. ∎

**I.16.T03.** Let the field be infinite and the weights finitely many distinct integers. For infinitely many non-zero ratios the vectors $(r^{k})_k$ span the space of coefficients, since otherwise a non-zero Laurent polynomial would vanish at infinitely many points; hence the $P_k$ are linear combinations of finitely many $F(r_i)$ and keep every subspace that all $F(r)$ keep; the converse is clear; and an induced action exists exactly when the kernel of $A$ is kept, by I.06.T05. ∎

**I.17.C01.** In the state without quanta, $a_j^\dagger$ creates the state with one quantum in mode $j$, of energy $\epsilon_j$, and $a_2^\dagger a_1^\dagger$ the state with one in each, of energy $\epsilon_1+\epsilon_2+g$; the evolution multiplies them by $e^{-i\theta\epsilon_j}$ and $e^{-i\theta(\epsilon_1+\epsilon_2+g)}$. The spectral sums have these single terms. For a diagonal mixture the occupation $(n,m)$ contributes $p_{nm}$ times a phase times $(n+1)$ to a two-point function and times $(n+1)(m+1)$ to $D$; the series are summable under the two conditions of the statement. ∎

**I.17.C02.** In $e^{-itH}\rho\,e^{itH}=\sum_{E,E'}e^{-it(E-E')}P_E\rho P_{E'}$ the mean over $0\le t\le T$ of each term with $E\ne E'$ tends to zero as $T\to\infty$. So $\bar\rho=\sum_EP_E\rho P_E$; this and $\sigma=\sum_E(w_E/d_E)P_E$ both have the weights $w_E$ in the sectors, which gives (1); and $\mathrm{Tr}((\bar\rho-\sigma)A)=\sum_E\mathrm{Tr}\big(P_E\rho P_E\,(P_EAP_E-c_EP_E)\big)$ with $c_E=\mathrm{Tr}(P_EA)/d_E$ vanishes for all $\rho$ exactly when each $P_EAP_E=c_EP_E$. That $\sigma$ has the largest entropy among the states $\tau$ with the weights $w_E$: where $w_E=0$, $\tau\ge0$ and $\mathrm{Tr}(\tau P_E)=0$ give $\tau P_E=0$, so that $\ln\sigma$ is needed only on the sectors with $w_E>0$, and $\mathrm{Tr}\,\tau\ln\sigma=\sum_{E:w_E>0}w_E\ln(w_E/d_E)=\mathrm{Tr}\,\sigma\ln\sigma$, so $S(\sigma)-S(\tau)$ is the relative entropy of $\tau$ to $\sigma$, which is non-negative and zero only for $\tau=\sigma$. ∎

**I.17.T03.** (1) Both sides sum the weights over the preimage of a point under the composite. (2) $\sum_c W_c\big(W_c^{-1}\sum_{i\in c}w_ix_i\big)=\sum_iw_ix_i$, with $W_c$ the total of the cell $c$; divide by the total. ∎

**I.18.T02.** If the compression keeps norms then $U$ and $U^{-1}$ map $K$ into itself, hence onto itself, and a unitary that maps $K$ onto itself maps its orthogonal complement onto itself. ∎


## Appendix R: computations

This paper contains no measurement and no simulation of a physical system. Its computations are checks of mathematical statements: they use exact arithmetic where the statement is exact, and floating-point arithmetic with a stated tolerance otherwise. They support the entries of the table of statements that are marked as tested; they are not proofs, and no claim rests on one alone unless its class is "Example" or "Numerical result".

### R.1 What the programs are

Each group of statements has one program. A program states each check in one line and runs it; its output is stored, and each run is compared with the stored output. The programs use the Python standard library only. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (P21: `p21_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

| Program (code) | Chapters | What it checks |
|---|---|---|
| P21 (general statements of the foundation) | 1, 3, 4, 6, 7, 19, 20 | associativity of composites of random partial maps; the weighted aggregation in several bracketings; zero sets under intertwined changes; common solution sets and preserving maps; two-way and ordered evolutions; transformations of families; tolerances |
| P22 (joint labels and readings with units) | 8, 14 | joint projections of commuting matrices; selection rules; blocks of a completely reducible action; changes of units |
| P01 (states, evolution, composition and update) | 15 | partial traces; operations; updates; the criterion of entanglement |
| P05 (an action with a global period) | 4, 5 | closedness and period of the angle form; the period of the response on a circle |
| P10 (a mass reading calibrated independently) | 8 | the three readings in the square-root and the quadratic branch |
| P20 (frequencies, labels and exchange) | 14, 15 | frequencies in repeated preparation; a label with continuous values |
| P23 (the response from dense scales) | 21 | the bound between two scales; restriction and extension |
| P25, P26, P27 (statistical state; assembled statements) | 5, 15, 17 | multipliers; effects; the time average against the state of largest entropy |
| P31 (domains of integrals) | 13 | integrability of weights; the entropy of a uniform density |
| U01 to U08 (selection of dimensions; the matrix model) | 9, 10, 11 | the selection results in small dimensions; the matrix model and its inverse; lifts; the pullback |
| U24 to U27, U31 (scale actions) | 3, 10, 16, 21 | integral weights and projections; exponents and logarithms; pairings; the ratio of a reading |
| J03, J07 (records and equivalence) | 21 | ranks, readings and boundary pairs of binary records; criteria of equivalence |
| S09, S11 (the scale theory) | 10, 12 | averages against slices; the collinear family |

### R.2 Parameters, units and errors

No program uses a physical unit or a measured value. Random cases are drawn from a seeded generator, so that a run is repeatable. Where floating-point arithmetic is used, the tolerance is stated in the check.

### R.3 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.

### R.4 What is not here

The computations produce no figures and use no empirical data. No comparison with observation is made; the paper makes no empirical claim.


## Table of statements

This table lists every numbered statement of the paper, with its class, its evidence and its state of formal verification: L3, the whole claim is formal; L2, a part is formal, and the rest is named in the row; L0, not formalized; NA, outside formal proof (an original form, a definition, an input, a cited result, an open question).

Formal state of the 197 statements: L2: 8, L3: 147, NA: 42.
An entry is marked L3 only when the declarations cited state the claim with its hypotheses (Appendix L of the paper, section L.1).

| Identifier | Class | Claim | Evidence | Formal state | Chapter |
|---|---|---|---|---|---|
| I.01.D01 | Definition | the action as a partial map of an action and an object to an outcome | a definition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.D02 | Definition | instance of the first principle | a definition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.T01 | Theorem | condition for a composite to be defined; associativity of composition | `pcomp_isSome_iff`, `pcomp_assoc`, `tcomp_isSome_iff`, `tcomp_assoc` | L2: formal for statements 1 and 2; statement 3 is a remark on what is not assumed | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.X01 | Example | a combination that is not associative; actions that do not commute | `operation_need_not_be_associative`, `subtraction_maps_not_commute`, `actions_need_not_commute` | L3 | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.D03 | Definition | declared equivalence weaker than equality | a definition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.D04 | Definition | reading; equivalent readings | a definition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.D05 | Definition | equivalence of two actions on a class | a definition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.T02 | Theorem | replacement by a single structure; what an equivalence on a class excludes | `classSetoid`, `equivOn_iff_class`, `classAct`, `classAct_mk`, `classAct_injective`, `equivOn_excludes`, `classSetoid_mono`, `Action.EquivOn.definedOn`, `partial_equivOn_excludes`, `partial_equivOn_mono`, `partial_classSetoid_mono` | L3 | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.D06 | Definition | realization; equivalence of realizations | a definition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.D07 | Definition | map between two structures of actions | in the library the structure of maps of actions with its identity and composition | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.T03 | Theorem | what a map of structures preserves and reflects | `Hom.agree`, `Hom.isInstance`, `Hom.equivOn`, `image_equalizer`, `agree_reflect`, `isInstance_iff` | L3 | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.X02 | Example | a preserved and a lost equivalence | proof in the text; `mod5_congruence_add_mul`, `mod6_does_not_reflect_instances`, `mod6_image_is_instance` | L3 | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.01.Q01 | Open question | which classes are admissible as scopes of the principle | open | NA | [Actions and observable equivalence](#1-actions-and-observable-equivalence) |
| I.02.F01 | Original form | A0 | a definition | NA | [From first to second order](#2-from-first-to-second-order) |
| I.02.F02 | Original form | A1 | a definition | NA | [From first to second order](#2-from-first-to-second-order) |
| I.02.X01 | Example | two models in which both principles hold and nothing geometric follows | `first_model_solutions`, `second_model_solutions`, `model_solutions_mod_three`, `multiplicative_bijection_fixes` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.X02 | Example | an instance of A0 with invertible actions | `matrix_witness`, `matrix_witness_invertible` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.T01 | Theorem | no instance of A0 at a right-cancellable object | `no_instance_of_right_cancel`, `right_cancel_of_right_inverse` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.T02 | Theorem | the bridge, with no inverse | `bridge`, `second_derivative_of_first_order` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.T03 | Theorem | the second principle against the second-order relation, for invertible $G$ | `riccati_iff_second_order` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.X03 | Counterexample | cancellation fails for an object that is not cancellable | proof in the text; `not_cancellable`, `not_cancellable_derivatives` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.T04 | Theorem | the defect vanishes everywhere if it vanishes once | `defect_equation`, `defect_vanishes_diff` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.X04 | Counterexample | the second-order relation does not select a first-order relation | `no_converse`, `second_order_extra_solution` | L3 | [From first to second order](#2-from-first-to-second-order) |
| I.02.Q01 | Open question | the reason for the quadratic form and for the choice of $\mathcal L$, $\mathcal R$ | open | NA | [From first to second order](#2-from-first-to-second-order) |
| I.03.T01 | Theorem | existence and associativity of a composite; left inverse; non-commutation | `pcomp_assoc`, `actions_need_not_commute`, `pcomp_isSome_iff`, `left_inverse_iff_injective`, `partial_left_inverse_iff_injective` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.D01 | Definition | local, collective, self and cross-scale actions; descent | a definition | NA | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.T02 | Theorem | local actions on different members commute; descent respects fibres | `local_actions_commute`, `localAct_comm`, `cross_scale_descends`, `local_actions_same_member_fail`, `dependent_change_fails_to_commute` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.T03 | Theorem | composition is inherited by the induced actions on wholes | `whole_action_comp`, `whole_action_id`, `whole_action_total` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.X01 | Example | a mixing is not induced by one map of the set, but is induced by a map of a larger set | `mixing_not_from_elements`, `mixing_from_elements_of_a_larger_set`, `induced_keeps_concentration` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.D02 | Definition | aggregation as a partial operation with a declared domain | a definition | NA | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.X02 | Example | the mean of two is not associative; the weighted aggregation is | `mean_not_associative`, `wagg_assoc`, `wagg_comm`, `wagg_fold`, `wagg_not_injective`, `bracketing_aggregate`, `waggIn_assoc_comm`, `waggIn_not_injective` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.P01 | Proposition | exactly the affine collective actions descend along the weighted mean | `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`, `mean_commutes_on_convex_iff_affine`, `aggregate_map_eq_law`, `mean_descends_iff_affine`, `mean_commutes_on_convex_set_iff_affine`, `aggregate_map_eq_law_on_set`, `mean_descends_on_convex_set_iff_affine`, `mean_descends_on_convex_iff_affine` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.T04 | Theorem | the second-order form from composition with a rule of exchange | `second_order_from_composition`, `second_order_commuting` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.T05 | Theorem | one identity for the differentiable and the discrete product rule | `twisted_generator_identity`, `discrete_generator_identity`, `discrete_minus_differentiable`, `difference_shift_twisted`, `discrete_identity_from_twisted` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.T06 | Theorem | a product of one-parameter groups that is again a one-parameter group forces commutation | `product_group_forces_commuting` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.T07 | Theorem | the ratio of a reading is multiplicative; the state-dependent case | `reading_ratio_multiplicative`, `reading_ratio_cocycle`, `no_global_factor` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.03.X03 | Example | a state-dependent ratio with no global factor | `ratio_depends_on_state`, `no_global_factor` | L3 | [Composition and aggregation](#3-composition-and-aggregation) |
| I.04.D01 | Definition | common solution set, existence, joint compatibility, closure, preservation | a definition | NA | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.T01 | Theorem | preservation of the common solution set; the group of invertible preserving maps | `common_solutions_preserved`, `existence_without_closure`, `modulo_seven_example`, `preserving_map_set_equalities`, `preserving_maps_closed`, `preserving_map_not_invertible` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.X01 | Example | existence without joint compatibility; closure under one operation and not another | `modulo_seven_example` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.T02 | Theorem | maps commuting with both actions send joint solutions to joint solutions | `commuting_maps_joint_solutions` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.T03 | Theorem | a realization carries solutions to solutions | `image_equalizer`, `agree_reflect`, `residual_map`, `solution_map`, `solution_reflect`, `Hom.isInstance_iff` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.T04 | Theorem | differences of solutions of the second principle; uniqueness of the source | `residual_difference`, `solution_iff_difference`, `riccati_difference`, `source_unique` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.T05 | Theorem | an obstruction for a system of two rows | `row_system_obstruction` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.T06 | Theorem | a closed response has an action on a star-shaped region | `response_symmetric`, `action_radial_integral`, `action_variation_is_response`, `radial_integral_is_action`, `action_unique_up_to_constant` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.K01 | Known result | closed forms are exact exactly when their periods vanish | cited | NA | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.04.X02 | Counterexample | the angle form: closed, with period $2\pi$, without a primitive | `angle_form_closed`, `angle_form_period`, `angle_form_no_primitive`, `angle_is_action_on_cut_plane`, `angle_jumps_by_period_across_cut` | L3 | [Closed responses and action functionals](#4-closed-responses-and-action-functionals) |
| I.05.T01 | Theorem | the exact variation of the residual | `residual_variation` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.T02 | Theorem | the weak form; stationarity in the multiplier | `residual_eq_zero_iff_weak`, `multiplier_variation`, `multiplier_stationary_iff` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.T03 | Theorem | projection of stationary pairs; existence and uniqueness of the multiplier | `multiplier_projection`, `multiplier_zero_stationary`, `multiplier_unique` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.X01 | Counterexample | a multiplier that is not unique | `multiplier_not_unique_example`, `zero_pairing_projection_is_everything`, `zero_pairing_projection_larger` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.X02 | Counterexample | a stationary point of a squared residual that is not a solution | `residual_counterexample`, `squared_residual_and_hessian` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.T04 | Theorem | for a linear residual the squared residual has exactly the solutions as stationary points | `linear_residual_stationary_iff`, `squared_residual_first_variation`, `pairing_with_every_direction_zero_iff`, `squared_residual_stationary_iff` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.C01 | Conditional theorem | an action in the original variables under symmetry conditions | `intrinsicAction_expansion`, `intrinsic_stationary_iff`, `first_variation_quadratic_residual` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.T05 | Theorem | stationarity under reduction, and the two-way condition | `reduced_stationarity`, `two_way_stationarity_condition` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.X03 | Counterexample | a stationary point of the reduced action that is not one of the ambient action | `reduction_counterexample`, `reduced_stationary_counterexample` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.T06 | Theorem | the response on a linear space of histories has an action; interior tests recover the equation | `response_symmetric`, `action_radial_integral`, `action_variation_is_response`, `interior_tests_recover_equation`, `response_linear_in_history` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.T07 | Theorem | a closed response with a non-zero period; stationarity is still the equation of motion | `response_period_of_force`, `force_primitive_periodic_iff`, `local_action_jump_round_loop`, `single_valued_action_zero_period`, `circle_response_closed`, `circle_action_differential`, `circle_stationarity_iff_equation` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.05.X04 | Example | the response does not fix the action | `added_action_of_winding`, `closed_term_euler_lagrange`, `winding_classes_and_constants`, `action_unique_up_to_constant`, `circle_history_has_lift`, `one_constant_for_each_class`, `one_constant_from_directional_derivatives`, `circleHistoryClass`, `circle_history_class_contractible` | L3 | [Stationarity of the quadratic equation](#5-stationarity-of-the-quadratic-equation) |
| I.06.D01 | Definition | ordered and two-way evolution; constraints | a definition | NA | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.T01 | Theorem | two-way evolutions as ratios of frames; ordered evolutions; constraints | `propagator_of_frames`, `propagator_of_frames_id`, `propagator_inverse`, `propagator_factor`, `ordered_evolution_composes`, `ordered_evolution_not_injective`, `constraint_transported`, `non_composable_example`, `propagator_is_ratio_of_frames`, `frames_unique_up_to_right_factor`, `two_way_iff_ratio_of_frames`, `evolution_carries_one_constraint_not_other` | L3 | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.T02 | Theorem | the cocycle on an object | `cocycle_on_object` | L3 | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.T03 | Theorem | a positive two-index factor composes exactly when it is a ratio | `cocycle_is_ratio`, `ratio_is_cocycle` | L3 | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.T04 | Theorem | composability without differentiability; the generator independent of the start | `composable_ratio`, `generator_independent_of_start`, `composable_not_differentiable`, `propagator_derivative`, `generator_of_two_way_family_independent_of_start`, `generator_of_frames_independent_of_start`, `generator_on_vectors_independent_of_start` | L3 | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.K01 | Known result | the unitary group of a self-adjoint operator | Teschl, Theorems 3.7 and 5.1 | NA | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.T05 | Theorem | an evolution on a quotient exists exactly when fibres are respected | `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes` | L3 | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.06.T06 | Theorem | composition is kept under a change of the unit of the parameter | `relabelled_composition` | L3 | [Evolution and its generator](#6-evolution-and-its-generator) |
| I.07.D01 | Definition | indexed family, source, interaction | a definition | NA | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.07.T01 | Theorem | transformations of index and values and their composition | `index_fibre_exchange`, `index_fibre_commute`, `index_fibre_need_not_commute`, `index_fibre_semidirect`, `index_fibre_commute_iff`, `index_fibre_exchange_types`, `index_fibre_semidirect_types`, `index_fibre_commute_iff_types` | L3 | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.07.D02 | Definition | compatibility; the conservation hypothesis | a definition; the equivalence stated in it for a bounded generator: `conserved_iff_generator` | NA | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.07.X01 | Counterexample | a reading conserved by the sum of two interactions and by neither of them | `conserved_by_sum_not_by_parts` | L3 | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.07.T02 | Theorem | factorization of the evolution of a sum forces commutation (restates I.03.T06) | `product_group_forces_commuting`, `factorization_forces_commuting` | L3 | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.07.C01 | Conditional theorem | the operator of a form and of its sum with a bounded term | `form_identity`, `operator_unique`, `operator_of_sum`, `H_selfadjoint`, `form_norms_equivalent`, `form_norms_comparable`, `new_form_space_complete`, `ham_of_sum_nonneg` | L2: for a form given by a continuous map with dense range from a complete space, the form identity, the self-adjointness of the operator and its uniqueness are formal; for a bounded non-negative added term, that the two form norms are equivalent (`form_norms_comparable`; as an inequality of numbers `form_norms_equivalent`), that the new form space is complete (`new_form_space_complete`), and that the operator of the new form is $H+B$ on the domain of $H$ (`ham_of_sum_nonneg`; in resolvent form, with the completeness as a hypothesis, `operator_of_sum`) are formal; that a closed form is given in this way is by hand; the spectral theorem is cited | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.07.T03 | Theorem | the source of an antisymmetric field strength is conserved; a potential gives the homogeneous relations | `source_conserved`, `potential_closed` | L3 | [Field strength and the conservation of its source](#7-field-strength-and-the-conservation-of-its-source) |
| I.08.D01 | Definition | constitutive relation; reading | a definition | NA | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.T01 | Theorem | when a response factors through a reading | `response_factors_iff` | L3 | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.X01 | Example | a reading that is not one-to-one | `reading_not_injective` | L3 | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.D02 | Definition | unit and calibration of a reading | a definition | NA | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.T02 | Theorem | references needed; constants carry units; composition of conversions | `calibrated_reading_unit_free`, `ratio_depends_on_zero`, `ratio_not_shift_invariant`, `affine_reading_invariant`, `power_law_constant`, `power_law_constant_rpow`, `conversion_constants_compose` | L3 | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.D03 | Definition | rest energy, inertia at rest, charge as readings of a branch | a definition; the acceleration of a packet stated in it: `packet_acceleration`, `packet_acceleration_at_rest`, `radial_rate_derivative_at_rest`, `packet_acceleration_at_rest_radial`, `radial_relation_gradient`, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable` | NA | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.C01 | Conditional theorem | rest energy and mass in the square-root branch | `inertia_at_rest`, `rate_gap`, `mass_difference_from_readings`, `rate_of_place`, `rate_below`, `rate_gap_tends_to_zero`, `rest_energy_with_reference`, `mass_difference_preserved`, `rate_of_place_space`, `rate_gap_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit`, `sqrt_branch_rate_derivative_at_rest`, `sqrt_branch_mass`, `sqrt_branch_rate_norm_tends_to_bound`, `sqrt_branch_rate_norm_lt` | L3 | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.08.X02 | Counterexample | a rest level that carries no mass | `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`, `quadratic_branch_any_dimension`, `quadratic_branch_rest_energy_levels` | L3 | [Mass, energy and charge as spectral readings](#8-mass-energy-and-charge-as-spectral-readings) |
| I.09.X01 | Example | the two principles select no dimension | proof in the text; `no_dimension_selected`, `no_dimension_selected_dim`, `solution_projector_second_form` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.C01 | Conditional theorem | Theorem T: one direction of history | `theorem_T_finrank` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.X02 | Counterexample | without closedness, or with only a partial order, the conclusion fails | `lexicographic_cone`, `orthant_closed_pointed_not_total` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.T01 | Theorem | a continuous additive reading of dilations is a logarithm | `additive_reading_is_log`, `calibration_unique_up_to_scale` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.C02 | Conditional theorem | Theorem X: three directions and the cross product | `theorem_X`, `cross_equivariant`, `cross_alternating_nonzero` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.X03 | Example | with other outputs, other dimensions are admitted or the operation vanishes | proof in the text; `odd_bilinear_is_zero`, `bivector_operation_exists`, `equivariant_under_reflections_is_zero` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.C03 | Conditional theorem | Theorem S: one central direction of a block | `theorem_S_irreducible` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.T02 | Theorem | positivity of the aggregate; the reading of scale and its inverse | `aggregate_positive_iff`, `aggregate_factor_exists`, `model_inverse`, `aggregate_posSemidef`, `transpose_kernel_trivial_iff_columns_span`, `aggregate_positive_iff_columns_span`, `model_readings_inverted`, `model_reading_not_positive`, `scale_acts_alone`, `shifted_posSemidef_iff_eigenvalues`, `complex_aggregate_posSemidef`, `complex_aggregate_posDef_iff_columns_span`, `complex_aggregate_factor_exists`, `model_form_complex`, `model_readings_inverted_complex`, `shifted_posSemidef_iff_eigenvalues_general`, `scale_acts_alone_complex` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.P01 | Proposition | the domain of the inverse for two and three components | proof in the text; `model_domain_two`, `model_eigenvalues_two`, `model_eigenvalues_two_complex`, `traceless_selfAdjoint_two_form`, `model_posSemidef_two_iff`, `model_domain_three_not_ball`, `shifted_posDef_iff_eigenvalues_general`, `model_domain_two_matrix`, `model_domain_three_not_any_ball`, `model_domain_three_not_any_complex_ball` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.T03 | Theorem | four conditional conclusions joined: Theorems T, X, S and the inverse reading | `common_generation` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.09.P02 | Proposition | one system that meets the hypotheses of the three selection theorems together | proof in the text; `cross_equivariant`, `dirMatrix_bracket`, `theorem_S_irreducible`, `central_element_is_scalar`, `central_selfadjoint_real`, `history_half_line`, `dirMatrix_selfAdjoint_traceless`, `traceless_selfAdjoint_is_direction`, `directions_dimension_three`, `directions_inner_product`, `bracket_operation_on_directions`, `bracket_operation_equivariant`, `cross_product_meets_hypothesis_X`, `direction_matrices_irreducible`, `block_central_direction`, `block_reading_recovered`, `axis_angle_conjugation_is_rotation`, `rotation_has_axis`, `rotation_has_axis_and_angle`, `every_rotation_is_conjugation` | L3 | [One direction of time, three of space, one of scale](#9-one-direction-of-time-three-of-space-one-of-scale) |
| I.10.T01 | Theorem | the fixed-time pullback; the effective dual vector | `effective_metric_on_graph`, `reduced_metric`, `effective_dual_vector_on_graph` | L3 | [Effective geometry on a configuration of scale](#10-effective-geometry-on-a-configuration-of-scale) |
| I.10.T02 | Theorem | the terms with the time derivative of the configuration | `time_dependent_configuration`, `trace_sq_traceless_plus_central`, `displacement_components` | L3 | [Effective geometry on a configuration of scale](#10-effective-geometry-on-a-configuration-of-scale) |
| I.10.T03 | Theorem | a restriction is not an average; when the two agree | `restriction_is_not_average`, `average_equals_restriction_iff` | L3 | [Effective geometry on a configuration of scale](#10-effective-geometry-on-a-configuration-of-scale) |
| I.10.X01 | Example | three different slices from one distribution of scales | proof in the text; `three_slices`, `average_of_slices_is_slice` | L3 | [Effective geometry on a configuration of scale](#10-effective-geometry-on-a-configuration-of-scale) |
| I.10.P01 | Proposition | the invariant measure on the scale | proof in the text; `scale_measure_invariant`, `scale_average_numbers`, `scale_measure_invariant_decreasing`, `scale_measure_invariant_general`, `sqrt_scale_coefficient`, `scale_average_invariant_value` | L3 | [Effective geometry on a configuration of scale](#10-effective-geometry-on-a-configuration-of-scale) |
| I.10.T04 | Theorem | the pairing between weight spaces; isometry against deformation | `pairing_scales`, `isometry_of_opposite_weights`, `opposite_weights_of_isometry`, `opposite_weights_of_isometry_on` | L3 | [Effective geometry on a configuration of scale](#10-effective-geometry-on-a-configuration-of-scale) |
| I.11.D01 | Definition | independent scale, fixed slice, configuration | a definition | NA | [Two spacetime geometries from one](#11-two-spacetime-geometries-from-one) |
| I.11.T01 | Theorem | the gap of an additional independent direction | `direction_gap` | L3 | [Two spacetime geometries from one](#11-two-spacetime-geometries-from-one) |
| I.11.T02 | Theorem | the effective metric on a graph | `effective_metric_on_graph`, `reduced_metric` | L3 | [Two spacetime geometries from one](#11-two-spacetime-geometries-from-one) |
| I.11.T03 | Theorem | a right inverse of the reduction, not unique | `right_inverse_of_lift`, `lifts_differ_off_the_slice`, `lift_recovers_metric`, `lift_not_unique`, `distinct_families_distinct_lifts`, `lift_recovers_metric_any_root` | L3 | [Two spacetime geometries from one](#11-two-spacetime-geometries-from-one) |
| I.11.X01 | Counterexample | two lifts with one reduction: the lift is not an inverse | `lifts_differ_off_the_slice`, `right_inverse_of_lift` | L3 | [Two spacetime geometries from one](#11-two-spacetime-geometries-from-one) |
| I.11.T04 | Theorem | two prescribed pairs of a clock rate and a spatial metric are the reductions of one set of data of the scale-dependent form on two configurations | `interpolation_weight`, `interpolation_positive`, `interpolation_slices`, `interpolated_metric_positive`, `effective_metric_on_graph` | L3 | [Two spacetime geometries from one](#11-two-spacetime-geometries-from-one) |
| I.12.C01 | Conditional theorem | reciprocity and closure give the form of a collinear family | `reciprocity_gives_unit_product`, `closure_gives_K`, `collinear_group`, `reciprocity_gives_equal_diagonal`, `collinear_member_form` | L3 | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.T01 | Theorem | the generator under reflection and its square | `generator_form`, `generator_square`, `reflection_is_opposite_parameter`, `generator_odd_under_reflection` | L3 | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.C02 | Conditional theorem | the characteristic constant of the hyperbolic branch | `characteristic_constant`, `hyp_add`, `exp_neg_smul_mul_of_sq_eq_one`, `exp_smul_of_sq_eq_one`, `hyperbolic_members_are_exponentials`, `one_parameter_group_eq_exp`, `hyperbolic_group_members`, `hyperbolic_members_negative_entries` | L3 | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.T02 | Theorem | the invariants of events and of frequency and wave number; the phase | `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `hyperbolic_phase_kept` | L3 | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.C03 | Conditional theorem | the matching condition | `conservation_iff_matching`, `temporal_law_matched_modes`, `time_frequency_difference`, `matching_cross_multiplied`, `matching_readings_from_map`, `matching_unit_directions`, `matching_from_map_iff`, `matching_ratio_form`, `matching_ratios_from_map_iff` | L3 | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.T03 | Theorem | transports between frames compose | `transport_compose`, `transport_compatible` | L3 | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.D01 | Definition | effective geometry, source, coupling | a definition | NA | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.I01 | Input | the null source law | an input | NA | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.I02 | Input | conservation of the source | an input | NA | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.T04 | Theorem | the contracted identity | `second_bianchi_normal`, `contracted_bianchi`, `contracted_bianchi_normal` | L2: the cyclic identity for the expression of $\nabla_eR_{abcd}$ in third derivatives of the metric, and the contraction, are formal; the existence of the coordinates in which the first derivatives of the metric vanish at a point, that $\nabla_eR_{abcd}$ has that expression in them, and that contraction with the metric commutes with the covariant derivative are by hand | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.C04 | Conditional theorem | conservation exactly when the constant is constant; the field equation | `conservation_iff_constant`, `constant_on_preconnected`, `field_equation`, `zero_gradient_locally_constant`, `contraction_of_scalar_times_metric` | L2: the equivalence, with the contracted identity and $\nabla^a(h\,g_{ab})=\nabla_bh$ as hypotheses, that a function with derivative zero on an open set is constant near each point (`zero_gradient_locally_constant`), the step from a locally constant function to one constant on a connected region, and the displayed equation from $f=\tfrac12R-\Lambda$ are formal; that $\nabla^a(h\,g_{ab})=\nabla_bh$ follows from the product rule and $\nabla g=0$ is formal as algebra at a point, with these two properties as hypotheses (`contraction_of_scalar_times_metric`); that the covariant derivative has these two properties is by hand (covariant derivative on a manifold) | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.12.C05 | Conditional theorem | a conserved pressureless source moves on geodesics | `dust_motion`, `dust_motion_iff`, `normalized_velocity_orthogonal` | L2: the algebraic step is formal in both directions (`dust_motion_iff`); that $g(u,a)=0$ follows from the normalization is formal for a derivation along $u$ that is compatible with $g$, the compatibility being a hypothesis (`normalized_velocity_orthogonal`); that the covariant derivative along $u$ is such a derivation, and the divergence of $\mu u\otimes u$, are by hand | [Reciprocal transformations and the field equation](#12-reciprocal-transformations-and-the-field-equation) |
| I.13.D01 | Definition | state, covariance, normalized weights | a definition | NA | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.T01 | Theorem | a state is Hermitian; the covariance of an aggregate; the variance of a mean | `map_star`, `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `cov_mean_identical`, `State.core`, `cov_conj`, `cov_self_im` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.T02 | Theorem | the criterion of concentration of a mean | `centred_mean_tendsto_iff`, `centred_mean_sq`, `centred_mean_sq_re` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.T03 | Theorem | statistical generation: the second principle for a generating function | `statistical_generation`, `derivative_tilt` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.T04 | Theorem | the domain of a state, of a mean, of a variance | `normalized_weight_integral`, `correlation_integrable`, `gaussian_weight_integrable_iff`, `constant_weight_not_integrable`, `continuous_weight_integrable_on_box`, `mean_may_not_exist`, `normalized_weight_state_iff`, `continuous_weight_integrable_on_closed_box`, `covariance_exists_of_measurable` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.X01 | Example | the domain of an entropy; its dependence on the measure | `entropy_uniform_box`, `density_without_finite_entropy` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.P01 | Proposition | no trace for a free particle on the whole of space; a limit of the density per volume | proof in the text; `multiplication_no_eigenfunction_of_null_levels`, `dispersion_level_set_null`, `boltzmann_multiplier_level_set_null`, `boltzmann_multiplier_no_eigenfunction` | L2: that the level sets of $k\mapsto e^{-\beta(\epsilon+\kappa\lvert k\rvert^{2s})}$ are null for $d\ge1$ (`boltzmann_multiplier_level_set_null`, from `dispersion_level_set_null`) and that the multiplication by this function has no eigenfunction (`boltzmann_multiplier_no_eigenfunction`, from `multiplication_no_eigenfunction_of_null_levels`, which holds on any measure space) are formal; by hand: that the Fourier transform carries $e^{-\beta h_0}$ to this multiplication, that the operator is not compact and has no trace (the cited facts on compact operators and operators with a trace), the periodic box with the limit of the density per volume, and the two remarks on confined particles | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.T05 | Theorem | Gibbs weights from the largest entropy at fixed mean; the free energy | `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`, `gibbs_minimizes_general`, `reservoir_gibbs_inequality`, `mean_energy_strictAnti`, `beta_of_mean_energy`, `finite_levels_assembled`, `gibbs_free_energy_at_weights`, `gibbs_maximizer_unique_with_zeros`, `existsUnique_beta_of_mean_energy`, `mean_energy_strictly_between`, `mean_energy_tendsto_least`, `mean_energy_tendsto_greatest` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.T06 | Theorem | the partition function, the mean energy and its variance | `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy`, `moment_deriv`, `finite_levels_assembled`, `log_partition_second_derivative` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.13.C01 | Conditional theorem | entropy production under detailed balance; the exchange condition derived for a joint step | `entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `reduced_kernel_detailed_balance`, `reduced_kernel_grand_balance`, `entropy_rate`, `split`, `gibbs_ratio`, `positivity_kept_forward`, `entropy_heat_balance_rate`, `entropy_heat_balance_nonneg`, `gibbs_weights_brackets_vanish`, `production_zero_iff_gibbs`, `entropy_production_displayed_form`, `detailed_balance_log_form`, `isolated_level_further_equality`, `weights_stay_nonneg`, `weights_positive_after_start` | L3 | [Statistical moments and fluctuations](#13-statistical-moments-and-fluctuations) |
| I.14.T01 | Theorem | the inner product space of a state | `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.D01 | Definition | amplitude | a definition | NA | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.D02 | Definition | label; reading | a definition | NA | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.T02 | Theorem | joint projections and joint labels | `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, `commutes_with_projections`, `projections_commute_iff_operators_commute` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.T03 | Theorem | what a reading reads; sharp readings; selection rule; conservation; completeness | `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `joint_projection_reads_first`, `joint_projection_reads_second`, `outcome_weight_nonneg`, `commutes_with_projections`, `joint_weights_sum`, `joint_weights_read_polynomials`, `sharp_reading_no_spread`, `commutes_with_joint_projection`, `joint_projection_selfadjoint`, `joint_eigenspace_is_range`, `joint_projection_idem` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.X01 | Counterexample | operators that do not commute and have a joint label on a proper subspace | `noncommuting_with_joint_label`, `commute_of_common_eigenvectors_span`, `no_common_eigenvector_of_directions` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.T04 | Theorem | a label with continuous values has no state of its own | `multiplication_no_eigenfunction`, `multiplication_ae`, `weights_of_sets` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.X02 | Example | a mixed spectrum | proof in the text; `min_zero_eigenfunction`, `min_zero_no_other_value`, `min_zero_eigen_support`, `min_zero_infinite_multiplicity`, `min_zero_multiplicity_in_L2`, `min_zero_weight_of_level_zero` | L2: that functions carried by the positive half line are eigenfunctions for the value zero, that an eigenfunction for zero vanishes almost everywhere on the negative half line, and that no other value has an eigenfunction are formal (`min_zero_eigenfunction`, `min_zero_eigen_support`, `min_zero_no_other_value`), and so is the infinite multiplicity: the indicator functions of the intervals $(k,k+1]$, $k=0,1,2,\dots$, are eigenfunctions for zero and linearly independent, as functions (`min_zero_infinite_multiplicity`) and as elements of the space of square-integrable functions, where functions equal almost everywhere are identified (`min_zero_multiplicity_in_L2`); that the projection on the closed span of the eigenvectors is the restriction to $x>0$, with the weight $\int_{x>0}\lvert\psi\rvert^2$, is formal (`min_zero_weight_of_level_zero`); by hand: that this projection is the spectral projection of the value zero, and that the values below zero belong to the spectrum (both need the spectral theorem for unbounded operators, cited in I.14.K01) | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.K01 | Known result | the spectral theorem; joint spectral measure | Teschl, Theorem 3.7 | NA | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.T05 | Theorem | the three types of an energy reading; a scale action leaves the type open | `mixed_iff_partial_weight`, `atomic_weights_le`, `all_weight_iff`, `no_weight_iff`, `energy_type_criteria`, `zero_energy_pure_point`, `no_eigenvector_continuous_type`, `scalar_scale_action_commutes`, `multiplicationDomain`, `multiplicationOperator`, `multiplication_by_coordinate_continuous_type`, `multiplication_by_min_zero_mixed_type`, `multiplicationPMap`, `multiplication_domain_dense`, `multiplication_isSelfAdjoint`, `coordinate_and_min_zero_multiplications_selfAdjoint` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.K02 | Known result | isotypic decomposition; Schur's lemma | cited | NA | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.T06 | Theorem | an invariant labels a whole block | `label_of_block` | L3 | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.14.X03 | Example | an invariant does not separate the copies in a block | by hand and by program; `quadInv_symmetric`, `quadInv_mixed`, `spin_product_is_exchange`, `exchange_commutes_with_quadInv`, `exchange_separates_copies`, `siteSpin`, `totalSpin`, `total_spin_square_is_quadInv`, `total_spin_commutes_with_permutations`, `mixed_block_is_two_copies`, `built_from_action_acts_on_carrier`, `invariant_does_not_separate_copies`, `invariantBlock`, `mixedPart`, `mem_invariantBlock_three_quarters`, `symmetric_block_dimension`, `mixed_block_dimension`, `mixed_part_plus_dimension`, `mixed_part_minus_dimension`, `exchangeDifference`, `copies_carry_same_action`, `no_line_kept_in_mixed_block` | L2: the first sentence is formal in finite dimension: on a block $V\otimes M$ on which the action is by operators $A\otimes1$, every element of the algebra generated by the action is of the form $B\otimes1$ (`built_from_action_acts_on_carrier`) and has the same value on every copy (`invariant_does_not_separate_copies`); for three two-component systems (`siteSpin`, `totalSpin`) that the quadratic invariant is $\tfrac34+P_{01}+P_{02}+P_{12}$ (`total_spin_square_is_quadInv`; for two systems $s_i\cdot s_j=\tfrac12P_{ij}-\tfrac14$, `spin_product_is_exchange`), its value $\tfrac{15}{4}$ on symmetric functions and $\tfrac34$ on functions whose three exchanges sum to zero (`quadInv_symmetric`, `quadInv_mixed`), that every permutation of the systems commutes with the whole action (`total_spin_commutes_with_permutations`; with the invariant, `exchange_commutes_with_quadInv`), and that the functions with the value $\tfrac34$ are the direct sum of the two parts on which the exchange of the first two systems is $1$ and $-1$, each kept by the action (`mixed_block_is_two_copies`) and neither of them zero (`exchange_separates_copies`), are formal; so are the dimension four of the space of all functions with the value $\tfrac{15}{4}$ and of that with the value $\tfrac34$ (`invariantBlock`, `symmetric_block_dimension`, `mixed_block_dimension`, `mem_invariantBlock_three_quarters`; confirmed also by program), the dimension two of each of the two parts (`mixedPart`, `mixed_part_plus_dimension`, `mixed_part_minus_dimension`), that the two parts carry the same action, an invertible map of the first onto the second that commutes with it being $P_{02}-P_{12}$ (`exchangeDifference`, `copies_carry_same_action`), and that no line in the block with the value $\tfrac34$ is kept by the action (`no_line_kept_in_mixed_block`); by hand: that each part, having dimension two and no line kept, is irreducible, and that the action on the block of dimension four with the value $\tfrac{15}{4}$ is irreducible, so that it is one block with one copy (Appendix M.9) | [Amplitudes and joint quantum numbers](#14-amplitudes-and-joint-quantum-numbers) |
| I.15.D01 | Definition | the trace realization; weights of effects | a definition; the bound by the identity stated in it: `effect_le_one` | NA | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T01 | Theorem | positivity and normalization of the weights | `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `complete_projections_orthogonal`, `effect_weight_cyclic` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.I01 | Input | the weight read as a probability | an input | NA | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T02 | Theorem | frequencies in repeated preparation | `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, `projection_parts`, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`, `frequency_deviation_norm`, `wrong_frequency_part_norm`, `frequency_operator_norm_sq`, `wrong_frequency_part_norm_sq` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T03 | Theorem | the update after an outcome | `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.C01 | Conditional theorem | operations; the update singled out by two conditions | `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`, `update_unique_of_states` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T05 | Theorem | restriction to a subsystem | `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`, `reduced_dynamics_state` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T06 | Theorem | product states are uncorrelated; correlations beyond the classical bound | `cov_eq`, `prodState_cov`, `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`, `two_pairs_sharp_identity`, `chsh_selfAdjoint`, `state_selfAdjoint_im`, `chsh_expectation_le`, `chsh_quantum_bound`, `commutator_norm_le_two`, `chsh_square_le_eight`, `chsh_value_fourteen_fifths`, `chsh_state_value_exceeds_two`, `chsh_separate_values`, `chsh_bound_fails_without_selfadjointness` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T07 | Theorem | a criterion of entanglement | `product_iff_minors`, `separable_partialTranspose` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.T08 | Theorem | the classical sum in a shared diagonal basis | `shared_basis_expectation` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.15.X01 | Counterexample | without commutation the classical sum is not kept under functions of the quantity | `noncommuting_expectation_example`; for the remark in parentheses, for polynomial functions, `spectral_weights_read_polynomials`, and for every function, `spectral_weights_read_functions` | L3 | [Outcome weights and the change of state](#15-outcome-weights-and-the-change-of-state) |
| I.16.T01 | Theorem | necessity and sufficiency for a reduced evolution; composition (restates I.06.T05) | `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.T02 | Theorem | a distinguishing pair refutes the reduction | `no_reduced_evolution_of_distinguishing_pair` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.X01 | Counterexample | the reading $x$ under $(x,s)\mapsto(x+s,s)$ | `no_induced_evolution` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.X02 | Counterexample | a decaying pair: one reading fails, two succeed | proof in the text, `decaying_pair_separates`, `scale_from_two_readings`, `decaying_pair_solution`, `decaying_pair_equal_rates`, `decaying_pair_unique`, `decaying_pair_difference`, `decaying_pair_difference_equal_rates` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.X03 | Counterexample | two scales with equal mean and variance evolve differently | `two_scale_distinguishing_pair`, `two_scale_model_closed_form` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.T03 | Theorem | a scale action descends to an aggregation exactly when the kernel is kept by the projections | `kernel_invariant_iff_projections`, `kernel_invariant_on_infinite_ratios`, `induced_scale_action_iff_projections`, `kernel_invariant_iff_projections_linear`, `induced_action_on_readings_iff`, `laurent_module_coefficients_zero_on` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.X04 | Counterexample | the sum of the two components of a reciprocal block has no induced action | `no_quotient_action` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.16.T04 | Theorem | a response through a reading (restates I.08.T01) | `response_factors_iff` | L3 | [Evolution after the removal of scale](#16-evolution-after-the-removal-of-scale) |
| I.17.D01 | Definition | the two paths | a definition | NA | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.T01 | Theorem | composition is inherited by wholes (restates I.03.T03) | `whole_action_comp`, `whole_of_acted_elements` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.T02 | Theorem | the mean commutes with a law exactly when the law is affine (restates I.03.P01) | `mean_commutes_iff_affine`, `weighted_mean_affine`, `weighted_mean_not_square`, `mean_commutes_all_families_iff_affine`, `mean_commutes_on_convex_iff_affine` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.T03 | Theorem | aggregation along two paths is consistent | `tower_property`, `aggregation_path_consistent` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.T04 | Theorem | the average of a square equals the square of the average exactly when the quantity does not vary (restates I.10.T03) | `average_equals_restriction_iff` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.T05 | Theorem | a scale action and a linear aggregation (restates I.16.T03) | `kernel_invariant_iff_projections`, `no_quotient_action`, `kernel_invariant_on_infinite_ratios`, `induced_scale_action_iff_projections`, `induced_action_on_readings_iff`, `induced_scale_action` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.C01 | Conditional theorem | two routes to the correlations agree in one shared model | `two_point_value`, `four_point_value`, `mixture_two_point`, `two_routes`, `mixture_summable`, `two_point_value₂`, `mixture_four_point`, `mixture_two_point_second`, `mixture_four_point_summable`, `mixture_four_point_counterexample`, `mixture_four_point_diverges`, `mixture_two_point_second_summable`, `mixture_four_point_partial_sums_diverge`, `sectorsFrom`, `mixtureValue`, `mixture_term_two_routes`, `mixture_correlations_two_routes` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.X01 | Counterexample | equal marginals, different two-point functions | `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.C02 | Conditional theorem | comparison of a time average with the state of largest entropy | `tendsto_mean_square`, `dephase_reads_functions`, `statState_reads_functions`, `agree_on_scalar_compressions`, `entropy_max_uniform`, `state_reads_functions`, `scalar_compressions_of_agree`, `entropy_le_statState`, `time_average_tendsto_dephase`, `time_average_tends_to_dephase`, `spectral_exponential`, `spectral_weights_read_functions`, `statState_posSemidef`, `statState_unique_largest_entropy`, `agree_iff_scalar_compressions` | L3 | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.17.Q01 | Open question | a general specification of the two paths and a criterion | open | NA | [Weighted averages and time averages](#17-weighted-averages-and-time-averages) |
| I.18.T01 | Theorem | readings agree when the map is compatible and keeps the readout | `readings_agree_of_compatible`, `readings_agree_iterate` | L3 | [Maps that keep evolution and readings](#18-maps-that-keep-evolution-and-readings) |
| I.18.X01 | Counterexample | readings agree at every step without compatibility | `compatible_not_of_readings_agree` | L3 | [Maps that keep evolution and readings](#18-maps-that-keep-evolution-and-readings) |
| I.18.X02 | Counterexample | equal readings with a map that is not injective | `equal_readings_not_injective` | L3 | [Maps that keep evolution and readings](#18-maps-that-keep-evolution-and-readings) |
| I.18.T02 | Theorem | a compression keeps the evolution exactly when the projection commutes with it | `compression_iff_commutes` | L3 | [Maps that keep evolution and readings](#18-maps-that-keep-evolution-and-readings) |
| I.18.T03 | Theorem | the weighted mean, for all positive weights, is compatible exactly with affine laws (restates I.03.P01) | `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`, `aggregate_map_eq_law`, `mean_descends_iff_affine`, `mean_commutes_on_convex_iff_affine` | L3 | [Maps that keep evolution and readings](#18-maps-that-keep-evolution-and-readings) |
| I.19.D01 | Definition | comparable readings; agreement to a tolerance on a domain | a definition | NA | [Errors at finite resolution](#19-errors-at-finite-resolution) |
| I.19.T01 | Theorem | comparison of exact agreement with mathematical equivalence | `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `exact_agreement_no_bijection` | L3 | [Errors at finite resolution](#19-errors-at-finite-resolution) |
| I.19.T02 | Theorem | composition, change of scale, samples to a domain, observed values | `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `agree_observed`, `agree_of_observed`, `agree_of_net_general`, `agree_of_net_moduli` | L3 | [Errors at finite resolution](#19-errors-at-finite-resolution) |
| I.20.D01 | Definition | the equality action and its reading | a definition | NA | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.X01 | Example | the structured zero; the moving origin | `structured_zero`, `moving_origin_derivatives` | L3 | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.D02 | Definition | admissible variation | a definition | NA | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.T01 | Theorem | the tangent equation with its two parts | `tangent_parts_general`, `compatible_tangent_parts`, `first_variation_product`, `tangent_condition` | L3 | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.T02 | Theorem | conditions for the reading to stay zero | `reading_stays_zero_iff`, `zero_set_invariant`, `zero_set_image_of_surjective`, `reading_stays_zero_on_interval`, `reading_zero_negative_clauses`, `zero_set_grows`, `composite_reading_stays_zero_iff` | L3 | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.X02 | Counterexample | a change of argument that is not onto, or a rule with a further zero, enlarges the zero set | `zero_set_grows` | L3 | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.T03 | Theorem | a reading depends only on the class exactly when the action leaves it unchanged; stationarity along the class | `orbit_invariant_respects`, `orbit_invariant_respects_converse`, `class_invariant_stationary` | L3 | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.20.X03 | Counterexample | class invariance without full stationarity | `class_invariance_counterexample` | L3 | [Variations at zero reading](#20-variations-at-zero-reading) |
| I.21.D01 | Definition | full equivalence of two models | a definition | NA | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.T01 | Theorem | criteria of full equivalence; uniqueness of the factor; conjugacy | `fullEquivalence_iff_quotient_bijection`, `bijective_factor_iff_fibers`, `factor_unique`, `conjugacy_of_common_classes`, `partialIndist_iff`, `partial_correspondence_matches_records`, `partialIndist_act`, `partialFullEquivalence_iff_quotient_bijection`, `partialIndist_total_iff`, `partialFullEquivalence_total_iff` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.X01 | Counterexample | finite checks do not give full equivalence | `equal_marginals_not_joint`, `eventually_zero_strings_match_finite_checks` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.T02 | Theorem | the reading of binary records: intertwining, limit, continuity | `prefix_action_intertwines`, `reading_bound`, `reading_close`, `prefix_action_relative_rank`, `prefix_action_on_reading`, `partial_reading_eq_relative_rank`, `partial_readings_tendsto` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.T03 | Theorem | the reading is a bijective isometry on the quotient by boundary pairs | proof in the text; `boundary_pair_adjacent`, `boundary_pair_same_reading`, `reading_mem`, `neighbours_iff_boundary`, `reading_eq_iff_equal_or_boundary`, `reading_surjective_on_unit_interval`, `reading_on_quotient_bijective_isometry` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.C01 | Conditional theorem | integral weights with their projections and the response determine each other, under condition A | `projections_of_composition_on`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`, `sum_projections_of_unit`, `scaleGenerator_is_derivative`, `scaleGenerator_eigenvalues`, `scaleGenerator_is_formal_derivative` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.X02 | Counterexample | composition alone does not give integral weights | `sqrt_two_response`, `sqrt_two_not_laurent` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.T04 | Theorem | exponents and logarithm on the positive rational branch | `coordinate_map_additive`, `coordinate_map_injective`, `log_group_dense`, `valuation_not_continuous`, `log_rationals_dense`, `valuation_not_continuous_prime`, `valuation_discontinuous_at_one`, `coordinate_map_value`, `coordinate_map_onto_log_rationals` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.K01 | Known result | the comparison theorem of the cited work on arithmetic tensor geometry | Cited from a preprint; not verified | NA | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.C02 | Conditional theorem | the response from dense sample scales, with its bound | `pointwise_scale_change`, `mean_scale_change`, `extension_exists`, `extension_keeps_bound`, `agree_on_dense_scales`, `lipschitz_of_mean_bound`, `positive_rational_scales_dense`, `sample_restriction_intertwines_dilation`, `loss_integrable_of_mean_bound`, `loss_response_lipschitz_into_L1` | L3 | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.21.Q01 | Open question | a correspondence between a discrete and a continuous description of a system with its evolution | open | NA | [Discrete and continuous representations](#21-discrete-and-continuous-representations) |
| I.22.D01 | Definition | the register of core forms, of results by group, and of choices and inputs | the text; the table of statements, chapters 1 to 21 | NA | [The forms, the choices and the inputs](#22-the-forms-the-choices-and-the-inputs) |


## Map of formal statements

For every statement of the paper that names a formal declaration: the module and the full name of each declaration. Where a short name is declared more than once, every declaration is listed. The names of modules are those of the source files of the formal package; the first part of a name (`AbstractPhysics`, `ArithmeticTensor`, `SDGT`, `SDGTEM`, `SDGTQM`, `SDGTS`, `SDGTG`, `Entities`, `PhaseOne`) is the name of a library of that package and has no further meaning. A name that is broken at the end of a line continues on the next line without a space. 

| Statement | Declaration | Module |
|---|---|---|
| I.01.T01 | `PhaseOne.pcomp_isSome_iff` | `PhaseOne.FoundationGeneral` |
| I.01.T01 | `PhaseOne.pcomp_assoc` | `PhaseOne.FoundationGeneral` |
| I.01.T01 | `PhaseOne.tcomp_isSome_iff` | `PhaseOne.FoundationGeneral` |
| I.01.T01 | `PhaseOne.tcomp_assoc` | `PhaseOne.FoundationGeneral` |
| I.01.X01 | `PhaseOne.operation_need_not_be_associative` | `PhaseOne.FoundationGeneral` |
| I.01.X01 | `PhaseOne.subtraction_maps_not_commute` | `PhaseOne.FoundationGeneral` |
| I.01.X01 | `PhaseOne.actions_need_not_commute` | `PhaseOne.FoundationGeneral` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Action.Action.classSetoid` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.classSetoid` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Action.Action.equivOn_iff_class` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.equivOn_iff_class` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Action.Action.classAct` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.classAct` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Action.Action.classAct_mk` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.classAct_mk` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Action.Action.classAct_injective` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.classAct_injective` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.equivOn_excludes` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Representation.classSetoid_mono` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `AbstractPhysics.AbstractStructure.Action.Action.EquivOn.definedOn` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T02 | `PhaseOne.CoverageFoundationsCompletion.partial_equivOn_excludes` | `PhaseOne.CoverageFoundationsCompletion` |
| I.01.T02 | `PhaseOne.CoverageFoundationsCompletion.partial_equivOn_mono` | `PhaseOne.CoverageFoundationsCompletion` |
| I.01.T02 | `PhaseOne.CoverageFoundationsCompletion.partial_classSetoid_mono` | `PhaseOne.CoverageFoundationsCompletion` |
| I.01.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.agree` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.isInstance` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.equivOn` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.image_equalizer` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.agree_reflect` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.isInstance_iff` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.01.X02 | `AbstractPhysics.AbstractStructure.Equality.mod5_congruence_add_mul` | `AbstractPhysics.AbstractStructure.Equality.Laws` |
| I.01.X02 | `PhaseOne.CoverageFoundations.mod6_does_not_reflect_instances` | `PhaseOne.CoverageFoundations` |
| I.01.X02 | `PhaseOne.CoverageFoundationsFurther.mod6_image_is_instance` | `PhaseOne.CoverageFoundationsFurther` |
| I.02.X01 | `AbstractPhysics.AbstractStructure.CoreForms.first_model_solutions` | `AbstractPhysics.AbstractStructure.CoreForms.IndependenceOfTheTwoForms` |
| I.02.X01 | `AbstractPhysics.AbstractStructure.CoreForms.second_model_solutions` | `AbstractPhysics.AbstractStructure.CoreForms.IndependenceOfTheTwoForms` |
| I.02.X01 | `AbstractPhysics.AbstractStructure.CoreForms.model_solutions_mod_three` | `AbstractPhysics.AbstractStructure.CoreForms.IndependenceOfTheTwoForms` |
| I.02.X01 | `AbstractPhysics.AbstractStructure.CoreForms.multiplicative_bijection_fixes` | `AbstractPhysics.AbstractStructure.CoreForms.IndependenceOfTheTwoForms` |
| I.02.X02 | `AbstractPhysics.AbstractStructure.Action.matrix_witness` | `AbstractPhysics.AbstractStructure.Action.ActionsAndInstances` |
| I.02.X02 | `PhaseOne.CoverageFoundations.matrix_witness_invertible` | `PhaseOne.CoverageFoundations` |
| I.02.T01 | `AbstractPhysics.AbstractStructure.Action.no_instance_of_right_cancel` | `AbstractPhysics.AbstractStructure.Action.ActionsAndInstances` |
| I.02.T01 | `AbstractPhysics.AbstractStructure.Action.right_cancel_of_right_inverse` | `AbstractPhysics.AbstractStructure.Action.ActionsAndInstances` |
| I.02.T02 | `AbstractPhysics.AbstractStructure.CoreForms.bridge` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| I.02.T02 | `AbstractPhysics.AbstractStructure.CoreForms.second_derivative_of_first_order` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| I.02.T03 | `AbstractPhysics.AbstractStructure.CoreForms.riccati_iff_second_order` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| I.02.X03 | `AbstractPhysics.Unification.FurtherStatements.not_cancellable` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.02.X03 | `PhaseOne.CoverageFoundations.not_cancellable_derivatives` | `PhaseOne.CoverageFoundations` |
| I.02.T04 | `AbstractPhysics.AbstractStructure.CoreForms.defect_equation` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.02.T04 | `AbstractPhysics.AbstractStructure.CoreForms.defect_vanishes_diff` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.02.X04 | `AbstractPhysics.AbstractStructure.CoreForms.no_converse` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| I.02.X04 | `AbstractPhysics.AbstractStructure.CoreForms.second_order_extra_solution` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.03.T01 | `PhaseOne.pcomp_assoc` | `PhaseOne.FoundationGeneral` |
| I.03.T01 | `PhaseOne.actions_need_not_commute` | `PhaseOne.FoundationGeneral` |
| I.03.T01 | `PhaseOne.pcomp_isSome_iff` | `PhaseOne.FoundationGeneral` |
| I.03.T01 | `PhaseOne.left_inverse_iff_injective` | `PhaseOne.FurtherParts` |
| I.03.T01 | `PhaseOne.partial_left_inverse_iff_injective` | `PhaseOne.FurtherParts` |
| I.03.T02 | `PhaseOne.local_actions_commute` | `PhaseOne.FoundationGeneral` |
| I.03.T02 | `PhaseOne.localAct_comm` | `PhaseOne.FoundationGeneral` |
| I.03.T02 | `PhaseOne.cross_scale_descends` | `PhaseOne.FoundationGeneral` |
| I.03.T02 | `PhaseOne.CoverageFoundations.local_actions_same_member_fail` | `PhaseOne.CoverageFoundations` |
| I.03.T02 | `PhaseOne.CoverageFoundations.dependent_change_fails_to_commute` | `PhaseOne.CoverageFoundations` |
| I.03.T03 | `AbstractPhysics.AbstractStructure.Composition.whole_action_comp` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.03.T03 | `AbstractPhysics.AbstractStructure.Composition.whole_action_id` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.03.T03 | `AbstractPhysics.AbstractStructure.Composition.whole_action_total` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.03.X01 | `AbstractPhysics.AbstractStructure.Composition.mixing_not_from_elements` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.03.X01 | `AbstractPhysics.AbstractStructure.Composition.mixing_from_elements_of_a_larger_set` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.03.X01 | `AbstractPhysics.AbstractStructure.Composition.induced_keeps_concentration` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.03.X02 | `PhaseOne.mean_not_associative` | `PhaseOne.FoundationGeneral` |
| I.03.X02 | `PhaseOne.wagg_assoc` | `PhaseOne.FoundationGeneral` |
| I.03.X02 | `PhaseOne.wagg_comm` | `PhaseOne.FoundationGeneral` |
| I.03.X02 | `PhaseOne.CoverageFoundations.wagg_fold` | `PhaseOne.CoverageFoundations` |
| I.03.X02 | `PhaseOne.CoverageFoundations.wagg_not_injective` | `PhaseOne.CoverageFoundations` |
| I.03.X02 | `PhaseOne.CoverageFoundationsFurther.bracketing_aggregate` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.X02 | `PhaseOne.CoverageFoundationsFurther.waggIn_assoc_comm` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.X02 | `PhaseOne.CoverageFoundationsFurther.waggIn_not_injective` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.P01 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_commutes_iff_affine` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| I.03.P01 | `PhaseOne.mean_commutes_all_families_iff_affine` | `PhaseOne.FurtherParts` |
| I.03.P01 | `AbstractPhysics.AbstractStructure.Statistics.weighted_mean_affine` | `AbstractPhysics.AbstractStructure.Statistics.WeightedMeans` |
| I.03.P01 | `PhaseOne.CoverageFoundations.mean_commutes_on_convex_iff_affine` | `PhaseOne.CoverageFoundations` |
| I.03.P01 | `PhaseOne.CoverageFoundations.aggregate_map_eq_law` | `PhaseOne.CoverageFoundations` |
| I.03.P01 | `PhaseOne.CoverageFoundations.mean_descends_iff_affine` | `PhaseOne.CoverageFoundations` |
| I.03.P01 | `PhaseOne.CoverageFoundationsFurther.mean_commutes_on_convex_set_iff_affine` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.P01 | `PhaseOne.CoverageFoundationsFurther.aggregate_map_eq_law_on_set` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.P01 | `PhaseOne.CoverageFoundationsFurther.mean_descends_on_convex_set_iff_affine` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.P01 | `PhaseOne.CoverageFoundationsFurther.mean_descends_on_convex_iff_affine` | `PhaseOne.CoverageFoundationsFurther` |
| I.03.T04 | `AbstractPhysics.AbstractStructure.CoreForms.second_order_from_composition` | `AbstractPhysics.AbstractStructure.CoreForms.CompositionForm` |
| I.03.T04 | `AbstractPhysics.AbstractStructure.CoreForms.second_order_commuting` | `AbstractPhysics.AbstractStructure.CoreForms.CompositionForm` |
| I.03.T05 | `AbstractPhysics.AbstractStructure.Dynamics.twisted_generator_identity` | `AbstractPhysics.AbstractStructure.Dynamics.DiscreteGeneration` |
| I.03.T05 | `AbstractPhysics.AbstractStructure.Dynamics.discrete_generator_identity` | `AbstractPhysics.AbstractStructure.Dynamics.DiscreteGeneration` |
| I.03.T05 | `AbstractPhysics.AbstractStructure.Dynamics.discrete_minus_differentiable` | `AbstractPhysics.AbstractStructure.Dynamics.DiscreteGeneration` |
| I.03.T05 | `PhaseOne.CoverageFoundations.difference_shift_twisted` | `PhaseOne.CoverageFoundations` |
| I.03.T05 | `PhaseOne.CoverageFoundations.discrete_identity_from_twisted` | `PhaseOne.CoverageFoundations` |
| I.03.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.product_group_forces_commuting` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution` |
| I.03.T07 | `AbstractPhysics.AbstractStructure.Action.reading_ratio_multiplicative` | `AbstractPhysics.AbstractStructure.Action.ScaleGeneration` |
| I.03.T07 | `AbstractPhysics.AbstractStructure.Action.reading_ratio_cocycle` | `AbstractPhysics.AbstractStructure.Action.ScaleGeneration` |
| I.03.T07 | `AbstractPhysics.Unification.FurtherStatements.no_global_factor` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.03.X03 | `AbstractPhysics.Unification.FurtherStatements.ratio_depends_on_state` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.03.X03 | `AbstractPhysics.Unification.FurtherStatements.no_global_factor` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.04.T01 | `PhaseOne.common_solutions_preserved` | `PhaseOne.FoundationGeneral` |
| I.04.T01 | `PhaseOne.existence_without_closure` | `PhaseOne.FoundationGeneral` |
| I.04.T01 | `AbstractPhysics.Unification.FurtherStatements.modulo_seven_example` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.04.T01 | `PhaseOne.CoverageFoundations.preserving_map_set_equalities` | `PhaseOne.CoverageFoundations` |
| I.04.T01 | `PhaseOne.CoverageFoundations.preserving_maps_closed` | `PhaseOne.CoverageFoundations` |
| I.04.T01 | `PhaseOne.CoverageFoundations.preserving_map_not_invertible` | `PhaseOne.CoverageFoundations` |
| I.04.X01 | `AbstractPhysics.Unification.FurtherStatements.modulo_seven_example` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.04.T02 | `AbstractPhysics.AbstractStructure.CoreForms.commuting_maps_joint_solutions` | `AbstractPhysics.AbstractStructure.CoreForms.IndependenceOfTheTwoForms` |
| I.04.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.image_equalizer` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.04.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.agree_reflect` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.04.T03 | `AbstractPhysics.AbstractStructure.Representation.residual_map` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.04.T03 | `AbstractPhysics.AbstractStructure.Representation.solution_map` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.04.T03 | `AbstractPhysics.AbstractStructure.Representation.solution_reflect` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.04.T03 | `AbstractPhysics.AbstractStructure.Action.Action.Hom.isInstance_iff` | `AbstractPhysics.AbstractStructure.Representation.Realization` |
| I.04.T04 | `AbstractPhysics.AbstractStructure.CoreForms.residual_difference` | `AbstractPhysics.AbstractStructure.CoreForms.GeneralSelfComposition` |
| I.04.T04 | `AbstractPhysics.AbstractStructure.CoreForms.solution_iff_difference` | `AbstractPhysics.AbstractStructure.CoreForms.GeneralSelfComposition` |
| I.04.T04 | `AbstractPhysics.AbstractStructure.CoreForms.riccati_difference` | `AbstractPhysics.AbstractStructure.CoreForms.GeneralSelfComposition` |
| I.04.T04 | `AbstractPhysics.AbstractStructure.CoreForms.source_unique` | `AbstractPhysics.AbstractStructure.CoreForms.GeneralSelfComposition` |
| I.04.T05 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.row_system_obstruction` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DistortionCoefficients` |
| I.04.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.response_symmetric` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.04.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.action_radial_integral` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.04.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.action_variation_is_response` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.04.T06 | `PhaseOne.CoverageFoundationsCompletion.radial_integral_is_action` | `PhaseOne.CoverageFoundationsCompletion` |
| I.04.T06 | `PhaseOne.CoverageFoundationsCompletion.action_unique_up_to_constant` | `PhaseOne.CoverageFoundationsCompletion` |
| I.04.X02 | `AbstractPhysics.AbstractStructure.Variation.angle_form_closed` | `AbstractPhysics.AbstractStructure.Variation.Periods` |
| I.04.X02 | `AbstractPhysics.AbstractStructure.Variation.angle_form_period` | `AbstractPhysics.AbstractStructure.Variation.Periods` |
| I.04.X02 | `AbstractPhysics.AbstractStructure.Variation.angle_form_no_primitive` | `AbstractPhysics.AbstractStructure.Variation.Periods` |
| I.04.X02 | `PhaseOne.CoverageFoundationsCompletion.angle_is_action_on_cut_plane` | `PhaseOne.CoverageFoundationsCompletion` |
| I.04.X02 | `PhaseOne.CoverageFoundationsCompletion.angle_jumps_by_period_across_cut` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.T01 | `AbstractPhysics.AbstractStructure.CoreForms.residual_variation` | `AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration` |
| I.05.T02 | `AbstractPhysics.AbstractStructure.Variation.residual_eq_zero_iff_weak` | `AbstractPhysics.AbstractStructure.Variation.VariationalRealization` |
| I.05.T02 | `AbstractPhysics.AbstractStructure.Variation.multiplier_variation` | `AbstractPhysics.AbstractStructure.Variation.VariationalRealization` |
| I.05.T02 | `AbstractPhysics.AbstractStructure.Variation.multiplier_stationary_iff` | `AbstractPhysics.AbstractStructure.Variation.VariationalRealization` |
| I.05.T03 | `AbstractPhysics.AbstractStructure.Variation.multiplier_projection` | `AbstractPhysics.AbstractStructure.Variation.Multipliers` |
| I.05.T03 | `AbstractPhysics.AbstractStructure.Variation.multiplier_zero_stationary` | `AbstractPhysics.AbstractStructure.Variation.Multipliers` |
| I.05.T03 | `AbstractPhysics.AbstractStructure.Variation.multiplier_unique` | `AbstractPhysics.AbstractStructure.Variation.Multipliers` |
| I.05.X01 | `AbstractPhysics.AbstractStructure.Variation.multiplier_not_unique_example` | `AbstractPhysics.AbstractStructure.Variation.Multipliers` |
| I.05.X01 | `PhaseOne.CoverageFoundationsFurther.zero_pairing_projection_is_everything` | `PhaseOne.CoverageFoundationsFurther` |
| I.05.X01 | `PhaseOne.CoverageFoundationsFurther.zero_pairing_projection_larger` | `PhaseOne.CoverageFoundationsFurther` |
| I.05.X02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.residual_counterexample` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| I.05.X02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.squared_residual_and_hessian` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ActionFunctionals` |
| I.05.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.linear_residual_stationary_iff` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ActionFunctionals` |
| I.05.T04 | `PhaseOne.CoverageFoundations.squared_residual_first_variation` | `PhaseOne.CoverageFoundations` |
| I.05.T04 | `PhaseOne.CoverageFoundationsFurther.pairing_with_every_direction_zero_iff` | `PhaseOne.CoverageFoundationsFurther` |
| I.05.T04 | `PhaseOne.CoverageFoundationsFurther.squared_residual_stationary_iff` | `PhaseOne.CoverageFoundationsFurther` |
| I.05.C01 | `AbstractPhysics.AbstractStructure.Variation.intrinsicAction_expansion` | `AbstractPhysics.AbstractStructure.Variation.VariationalRealization` |
| I.05.C01 | `AbstractPhysics.AbstractStructure.Variation.intrinsic_stationary_iff` | `AbstractPhysics.AbstractStructure.Variation.VariationalRealization` |
| I.05.C01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.first_variation_quadratic_residual` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DeformationRatesAndVariation` |
| I.05.T05 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.reduced_stationarity` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionOfVariations` |
| I.05.T05 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.two_way_stationarity_condition` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionOfVariations` |
| I.05.X03 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.reduction_counterexample` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionOfVariations` |
| I.05.X03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.reduced_stationary_counterexample` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ActionFunctionals` |
| I.05.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.response_symmetric` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.05.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.action_radial_integral` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.05.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.action_variation_is_response` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.05.T06 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.interior_tests_recover_equation` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ActionFromResponse` |
| I.05.T06 | `PhaseOne.CoverageFoundationsCompletion.response_linear_in_history` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.T07 | `AbstractPhysics.AbstractStructure.Variation.response_period_of_force` | `AbstractPhysics.AbstractStructure.Variation.Periods` |
| I.05.T07 | `PhaseOne.CoverageFoundationsCompletion.force_primitive_periodic_iff` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.T07 | `PhaseOne.CoverageFoundationsCompletion.local_action_jump_round_loop` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.T07 | `PhaseOne.CoverageFoundationsCompletion.single_valued_action_zero_period` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.T07 | `PhaseOne.CoverageFoundationsRemainder.circle_response_closed` | `PhaseOne.CoverageFoundationsRemainder` |
| I.05.T07 | `PhaseOne.CoverageFoundationsRemainder.circle_action_differential` | `PhaseOne.CoverageFoundationsRemainder` |
| I.05.T07 | `PhaseOne.CoverageFoundationsRemainder.circle_stationarity_iff_equation` | `PhaseOne.CoverageFoundationsRemainder` |
| I.05.X04 | `AbstractPhysics.AbstractStructure.Variation.added_action_of_winding` | `AbstractPhysics.AbstractStructure.Variation.Periods` |
| I.05.X04 | `AbstractPhysics.AbstractStructure.Variation.closed_term_euler_lagrange` | `AbstractPhysics.AbstractStructure.Variation.Periods` |
| I.05.X04 | `PhaseOne.CoverageFoundationsCompletion.winding_classes_and_constants` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.X04 | `PhaseOne.CoverageFoundationsCompletion.action_unique_up_to_constant` | `PhaseOne.CoverageFoundationsCompletion` |
| I.05.X04 | `PhaseOne.CoverageFoundationsRemainder.circle_history_has_lift` | `PhaseOne.CoverageFoundationsRemainder` |
| I.05.X04 | `PhaseOne.CoverageFoundationsRemainder.one_constant_for_each_class` | `PhaseOne.CoverageFoundationsRemainder` |
| I.05.X04 | `PhaseOne.CoverageClosing.one_constant_from_directional_derivatives` | `PhaseOne.CoverageClosing` |
| I.05.X04 | `PhaseOne.CoverageClosing.circleHistoryClass` | `PhaseOne.CoverageClosing` |
| I.05.X04 | `PhaseOne.CoverageClosing.circle_history_class_contractible` | `PhaseOne.CoverageClosing` |
| I.06.T01 | `PhaseOne.propagator_of_frames` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.propagator_of_frames_id` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.propagator_inverse` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.propagator_factor` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.ordered_evolution_composes` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.ordered_evolution_not_injective` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.constraint_transported` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.non_composable_example` | `PhaseOne.FoundationGeneral` |
| I.06.T01 | `PhaseOne.propagator_is_ratio_of_frames` | `PhaseOne.FurtherParts` |
| I.06.T01 | `PhaseOne.frames_unique_up_to_right_factor` | `PhaseOne.FurtherParts` |
| I.06.T01 | `PhaseOne.CoverageFoundationsFurther.two_way_iff_ratio_of_frames` | `PhaseOne.CoverageFoundationsFurther` |
| I.06.T01 | `PhaseOne.CoverageFoundationsFurther.evolution_carries_one_constraint_not_other` | `PhaseOne.CoverageFoundationsFurther` |
| I.06.T02 | `AbstractPhysics.AbstractStructure.CoreForms.cocycle_on_object` | `AbstractPhysics.AbstractStructure.CoreForms.CocycleAndBianchi` |
| I.06.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.cocycle_is_ratio` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.TemporalFactors` |
| I.06.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ratio_is_cocycle` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.TemporalFactors` |
| I.06.T04 | `PhaseOne.composable_ratio` | `PhaseOne.FoundationGeneral` |
| I.06.T04 | `PhaseOne.generator_independent_of_start` | `PhaseOne.FoundationGeneral` |
| I.06.T04 | `PhaseOne.CoverageFoundations.composable_not_differentiable` | `PhaseOne.CoverageFoundations` |
| I.06.T04 | `PhaseOne.CoverageFoundations.propagator_derivative` | `PhaseOne.CoverageFoundations` |
| I.06.T04 | `PhaseOne.CoverageFoundationsFurther.generator_of_two_way_family_independent_of_start` | `PhaseOne.CoverageFoundationsFurther` |
| I.06.T04 | `PhaseOne.CoverageFoundationsFurther.generator_of_frames_independent_of_start` | `PhaseOne.CoverageFoundationsFurther` |
| I.06.T04 | `PhaseOne.CoverageFoundationsCompletion.generator_on_vectors_independent_of_start` | `PhaseOne.CoverageFoundationsCompletion` |
| I.06.T05 | `AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.06.T05 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.quotient_dynamics_family` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.06.T05 | `AbstractPhysics.AbstractStructure.Representation.factor_unique` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| I.06.T05 | `PhaseOne.reduced_family_composes` | `PhaseOne.FurtherParts` |
| I.06.T06 | `AbstractPhysics.SpacetimeAndScaleGeometry.Deformation.relabelled_composition` | `AbstractPhysics.SpacetimeAndScaleGeometry.Deformation.RelabelledTransformations` |
| I.07.T01 | `PhaseOne.index_fibre_exchange` | `PhaseOne.FoundationGeneral` |
| I.07.T01 | `PhaseOne.index_fibre_commute` | `PhaseOne.FoundationGeneral` |
| I.07.T01 | `PhaseOne.index_fibre_need_not_commute` | `PhaseOne.FoundationGeneral` |
| I.07.T01 | `PhaseOne.CoverageFoundationsFurther.index_fibre_semidirect` | `PhaseOne.CoverageFoundationsFurther` |
| I.07.T01 | `PhaseOne.CoverageFoundationsFurther.index_fibre_commute_iff` | `PhaseOne.CoverageFoundationsFurther` |
| I.07.T01 | `PhaseOne.CoverageFoundationsCompletion.index_fibre_exchange_types` | `PhaseOne.CoverageFoundationsCompletion` |
| I.07.T01 | `PhaseOne.CoverageFoundationsCompletion.index_fibre_semidirect_types` | `PhaseOne.CoverageFoundationsCompletion` |
| I.07.T01 | `PhaseOne.CoverageFoundationsCompletion.index_fibre_commute_iff_types` | `PhaseOne.CoverageFoundationsCompletion` |
| I.07.D02 | `PhaseOne.CoverageFoundations.conserved_iff_generator` | `PhaseOne.CoverageFoundations` |
| I.07.X01 | `PhaseOne.conserved_by_sum_not_by_parts` | `PhaseOne.FoundationGeneral` |
| I.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.product_group_forces_commuting` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution` |
| I.07.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.factorization_forces_commuting` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution` |
| I.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.form_identity` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| I.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_unique` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| I.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.operator_of_sum` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.OperatorOfSum` |
| I.07.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.H_selfadjoint` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator` |
| I.07.C01 | `Entities.FieldTheory.form_norms_equivalent` | `Entities.FieldTheory` |
| I.07.C01 | `PhaseOne.CoverageQuantumFurther.form_norms_comparable` | `PhaseOne.CoverageQuantumFurther` |
| I.07.C01 | `PhaseOne.CoverageQuantumFurther.new_form_space_complete` | `PhaseOne.CoverageQuantumFurther` |
| I.07.C01 | `PhaseOne.CoverageQuantumFurther.ham_of_sum_nonneg` | `PhaseOne.CoverageQuantumFurther` |
| I.07.T03 | `AbstractPhysics.AbstractStructure.Dynamics.source_conserved` | `AbstractPhysics.AbstractStructure.Dynamics.FieldIdentities` |
| I.07.T03 | `AbstractPhysics.AbstractStructure.Dynamics.potential_closed` | `AbstractPhysics.AbstractStructure.Dynamics.FieldIdentities` |
| I.08.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.response_factors_iff` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionOfVariations` |
| I.08.X01 | `PhaseOne.reading_not_injective` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.calibrated_reading_unit_free` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.ratio_depends_on_zero` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.ratio_not_shift_invariant` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.affine_reading_invariant` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.power_law_constant` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.power_law_constant_rpow` | `PhaseOne.JointLabels` |
| I.08.T02 | `PhaseOne.conversion_constants_compose` | `PhaseOne.JointLabels` |
| I.08.D03 | `PhaseOne.CoverageFoundations.packet_acceleration` | `PhaseOne.CoverageFoundations` |
| I.08.D03 | `PhaseOne.CoverageFoundations.packet_acceleration_at_rest` | `PhaseOne.CoverageFoundations` |
| I.08.D03 | `PhaseOne.CoverageFoundationsFurther.radial_rate_derivative_at_rest` | `PhaseOne.CoverageFoundationsFurther` |
| I.08.D03 | `PhaseOne.CoverageFoundationsFurther.packet_acceleration_at_rest_radial` | `PhaseOne.CoverageFoundationsFurther` |
| I.08.D03 | `PhaseOne.CoverageCorrespondencesFurther.radial_relation_gradient` | `PhaseOne.CoverageCorrespondencesFurther` |
| I.08.D03 | `PhaseOne.CoverageCorrespondencesCompletion.radial_profile_rate_zero_at_rest` | `PhaseOne.CoverageCorrespondencesCompletion` |
| I.08.D03 | `PhaseOne.CoverageCorrespondencesCompletion.radial_relation_gradient_of_differentiable` | `PhaseOne.CoverageCorrespondencesCompletion` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_from_readings` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_of_place` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_below` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap_tends_to_zero` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_energy_with_reference` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.mass_difference_preserved` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_of_place_space` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap_space` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.C01 | `PhaseOne.sqrt_branch_along_unit` | `PhaseOne.FurtherParts` |
| I.08.C01 | `PhaseOne.norm_sq_along_unit` | `PhaseOne.FurtherParts` |
| I.08.C01 | `PhaseOne.CoverageCorrespondences.sqrt_branch_rate_derivative_at_rest` | `PhaseOne.CoverageCorrespondences` |
| I.08.C01 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_branch_mass` | `PhaseOne.CoverageCorrespondencesFurther` |
| I.08.C01 | `PhaseOne.CoverageCorrespondencesFurther.sqrt_branch_rate_norm_tends_to_bound` | `PhaseOne.CoverageCorrespondencesFurther` |
| I.08.C01 | `PhaseOne.CoverageFoundationsCompletion.sqrt_branch_rate_norm_lt` | `PhaseOne.CoverageFoundationsCompletion` |
| I.08.X02 | `AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_level_carries_no_mass` | `AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout` |
| I.08.X02 | `PhaseOne.quadratic_branch_along_unit` | `PhaseOne.FurtherParts` |
| I.08.X02 | `PhaseOne.norm_sq_along_unit` | `PhaseOne.FurtherParts` |
| I.08.X02 | `PhaseOne.CoverageCorrespondencesFurther.quadratic_branch_any_dimension` | `PhaseOne.CoverageCorrespondencesFurther` |
| I.08.X02 | `PhaseOne.CoverageFoundationsCompletion.quadratic_branch_rest_energy_levels` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.X01 | `AbstractPhysics.Unification.FurtherStatements.no_dimension_selected` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.09.X01 | `AbstractPhysics.Unification.FurtherStatements.no_dimension_selected_dim` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.09.X01 | `PhaseOne.CoverageFoundationsCompletion.solution_projector_second_form` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.C01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.theorem_T_finrank` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.X02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.lexicographic_cone` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DirectionsAndCentralElements` |
| I.09.X02 | `PhaseOne.CoverageFoundationsFurther.orthant_closed_pointed_not_total` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.additive_reading_is_log` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.calibration_unique_up_to_scale` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.C02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.theorem_X` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.C02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.cross_equivariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.C02 | `AbstractPhysics.Unification.FurtherStatements.cross_alternating_nonzero` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.09.X03 | `AbstractPhysics.Unification.FurtherStatements.odd_bilinear_is_zero` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.09.X03 | `PhaseOne.CoverageFoundationsFurther.bivector_operation_exists` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.X03 | `PhaseOne.CoverageFoundationsCompletion.equivariant_under_reflections_is_zero` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.C03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.theorem_S_irreducible` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.aggregate_positive_iff` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CompositeComparisons` |
| I.09.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.aggregate_factor_exists` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CompositeComparisons` |
| I.09.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.model_inverse` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ModelGeometry` |
| I.09.T02 | `PhaseOne.aggregate_posSemidef` | `PhaseOne.FurtherParts` |
| I.09.T02 | `PhaseOne.CoverageFoundations.transpose_kernel_trivial_iff_columns_span` | `PhaseOne.CoverageFoundations` |
| I.09.T02 | `PhaseOne.CoverageFoundations.aggregate_positive_iff_columns_span` | `PhaseOne.CoverageFoundations` |
| I.09.T02 | `PhaseOne.CoverageFoundations.model_readings_inverted` | `PhaseOne.CoverageFoundations` |
| I.09.T02 | `PhaseOne.CoverageFoundations.model_reading_not_positive` | `PhaseOne.CoverageFoundations` |
| I.09.T02 | `PhaseOne.CoverageFoundations.scale_acts_alone` | `PhaseOne.CoverageFoundations` |
| I.09.T02 | `PhaseOne.CoverageFoundationsFurther.shifted_posSemidef_iff_eigenvalues` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.complex_aggregate_posSemidef` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.complex_aggregate_posDef_iff_columns_span` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.complex_aggregate_factor_exists` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.model_form_complex` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.model_readings_inverted_complex` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.shifted_posSemidef_iff_eigenvalues_general` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.T02 | `PhaseOne.CoverageFoundationsCompletion.scale_acts_alone_complex` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.model_domain_two` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ModelGeometry` |
| I.09.P01 | `PhaseOne.CoverageFoundations.model_eigenvalues_two` | `PhaseOne.CoverageFoundations` |
| I.09.P01 | `PhaseOne.CoverageFoundationsFurther.model_eigenvalues_two_complex` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.P01 | `PhaseOne.CoverageFoundationsFurther.traceless_selfAdjoint_two_form` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.P01 | `PhaseOne.CoverageFoundationsFurther.model_posSemidef_two_iff` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.P01 | `PhaseOne.CoverageFoundationsFurther.model_domain_three_not_ball` | `PhaseOne.CoverageFoundationsFurther` |
| I.09.P01 | `PhaseOne.CoverageFoundationsCompletion.shifted_posDef_iff_eigenvalues_general` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P01 | `PhaseOne.CoverageFoundationsCompletion.model_domain_two_matrix` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P01 | `PhaseOne.CoverageFoundationsCompletion.model_domain_three_not_any_ball` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P01 | `PhaseOne.CoverageFoundationsRemainder.model_domain_three_not_any_complex_ball` | `PhaseOne.CoverageFoundationsRemainder` |
| I.09.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.common_generation` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.09.P02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.cross_equivariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.P02 | `AbstractPhysics.AbstractStructure.Action.dirMatrix_bracket` | `AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin` |
| I.09.P02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.theorem_S_irreducible` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.SelectionTheorems` |
| I.09.P02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.central_element_is_scalar` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DirectionsAndCentralElements` |
| I.09.P02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.central_selfadjoint_real` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.DirectionsAndCentralElements` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.history_half_line` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.dirMatrix_selfAdjoint_traceless` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.traceless_selfAdjoint_is_direction` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.directions_dimension_three` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.directions_inner_product` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.bracket_operation_on_directions` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.bracket_operation_equivariant` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.cross_product_meets_hypothesis_X` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.direction_matrices_irreducible` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.block_central_direction` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsCompletion.block_reading_recovered` | `PhaseOne.CoverageFoundationsCompletion` |
| I.09.P02 | `PhaseOne.CoverageFoundationsRemainder.axis_angle_conjugation_is_rotation` | `PhaseOne.CoverageFoundationsRemainder` |
| I.09.P02 | `PhaseOne.CoverageClosing.rotation_has_axis` | `PhaseOne.CoverageClosing` |
| I.09.P02 | `PhaseOne.CoverageClosing.rotation_has_axis_and_angle` | `PhaseOne.CoverageClosing` |
| I.09.P02 | `PhaseOne.CoverageClosing.every_rotation_is_conjugation` | `PhaseOne.CoverageClosing` |
| I.10.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.effective_metric_on_graph` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| I.10.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.reduced_metric` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ForwardReduction` |
| I.10.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.effective_dual_vector_on_graph` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ConservationLaw` |
| I.10.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.time_dependent_configuration` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CompositeComparisons` |
| I.10.T02 | `PhaseOne.CoverageFoundationsCompletion.trace_sq_traceless_plus_central` | `PhaseOne.CoverageFoundationsCompletion` |
| I.10.T02 | `PhaseOne.CoverageFoundationsCompletion.displacement_components` | `PhaseOne.CoverageFoundationsCompletion` |
| I.10.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.restriction_is_not_average` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| I.10.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.average_equals_restriction_iff` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| I.10.X01 | `AbstractPhysics.Unification.FurtherStatements.three_slices` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.10.X01 | `PhaseOne.CoverageFoundationsCompletion.average_of_slices_is_slice` | `PhaseOne.CoverageFoundationsCompletion` |
| I.10.P01 | `AbstractPhysics.Unification.FurtherStatements.scale_measure_invariant` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.10.P01 | `AbstractPhysics.Unification.FurtherStatements.scale_average_numbers` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.10.P01 | `PhaseOne.CoverageFoundations.scale_measure_invariant_decreasing` | `PhaseOne.CoverageFoundations` |
| I.10.P01 | `PhaseOne.CoverageFoundationsFurther.scale_measure_invariant_general` | `PhaseOne.CoverageFoundationsFurther` |
| I.10.P01 | `PhaseOne.CoverageFoundationsCompletion.sqrt_scale_coefficient` | `PhaseOne.CoverageFoundationsCompletion` |
| I.10.P01 | `PhaseOne.CoverageFoundationsCompletion.scale_average_invariant_value` | `PhaseOne.CoverageFoundationsCompletion` |
| I.10.T04 | `AbstractPhysics.AbstractStructure.Action.pairing_scales` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.10.T04 | `AbstractPhysics.AbstractStructure.Action.isometry_of_opposite_weights` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.10.T04 | `AbstractPhysics.AbstractStructure.Action.opposite_weights_of_isometry` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.10.T04 | `AbstractPhysics.AbstractStructure.Action.opposite_weights_of_isometry_on` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.11.T01 | `AbstractPhysics.AbstractStructure.Action.direction_gap` | `AbstractPhysics.AbstractStructure.Action.ScaleGeneration` |
| I.11.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.effective_metric_on_graph` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| I.11.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.reduced_metric` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ForwardReduction` |
| I.11.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.right_inverse_of_lift` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.11.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.lifts_differ_off_the_slice` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.11.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.lift_recovers_metric` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.LiftFromDeformation` |
| I.11.T03 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.lift_not_unique` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.LiftFromDeformation` |
| I.11.T03 | `PhaseOne.CoverageFoundationsFurther.distinct_families_distinct_lifts` | `PhaseOne.CoverageFoundationsFurther` |
| I.11.T03 | `PhaseOne.CoverageFoundationsCompletion.lift_recovers_metric_any_root` | `PhaseOne.CoverageFoundationsCompletion` |
| I.11.X01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.lifts_differ_off_the_slice` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.11.X01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.right_inverse_of_lift` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.11.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.interpolation_weight` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| I.11.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.interpolation_positive` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| I.11.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.interpolation_slices` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults` |
| I.11.T04 | `PhaseOne.CoverageFoundations.interpolated_metric_positive` | `PhaseOne.CoverageFoundations` |
| I.11.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.effective_metric_on_graph` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| I.12.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_unit_product` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| I.12.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.closure_gives_K` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| I.12.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.collinear_group` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| I.12.C01 | `AbstractPhysics.SpacetimePhysics.Kinematics.reciprocity_gives_equal_diagonal` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| I.12.C01 | `PhaseOne.CoverageFoundations.collinear_member_form` | `PhaseOne.CoverageFoundations` |
| I.12.T01 | `AbstractPhysics.SpacetimePhysics.Kinematics.generator_form` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| I.12.T01 | `AbstractPhysics.SpacetimePhysics.Kinematics.generator_square` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| I.12.T01 | `PhaseOne.CoverageFoundations.reflection_is_opposite_parameter` | `PhaseOne.CoverageFoundations` |
| I.12.T01 | `PhaseOne.CoverageFoundations.generator_odd_under_reflection` | `PhaseOne.CoverageFoundations` |
| I.12.C02 | `AbstractPhysics.SpacetimePhysics.Kinematics.characteristic_constant` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| I.12.C02 | `AbstractPhysics.SpacetimePhysics.Kinematics.hyp_add` | `AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix` |
| I.12.C02 | `PhaseOne.CoverageFoundations.exp_neg_smul_mul_of_sq_eq_one` | `PhaseOne.CoverageFoundations` |
| I.12.C02 | `PhaseOne.CoverageFoundations.exp_smul_of_sq_eq_one` | `PhaseOne.CoverageFoundations` |
| I.12.C02 | `PhaseOne.CoverageFoundations.hyperbolic_members_are_exponentials` | `PhaseOne.CoverageFoundations` |
| I.12.C02 | `PhaseOne.CoverageFoundationsFurther.one_parameter_group_eq_exp` | `PhaseOne.CoverageFoundationsFurther` |
| I.12.C02 | `PhaseOne.CoverageFoundationsFurther.hyperbolic_group_members` | `PhaseOne.CoverageFoundationsFurther` |
| I.12.C02 | `PhaseOne.CoverageFoundationsFurther.hyperbolic_members_negative_entries` | `PhaseOne.CoverageFoundationsFurther` |
| I.12.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.event_interval_invariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| I.12.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.dispersion_invariant` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| I.12.T02 | `AbstractPhysics.SpacetimePhysics.Kinematics.spectral_invariant` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| I.12.T02 | `PhaseOne.hyperbolic_phase_kept` | `PhaseOne.FurtherParts` |
| I.12.C03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.conservation_iff_matching` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ConservationLaw` |
| I.12.C03 | `AbstractPhysics.SpacetimePhysics.Kinematics.temporal_law_matched_modes` | `AbstractPhysics.SpacetimePhysics.Kinematics.ReciprocityAndCollinearGroup` |
| I.12.C03 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.time_frequency_difference` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonModel` |
| I.12.C03 | `PhaseOne.CoverageFoundations.matching_cross_multiplied` | `PhaseOne.CoverageFoundations` |
| I.12.C03 | `PhaseOne.CoverageFoundationsFurther.matching_readings_from_map` | `PhaseOne.CoverageFoundationsFurther` |
| I.12.C03 | `PhaseOne.CoverageFoundationsFurther.matching_unit_directions` | `PhaseOne.CoverageFoundationsFurther` |
| I.12.C03 | `PhaseOne.CoverageFoundationsFurther.matching_from_map_iff` | `PhaseOne.CoverageFoundationsFurther` |
| I.12.C03 | `PhaseOne.CoverageFoundationsCompletion.matching_ratio_form` | `PhaseOne.CoverageFoundationsCompletion` |
| I.12.C03 | `PhaseOne.CoverageFoundationsCompletion.matching_ratios_from_map_iff` | `PhaseOne.CoverageFoundationsCompletion` |
| I.12.T03 | `AbstractPhysics.AbstractStructure.Variation.transport_compose` | `AbstractPhysics.AbstractStructure.Variation.ScaleCompatibility` |
| I.12.T03 | `AbstractPhysics.AbstractStructure.Variation.transport_compatible` | `AbstractPhysics.AbstractStructure.Variation.ScaleCompatibility` |
| I.12.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.second_bianchi_normal` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| I.12.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.contracted_bianchi` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| I.12.T04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.contracted_bianchi_normal` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| I.12.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.conservation_iff_constant` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| I.12.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.constant_on_preconnected` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| I.12.C04 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.field_equation` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.FocusingAndFieldEquation` |
| I.12.C04 | `PhaseOne.CoverageFoundations.zero_gradient_locally_constant` | `PhaseOne.CoverageFoundations` |
| I.12.C04 | `PhaseOne.CoverageFoundationsCompletion.contraction_of_scalar_times_metric` | `PhaseOne.CoverageFoundationsCompletion` |
| I.12.C05 | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.dust_motion` | `AbstractPhysics.SpacetimePhysics.GravitationalPhenomena.ConditionalFieldEquation` |
| I.12.C05 | `PhaseOne.dust_motion_iff` | `PhaseOne.FurtherParts` |
| I.12.C05 | `PhaseOne.CoverageFoundations.normalized_velocity_orthogonal` | `PhaseOne.CoverageFoundations` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.map_star` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_sum_sum` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.gram_nonneg` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_mean_orthogonal` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_mean_identical` | `AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.core` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_conj` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| I.13.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_self_im` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| I.13.T02 | `AbstractPhysics.AbstractStructure.Statistics.State.centred_mean_tendsto_iff` | `AbstractPhysics.AbstractStructure.Statistics.Concentration` |
| I.13.T02 | `AbstractPhysics.AbstractStructure.Statistics.State.centred_mean_sq` | `AbstractPhysics.AbstractStructure.Statistics.Concentration` |
| I.13.T02 | `AbstractPhysics.AbstractStructure.Statistics.State.centred_mean_sq_re` | `AbstractPhysics.AbstractStructure.Statistics.Concentration` |
| I.13.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.statistical_generation` | `AbstractPhysics.AbstractStructure.Statistics.StatisticalGeneration` |
| I.13.T03 | `AbstractPhysics.AbstractStructure.Statistics.State.derivative_tilt` | `AbstractPhysics.AbstractStructure.Statistics.StatisticalGeneration` |
| I.13.T04 | `PhaseOne.normalized_weight_integral` | `PhaseOne.IntegralDomains` |
| I.13.T04 | `PhaseOne.correlation_integrable` | `PhaseOne.IntegralDomains` |
| I.13.T04 | `PhaseOne.gaussian_weight_integrable_iff` | `PhaseOne.IntegralDomains` |
| I.13.T04 | `PhaseOne.constant_weight_not_integrable` | `PhaseOne.IntegralDomains` |
| I.13.T04 | `PhaseOne.continuous_weight_integrable_on_box` | `PhaseOne.IntegralDomains` |
| I.13.T04 | `PhaseOne.mean_may_not_exist` | `PhaseOne.IntegralDomains` |
| I.13.T04 | `PhaseOne.CoverageFoundationsCompletion.normalized_weight_state_iff` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.T04 | `PhaseOne.CoverageFoundationsCompletion.continuous_weight_integrable_on_closed_box` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.T04 | `PhaseOne.CoverageFoundationsRemainder.covariance_exists_of_measurable` | `PhaseOne.CoverageFoundationsRemainder` |
| I.13.X01 | `PhaseOne.entropy_uniform_box` | `PhaseOne.IntegralDomains` |
| I.13.X01 | `PhaseOne.CoverageFoundationsRemainder.density_without_finite_entropy` | `PhaseOne.CoverageFoundationsRemainder` |
| I.13.P01 | `AbstractPhysics.Unification.FurtherStatements.multiplication_no_eigenfunction_of_null_levels` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.13.P01 | `PhaseOne.CoverageQuantumFurther.dispersion_level_set_null` | `PhaseOne.CoverageQuantumFurther` |
| I.13.P01 | `PhaseOne.CoverageFoundationsCompletion.boltzmann_multiplier_level_set_null` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.P01 | `PhaseOne.CoverageFoundationsCompletion.boltzmann_multiplier_no_eigenfunction` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.T05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_maximizes_entropy` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.GibbsMaximum` |
| I.13.T05 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_maximizer_unique` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.GibbsMaximum` |
| I.13.T05 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.gibbs_minimizes_general` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.FreeEnergyMinimum` |
| I.13.T05 | `AbstractPhysics.Unification.FurtherStatements.reservoir_gibbs_inequality` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.13.T05 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.mean_energy_strictAnti` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| I.13.T05 | `AbstractPhysics.ClassicalPhysics.Thermodynamics.beta_of_mean_energy` | `AbstractPhysics.ClassicalPhysics.Thermodynamics.ThermalReadings` |
| I.13.T05 | `AbstractPhysics.AbstractStructure.Statistics.finite_levels_assembled` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| I.13.T05 | `PhaseOne.CoverageFoundationsFurther.gibbs_free_energy_at_weights` | `PhaseOne.CoverageFoundationsFurther` |
| I.13.T05 | `PhaseOne.CoverageClassical.gibbs_maximizer_unique_with_zeros` | `PhaseOne.CoverageClassical` |
| I.13.T05 | `PhaseOne.CoverageClassical.existsUnique_beta_of_mean_energy` | `PhaseOne.CoverageClassical` |
| I.13.T05 | `PhaseOne.CoverageFoundationsCompletion.mean_energy_strictly_between` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.T05 | `PhaseOne.CoverageFoundationsCompletion.mean_energy_tendsto_least` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.T05 | `PhaseOne.CoverageFoundationsCompletion.mean_energy_tendsto_greatest` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.T06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.partition_deriv` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.PartitionDerivatives` |
| I.13.T06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.mean_energy_from_log_partition` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.PartitionDerivatives` |
| I.13.T06 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.variance_from_mean_energy` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.PartitionDerivatives` |
| I.13.T06 | `AbstractPhysics.AbstractStructure.Statistics.moment_deriv` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| I.13.T06 | `AbstractPhysics.AbstractStructure.Statistics.finite_levels_assembled` | `AbstractPhysics.AbstractStructure.Statistics.LevelMoments` |
| I.13.T06 | `PhaseOne.log_partition_second_derivative` | `PhaseOne.FurtherParts` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_eq_zero_iff` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reduced_kernel_detailed_balance` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.reduced_kernel_grand_balance` | `AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ChemicalPotential` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_rate` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.split` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.gibbs_ratio` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.positivity_kept_forward` | `AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses` |
| I.13.C01 | `PhaseOne.CoverageFoundations.entropy_heat_balance_rate` | `PhaseOne.CoverageFoundations` |
| I.13.C01 | `PhaseOne.CoverageFoundations.entropy_heat_balance_nonneg` | `PhaseOne.CoverageFoundations` |
| I.13.C01 | `PhaseOne.CoverageFoundations.gibbs_weights_brackets_vanish` | `PhaseOne.CoverageFoundations` |
| I.13.C01 | `PhaseOne.CoverageFoundations.production_zero_iff_gibbs` | `PhaseOne.CoverageFoundations` |
| I.13.C01 | `PhaseOne.CoverageClassical.entropy_production_displayed_form` | `PhaseOne.CoverageClassical` |
| I.13.C01 | `PhaseOne.CoverageClassicalFurther.detailed_balance_log_form` | `PhaseOne.CoverageClassicalFurther` |
| I.13.C01 | `PhaseOne.CoverageFoundationsCompletion.isolated_level_further_equality` | `PhaseOne.CoverageFoundationsCompletion` |
| I.13.C01 | `PhaseOne.CoverageClassicalCompletion.weights_stay_nonneg` | `PhaseOne.CoverageClassicalCompletion` |
| I.13.C01 | `PhaseOne.CoverageClassicalCompletion.weights_positive_after_start` | `PhaseOne.CoverageClassicalCompletion` |
| I.14.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.mean_eq_inner` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| I.14.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.inner_toHilbert` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| I.14.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.norm_omega` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| I.14.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.denseRange_toHilbert` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| I.14.T01 | `AbstractPhysics.AbstractStructure.Statistics.State.inner_mul_left` | `AbstractPhysics.AbstractStructure.Statistics.HilbertSpaceOfAState` |
| I.14.T02 | `PhaseOne.joint_projection_idem` | `PhaseOne.JointLabels` |
| I.14.T02 | `PhaseOne.joint_projection_orthogonal` | `PhaseOne.JointLabels` |
| I.14.T02 | `PhaseOne.joint_projection_sum` | `PhaseOne.JointLabels` |
| I.14.T02 | `PhaseOne.joint_projection_reads_first` | `PhaseOne.JointLabels` |
| I.14.T02 | `PhaseOne.joint_projection_reads_second` | `PhaseOne.JointLabels` |
| I.14.T02 | `PhaseOne.CoverageFoundations.commutes_with_projections` | `PhaseOne.CoverageFoundations` |
| I.14.T02 | `PhaseOne.CoverageFoundations.projections_commute_iff_operators_commute` | `PhaseOne.CoverageFoundations` |
| I.14.T03 | `PhaseOne.joint_projection_reads_product` | `PhaseOne.JointLabels` |
| I.14.T03 | `PhaseOne.sharp_reading` | `PhaseOne.JointLabels` |
| I.14.T03 | `PhaseOne.joint_selection_rule` | `PhaseOne.JointLabels` |
| I.14.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.selection_rule` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| I.14.T03 | `PhaseOne.joint_weight_conserved` | `PhaseOne.JointLabels` |
| I.14.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.label_kept` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| I.14.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.complete_label_names_state_up_to_phase` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| I.14.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.sector_weights_determine_expectation` | `AbstractPhysics.AbstractStructure.QuantumTheory.Labels` |
| I.14.T03 | `PhaseOne.joint_projection_reads_first` | `PhaseOne.JointLabels` |
| I.14.T03 | `PhaseOne.joint_projection_reads_second` | `PhaseOne.JointLabels` |
| I.14.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.outcome_weight_nonneg` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.14.T03 | `PhaseOne.CoverageFoundations.commutes_with_projections` | `PhaseOne.CoverageFoundations` |
| I.14.T03 | `PhaseOne.CoverageFoundationsFurther.joint_weights_sum` | `PhaseOne.CoverageFoundationsFurther` |
| I.14.T03 | `PhaseOne.CoverageFoundationsFurther.joint_weights_read_polynomials` | `PhaseOne.CoverageFoundationsFurther` |
| I.14.T03 | `PhaseOne.CoverageFoundationsFurther.sharp_reading_no_spread` | `PhaseOne.CoverageFoundationsFurther` |
| I.14.T03 | `PhaseOne.CoverageFoundationsFurther.commutes_with_joint_projection` | `PhaseOne.CoverageFoundationsFurther` |
| I.14.T03 | `PhaseOne.CoverageQuantum.joint_projection_selfadjoint` | `PhaseOne.CoverageQuantum` |
| I.14.T03 | `PhaseOne.CoverageQuantumFurther.joint_eigenspace_is_range` | `PhaseOne.CoverageQuantumFurther` |
| I.14.T03 | `PhaseOne.joint_projection_idem` | `PhaseOne.JointLabels` |
| I.14.X01 | `PhaseOne.noncommuting_with_joint_label` | `PhaseOne.JointLabels` |
| I.14.X01 | `PhaseOne.CoverageFoundationsFurther.commute_of_common_eigenvectors_span` | `PhaseOne.CoverageFoundationsFurther` |
| I.14.X01 | `PhaseOne.CoverageFoundationsFurther.no_common_eigenvector_of_directions` | `PhaseOne.CoverageFoundationsFurther` |
| I.14.T04 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.multiplication_no_eigenfunction` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| I.14.T04 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.multiplication_ae` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| I.14.T04 | `PhaseOne.CoverageFoundations.weights_of_sets` | `PhaseOne.CoverageFoundations` |
| I.14.X02 | `AbstractPhysics.Unification.FurtherStatements.min_zero_eigenfunction` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.14.X02 | `AbstractPhysics.Unification.FurtherStatements.min_zero_no_other_value` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.14.X02 | `AbstractPhysics.Unification.FurtherStatements.min_zero_eigen_support` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.14.X02 | `PhaseOne.CoverageFoundationsCompletion.min_zero_infinite_multiplicity` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.X02 | `PhaseOne.CoverageFoundationsRemainder.min_zero_multiplicity_in_L2` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X02 | `PhaseOne.CoverageFoundationsRemainder.min_zero_weight_of_level_zero` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.mixed_iff_partial_weight` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| I.14.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.atomic_weights_le` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| I.14.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.all_weight_iff` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| I.14.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.no_weight_iff` | `AbstractPhysics.AbstractStructure.QuantumTheory.SpectralCriteria` |
| I.14.T05 | `PhaseOne.CoverageFoundationsCompletion.energy_type_criteria` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.T05 | `PhaseOne.CoverageFoundationsCompletion.zero_energy_pure_point` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.T05 | `PhaseOne.CoverageFoundationsCompletion.no_eigenvector_continuous_type` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.T05 | `PhaseOne.CoverageFoundationsCompletion.scalar_scale_action_commutes` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.T05 | `PhaseOne.CoverageFoundationsRemainder.multiplicationDomain` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.T05 | `PhaseOne.CoverageFoundationsRemainder.multiplicationOperator` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.T05 | `PhaseOne.CoverageFoundationsRemainder.multiplication_by_coordinate_continuous_type` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.T05 | `PhaseOne.CoverageFoundationsRemainder.multiplication_by_min_zero_mixed_type` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.T05 | `PhaseOne.CoverageClosing.multiplicationPMap` | `PhaseOne.CoverageClosing` |
| I.14.T05 | `PhaseOne.CoverageClosing.multiplication_domain_dense` | `PhaseOne.CoverageClosing` |
| I.14.T05 | `PhaseOne.CoverageClosing.multiplication_isSelfAdjoint` | `PhaseOne.CoverageClosing` |
| I.14.T05 | `PhaseOne.CoverageClosing.coordinate_and_min_zero_multiplications_selfAdjoint` | `PhaseOne.CoverageClosing` |
| I.14.T06 | `PhaseOne.label_of_block` | `PhaseOne.JointLabels` |
| I.14.X03 | `AbstractPhysics.Unification.FurtherStatements.quadInv_symmetric` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.14.X03 | `AbstractPhysics.Unification.FurtherStatements.quadInv_mixed` | `AbstractPhysics.Unification.FurtherStatements.RemainingStatements` |
| I.14.X03 | `PhaseOne.CoverageFoundationsCompletion.spin_product_is_exchange` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.X03 | `PhaseOne.CoverageFoundationsCompletion.exchange_commutes_with_quadInv` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.X03 | `PhaseOne.CoverageFoundationsCompletion.exchange_separates_copies` | `PhaseOne.CoverageFoundationsCompletion` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.siteSpin` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.totalSpin` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.total_spin_square_is_quadInv` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.total_spin_commutes_with_permutations` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.mixed_block_is_two_copies` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.built_from_action_acts_on_carrier` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageFoundationsRemainder.invariant_does_not_separate_copies` | `PhaseOne.CoverageFoundationsRemainder` |
| I.14.X03 | `PhaseOne.CoverageClosing.invariantBlock` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.mixedPart` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.mem_invariantBlock_three_quarters` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.symmetric_block_dimension` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.mixed_block_dimension` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.mixed_part_plus_dimension` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.mixed_part_minus_dimension` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.exchangeDifference` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.copies_carry_same_action` | `PhaseOne.CoverageClosing` |
| I.14.X03 | `PhaseOne.CoverageClosing.no_line_kept_in_mixed_block` | `PhaseOne.CoverageClosing` |
| I.15.D01 | `PhaseOne.CoverageFoundations.effect_le_one` | `PhaseOne.CoverageFoundations` |
| I.15.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.effect_weight_nonneg` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.effect_weight_nonneg_general` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.outcome_weight_nonneg` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.outcome_weights_sum` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T01 | `AbstractPhysics.AbstractStructure.QuantumTheory.complete_projections_orthogonal` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T01 | `PhaseOne.effect_weight_cyclic` | `PhaseOne.FurtherParts` |
| I.15.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.frequency_mean_square` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| I.15.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.frequency_mean_square_div` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| I.15.T02 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.wrong_frequency_weight` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.FrequenciesAndContinuousLabels` |
| I.15.T02 | `PhaseOne.CoverageQuantumCompletion.projection_parts` | `PhaseOne.CoverageQuantumCompletion` |
| I.15.T02 | `PhaseOne.CoverageQuantumCompletion.productVector_eq_sum_sectors` | `PhaseOne.CoverageQuantumCompletion` |
| I.15.T02 | `PhaseOne.CoverageQuantumCompletion.actOnCopy_sectorVector` | `PhaseOne.CoverageQuantumCompletion` |
| I.15.T02 | `PhaseOne.CoverageQuantumCompletion.frequency_deviation_norm` | `PhaseOne.CoverageQuantumCompletion` |
| I.15.T02 | `PhaseOne.CoverageQuantumCompletion.wrong_frequency_part_norm` | `PhaseOne.CoverageQuantumCompletion` |
| I.15.T02 | `PhaseOne.CoverageFoundationsCompletion.frequency_operator_norm_sq` | `PhaseOne.CoverageFoundationsCompletion` |
| I.15.T02 | `PhaseOne.CoverageFoundationsCompletion.wrong_frequency_part_norm_sq` | `PhaseOne.CoverageFoundationsCompletion` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.normalized_update_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_repeats` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_excludes` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.nonselective_update_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.projection_update_trace` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T03 | `AbstractPhysics.AbstractStructure.QuantumTheory.complete_projections_orthogonal` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.T03 | `PhaseOne.normalized_update_repeats_excludes` | `PhaseOne.FurtherParts` |
| I.15.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.kraus_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.kraus_trace_preserved` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.weights_fix_effect` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.C01 | `AbstractPhysics.AbstractStructure.QuantumTheory.update_unique` | `AbstractPhysics.AbstractStructure.QuantumTheory.Measurement` |
| I.15.C01 | `PhaseOne.update_unique_of_states` | `PhaseOne.FurtherParts` |
| I.15.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_local_expectation` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_trace` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_posSemidef` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.partialTrace_product` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.product_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T05 | `AbstractPhysics.AbstractStructure.QuantumTheory.reduced_dynamics_state` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T06 | `AbstractPhysics.AbstractStructure.Statistics.State.cov_eq` | `AbstractPhysics.AbstractStructure.Statistics.Covariance` |
| I.15.T06 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.prodState_cov` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.VectorStates` |
| I.15.T06 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.chsh_square` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| I.15.T06 | `AbstractPhysics.QuantumPhysics.QuantumMechanics.chsh_commuting` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| I.15.T06 | `AbstractPhysics.AbstractStructure.Statistics.State.sq_mean_le` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| I.15.T06 | `AbstractPhysics.AbstractStructure.Statistics.State.chsh_classical` | `AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference` |
| I.15.T06 | `AbstractPhysics.Unification.FurtherStatements.two_pairs_sharp_identity` | `AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals` |
| I.15.T06 | `PhaseOne.CoverageFoundations.chsh_selfAdjoint` | `PhaseOne.CoverageFoundations` |
| I.15.T06 | `PhaseOne.CoverageFoundations.state_selfAdjoint_im` | `PhaseOne.CoverageFoundations` |
| I.15.T06 | `PhaseOne.CoverageFoundations.chsh_expectation_le` | `PhaseOne.CoverageFoundations` |
| I.15.T06 | `PhaseOne.CoverageFoundations.chsh_quantum_bound` | `PhaseOne.CoverageFoundations` |
| I.15.T06 | `PhaseOne.CoverageQuantumFurther.commutator_norm_le_two` | `PhaseOne.CoverageQuantumFurther` |
| I.15.T06 | `PhaseOne.CoverageQuantumFurther.chsh_square_le_eight` | `PhaseOne.CoverageQuantumFurther` |
| I.15.T06 | `PhaseOne.CoverageQuantum.chsh_value_fourteen_fifths` | `PhaseOne.CoverageQuantum` |
| I.15.T06 | `PhaseOne.CoverageFoundationsFurther.chsh_state_value_exceeds_two` | `PhaseOne.CoverageFoundationsFurther` |
| I.15.T06 | `PhaseOne.CoverageFoundationsCompletion.chsh_separate_values` | `PhaseOne.CoverageFoundationsCompletion` |
| I.15.T06 | `PhaseOne.CoverageFoundationsCompletion.chsh_bound_fails_without_selfadjointness` | `PhaseOne.CoverageFoundationsCompletion` |
| I.15.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.product_iff_minors` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T07 | `AbstractPhysics.AbstractStructure.QuantumTheory.separable_partialTranspose` | `AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates` |
| I.15.T08 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.shared_basis_expectation` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.SharedBasis` |
| I.15.X01 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.noncommuting_expectation_example` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.SharedBasis` |
| I.15.X01 | `PhaseOne.CoverageFoundations.spectral_weights_read_polynomials` | `PhaseOne.CoverageFoundations` |
| I.15.X01 | `PhaseOne.CoverageFoundationsFurther.spectral_weights_read_functions` | `PhaseOne.CoverageFoundationsFurther` |
| I.16.T01 | `AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.16.T01 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.quotient_dynamics_family` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CommonGenerationAndQuotients` |
| I.16.T01 | `AbstractPhysics.AbstractStructure.Representation.factor_unique` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| I.16.T01 | `PhaseOne.reduced_family_composes` | `PhaseOne.FurtherParts` |
| I.16.T02 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.no_reduced_evolution_of_distinguishing_pair` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionAndInference` |
| I.16.X01 | `AbstractPhysics.Unification.FurtherStatements.no_induced_evolution` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.16.X02 | `AbstractPhysics.Unification.FurtherStatements.decaying_pair_separates` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.16.X02 | `AbstractPhysics.Unification.FurtherStatements.scale_from_two_readings` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.16.X02 | `PhaseOne.CoverageFoundations.decaying_pair_solution` | `PhaseOne.CoverageFoundations` |
| I.16.X02 | `PhaseOne.CoverageFoundations.decaying_pair_equal_rates` | `PhaseOne.CoverageFoundations` |
| I.16.X02 | `PhaseOne.CoverageFoundationsFurther.decaying_pair_unique` | `PhaseOne.CoverageFoundationsFurther` |
| I.16.X02 | `PhaseOne.CoverageFoundationsCompletion.decaying_pair_difference` | `PhaseOne.CoverageFoundationsCompletion` |
| I.16.X02 | `PhaseOne.CoverageFoundationsCompletion.decaying_pair_difference_equal_rates` | `PhaseOne.CoverageFoundationsCompletion` |
| I.16.X03 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.two_scale_distinguishing_pair` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.StatisticsAcrossScale` |
| I.16.X03 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.two_scale_model_closed_form` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.StatisticsAcrossScale` |
| I.16.T03 | `AbstractPhysics.AbstractStructure.Action.kernel_invariant_iff_projections` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.16.T03 | `PhaseOne.CoverageFoundations.kernel_invariant_on_infinite_ratios` | `PhaseOne.CoverageFoundations` |
| I.16.T03 | `PhaseOne.CoverageFoundations.induced_scale_action_iff_projections` | `PhaseOne.CoverageFoundations` |
| I.16.T03 | `PhaseOne.CoverageCorrespondences.kernel_invariant_iff_projections_linear` | `PhaseOne.CoverageCorrespondences` |
| I.16.T03 | `PhaseOne.CoverageCorrespondences.induced_action_on_readings_iff` | `PhaseOne.CoverageCorrespondences` |
| I.16.T03 | `PhaseOne.CoverageCorrespondences.laurent_module_coefficients_zero_on` | `PhaseOne.CoverageCorrespondences` |
| I.16.X04 | `AbstractPhysics.AbstractStructure.Action.no_quotient_action` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.16.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.response_factors_iff` | `AbstractPhysics.SpacetimeAndScaleGeometry.ScaleGeometry.ReductionOfVariations` |
| I.17.T01 | `AbstractPhysics.AbstractStructure.Composition.whole_action_comp` | `AbstractPhysics.AbstractStructure.Composition.WholeActions` |
| I.17.T01 | `PhaseOne.CoverageFoundations.whole_of_acted_elements` | `PhaseOne.CoverageFoundations` |
| I.17.T02 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_commutes_iff_affine` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| I.17.T02 | `AbstractPhysics.AbstractStructure.Statistics.weighted_mean_affine` | `AbstractPhysics.AbstractStructure.Statistics.WeightedMeans` |
| I.17.T02 | `AbstractPhysics.AbstractStructure.Statistics.weighted_mean_not_square` | `AbstractPhysics.AbstractStructure.Statistics.WeightedMeans` |
| I.17.T02 | `PhaseOne.mean_commutes_all_families_iff_affine` | `PhaseOne.FurtherParts` |
| I.17.T02 | `PhaseOne.CoverageFoundations.mean_commutes_on_convex_iff_affine` | `PhaseOne.CoverageFoundations` |
| I.17.T03 | `AbstractPhysics.Unification.ScaleAndRenormalization.tower_property` | `AbstractPhysics.Unification.ScaleAndRenormalization.AggregationFlow` |
| I.17.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.aggregation_path_consistent` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| I.17.T04 | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.average_equals_restriction_iff` | `AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ReadoutToDeformation` |
| I.17.T05 | `AbstractPhysics.AbstractStructure.Action.kernel_invariant_iff_projections` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.17.T05 | `AbstractPhysics.AbstractStructure.Action.no_quotient_action` | `AbstractPhysics.AbstractStructure.Action.ScalePairings` |
| I.17.T05 | `PhaseOne.CoverageFoundations.kernel_invariant_on_infinite_ratios` | `PhaseOne.CoverageFoundations` |
| I.17.T05 | `PhaseOne.CoverageFoundations.induced_scale_action_iff_projections` | `PhaseOne.CoverageFoundations` |
| I.17.T05 | `PhaseOne.CoverageCorrespondences.induced_action_on_readings_iff` | `PhaseOne.CoverageCorrespondences` |
| I.17.T05 | `PhaseOne.CoverageCorrespondencesFurther.induced_scale_action` | `PhaseOne.CoverageCorrespondencesFurther` |
| I.17.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.two_point_value` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.four_point_value` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixture_two_point` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.two_routes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.C01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixture_summable` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.C01 | `PhaseOne.two_point_value₂` | `PhaseOne.FurtherParts` |
| I.17.C01 | `PhaseOne.CoverageFoundations.mixture_four_point` | `PhaseOne.CoverageFoundations` |
| I.17.C01 | `PhaseOne.CoverageFoundations.mixture_two_point_second` | `PhaseOne.CoverageFoundations` |
| I.17.C01 | `PhaseOne.CoverageFoundations.mixture_four_point_summable` | `PhaseOne.CoverageFoundations` |
| I.17.C01 | `PhaseOne.CoverageFoundations.mixture_four_point_counterexample` | `PhaseOne.CoverageFoundations` |
| I.17.C01 | `PhaseOne.CoverageFoundationsFurther.mixture_four_point_diverges` | `PhaseOne.CoverageFoundationsFurther` |
| I.17.C01 | `PhaseOne.CoverageFoundationsCompletion.mixture_two_point_second_summable` | `PhaseOne.CoverageFoundationsCompletion` |
| I.17.C01 | `PhaseOne.CoverageFoundationsCompletion.mixture_four_point_partial_sums_diverge` | `PhaseOne.CoverageFoundationsCompletion` |
| I.17.C01 | `PhaseOne.CoverageFoundationsRemainder.sectorsFrom` | `PhaseOne.CoverageFoundationsRemainder` |
| I.17.C01 | `PhaseOne.CoverageFoundationsRemainder.mixtureValue` | `PhaseOne.CoverageFoundationsRemainder` |
| I.17.C01 | `PhaseOne.CoverageFoundationsRemainder.mixture_term_two_routes` | `PhaseOne.CoverageFoundationsRemainder` |
| I.17.C01 | `PhaseOne.CoverageFoundationsRemainder.mixture_correlations_two_routes` | `PhaseOne.CoverageFoundationsRemainder` |
| I.17.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixtures_marginals_equal` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixtures_two_point_differ` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations` |
| I.17.X01 | `PhaseOne.ph_eq_one_iff` | `PhaseOne.FurtherParts` |
| I.17.X01 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ph_ne_zero` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts` |
| I.17.X01 | `PhaseOne.mixtures_difference_zero_iff` | `PhaseOne.FurtherParts` |
| I.17.C02 | `AbstractPhysics.AbstractStructure.Statistics.tendsto_mean_square` | `AbstractPhysics.AbstractStructure.Statistics.LogarithmicAndTimeMeans` |
| I.17.C02 | `PhaseOne.dephase_reads_functions` | `PhaseOne.TimeAverage` |
| I.17.C02 | `PhaseOne.statState_reads_functions` | `PhaseOne.TimeAverage` |
| I.17.C02 | `PhaseOne.agree_on_scalar_compressions` | `PhaseOne.TimeAverage` |
| I.17.C02 | `PhaseOne.entropy_max_uniform` | `PhaseOne.TimeAverage` |
| I.17.C02 | `PhaseOne.CoverageFoundationsFurther.state_reads_functions` | `PhaseOne.CoverageFoundationsFurther` |
| I.17.C02 | `PhaseOne.CoverageFoundationsFurther.scalar_compressions_of_agree` | `PhaseOne.CoverageFoundationsFurther` |
| I.17.C02 | `PhaseOne.CoverageCorrespondences.entropy_le_statState` | `PhaseOne.CoverageCorrespondences` |
| I.17.C02 | `PhaseOne.CoverageFoundationsCompletion.time_average_tendsto_dephase` | `PhaseOne.CoverageFoundationsCompletion` |
| I.17.C02 | `PhaseOne.CoverageCorrespondencesCompletion.time_average_tends_to_dephase` | `PhaseOne.CoverageCorrespondencesCompletion` |
| I.17.C02 | `PhaseOne.CoverageCorrespondencesCompletion.spectral_exponential` | `PhaseOne.CoverageCorrespondencesCompletion` |
| I.17.C02 | `PhaseOne.CoverageFoundationsFurther.spectral_weights_read_functions` | `PhaseOne.CoverageFoundationsFurther` |
| I.17.C02 | `PhaseOne.CoverageCorrespondences.statState_posSemidef` | `PhaseOne.CoverageCorrespondences` |
| I.17.C02 | `PhaseOne.CoverageCorrespondencesCompletion.statState_unique_largest_entropy` | `PhaseOne.CoverageCorrespondencesCompletion` |
| I.17.C02 | `PhaseOne.CoverageCorrespondencesFurther.agree_iff_scalar_compressions` | `PhaseOne.CoverageCorrespondencesFurther` |
| I.18.T01 | `AbstractPhysics.AbstractStructure.Representation.readings_agree_of_compatible` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| I.18.T01 | `AbstractPhysics.AbstractStructure.Representation.readings_agree_iterate` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| I.18.X01 | `AbstractPhysics.AbstractStructure.Representation.compatible_not_of_readings_agree` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| I.18.X02 | `AbstractPhysics.AbstractStructure.Representation.equal_readings_not_injective` | `AbstractPhysics.AbstractStructure.Representation.CompatibleMaps` |
| I.18.T02 | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.compression_iff_commutes` | `AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression` |
| I.18.T03 | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_commutes_iff_affine` | `AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations` |
| I.18.T03 | `PhaseOne.mean_commutes_all_families_iff_affine` | `PhaseOne.FurtherParts` |
| I.18.T03 | `AbstractPhysics.AbstractStructure.Statistics.weighted_mean_affine` | `AbstractPhysics.AbstractStructure.Statistics.WeightedMeans` |
| I.18.T03 | `PhaseOne.CoverageFoundations.aggregate_map_eq_law` | `PhaseOne.CoverageFoundations` |
| I.18.T03 | `PhaseOne.CoverageFoundations.mean_descends_iff_affine` | `PhaseOne.CoverageFoundations` |
| I.18.T03 | `PhaseOne.CoverageFoundations.mean_commutes_on_convex_iff_affine` | `PhaseOne.CoverageFoundations` |
| I.19.T01 | `PhaseOne.agree_zero_iff` | `PhaseOne.FoundationGeneral` |
| I.19.T01 | `PhaseOne.equivalence_gives_exact_agreement` | `PhaseOne.FoundationGeneral` |
| I.19.T01 | `PhaseOne.exact_agreement_without_equivalence` | `PhaseOne.FoundationGeneral` |
| I.19.T01 | `PhaseOne.agree_says_nothing_outside` | `PhaseOne.FoundationGeneral` |
| I.19.T01 | `PhaseOne.exact_agreement_no_bijection` | `PhaseOne.FurtherParts` |
| I.19.T02 | `PhaseOne.agree_comp` | `PhaseOne.FoundationGeneral` |
| I.19.T02 | `PhaseOne.agree_mono` | `PhaseOne.FoundationGeneral` |
| I.19.T02 | `PhaseOne.agree_lipschitz` | `PhaseOne.FoundationGeneral` |
| I.19.T02 | `PhaseOne.agree_of_net` | `PhaseOne.FoundationGeneral` |
| I.19.T02 | `PhaseOne.agree_observed` | `PhaseOne.FoundationGeneral` |
| I.19.T02 | `PhaseOne.agree_of_observed` | `PhaseOne.FoundationGeneral` |
| I.19.T02 | `PhaseOne.CoverageFoundationsFurther.agree_of_net_general` | `PhaseOne.CoverageFoundationsFurther` |
| I.19.T02 | `PhaseOne.CoverageFoundationsFurther.agree_of_net_moduli` | `PhaseOne.CoverageFoundationsFurther` |
| I.20.X01 | `AbstractPhysics.AbstractStructure.CoreForms.structured_zero` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.20.X01 | `AbstractPhysics.AbstractStructure.Equality.moving_origin_derivatives` | `AbstractPhysics.AbstractStructure.Equality.MovingOrigin` |
| I.20.T01 | `AbstractPhysics.AbstractStructure.CoreForms.tangent_parts_general` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.20.T01 | `AbstractPhysics.AbstractStructure.CoreForms.compatible_tangent_parts` | `AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect` |
| I.20.T01 | `AbstractPhysics.AbstractStructure.Equality.first_variation_product` | `AbstractPhysics.AbstractStructure.Equality.OperatorRealization` |
| I.20.T01 | `AbstractPhysics.AbstractStructure.Equality.tangent_condition` | `AbstractPhysics.AbstractStructure.Equality.OperatorRealization` |
| I.20.T02 | `PhaseOne.reading_stays_zero_iff` | `PhaseOne.FoundationGeneral` |
| I.20.T02 | `PhaseOne.zero_set_invariant` | `PhaseOne.FoundationGeneral` |
| I.20.T02 | `PhaseOne.zero_set_image_of_surjective` | `PhaseOne.FurtherParts` |
| I.20.T02 | `PhaseOne.CoverageFoundations.reading_stays_zero_on_interval` | `PhaseOne.CoverageFoundations` |
| I.20.T02 | `PhaseOne.CoverageFoundations.reading_zero_negative_clauses` | `PhaseOne.CoverageFoundations` |
| I.20.T02 | `AbstractPhysics.Unification.FurtherStatements.zero_set_grows` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.20.T02 | `PhaseOne.CoverageFoundationsFurther.composite_reading_stays_zero_iff` | `PhaseOne.CoverageFoundationsFurther` |
| I.20.X02 | `AbstractPhysics.Unification.FurtherStatements.zero_set_grows` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.20.T03 | `AbstractPhysics.AbstractStructure.Equality.orbit_invariant_respects` | `AbstractPhysics.AbstractStructure.Equality.OrbitCongruence` |
| I.20.T03 | `AbstractPhysics.AbstractStructure.Equality.orbit_invariant_respects_converse` | `AbstractPhysics.AbstractStructure.Equality.OrbitCongruence` |
| I.20.T03 | `AbstractPhysics.AbstractStructure.Equality.class_invariant_stationary` | `AbstractPhysics.AbstractStructure.Equality.Stationarity` |
| I.20.X03 | `AbstractPhysics.AbstractStructure.Equality.class_invariance_counterexample` | `AbstractPhysics.AbstractStructure.Equality.Stationarity` |
| I.21.T01 | `AbstractPhysics.AbstractStructure.Representation.fullEquivalence_iff_quotient_bijection` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| I.21.T01 | `AbstractPhysics.AbstractStructure.Representation.bijective_factor_iff_fibers` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| I.21.T01 | `AbstractPhysics.AbstractStructure.Representation.factor_unique` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| I.21.T01 | `AbstractPhysics.AbstractStructure.Representation.conjugacy_of_common_classes` | `AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence` |
| I.21.T01 | `PhaseOne.CoverageFoundations.partialIndist_iff` | `PhaseOne.CoverageFoundations` |
| I.21.T01 | `PhaseOne.CoverageFoundations.partial_correspondence_matches_records` | `PhaseOne.CoverageFoundations` |
| I.21.T01 | `PhaseOne.CoverageFoundations.partialIndist_act` | `PhaseOne.CoverageFoundations` |
| I.21.T01 | `PhaseOne.CoverageFoundations.partialFullEquivalence_iff_quotient_bijection` | `PhaseOne.CoverageFoundations` |
| I.21.T01 | `PhaseOne.CoverageFoundations.partialIndist_total_iff` | `PhaseOne.CoverageFoundations` |
| I.21.T01 | `PhaseOne.CoverageFoundations.partialFullEquivalence_total_iff` | `PhaseOne.CoverageFoundations` |
| I.21.X01 | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.equal_marginals_not_joint` | `AbstractPhysics.Unification.DiscreteContinuousEquivalence.LimitsOfEquivalence` |
| I.21.X01 | `PhaseOne.CoverageFoundationsCompletion.eventually_zero_strings_match_finite_checks` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T02 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.prefix_action_intertwines` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| I.21.T02 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.reading_bound` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| I.21.T02 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.reading_close` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| I.21.T02 | `PhaseOne.CoverageFoundationsCompletion.prefix_action_relative_rank` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T02 | `PhaseOne.CoverageFoundationsCompletion.prefix_action_on_reading` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T02 | `PhaseOne.CoverageFoundationsCompletion.partial_reading_eq_relative_rank` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T02 | `PhaseOne.CoverageFoundationsCompletion.partial_readings_tendsto` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.boundary_pair_adjacent` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.OrderedBinaryModel` |
| I.21.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.boundary_pair_same_reading` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| I.21.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading.reading_mem` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ReadingOfRecords` |
| I.21.T03 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.neighbours_iff_boundary` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.OrderedBinaryModel` |
| I.21.T03 | `PhaseOne.CoverageFoundationsCompletion.reading_eq_iff_equal_or_boundary` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T03 | `PhaseOne.CoverageFoundationsCompletion.reading_surjective_on_unit_interval` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.T03 | `PhaseOne.CoverageFoundationsCompletion.reading_on_quotient_bijective_isometry` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.C01 | `AbstractPhysics.AbstractStructure.Action.projections_of_composition_on` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| I.21.C01 | `AbstractPhysics.AbstractStructure.Action.scaleFamily_coefficients_unique_on` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| I.21.C01 | `AbstractPhysics.AbstractStructure.Action.projection_from_generator` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| I.21.C01 | `AbstractPhysics.AbstractStructure.Action.sum_projections_of_unit` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| I.21.C01 | `AbstractPhysics.AbstractStructure.Action.scaleGenerator_is_derivative` | `AbstractPhysics.AbstractStructure.Action.ScaleWeights` |
| I.21.C01 | `PhaseOne.CoverageFoundationsFurther.scaleGenerator_eigenvalues` | `PhaseOne.CoverageFoundationsFurther` |
| I.21.C01 | `PhaseOne.CoverageFoundationsCompletion.scaleGenerator_is_formal_derivative` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.X02 | `AbstractPhysics.Unification.FurtherStatements.sqrt_two_response` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.21.X02 | `AbstractPhysics.Unification.FurtherStatements.sqrt_two_not_laurent` | `AbstractPhysics.Unification.FurtherStatements.ElementaryStatements` |
| I.21.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.coordinate_map_additive` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| I.21.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.coordinate_map_injective` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| I.21.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.PrefixActions` |
| I.21.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.valuation_not_continuous` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| I.21.T04 | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_rationals_dense` | `AbstractPhysics.AbstractStructure.DiscreteAndContinuous.ArithmeticCoordinates` |
| I.21.T04 | `PhaseOne.CoverageFoundations.valuation_not_continuous_prime` | `PhaseOne.CoverageFoundations` |
| I.21.T04 | `PhaseOne.CoverageFoundations.valuation_discontinuous_at_one` | `PhaseOne.CoverageFoundations` |
| I.21.T04 | `PhaseOne.CoverageFoundations.coordinate_map_value` | `PhaseOne.CoverageFoundations` |
| I.21.T04 | `PhaseOne.CoverageFoundations.coordinate_map_onto_log_rationals` | `PhaseOne.CoverageFoundations` |
| I.21.C02 | `PhaseOne.pointwise_scale_change` | `PhaseOne.DenseScales` |
| I.21.C02 | `PhaseOne.mean_scale_change` | `PhaseOne.DenseScales` |
| I.21.C02 | `PhaseOne.extension_exists` | `PhaseOne.DenseScales` |
| I.21.C02 | `PhaseOne.extension_keeps_bound` | `PhaseOne.DenseScales` |
| I.21.C02 | `PhaseOne.agree_on_dense_scales` | `PhaseOne.DenseScales` |
| I.21.C02 | `PhaseOne.lipschitz_of_mean_bound` | `PhaseOne.DenseScales` |
| I.21.C02 | `PhaseOne.CoverageFoundationsCompletion.positive_rational_scales_dense` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.C02 | `PhaseOne.CoverageFoundationsCompletion.sample_restriction_intertwines_dilation` | `PhaseOne.CoverageFoundationsCompletion` |
| I.21.C02 | `PhaseOne.CoverageFoundationsRemainder.loss_integrable_of_mean_bound` | `PhaseOne.CoverageFoundationsRemainder` |
| I.21.C02 | `PhaseOne.CoverageFoundationsRemainder.loss_response_lipschitz_into_L1` | `PhaseOne.CoverageFoundationsRemainder` |
