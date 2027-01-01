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
