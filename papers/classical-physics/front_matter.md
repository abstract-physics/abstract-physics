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
