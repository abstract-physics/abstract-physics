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
