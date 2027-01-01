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
