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
