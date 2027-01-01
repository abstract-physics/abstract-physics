# Self-contained foundations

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

## What is taken from Paper I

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

## What is taken from Paper II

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

## What is taken from Paper III

**III.01.T06 (Theorem, a discrete label with its continuous object; two components; formal).** For a unit vector $u$ and the three matrices $\sigma_x,\sigma_y,\sigma_z$ of a system with two components, the readings of $M(u)=u_x\sigma_x+u_y\sigma_y+u_z\sigma_z$ are $1$ and $-1$: the two labels of spin.

**III.08.T01 (Theorem, the equilibrium state: normalization and the free energy; formal).** In finite dimension, for a self-adjoint $H$ and $T=1/\beta>0$ in units of energy, every state satisfies $\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ge-T\ln\mathrm{Tr}\,e^{-\beta H}$, with equality exactly for $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$.

**III.08.C01 (Conditional theorem, the distributions of Bose and of Fermi; under E1 to E3; formal).** A mode of energy $\epsilon$ without interaction, in exchange with a reservoir at $\beta$ and the potential $\mu$, has the mean occupation $1/(e^{\beta(\epsilon-\mu)}-1)$ for bosons, $\mu<\epsilon$, and $1/(e^{\beta(\epsilon-\mu)}+1)$ for fermions.

Chapter 4 of Paper III chooses, for distinguishable systems in finite dimension, the tensor product as the composition. That choice belongs to the quantum branch. In the general theory, commuting operations on separate members do not give separate linearity: independent replacements on finite sets commute without any addition of vectors. Condition C1 states the separate linearity as a condition.

## What is taken from Paper IV

**IV.02.T01 (Theorem, readings agree when the map intertwines the evolutions and preserves the readout; restates I.18.T01; formal).** If $F\,U_t=V_t\,F$ and $O_1=O_2\,F$, then $O_1\,U_t=O_2\,V_t\,F$ for every $t$ at which both evolutions are defined.

**IV.02.T08 (Theorem, a converse when the readings separate states; formal).** If the readings $O_2^\alpha$ separate the states of the second description, $O_1^\alpha=O_2^\alpha F$ and $O_1^\alpha U_t=O_2^\alpha V_tF$ for every $\alpha$, then $FU_t=V_tF$.

## The equations of chapter 0, with their domains and conditions

| Relation | Domain | Source |
|---|---|---|
| $AG\doteq BG$, $A\ne B$ | one common object | I.02.F01 |
| $\mathcal L(X)+\mathcal R(X^2)=K$ | a specified associative product | I.02.F02 |
| $\nabla^2G=(D(X)+X^2)G$ | a product realization with a derivation | I.02.T02 |
| the sum over the primes of the expected losses is at most the scale times the height at infinity | non-zero tensors of algebraic integers placed in the plane | I.21.K01 |

## Conditions and open points of chapter 0

**Conditional results.** Every result of class C of chapters 14, 15 and 16 rests on C2 or C3 and on the cited theorems named in its statement. In chapter 3, ATG.03.C02 and ATG.03.C03 rest on the cited properties of the loss, and ATG.03.C08 on ATG.13.K01, ATG.14.K03 and the equivalence it names; the others rest on the model named in each. Those of chapters 4 to 10 rest on the premises named there.

**Representability alone.** C1 is a condition on a representation; a system that does not satisfy it is not covered.

**Missing steps.** The two principles do not give C1, C2 or C3 (chapters 1, 2, 11 and 13 give the counterexamples).
