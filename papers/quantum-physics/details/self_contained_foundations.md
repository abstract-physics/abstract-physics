# Self-contained foundations

## The two principles and the bridge

- **A0.** Two distinct actions on one object have equivalent outcomes: $AG\doteq BG$, $A\ne B$.
- **A1.** $\mathcal L(X)+\mathcal R(X^2)=K$, with a source $K$ given independently.

**The bridge (I.02.T02).** If $D$ obeys the product rule and $DG=BG$, then $D^2G=(DB+B^2)G$, with no inverse of $G$. *Proof.* $D(BG)=D(B)G+B\,BG$. ∎

In this paper the bridge applies to the stationary amplitude, with source $(V-E)/b$, $b$ the kinetic coefficient of the equation, independent of the amplitude for a given $E$ (III.02.T10); the amplitude of the statistical route (III.02.T08); the generator of an evolution, $X=-iH/\hbar$, where the source is defined from $H$ and the relation organizes without predicting (III.07.T03); the factorized action of III.01.C02, with a constant source. The test of the theory is applied throughout: a source defined after the object supplies no prediction.

**The zero of a reading (I.20.D01, I.20.X01).** In Paper I the comparison of two outcomes is an element $Z=\mathcal E_\lambda(AG,BG)$ that keeps the data of the comparison, and compatibility is the vanishing of a reading $F=P_\lambda(Z)$ of it. A zero of the reading is not the absence of structure: for $Z=(u-v,\,u+v)$ with the first component read, the reading is zero along $u=v=t$ while the second component changes. Where this paper writes that a quantity is zero or vanishes, it is the zero of a named reading under the conditions of the statement, in this sense; a mean that vanishes is a reading over the range of space and of time over which it is taken.

## Observables, readings, states

- An *observable* is an element of an algebra with involution; a *state* is a positive normalized linear functional on it; the *covariance* is $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ with $X_c=X-\varphi(X)$ (I.13.D01).
- A *reading* is a map from states to values, with a unit and a reference (I.08.D02). A *label* names a sector (III.01.D01).
- $|\Gamma(X,Y)|^2\le\Gamma(X,X)\Gamma(Y,Y)$: the form $\Gamma$ is positive semidefinite and Hermitian. This is used in III.02.T07.
- The covariance of sums is the sum of covariances; the variance of the mean of $N$ uncorrelated terms of variance $\sigma^2$ is $\sigma^2/N$ (I.13.T01). This is used in III.03.T02.

## Composition and aggregation

- Actions compose associatively wherever the composites are defined (I.01.T01). Actions on different members of a product commute (I.03.T02).
- If the evolution of a sum is the product of the evolutions of its terms at all times, the terms commute (I.03.T06); this is used in III.07.T04. *Proof.* $U(s+t)V(s+t)$ equals $U(s)V(s)U(t)V(t)$ and $U(s)U(t)V(s)V(t)$; cancel. ∎
- An evolution has a reduced evolution on a reading exactly when equal readings stay equal (I.16.T01). This is used in III.04.T06: a reduced dynamics need not compose.
- Marginals do not fix a joint reading (I.17.X01); the statement is restated as III.10.X01.

## Action functionals

A closed response on a linear space of histories is the differential of the functional given by its radial integral, and stationarity under variations with vanishing ends is the original equation (I.04.T06, I.05.T06). This construction is used for the scalar field (III.06.C01) and the gauge field (III.06.C03), where its steps are carried out for the response named there; the wave functional is given, and its variation is computed directly (III.02.C01).

## Spectra

The spectral theorem and the unitary group of a self-adjoint operator are cited (III.01.K01; Teschl (2009), Theorems 3.7 and 5.1). Everything proved in this paper about unbounded operators is either on an explicit domain (III.02.T07, III.07.T01) or reduces by a closed form to these two theorems (III.02.C02, III.07.C02); further cited theorems are used and are listed in Appendix L.1 (among them the polar decomposition, the min–max principle for the eigenvalues of forms, the passage from convergence of resolvents to convergence of groups, and the Fourier transform).

## The realizations selected in this paper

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

## Clocks, geometry, and the classical calibrations

- *Time.* There is one parameter of evolution; this is a selection under a condition (I.09.C01). For a process and a clock that are matched, the reading of time between two of its events and its reading of frequency in two descriptions related by the kinematic family satisfy $dt_2/\omega_2=dt_1/\omega_1$; here $\omega$ is the frequency of the pair $(\omega,\mathbf k)$ of the process in each description, not that of one oscillation seen by two clocks (II.02.C03).
- *Frequency and wave number* are the dual pair defined by a phase (II.02.T05; I.12.T02). In the hyperbolic branch of the kinematics $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (II.02.T05); this is the relation of the free field of III.06.C01.
- *The action constant* $a$ (also written $\hbar$) converts frequency and wave number into energy and momentum, $E=a\omega$, $\mathbf p=a\mathbf k$ (readings used in this paper; at rest they are those of I.08.D03). Mass is the reading $m=a^2/2b$ of the wave functional (III.02.C01). It is the inertia at rest $a/\omega''(0)$ of I.08.D03 for the branch $a\omega=b|\mathbf k|^2+V$, as $a\omega_0/c_*^2$ is for the branch $\omega^2=\omega_0^2+c_*^2|\mathbf k|^2$ (I.08.C01).
- *Classical mechanics as a calibration.* For $H=p^2/2m+V$ the classical equations are $\dot q=p/m$, $\dot p=-V'(q)$ (II.05.T01); the equations of the means in III.02.T05 are compared with them. The Hamilton–Jacobi equation $\partial_ts+(\partial_xs)^2/2m+V=0$ (II.04.T05) is what the phase equation of III.02.T08 becomes without its last term.
- *The classical field.* $\mathbf E=-\nabla\Phi-\partial_t\mathbf A_s$, $\mathbf B=\nabla\times\mathbf A_s$ (Paper II, chapter 6, premise E2; the two identities that follow are II.06.T02); the covariant derivative of III.06.T03 with one component has these as its field strength.
- *Classical statistics.* For weights on finitely many levels, the Gibbs weights are those of largest entropy at their mean energy (II.08.C01); a step with unit row and column sums does not lower the entropy (II.10.T02); the proof by concavity is given where it is used, in III.09.T02. Jumps with rates in detailed balance have non-negative entropy production (II.08.C02); the proof is given in III.09.C02.
- *Fields.* For commuting derivatives and a potential, the field strength satisfies the cyclic identity (I.07.T03); III.06.T03 gives the field strength as a commutator; the cyclic identity then follows from the Jacobi identity of the commutator.

No quantum–classical correspondence is claimed by these calibrations. The systematic comparison is the subject of Paper IV, chapter 3.

## The equations of chapter 0, with their domains and conditions

The equations and their domains are those of the chapters cited. The relation $E=a\omega$, $\mathbf p=a\mathbf k$ is the definition of the two readings energy and momentum, with the action constant $a$ as the constant of conversion; it asserts nothing to be proved and has no identifier.

## Conditions and open points of chapter 0

**What a reader needs from the other papers.** From Paper I the reader needs the longer proofs behind I.04.T06 and Paper I, chapter 9, and the proofs of I.15.T03, I.15.T05, I.15.T06 and I.21.C01, to which the chapters refer. From Paper II no proof is needed; the relations used are restated above, those of the two configurations (II.02.C04, II.03.T06, II.03.T07) where they are used, in Appendix A.6 (The free equations on a configuration of the spacetime–scale model), and the three arguments taken from it (the converse of stationarity, the entropy under a mixing step, entropy production under detailed balance) are given in the chapters where they are used.

**What is reserved.** The systematic relation of quantum and classical descriptions, the comparison with independent statistical laws, and maps between discrete and continuous descriptions are the subject of Paper IV.
