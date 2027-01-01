# Outcome weights and projection measurements

*Paper III, chapter 3.*

## 1. The weight of an outcome

$$p_j=\mathrm{Tr}(\rho E_j)\ \ge 0,\qquad \sum_jp_j=1 . \qquad\text{(III.03.T01)}$$

In finite dimension a preparation yields a state $\rho$, a positive semidefinite matrix of trace one; a readout with outcomes $j$ is a family of effects $E_j$, positive semidefinite matrices with $\sum_jE_j=1$, sharp when the effects are self-adjoint projections; and $p_j$ is the weight of the outcome $j$ (III.03.D01). The trace realization is selected, and the statement restates I.15.T01. With $E=B^\dagger B$,

$$\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)\ge0,\qquad \sum_j\mathrm{Tr}(\rho E_j)=\mathrm{Tr}\,\rho=1 ,$$

and for a vector state and a projection the weight is a squared norm, $\mathrm{Tr}(\psi\psi^\dagger P)=\lVert P\psi\rVert^2$. Positivity uses the positivity of the state and of the effect, normalization uses completeness and the trace of the state, and neither uses any interpretation of the weights.

## 2. The state after an outcome

Let the change of a state at an outcome with projection $P$ be an operation $\rho\mapsto\sum_aK_a\rho K_a^\dagger$; that it has this form is a premise, not a derived statement. If the trace of the result, the total weight of the operation, is $\mathrm{Tr}(P\rho)$ for every state $\rho$, and the operation leaves unchanged every state for which the outcome is certain, $P\rho P=\rho$, then it is (III.03.C01)

$$\rho\ \mapsto\ P\rho P .$$

Where the weight is not zero, the state after the outcome is $P\rho P/\mathrm{Tr}(P\rho)$ (III.03.T03). The first condition is $\sum_aK_a^\dagger K_a=P$, so that $K_a=K_aP$; by the second, for a unit vector $\psi$ in the range of $P$ the positive matrices $K_a\psi\psi^\dagger K_a^\dagger$ add to $\psi\psi^\dagger$, so that every vector of the range is an eigenvector of each $K_a$, and by linearity $K_a=c_aP$ with $\sum_a|c_a|^2=1$. For $P=0$ every $K_a$ vanishes. For a projection of rank at least two, the conditions that a repetition of the outcome changes nothing and that the other outcomes are excluded do not by themselves determine the update.

## 3. Weight and frequency

That the weight $p_j$ is the probability of the outcome $j$, its relative frequency in repeated trials on the same preparation, is an input (III.03.I01). What is proved without it is the concentration of the weight: for $N$ copies of one normalized vector $\psi$, with the vector $\psi^{\otimes N}$ in the tensor product of their spaces (chapter 4), an outcome with projection $P$, $p=\lVert P\psi\rVert^2$, and $F_N$ the mean of the $N$ projections, each acting on one copy (III.03.T02),

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N} .$$

The $N$ projections commute and are uncorrelated in the product vector, each with variance $p(1-p)$. What must still be assumed is a rule for small weights: the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than a fixed tolerance is not found in the limit of large $N$; the copies are prepared, and the frequencies are not obtained from the dynamics of one system.

Appendix A.3 gives the conditions and proofs, the update from a coupling to a second object (III.03.C02), unsharp readouts, and the time average of the return amplitude (III.03.T04).
