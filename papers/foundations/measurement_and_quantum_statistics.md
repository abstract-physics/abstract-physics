# Outcome weights and the change of state

*Paper I, chapter 15.*

## 1. The weight of an outcome

$$p_j=\mathrm{Tr}(\rho E_j)\ge0,\qquad\sum_jp_j=\mathrm{Tr}\,\rho=1 . \qquad\text{(I.15.T01)}$$

In finite dimension a state is a positive semidefinite matrix $\rho$ of trace one; this trace realization is a choice. An effect is a positive semidefinite self-adjoint matrix $E_j$, and the family is complete, $\sum_jE_j=1$ (I.15.D01). Positivity is one line: with $E=B^\dagger B$,

$$\mathrm{Tr}(\rho E)=\mathrm{Tr}(B\rho B^\dagger)\ge0 .$$

Positivity uses $\rho\ge0$ and $E\ge0$; normalization uses completeness and the trace of $\rho$. Neither uses any interpretation of the weights.

That the weight $p_j$ is read as a probability, the relative frequency of the outcome in repeated trials, is an input (I.15.I01). Without it, the weight concentrates: in the product $\psi^{\otimes N}$ of one normalized vector the part in which the frequency of an outcome differs from its weight $p$ by more than $\delta>0$ has a squared norm of at most $p(1-p)/(N\delta^2)$ (I.15.T02); a rule for small weights must still be assumed in order to pass from weights to observed frequencies.

## 2. The update singled out by two conditions

The change of state after an outcome is taken to be an operation, $\rho\mapsto\sum_aK_a\rho K_a^\dagger$. If, for an outcome with projection $P$, the total weight of the operation is $\mathrm{Tr}(P\rho)$ for every state and the operation leaves unchanged every state for which the outcome is certain, $P\rho P=\rho$, then it is (I.15.C01)

$$\rho\ \mapsto\ P\rho P .$$

The weight condition is $\sum_aK_a^\dagger K_a=P$, so that $K_a=K_aP$; the second condition makes every vector of the range of $P$ an eigenvector of $K_a$, hence, for $P\neq0$, $K_aP=c_aP$ with $\sum_a\lvert c_a\rvert^2=1$; for $P=0$ every $K_a$ vanishes. That the change is an operation, and the two conditions, are assumptions proposed here. Where the weight is not zero the normalized update is a state; when the measurement with the same complete family of projections is repeated, a repetition of the same outcome leaves the updated state unchanged and every other outcome is excluded (I.15.T03).

## 3. The state of a subsystem

With the partial trace $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$ over the second factor of a product, local expectations are kept for every operator $A$ on the first part (I.15.T05):

$$\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big) .$$

The reduced matrix of a state is a state. Restriction is neither an update nor a reading of weights as probabilities: it uses no outcome and no interpretation.

Appendix A.15 gives the proofs, the properties of the update in full (I.15.T03), the correlations of a composite (I.15.T06), and the criterion of entanglement (I.15.T07).
