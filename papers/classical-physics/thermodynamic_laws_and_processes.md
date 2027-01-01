# Entropy production in thermal processes

*Paper II, chapter 10.*

## 1. The entropy of a step

$$S(q)\ \ge\ S(p),\qquad q_b=\sum_ap_aw_{ab} . \qquad\text{(II.10.T02)}$$

A step is given by a doubly stochastic matrix, weights $w_{ab}\ge0$ on pairs of levels with all row sums and all column sums equal to one; $p$ are the weights before it, $q$ those after, and $S(p)=-\sum_ap_a\ln p_a$. Such a step leaves equal weights unchanged and in this sense prefers no level; a mixture of permutations of the levels is one. The proof uses the concavity of $-x\ln x$: each $q_b$ is a mean of the $p_a$ by the column sums, so

$$-q_b\ln q_b\ \ge\ \sum_aw_{ab}\,(-p_a\ln p_a) ,$$

and the sum over $b$ with the row sums gives the result. A permutation preserves the entropy; a proper mixture can raise it, and represents an evolution whose details are not followed.

## 2. Heat and work with a reservoir

A reservoir is a finite system in Gibbs weights at one $\beta>0$, uncorrelated with the system before the step. For a system in any weights whose levels are changed from $E$ to $E'$, and any step on the pairs of levels of system and reservoir, with $Q=-\Delta E_R$ the energy the system receives from the reservoir and $W=\Delta U_S-Q$ the rest of the change of its energy, and $T=1/\beta$ (II.10.C05),

$$\Delta S_S\ \ge\ \beta\,Q,\qquad W\ \ge\ \Delta\big(U_S-T\,S_S\big) .$$

For a symmetric joint step that conserves the energy, at fixed levels, $W=0$ and $\Delta U_S=-\Delta E_R$: the first law with a reservoir (II.10.C03). In general the joint step does not lower the joint entropy, which is $S_S+S_R$ before the step, when the two are uncorrelated, and at most the sum of the two entropies after it; for the reservoir, whose levels are fixed, $\Delta S_R=-\beta Q-D\le-\beta Q$, where $D=\sum_ir'_i\ln(r'_i/r_i)\ge0$ is the relative entropy of its weights $r'$ after the step with respect to its Gibbs weights $r$. The second law rests here on two assumptions: a step with unit row and column sums; and a reservoir in Gibbs weights that is uncorrelated with the system before each step, the correlations made by the step being discarded. The direction of the second law is the direction in which the details of a mixing step or the correlations are omitted; whether that omission is always legitimate is not decided by the model.

## 3. Thermal contact

For continuous exchange by jumps with positive rates in detailed balance at each reservoir, the entropy production of II.08.C02 summed over the reservoirs is not negative, $\dot S-\sum_r\beta_r\,\dot Q_r\ge0$ for positive weights (II.10.C06). Here $-\beta_r\dot Q_r$ is identified with the rate of change of the entropy of the reservoir, exactly so when the reservoir stays in its Gibbs weights. For a system with levels not all equal, in contact with two reservoirs at $\beta_1$, $\beta_2$, a stationary state then has (II.10.C01)

$$\dot Q_1+\dot Q_2=0,\qquad(\beta_2-\beta_1)\,\dot Q_1\ \ge0,\qquad\dot Q_1=0\ \text{exactly when}\ \beta_1=\beta_2 .$$

Heat flows from the hotter reservoir to the colder, and the flow vanishes exactly when the temperatures are equal; this is the zeroth law in this model. That equal temperatures give no flow is nearly contained in the assumptions; the content is the converse.

## 4. The limit of low temperature

As $T\to0$ the entropy of the Gibbs state tends to $\ln g_0$, with $g_0$ the multiplicity of the lowest level, and this limit is zero exactly when that level is non-degenerate (II.10.T03). A system that has a level above the lowest and whose weights are all positive is not brought exactly into its lowest level by finitely many steps, each with a fresh finite reservoir at a positive temperature (II.10.C08).

Appendix A.10 holds the proofs and the full conditions, law by law, with detailed balance from a joint step (II.10.C02), the least work from an equilibrium state (II.10.C04), the cost of approaching the lowest level (II.10.C09) and the unattainability of the limit $T\to0$ at constant entropy (II.10.C10).
