# Gibbs equilibrium and relaxation

*Paper II, chapter 8.*

## 1. The Gibbs weights

$$p_i=\frac{e^{-\beta E_i}}{Z(\beta)},\qquad Z(\beta)=\sum_ie^{-\beta E_i} . \qquad\text{(II.08.C01)}$$

A system has finitely many levels $E_1,\dots,E_n$, and a state is a list of weights $p_i\ge0$ with $\sum_ip_i=1$; $\beta$ is a real number, and for $\beta\ne0$ the temperature is $T=1/\beta$. The Gibbs weights are the unique maximizer of the entropy $S(p)=-\sum_ip_i\ln p_i$ among all weights of the same mean energy. The entropy is in units with Boltzmann's constant one and counts each level once, which is a choice of reference measure; equilibrium as the largest entropy at fixed normalization and mean energy is a selection principle and an input.

Gibbs' inequality $\sum_iq_i\ln(q_i/p_i)\ge0$, with equality only for $q=p$, and $\ln p_i=-\beta E_i-\ln Z$ give, for any weights $q$ with $\sum_iq_iE_i=\sum_ip_iE_i$,

$$S(q)\le-\sum_iq_i\ln p_i=\beta\sum_iq_iE_i+\ln Z=S(p) .$$

The result has three ingredients: normalization, the fixed mean energy and the concavity of the entropy. With finitely many levels $\beta$ may have either sign, and at $\beta=0$ the weights are uniform.

## 2. The partition function and the mean energy

For finitely many levels and real $\beta$, with $U=\sum_ip_iE_i$, differentiation of the finite sum gives (II.08.T01)

$$U=-\frac{d}{d\beta}\ln Z,\qquad\frac{dU}{d\beta}=-\big(\langle E^2\rangle-\langle E\rangle^2\big) .$$

The mean energy is therefore strictly decreasing in $\beta$ when the levels are not all equal, and every $U$ strictly between the least and the greatest level belongs to exactly one $\beta$. With $X=Z'/Z=-U$ the same differentiation reads $X'+X^2=Z''/Z$: the second principle $\mathcal L(X)+\mathcal R(X^2)=K$, with the source $K=Z''/Z$ defined from $Z$ (I.02.T02, I.13.T03).

## 3. Relaxation by exchange and by collisions

Let the weights change by jumps, $\dot p_i=\sum_j(W_{ij}p_j-W_{ji}p_i)$, with constant rates $W_{ij}>0$ in detailed balance at $\beta$, $W_{ij}e^{-\beta E_j}=W_{ji}e^{-\beta E_i}$, and let $\dot Q=\sum_i\dot p_iE_i$ be the heat absorbed per unit time. For positive weights (II.08.C02),

$$\dot S-\beta\dot Q=\tfrac12\sum_{i,j}(W_{ij}p_j-W_{ji}p_i)\ln\frac{W_{ij}p_j}{W_{ji}p_i}\ \ge0 ,$$

each term being of the form $(x-y)\ln(x/y)$. Equality holds exactly at the Gibbs weights at $\beta$, which are stationary and to which every solution converges. That $-\beta\dot Q$ is the rate of change of the entropy of the reservoir is assumed.

Without an additional process the entropy does not increase: under the flow of the canonical equations alone a density is carried along the solutions and $-\int f\ln f\,dq\,dp$, where finite, is constant (II.08.T02). Exchange is one such process; collisions with an assumption of independence are another. With the input that the mean number of pairs of carriers with labels $a$, $b$ is the product $f_af_b$ of the mean occupations (II.08.I01), and with symmetric rates that conserve momentum and energy, the sum $\sum_af_a\ln f_a$ over the occupations does not increase for positive occupations. When number, momentum, energy and their linear combinations are the only quantities conserved in every collision, the positive occupations at which the rate of $\sum_af_a\ln f_a$ is zero are exactly $f_a=\exp(\alpha+\boldsymbol\gamma\cdot\mathbf p_a-\beta e_a)$: the Gibbs form in the energy, obtained here from a dynamics and not from the principle of largest entropy (II.08.C06).

Appendix A.8 holds the proofs, the full conditions, the concentration of an aggregate (II.08.T03), and models of transport, among them diffusion along a chain (II.08.C04) and the mobility $\beta D$ (II.08.C05).
