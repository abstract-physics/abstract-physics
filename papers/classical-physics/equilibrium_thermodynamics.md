# Work and heat in equilibrium

*Paper II, chapter 9.*

## 1. Work, heat and temperature

$$dU=\delta W_{\rm on}+T\,dS \qquad\text{(II.09.T01)}$$

along a family of Gibbs states. The levels $E_i(y)$, finitely many, depend differentiably on external parameters $y$ and carry the weights $p_i=e^{-\beta E_i}/Z$ of II.08.C01 with $\beta>0$; $U=\sum_ip_iE_i$, $S=-\sum_ip_i\ln p_i$ and $T=1/\beta$. The work done on the system and the heat absorbed are defined along a differentiable path of states and levels (II.09.D01),

$$\delta W_{\rm on}=\sum_ip_i\,dE_i,\qquad\delta Q=\sum_iE_i\,dp_i ,$$

the change of the energy due to the levels at fixed weights and that due to the weights at fixed levels. That an external agent changes the levels and exchange with a reservoir changes the weights is an assignment.

The product rule on $\sum_ip_iE_i$ gives $dU=\delta W_{\rm on}+\delta Q$ for any differentiable weights and levels. Equilibrium enters in the heat: with $\sum_idp_i=0$ and $\ln p_i=-\beta E_i-\ln Z$,

$$dS=-\sum_i(\ln p_i+1)\,dp_i=\beta\sum_iE_i\,dp_i ,\qquad\text{so}\qquad\delta Q=T\,dS .$$

The relation is an identity of a family of states; it does not say that a process passes through such states, nor how fast.

## 2. The free energy

With $F=U-TS$, the relation $S=\beta U+\ln Z$ gives (II.09.T02)

$$F=-T\ln Z,\qquad dF=-S\,dT+\delta W_{\rm on},\qquad S=-\frac{\partial F}{\partial T},\qquad\frac{\partial F}{\partial y}=\Big\langle\frac{\partial E}{\partial y}\Big\rangle .$$

The generalized force conjugate to $y$ is $f=-\partial F/\partial y$.

## 3. The heat capacity and the temperature as a reading

At fixed $y$, from $\partial_\beta U=-\mathrm{Var}(E)$ (II.08.T01) and $\partial_T=-\beta^2\partial_\beta$ (II.09.T03),

$$\frac{\partial U}{\partial T}=\frac{\mathrm{Var}(E)}{T^2}\ \ge0,\qquad T\frac{\partial S}{\partial T}=\frac{\partial U}{\partial T} .$$

The heat capacity is the variance of $E/T$. At fixed levels, not all equal, $U$ is strictly decreasing in $\beta$, so the mean energy fixes $\beta$ and with it the Gibbs state (II.09.T04): the temperature is not an additional variable but a reading of the state, determined by the energy and the parameters.

Appendix A.9 holds the proofs, the response of the entropy (II.09.T03), and an example off the Gibbs family in which mean energy and entropy do not fix the weights (II.09.X01).
