# Entropy under quantum operations

*Paper III, chapter 9.*

## 1. Operations that lower the entropy of no state

$$S(\Phi(\rho))\ \ge\ S(\rho)\ \text{ for every state }\rho\qquad\Longleftrightarrow\qquad\sum_iK_iK_i^\dagger=1 . \qquad\text{(III.09.T02)}$$

$\Phi(\rho)=\sum_iK_i\rho K_i^\dagger$ is an operation of one state space of finite dimension into itself, with $\sum_iK_i^\dagger K_i=1$, and $S(\rho)=-\mathrm{Tr}(\rho\ln\rho)$; the condition on the right says that the operation is unital, that is, preserves the identity, so that the uniform state (the maximally mixed state, a multiple of the identity) is unchanged. With $\lambda$ the eigenvalues of $\rho=V\,\mathrm{diag}(\lambda)\,V^\dagger$ and $\mu$ those of $\Phi(\rho)=W\,\mathrm{diag}(\mu)\,W^\dagger$, $\mu=D\lambda$ with $D_{jk}=\sum_i|(W^\dagger K_iV)_{jk}|^2$, a matrix with non-negative entries and, by the two conditions, unit row and column sums. Since $\eta(x)=-x\ln x$ is concave,

$$S(D\lambda)=\sum_j\eta\Big(\sum_kD_{jk}\lambda_k\Big)\ \ge\ \sum_{jk}D_{jk}\,\eta(\lambda_k)=S(\lambda).$$

Conversely, an operation that does not preserve the identity sends the uniform state to another state, whose entropy is below the largest value. No commutation of $\rho$ with the energy is assumed. The decay of the upper of two levels is not such an operation, and it lowers the entropy of the uniform state.

## 2. Closed evolution

For a unitary $U$ the state $U\rho U^\dagger$ has the same characteristic polynomial as $\rho$, so that every function of the spectrum is unchanged (III.09.T01):

$$S(U\rho U^\dagger)=S(\rho).$$

Closed evolution produces no entropy, whatever the energy is and however it depends on time; the change of the mean energy in it is work only.

## 3. One contact with a reservoir

Let a system in any state $\rho$ and a reservoir in its equilibrium state $\gamma=e^{-\beta H_R}/Z_R$ be initially uncorrelated and undergo any joint closed evolution. With $\Delta S_S$ the change of the entropy of the system and $\Delta E_R$ the change of the mean energy of the reservoir (III.09.C01),

$$\Delta S_S+\beta\,\Delta E_R\ \ge\ 0 .$$

The joint entropy is unchanged by section 9.2 and equals $S(\rho)+S(\gamma)$ at the beginning; at the end it is at most the sum of the entropies of the two parts; and the inequality of Klein for the reservoir gives $\Delta S_R\le\beta\,\Delta E_R$. With the heat $Q=-\Delta E_R$ and the work $W=\Delta U_S-Q$, where $U_S$ is the mean energy of the system, this reads $\Delta S_S\ge\beta Q$ and, for $T=1/\beta>0$, $W\ge\Delta(U_S-TS_S)$. It is a statement about the total change from an uncorrelated initial state; for repeated contacts, each with a fresh reservoir, the inequalities add.

Appendix A.9 gives the conditions and proofs, heat and work (III.09.D01), an example in which $\Delta S_S+\beta\,\Delta E_R$ later falls (III.09.X02), and jumps in detailed balance (III.09.C02).
