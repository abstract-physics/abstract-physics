# Time averages and maximum entropy

*Paper IV, chapter 4.*

## 1. The time average against the state of largest entropy

$$\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)\ \text{ for every }\rho\quad\Longleftrightarrow\quad P_EAP_E=c_EP_E\ \text{ for every }E .\qquad\text{(IV.04.T01)}$$

In finite dimension and in units with the action constant one, $H$ is self-adjoint with eigenvalues $E$, $P_E$ is the projection on the sector of $E$ and $d_E$ the dimension of the sector, $\rho$ is a preparation with weights $w_E=\mathrm{Tr}(\rho P_E)$, $A$ is self-adjoint, and the $c_E$ are numbers. On the analysis side $\bar\rho=\sum_EP_E\rho P_E$ is the limit of the time average $\bar\rho_T=\frac1T\int_0^Te^{-iHt}\rho\,e^{iHt}dt$. On the statistics side $\sigma=\sum_E\frac{w_E}{d_E}P_E$ is the state of largest entropy, the maximum-entropy state, among all states with these weights (IV.04.D01), a law chosen for this comparison and obtained without solving the evolution.

The element of $\rho_t$ between levels $E\ne E'$ carries the phase $e^{-i(E-E')t}$, whose average over $[0,T]$ has modulus at most $2/(T|E-E'|)$; with $g$ the least distance between two distinct values of $E$, in the Hilbert–Schmidt norm (for a single value $\bar\rho_T=\rho$),

$$\lVert\bar\rho_T-\bar\rho\rVert\le\frac{2\lVert\rho-\bar\rho\rVert}{T\,g},\qquad\mathrm{Tr}(\bar\rho A)=\sum_E\mathrm{Tr}(P_E\rho P_E\,P_EAP_E),\qquad\mathrm{Tr}(\sigma A)=\sum_E\frac{w_E}{d_E}\mathrm{Tr}(P_EAP_E).$$

For scalar compressions both traces are $\sum_Ec_Ew_E$, which depends on the shared weights alone: the readings on which the two sides agree for every preparation are exactly those whose time-averaged value the shared weights already fix, so the law is not tested on them. As states, $\bar\rho=\sigma$ exactly when every block $P_E\rho P_E$ is a multiple of $P_E$, and the von Neumann entropies are ordered, $S(\rho)\le S(\bar\rho)\le S(\sigma)$. The law need not be compatible with the composition of systems: for two uncoupled systems the product of their states $\sigma$ is in general not the state $\sigma$ of the whole when the total energy is its only label (IV.04.X01).

## 2. Correlations averaged over the starting time

For operators inserted at fixed times relative to a starting time $s$, with ordered product $M$ in the Heisenberg picture, the bound on the time average and the Cauchy–Schwarz inequality give, in Hilbert–Schmidt norms (IV.04.T03),

$$\Big|\frac1T\int_0^T\mathrm{Tr}(\rho_sM)\,ds-\mathrm{Tr}(\bar\rho M)\Big|\le\frac{2\lVert\rho-\bar\rho\rVert\,\lVert M\rVert}{T\,g},$$

and the limit equals $\mathrm{Tr}(\sigma M)$ for every preparation exactly when the compressions of $M$ are scalar. The correlation at a fixed starting time is in general not given by $\sigma$.

## 3. Counted weights and the Gibbs weights

A system with one state for each number $k$ of quanta exchanges them with a reservoir of $M$ two-level units, with $n$ quanta in total, $k<n<M$, and every joint configuration counted once. The weight of the system is $\binom{M}{n-k}$, and its successive ratio lies below the constant ratio $n/(M-n)$ of the Gibbs weights $e^{-\beta k}$, with $\beta$ taken from the filling of the reservoir, $e^{-\beta}=n/(M-n)$, by the gap in the last term below, which is exact and of order $1/M$ at fixed filling and bounded $k$ (IV.04.T02):

$$\frac{w_{k+1}}{w_k}=\frac{n-k}{M-n+k+1}=\frac{n}{M-n}-\frac{kM+n}{(M-n)(M-n+k+1)} .$$

Both sides of this comparison are statistical.

Appendix A.4 holds the proofs, the conditions in full, two routes to correlations in one model (IV.04.C01), and time averages on the cycles of an invertible map (IV.04.T04).
