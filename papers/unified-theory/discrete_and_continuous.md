# Discrete and continuous dynamics at finite resolution

*Paper IV, chapter 8.*

## 1. Exact correspondence of a discrete and a continuous readout

$$P_c=T\,P_d,\qquad T\,U_d=U_c\,T . \qquad\text{(IV.08.T02)}$$

$P_d$ and $P_c$ are two readouts, a discrete and a continuous one, of one family of states onto their images; $U_d$ and $U_c$ are the evolutions that one evolution of the family induces on them. A bijection $T$ with $P_c=TP_d$ exists exactly when the two readouts have the same fibres, and it is then unique; the second relation follows for this $T$. In general, two models are fully equivalent exactly when there is a bijection of their quotients by indistinguishability that keeps every reading and intertwines every action (I.21.T01). When the two evolutions are not induced from common data, the second relation must be proved separately.

Three correspondences are exact, each on its domain: binary records modulo boundary pairs (the two expansions of one number) and the unit interval, with prepending a symbol $i$ acting on the reading $R$ as $R\mapsto(i+R)/2$ (IV.08.T03); the integral weights of a scale action with their projections and its response $r\mapsto\sum_kr^kP_k$ (IV.08.C01); the exponents of a positive rational and its logarithm (IV.08.T04).

## 2. A wave sampled on a chain

The samples of $\cos kx$ on a chain of spacing $a$, at the sites $x_n=na$ with $n$ an integer, are eigenvectors of minus the second difference divided by $a^2$, and the eigenvalue differs from that of the continuous wave by at most $k^4a^2/12$ (IV.08.T05),

$$\Big\lvert\frac{2(1-\cos ka)}{a^2}-k^2\Big\rvert\le\frac{k^4a^2}{12},$$

and the two eigenvalues are equal for no $k\ne0$. The sampling is one-to-one on $0\le ka\le\pi$; beyond it $k$ and $k+2\pi/a$ have the same samples. A standing wave $\cos(kx)\cos(c\lvert k\rvert t)$ and the nearest-neighbour chain started at rest from its samples, of frequency $2c\lvert\sin(ka/2)\rvert/a$, differ at the sites at the time $t\ge0$ by at most $t\,c\,\lvert k\rvert^3a^2/24$, with $c$ the wave rate (IV.02.T06, map 13). On pairs of a displacement and its rate in the span of the waves with $0\le ka<\pi$, an exactly intertwined evolution of the samples exists, $V_t=FU_tF^{-1}$ with $F$ the sampling; it is not local on the chain, and it is obtained by transport from the continuous side.

## 3. The type of a spectrum under finite observation

The average over $[-T,T]$ of the squared modulus of the return amplitude differs from its limit, for each pair of energies $E\ne E'$, by terms of modulus at most (IV.08.T07)

$$\frac{\lvert a\rvert}{T\,\lvert E-E'\rvert}$$

times the two weights, with $T>0$ and $a$ here the action constant; replacing each level by a band of the same weight and of half-width $\delta$ changes the return amplitude for $\lvert t\rvert\le T$ by at most $T\delta/\lvert a\rvert$. At a positive tolerance a finite window therefore does not distinguish close levels from a continuous band, while exact readings over all times do; the discrete description needs a separate hypothesis.

Appendix A.8 holds the proofs and domains, counterexamples showing that finite checks do not give full equivalence (IV.08.X01), and the response extended from dense sample scales under cited hypotheses (IV.08.T01).
