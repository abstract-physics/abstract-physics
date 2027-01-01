# Weighted averages and time averages

*Paper I, chapter 17.*

## 1. A time average and the state of largest entropy

$$\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)\ \text{ for every preparation }\rho\iff P_EAP_E=c_EP_E\ \text{ for every }E . \qquad\text{(I.17.C02)}$$

$H$ is a self-adjoint generator on a space of finite dimension, with spectral projections $P_E$; $\bar\rho$ is the average of the state $\rho$ over time, the limit as $T\to\infty$ of the mean of $e^{-itH}\rho\,e^{itH}$ over $0\le t\le T$; $\sigma$ is the state of largest entropy with the same weights $w_E=\mathrm{Tr}(\rho P_E)$ in the sectors; each $c_E$ is a number. The two states are

$$\bar\rho=\sum_EP_E\,\rho\,P_E,\qquad\sigma=\sum_E\frac{w_E}{d_E}\,P_E ,$$

with $d_E$ the dimension of the sector: the first keeps the state inside a sector and the second replaces it by the uniform one, so that they agree in a sector exactly when the state is already uniform there. For every function of the label

$$\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)\,w_E ,$$

which follows from the shared weights alone and does not test the statistical law.

The statement compares the two paths of derivation of the theory (I.17.D01): the analysis path, which starts from given elements and here uses the values of the label and the whole of $\rho$, and the statistics path, which starts from wholes and here uses the principle of largest entropy, an input that is not derived from the two principles. Neither path is the foundation of the other.

## 2. The weighted mean and affine laws

For real values, the weighted mean commutes with a change of values applied to every member, for all positive weights, exactly when the change is affine (I.03.P01, restated as I.17.T02). For the square the difference is the variance, for weights $\mu_i$ of total one (I.10.T03):

$$\sum_i\mu_iG_i^2-\Big(\sum_i\mu_iG_i\Big)^2=\sum_i\mu_i\Big(G_i-\sum_j\mu_jG_j\Big)^2 .$$

## 3. Aggregation in two steps

Aggregating weights along a map and then along a second map gives the same result as aggregating along the composite (I.17.T03):

$$\mathcal A_{32}\,\mathcal A_{21}=\mathcal A_{31} .$$

For positive weights, averaging inside the cells of a partition and then over the cells, with the totals as weights, likewise gives the average over the whole. The transport of readings through an aggregation is in general not multiplicative: the transported product of two readings is not in general the product of the transported readings.

Appendix A.17 gives the two paths in full (I.17.D01), the proofs, and the agreement of two routes to the correlations of a two-mode model (I.17.C01).
