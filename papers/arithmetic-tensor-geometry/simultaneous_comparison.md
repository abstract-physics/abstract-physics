# Prime losses bounded by the height of a tensor

*Topical paper, chapter 14.*

## 1. The bound at all primes

$$P_\lambda(T)\le H(T),\qquad\sum_p\mathbb E_{\lambda,p}\big[H(T)-P_\lambda(T)\big]\le\lambda\,h_\infty(T) .\qquad\text{(ATG.14.K03)}$$

$T$ is a non-zero integral placed tensor over $\overline{\mathbb Q}$ and $\lambda>0$ the scale; $H$ is one geometric tensor functional; $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ is a local functional at the placement $\mathbf x$ of the sites, the functional $P_1$ at the scale one being drawn, together with a place above the prime $p$, from one probability law for each prime; $h_\infty(T)=\frac1{[K:\mathbb Q]}\sum_\sigma\log\|\sigma T\|_F$ is the height at infinity, $K$ a number field that contains the coefficients and $\sigma$ its embeddings. The comparison is a cited theorem, OpenAI (2026c), Theorem 1.3, not verified here. For a fixed tensor and a fixed sample the loss $L(\lambda)=H-P_\lambda$ is concave and non-decreasing, and $L(\lambda)/\lambda$ is non-increasing.

## 2. The finite losses of one number field

Under C3 with a totally imaginary number field $K$, let $F_v(T)$ be the largest absolute value of a coefficient at a finite place and the Euclidean norm at an infinite place, and $n_v$ the weights of the places. Suppose, for a geometric value $H(T)$ and expected local values $\mathbb EP_v(T)$, the two inequalities that the cited comparison gives for one number field,

$$P_v(T)\le H(T)+\log F_v(T)\ \text{ at every place},\qquad\sum_vn_v\big(\mathbb EP_v(T)-H(T)\big)\ge0 .$$

Then for a non-zero tensor of algebraic integers (ATG.14.C02)

$$0\le\sum_{v\nmid\infty}n_v\big(H-\mathbb EP_v\big)\le\sum_{v\mid\infty}n_v\big(\mathbb EP_v-H\big)\le h_\infty(T).$$

At the finite places $F_v(T)\le1$, so that $P_v\le H$; the finite terms of the second inequality are then separated from the infinite ones. Without the second inequality the separate upper bounds give no bound on the sum of the finite losses.

Appendix A.14 holds the route of the sources to the comparison, the criterion for common probability laws with its proof (ATG.14.T02), and block sums under a change of scale (ATG.14.T03).
