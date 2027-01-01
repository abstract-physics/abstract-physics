# Effective geometry on a configuration of scale

*Paper I, chapter 10.*

## 1. The metric and the dual vector on a configuration

$$g_{\mathrm{eff}}=g+h\,pp^{\mathsf T},\qquad p=\nabla f . \qquad\text{(I.10.T01)}$$

The measures are those of the block class, $d\Sigma^2=g_{ij}\,dx^idx^j+h\,ds^2$ and $d\tau=N\,dt$, a chosen class: $g$ is the metric of ordinary space, $h$ the coefficient of the scale direction and $N$ the clock rate. A configuration $s=f$ at fixed time selects a graph, and $p$ is the column of the partial derivatives $p_i=\partial_if$. On the graph the increment of scale is $ds=p\cdot dx$, so for every displacement $v$ within it

$$v^{\mathsf T}g\,v+h\,(p\cdot v)^2=v^{\mathsf T}\big(g+h\,pp^{\mathsf T}\big)v .$$

If $g$ is positive on non-zero vectors and $h\ge0$, so is $g_{\mathrm{eff}}$; the clock rate on the graph is $N$ evaluated there. The same substitution, now with $ds=f_t\,dt+\nabla f\cdot dx$, acts on dual vectors:

$$\omega\,dt-k\cdot dx-\kappa\,ds=(\omega-\kappa f_t)\,dt-(k+\kappa\nabla f)\cdot dx .$$

A frequency and a wave number read on a configuration are shifted by the conjugate $\kappa$ of the scale multiplied by the derivatives of the configuration. Frequency and wave number are the basic readings; no velocity enters.

## 2. A configuration that changes in time

When the configuration depends on time, the pullback acquires terms with $f_t$. In the positive matrix model (I.09.T02), with $\rho=\ell_*e^{f}$ and $\ell_*$ a reference length, the squared length $\mathrm{Tr}\big((dR)^2\big)$ of a displacement of the state $R=\rho\,Q(x)$ for $\lvert x\rvert^2=\mathrm{Tr}\,x^2<1$ is $\rho^2\,\mathrm{Tr}\big((dQ)^2\big)+d\rho^2$, because $\mathrm{Tr}\,Q^2=1$ gives $\mathrm{Tr}(Q\,dQ)=0$; written out (I.10.T02),

$$\rho^2\Big(\lvert dx\rvert^2+\frac{(x\cdot dx)^2}{1-\lvert x\rvert^2}\Big)+\big(\rho_t\,dt+\nabla\rho\cdot dx\big)^2 .$$

The term that mixes $dt$ and $dx$ is $2\rho_t\,(\nabla\rho\cdot dx)\,dt$, and the temporal direction carries $\rho_t^2\,dt^2$. The metric of section 10.1 is the part that does not contain $dt$; the other terms belong to the history of the configuration and to none of its fixed-time metrics.

## 3. Isometry and deformation under a change of scale

For a scale action $F(r)=\sum_kr^kP_k$ with complementary projections (chapter 21, I.21.C01), over an infinite field, and a reference pairing $g_0$, the transported pairing is, for $u$ in the range of $P_i$, $v$ in that of $P_j$ and $r\neq0$ (I.10.T04),

$$u^{\mathsf T}F(r)^{\mathsf T}g_0\,F(r)\,v=r^{\,i+j}\,u^{\mathsf T}g_0\,v .$$

Every $F(r)$ is an isometry of $g_0$ exactly when $g_0$ joins only weight spaces of opposite weights; a pairing that joins weights with $i+j\neq0$ is rescaled, and this is deformation. The pairing is a datum.

Appendix A.10 gives the proofs, the difference between a slice and an average over the scale (I.10.T03), and the average that is independent of the coordinate of scale (I.10.P01).
