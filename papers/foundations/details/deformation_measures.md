# Deformation measures: pullback, histories, and what slicing is not

**Starting point.** The chapter uses the block form of the metric and the clock rate, and the reading on a configuration (C2 and C5 of the scale-dependent form). Restriction, averaging and normalization are three different operations and are treated separately.

**Proven results taken from other chapters.** This chapter uses, in Appendix A.10 (Along a history), the matrix model (I.09.T02) and, in Appendix A.10 (Isometry against deformation under a scale action), the scale action with its integral weights (I.21.C01).

**Choices introduced in this chapter.** The chapter chooses the block class of metrics, which chapter 11 uses as well. In the matrix model the squared length of an increment is chosen as $\mathrm{Tr}\,\big((dR)^2\big)$. In Appendix A.10 (Along a history) the statement for a configuration that depends on time is made in the positive matrix model of chapter 9.

**Notation.** $p=\nabla f$ is the gradient of the configuration. $\mathcal P$ with weights $\mu_i$ summing to one denotes an average. A *scale action* is a family of linear maps $F(r)$, indexed by ratios $r\neq0$, with $F(1)=1$ and $F(rt)=F(r)F(t)$; its form $\sum_kr^kP_k$ is that of condition A (I.21.C01). In the matrix model the dilation $a_j\mapsto e^{u/2}a_j$ acts on the aggregates as $R\mapsto rR$ with $r=e^u$, a scale action with the single weight one. $g_0$ is a reference pairing.

## The pullback at fixed time

**I.10.T01 (Theorem; formal).** For every displacement $v$ within the graph of a configuration, with scale increment $p\cdot v$:

$$v^{\mathsf T}g\,v+h\,(p\cdot v)^2=v^{\mathsf T}\big(g+h\,pp^{\mathsf T}\big)v .$$

If $g$ is positive on non-zero vectors and $h\ge0$, so is $g+h\,pp^{\mathsf T}$ (formal: `reduced_metric`). The clock rate on the graph is $N$ evaluated there.

*Proof.* Substitute $ds=p\cdot dx$. ∎ *(Formal: `effective_metric_on_graph`, `reduced_metric`.)*

The same substitution acts on dual vectors: on a graph with $ds=f_t\,dt+\nabla f\cdot dx$,

$$\omega\,dt-k\cdot dx-\kappa\,ds=(\omega-\kappa f_t)\,dt-(k+\kappa\nabla f)\cdot dx .$$

*(Formal: `effective_dual_vector_on_graph`.)* A frequency and a wave number read on a configuration are therefore shifted by the conjugate of the scale. Frequency and wave number are the basic readings here; no velocity enters.

## Along a history

When the configuration depends on time, $ds=f_t\,dt+\nabla f\cdot dx$, and the pullback acquires terms with $f_t$.

**I.10.T02 (Theorem; in the matrix model; formal).** *(Proof: Appendix M.9.)* In the positive matrix model with $\rho=\ell_*e^{f}$, $\ell_*$ a reference length (written $r_*$ in chapter 9), the squared length of a displacement of the state, for $\lvert x\rvert<1$, is

$$\rho^2\Big(\lvert dx\rvert^2+\frac{(x\cdot dx)^2}{1-\lvert x\rvert^2}\Big)+\big(\rho_t\,dt+\nabla\rho\cdot dx\big)^2 ,$$

so the term that mixes $dt$ and $dx$ is $2\rho_t\,(\nabla\rho\cdot dx)\,dt$, and there is a term $\rho_t^2\,dt^2$ in the temporal direction.

*(Formal: the identity for the squared length, `time_dependent_configuration`; that the displacement of the state has the components used in it, `displacement_components`; that the squared length $\mathrm{Tr}(dR^2)$ is the sum of the parts of the traceless and of the central component, `trace_sq_traceless_plus_central`; also tested exactly.)*

The fixed-time pullback of I.10.T01 is thus the part of the full pullback that does not contain $dt$. The terms that contain $dt$ belong to the history of the configuration and are not part of any of its fixed-time metrics.

## Slicing is not averaging, and not normalization

**I.10.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* For real $G_i$ and weights $\mu_i$ summing to one,

$$\sum_i\mu_iG_i^2-\Big(\sum_i\mu_iG_i\Big)^2=\sum_i\mu_i\Big(G_i-\sum_j\mu_jG_j\Big)^2 .$$

With positive weights the average of the squares equals the square of the average exactly when all $G_i$ are equal.

*(Formal: `restriction_is_not_average`, `average_equals_restriction_iff`.)*

**I.10.X01 (Example; formal).** At a fixed position the average of the metric of the matrix model over a distribution of scales is the metric of the slice with $e^{2\bar s}=\mathcal P(e^{2s})$. When the scale varies, this is neither the slice at the mean of $e^s$ nor the slice at the mean of $s$: for $e^s=1,3$ with equal weights, the three give $e^{2s}=5$, $4$ and $3$. *(Lengths $1$ and $3$ have mean $2$ and root mean square $\sqrt5$.)* *(Formal: the average as a slice, for finitely many scales with non-negative weights of total one, `average_of_slices_is_slice`; the three values, `three_slices`.)*

The three operations are:

- *Slicing* (restriction) evaluates the data on one slice or graph. It uses no weights.
- *Averaging* integrates the data against weights over the scale. It depends on the weights, and by I.10.T03 the average of the square of a scalar agrees with the square of its average only when the scalar does not vary over the support of the weights. An average may still be the value on some other slice (I.10.X01).
- *Normalization* divides by a total, as in $Q=R/r$ of chapter 9. It removes the overall factor and changes no ratio.

**I.10.P01 (Proposition; formal).** *(Proof: Appendix M.9.)* A measure on the scale of the form $\mu(ds)=Z^{-1}\rho\sqrt h\,ds$, with $0<Z=\int\rho\sqrt h\,ds<\infty$, is unchanged under a change of the coordinate of scale, with $\rho$ and the readout treated as scalars. An average taken with the bare $ds$ is not. For $h=(1+s)^2$, $\rho=1$ and the reading $s$ on $[0,1]$, the invariant average is $5/9$ against $1/2$ for uniform $ds$ (and $1/3$ for uniform $du$ in the coordinate $u$ with $s=u^2$). *(Formal: the invariance for every density and reading, without continuity, under every injective differentiable change of coordinate on a measurable set, `scale_measure_invariant_general`; for a continuous integrand, under an increasing change of coordinate, `scale_measure_invariant`, and a decreasing one, `scale_measure_invariant_decreasing`; the numbers, `scale_average_numbers`, and the first with the measure written as $\sqrt h\,ds$, `scale_average_invariant_value`, by `sqrt_scale_coefficient`.)*

## Isometry against deformation under a scale action

**I.10.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $F(r)=\sum_kr^kP_k$ be a scale action over an infinite field, with complementary projections, and $g_0$ a reference pairing. Then between the weight spaces $i$ and $j$ the transported pairing $F(r)^{\mathsf T}g_0F(r)$ is $r^{\,i+j}$ times the reference pairing. Hence every scale is an isometry of $g_0$ exactly when $g_0$ joins only weight spaces of opposite weights.

*(Formal: `pairing_scales`, `isometry_of_opposite_weights`, `opposite_weights_of_isometry`, `opposite_weights_of_isometry_on`.)*

Whether a change of scale *deforms* the measures or leaves them unchanged is thus decided by the relation of the pairing to the weights. A pairing that joins weights $i$ and $j$ with $i+j\neq0$ is rescaled; this is deformation. The pairing itself is a datum, and the question which pairing is physical is not decided here.

## The equations of chapter 10, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $d\Sigma^2=g_{ij}dx^idx^j+h\,ds^2$, $d\tau=N\,dt$ | the block class |
| $g_{\mathrm{eff}}=g+h\,pp^{\mathsf T}$ | a configuration at fixed time |
| mixed term $2\rho_t(\nabla\rho\cdot dx)\,dt$ | a configuration depending on time; the matrix model |
| $\mathcal P(G^2)-(\mathcal PG)^2=\sum_i\mu_i(G_i-\mathcal PG)^2$ | weights summing to one |
| $F(r)^{\mathsf T}g_0F(r)=g_0$ for all $r$ | exactly when $g_0$ joins only opposite weights |

## Conditions and open points of chapter 10

**Conditional results.** I.10.T02 holds in the positive matrix model. I.10.T04 holds for a scale action with complementary projections over an infinite field.

**Representability alone.** The block form of the metric is a class chosen for the statements.

**Missing steps.**
- The time-dependent pullback is formal in the matrix model only.
