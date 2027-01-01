# One realization shared by the deformation theory and its scale-dependent form

**The two theories.** Their core forms are stated in the part *The deformation theory and its scale-dependent form*, which precedes chapter 10.



**Original forms used.** The definitions and premises of the two theories are used, each kept unchanged. The lift from the smaller description to the larger is a right inverse that is not unique, within the general metric class of the scale-dependent theory.

**Proven results taken from other chapters.** This chapter uses the local model with one temporal, three spatial and one scale direction, under its conditions (I.09.C01 to I.09.C03, I.09.T02); the descent of an action along a map (I.03.T02); the criterion for an evolution on a quotient (I.06.T05); and the pullback to a configuration (I.10.T01).

**Choices introduced in this chapter.** The chapter chooses the *block realization*: metric data $g_{ij}(t,x,s)$, a clock rate $N(t,x,s)$ and a coefficient $h(t,x,s)$ of the scale direction, with no cross terms between the scale and the other directions. It is one class of metrics; the theory does not require it.

**Notation.** $s$ is the coordinate of scale. A *slice* is a set $s=s_0$. A *configuration* is a function $s=f(t,x)$; its graph is the set of states actually occupied. $\mathcal P$ is the restriction to a slice or a graph and $\mathcal I$ a lift in the other direction.

## Three places for the scale

**I.11.D01 (Definitions).**

1. *Independent scale.* The scale is a coordinate of its own: the data $g$, $N$, $h$ depend on $(t,x,s)$. This is the scale-dependent description.
2. *Fixed slice.* The scale is held at a value $s_0$: the data are $g(t,x,s_0)$, $N(t,x,s_0)$.
3. *Configuration.* The scale is a function of place and time, $s=f(t,x)$; the data are read on the graph of $f$.

**I.11.T01 (Theorem; when the scale counts as an independent direction; formal).** *(Proof: Appendix M.9.)* In a complete real inner product space of readings (a Hilbert space, or finite dimension), let $K$ be the closed span of the responses already present and $b$ a candidate direction. The *gap* $\Delta=\lVert b-P_Kb\rVert^2$ equals $\langle b,\,b-P_Kb\rangle$, is non-negative, and vanishes exactly when $b$ lies in $K$.

*(Formal: `direction_gap`. In a complex Hilbert space, with $K$ a closed complex subspace, the same proof applies; by hand.)*

A positive gap thus indicates one further independent local direction; at zero gap the candidate lies in the closed linear span of the directions already present. The inner product is defined on the space of readings and carries no information about a signature.

## Reduction: from the larger description to the smaller

**I.11.T02 (Theorem; formal).** *(Proof: by substitution, as for I.10.T01.)* On the graph of a configuration at fixed time, where $ds=\partial_if\,dx^i$, the length $g_{ij}dx^idx^j+h\,ds^2$ is that of the *effective metric*

$$(g_{\mathrm{eff}})_{ij}=g_{ij}\big|_f+h\big|_f\,\partial_if\,\partial_jf,\qquad N_{\mathrm{eff}}=N\big|_f .$$

If $g$ is positive and $h\ge0$, so is $g_{\mathrm{eff}}$ (formal: `reduced_metric`).

*(Formal: `effective_metric_on_graph`, `reduced_metric`. The details and the case of a configuration that depends on time are in chapter 10.)*

Reduction is thus a map $\mathcal P$ from the data of the scale-dependent description to data of the deformation theory. In the block class, at fixed time, this map always exists. It discards the dependence on the scale away from the graph.

## Lift: from the smaller description to the larger

**I.11.T03 (Theorem, a right inverse that is not unique; formal).** *(Proof: Appendix M.9.)* For any prescribed positive metric $g_0$ and clock rate $N_0$ of the deformation theory, and any $a$, $b$, the lift

$$g(s)=e^{2b(s-s_0)}g_0,\qquad N(s)=e^{a(s-s_0)}N_0$$

returns $g_0$ and $N_0$ on the slice $s=s_0$. Two lifts with different $b$ differ on every other slice when $g_0\neq0$. More generally: let $q_0$ be the effective metric of the deformation theory on a configuration $s=f$ with gradient $p=\nabla f$, let $h_0>0$ be the coefficient of the scale direction, and suppose $g_*=q_0-h_0\,pp^{\mathsf T}$ is positive definite. For an invertible $S$ with $S^{\mathsf T}S=g_*$ and any smooth family of invertible matrices $E(\sigma)$ with $E(0)=1$, the data $g(s)=S^{\mathsf T}E(s-f)^{\mathsf T}E(s-f)S$, $h=h_0$, $N(s)=e^{a(s-f)}N_0$ reduce at $s=f$ to $q_0$ and $N_0$ by I.10.T01. Distinct families $E^{\mathsf T}E$ give distinct extensions, $S$ being invertible.

*(Formal: `right_inverse_of_lift` and `lifts_differ_off_the_slice` for the scalar form of the first lift; `lift_recovers_metric_any_root` for the general lift with any $S$, $S^{\mathsf T}S=g_*$, of which the first lift is the case $p=0$, $E(\sigma)=e^{b\sigma}I$; `lift_recovers_metric` for a symmetric root $S$; `distinct_families_distinct_lifts` for distinct families, and `lift_not_unique` for one pair of them, $E=1$ and $E^{\mathsf T}E=e^{\sigma}$.)*

Hence $\mathcal P\mathcal I=\mathrm{id}$: every pair $(g_0,N_0)$ of the deformation theory is the reduction of a state of the scale-dependent form. The lift is not determined: the deformation theory does not fix what happens off the slice. The construction does not place every lift in the matrix family of chapter 9, and it supplies no dynamics.

**I.11.T04 (Theorem, simultaneous realization; formal).** Let $(N_1,q_1)$ and $(N_2,q_2)$ be two positive clock rates and positive definite spatial metrics of the deformation theory on one domain of time and space, and let $s_1\ne s_2$. Then there is one set of data $(N,g,h)$ of the scale-dependent form whose reduction on the configuration $s=s_1$ is the first pair and on $s=s_2$ the second. No relation between the two pairs is required.

*Proof.* Put

$$w(s)=\frac{(s-s_1)^2}{(s-s_1)^2+(s-s_2)^2},\qquad N=(1-w)N_1+wN_2,\qquad g=(1-w)q_1+wq_2,\qquad h=1 .$$

The denominator is positive because $s_1\ne s_2$; $0\le w\le1$, $w(s_1)=0$ and $w(s_2)=1$. For a non-zero spatial vector $v$, $g(v,v)=(1-w)\,q_1(v,v)+w\,q_2(v,v)>0$, and $N>0$ in the same way. On a constant configuration the gradient of $f$ vanishes, so I.11.T02 gives $(N,g)$ at that value of $s$. ∎ *(Formal: `interpolation_weight`, `interpolation_positive`, `interpolation_slices`, for the clock rate; `interpolated_metric_positive`, for the metric at each point: symmetry, positivity on every non-zero vector, and the two slices; `effective_metric_on_graph` with gradient zero for the reduction.)*

The statement is: for every two prescribed pairs there is one set of data. It does not say that one set of data fixed beforehand realizes every pair. An explicit geometry for the kinematic and the gravitational branch of the deformation theory, constructed differently (one set of data, the slice $s=0$ and a graph over it), is given in II.03.T06 to II.03.T08.

## Existence, reduction and two-way equivalence

Existence, reduction and two-way equivalence are three statements of different strength.

1. *Existence.* There is one realization in which both descriptions are obtained from the same actions: the positive matrix realization of chapter 9, read on a configuration. The squared length of an increment of the matrix is chosen as $\mathrm{Tr}\,(dR)^2$; with $\rho=r_*e^s$ and orthonormal coordinates $x_i$ of the traceless part this is $\rho^2\big(|dx|^2+(x\cdot dx)^2/(1-|x|^2)+ds^2\big)$, a member of the block class with $g_{ij}=\rho^2\big(\delta_{ij}+x_ix_j/(1-|x|^2)\big)$ and $h=\rho^2$ on the positive definite interior (Appendix M.9, I.10.T02). This holds for the metric data, under the conditions of chapter 9; the direction of history is not in that realization (Appendix A.9 (Conditions and open points of chapter 9)).
2. *Reduction.* The map $\mathcal P$ exists, and a reduced evolution on its image exists exactly when the full evolution respects the fibres of $\mathcal P$ (I.06.T05; chapter 16).
3. *Two-way equivalence.* This requires more, namely three conditions: that $\mathcal P\mathcal I=\mathrm{id}$, that $\mathcal I\mathcal P\simeq\mathrm{id}$, and that the readout of the larger description factors through $\mathcal P$. In the second condition, equivalence allows only a redundancy that is declared unobservable.

**I.11.X01 (Counterexample; the lift is not an inverse; formal).** By I.11.T03 two different lifts have the same reduction. Hence $\mathcal I\mathcal P$ is not the identity on the data of the scale-dependent description, and the two descriptions are equivalent only if the difference of the lifts is unobservable, which is a further condition on the readings and on the dynamics. *(Formal: `lifts_differ_off_the_slice`, `right_inverse_of_lift`.)*

No two-way equivalence of the two theories is claimed.

## The equations of chapter 11, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| data $g(t,x,s)$, $N(t,x,s)$, $h(t,x,s)$ | the block class; $g$ positive, $h\ge0$ for the effective metric on a graph; $h>0$ for the line element with the scale direction to be positive on every non-zero increment |
| $(g_{\mathrm{eff}})_{ij}=g_{ij}\vert_f+h\vert_f\partial_if\partial_jf$, $N_{\mathrm{eff}}=N\vert_f$ | a configuration $s=f$ at fixed time |
| $g(s)=e^{2b(s-s_0)}g_0$, $N(s)=e^{a(s-s_0)}N_0$ | any $a$, $b$; a right inverse of the restriction to $s=s_0$ |
| $\mathcal P\mathcal I=\mathrm{id}$ | holds for every such lift |
| $\mathcal I\mathcal P\simeq\mathrm{id}$ | not implied; needed for two-way equivalence |

## Conditions and open points of chapter 11

**Conditional results.** The common realization exists, for the metric data and without the direction of history, under the conditions of chapter 9.

**Representability alone.** That the deformation theory can be *written* as a slice of the scale-dependent form does not make the two equivalent, and does not supply dynamics off the slice.

**Missing steps.**
- A two-way equivalence is not shown and is not claimed; the condition for it is named.
- The dynamics of the scale is not prescribed by the lift.
