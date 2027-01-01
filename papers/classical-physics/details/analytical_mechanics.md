# Analytical mechanics

**Results of Paper I used.** The chapter uses the notion of an admissible variation (I.20.D02) and the following results. A response is the differential of an action functional on a star-shaped region when it is closed (I.04.T06). For the linear response of first order in the time treated in Paper I, tests in the interior recover the equation (I.05.T06; cited for comparison). The equation does not fix the action functional; the response fixes it up to a constant on a star-shaped region (I.05.X04).

**Premises of this chapter.**

- *(L1) The action functional.* $S[q]=\int_{t_0}^{t_1}L(q,\dot q,t)\,dt$ with $L$ of class $C^2$, on histories of class $C^2$.
- *(L2) Admissible variations.* Variations $\eta$ of class $C^2$ with $\eta(t_0)=\eta(t_1)=0$, otherwise arbitrary.
- *(L3) The source of the chosen action.* For the mechanics of chapter 5, $L=\tfrac12m|v|^2-V(q)$. This is a choice of realization: by I.05.X04, other functionals give the same equation.

**Notation.** $v$ stands for the rate in $L(q,v,t)$; $L_q$, $L_v$ are the partial derivatives; $p=L_v$; $H=p\,v-L$.

**Known results.** The Euler–Lagrange equation, the Legendre correspondence, the canonical form and the Hamilton–Jacobi equation are classical: the first is in Lagrange (1788), the characteristic function in Hamilton (1834), the canonical equations in Hamilton (1835), the last in Jacobi (1837); a standard account is Arnold (1989).

## The first variation

**II.04.D01 (Definition).** The *first variation* of $S$ at $q$ in the direction $\eta$ is $dS_q[\eta]=\frac{d}{d\epsilon}S[q+\epsilon\eta]\big|_{\epsilon=0}$. A history is *stationary* if $dS_q[\eta]=0$ for every admissible $\eta$. The *canonical momentum* is $p=L_v(q,\dot q,t)$.

**II.04.T02 (Theorem, the Euler–Lagrange equation; formal).** Under L1,

$$dS_q[\eta]=\int_{t_0}^{t_1}\Big(L_q-\frac{d}{dt}L_v\Big)\eta\,dt+\Big[L_v\,\eta\Big]_{t_0}^{t_1}.$$

A history is stationary under L2 exactly when

$$\frac{d}{dt}L_v(q,\dot q,t)=L_q(q,\dot q,t)\qquad\text{on }[t_0,t_1].$$

*Proof.* Differentiating under the integral, $dS_q[\eta]=\int(L_q\eta+L_v\dot\eta)\,dt$; integrate the second term by parts. With L2 the boundary term vanishes. If the bracket vanishes the variation is zero. Conversely, if a continuous function $g$ has $\int g\,\eta\,dt=0$ for all admissible $\eta$, then $g=0$: where $g(t_*)\ne0$ take $\eta$ of one sign, supported in a neighbourhood of $t_*$ on which $g$ keeps its sign. ∎ *(Formal, for positions in a real normed space, hence for any number of degrees of freedom: the differentiation under the integral, `action_first_variation`, with the differential of $L$ as $L_q\eta+L_v\dot\eta$, `lagrangian_differential_split`; the formula with the boundary term, `first_variation_by_parts`; stationarity under L2 exactly when the equation holds on $[t_0,t_1]$, `stationary_iff_euler_lagrange`. For real functions the integration by parts with end points fixed, `first_variation_kinetic`; for a finite sum, where stationarity under interior variations is equivalent to the discrete equation at every interior index, `euler_lagrange_finite_dim`.)*

The boundary term is the response at the end points. It is $p\,\eta$: on a stationary history the canonical momentum is the response of the action functional to a displacement of an end point.

**II.04.T03 (Theorem, the mechanics of chapter 5; formal).** *(Proof: insert $L$ in II.04.T02.)* For $L=\tfrac12m|v|^2-V(q)$ with $V$ of class $C^1$ (for this $L$ the proof of II.04.T02 requires no more: along a history of class $C^2$, $L_v=m\dot q$ is of class $C^1$ and $L_q=-\nabla V(q)$ is continuous), $p=m\dot q$ and the Euler–Lagrange equation is $m\ddot q=-\nabla V$. *(Formal: the two derivatives of $L$, with the derivative of $V$ as its gradient, and the equation in both directions at an instant, `newtonian_euler_lagrange_iff`, with the parts `newtonian_lagrangian_derivatives`, `kinetic_lagrangian_gradient`, `newtonian_equation`; the insertion in II.04.T02, that the action is stationary exactly when the equation holds on $[t_0,t_1]$, for $V$ of class $C^1$, `newtonian_stationary_iff_class_one`, and with $p=m\dot q$ along the history for $V$ of class $C^2$, `newtonian_stationary_iff`; the form of II.04.T02 that this uses, for $L$ of class $C^1$ and a momentum of class $C^1$ along the history, `first_variation_by_parts_class_one`, `stationary_iff_euler_lagrange_class_one`.)*

For constant mass and a conservative force, stationarity of this functional and the equation of motion therefore select the same histories. For $V$ of class $C^2$ this is a case of I.04.T06: the response $-(m\ddot q+\nabla V)$ is closed.

## The Legendre map

**II.04.T01 (Theorem, the regular Legendre correspondence; formal).** At a fixed time, on which $L$ may also depend, let the map $v\mapsto p=L_v(q,v)$ be invertible for each $q$, with an inverse $v=\varphi(q,p)$ that is differentiable as a function of the pair $(q,p)$, $L$ being of class $C^2$ (L1), and put $H(q,p)=p\,\varphi-L(q,\varphi)$. Then

1. $\partial_pH=\varphi$ and $\partial_qH=-L_q(q,\varphi)$;
2. at each instant, the pair $p=L_v(q,\dot q)$, $\dot p=L_q(q,\dot q)$ holds exactly when $\dot q=\partial_pH$, $\dot p=-\partial_qH$.

For $L=\tfrac12mv^2-V$: $\varphi=p/m$ and $H=p^2/2m+V$.

*Proof.* (1) $dH=\varphi\,dp+p\,d\varphi-L_q\,dq-L_v\,d\varphi=\varphi\,dp-L_q\,dq$, because $L_v=p$ along $\varphi$. (2) $p=L_v(q,\dot q)$ exactly when $\dot q=\varphi(q,p)$, by invertibility; then $L_q(q,\dot q)=L_q(q,\varphi)=-\partial_qH$. ∎ *(Formal: for any number of degrees of freedom, `legendre_correspondence_several`; for one degree of freedom, `legendre_differential`, `legendre_regular`, `legendre_joint`, `hamilton_iff_lagrange`, `legendre_correspondence`; the case $L=\tfrac12mv^2-V$, `legendre_quadratic`.)*

In the formal statement positions and rates lie in a real normed space and momenta in its dual, with $L$ and the inverse differentiable everywhere as functions of the pair.

**II.04.T04 (Theorem, the action functional of pairs; formal).** For independent variations $\delta q$, $\delta p$ with $\delta q=0$ at the end points,

$$\delta\!\int(p\,\dot q-H)\,dt=\int\Big[\delta p\,(\dot q-\partial_pH)-\delta q\,(\dot p+\partial_qH)\Big]dt+\Big[p\,\delta q\Big],$$

and stationarity is equivalent to the pair of canonical equations. *(Formal: `action_variation_identity`, the identity of the integrands; the displayed formula, for $H$, histories and variations of class $C^1$ and with no condition on $\delta q$ at the end points, `pair_action_first_variation`; the equivalence of stationarity with the canonical equations, for $H$ and histories of class $C^1$, `pair_action_stationary_iff_class_one`, and of class $C^2$, `pair_action_stationary_iff`.)*

No Legendre map is used here: a function $H(q,p)$ of class $C^1$ suffices. On a solution the variation of the integrand is the exact derivative $\frac{d}{dt}(p\,\delta q)$.

## The Hamilton–Jacobi equation

**II.04.T05 (Theorem; formal in part).** *Conditions.* $H$ is of class $C^2$, so that the flow is unique. Let $s(q,t)$ be of class $C^2$. The flow of the canonical equations carries the graph $p=\partial_qs$ at one time into the graph at another exactly when $\partial_ts+H(q,\partial_qs,t)$ does not depend on $q$ (on a connected domain of configurations). A function of time alone can be absorbed into $s$ without changing the graph, which gives

$$\partial_ts+H(q,\partial_qs,t)=0 .$$

*Proof.* The graph is carried by the flow exactly when along every solution on it $\dot p=\partial_t\partial_qs+\partial_q^2s\,\dot q$, that is $-\partial_qH=\partial_q\partial_ts+\partial_q^2s\,\partial_pH$ at $p=\partial_qs$. Conversely, when this identity holds at every point of the graph, let $q$ solve $\dot q=\partial_pH(q,\partial_qs(q,t),t)$ from the place of a given point of the graph; the right side is of class $C^1$, so $q$ exists for times near the starting time. Put $p=\partial_qs(q,t)$; then $(q,p)$ satisfies the canonical equations, and by uniqueness it is the solution that starts at the given point of the graph, so this solution is on the graph for these times. The times at which the solution is on the graph thus form an open set, which is closed by continuity; so the solution stays on the graph as long as its configuration is in the domain of $s$. By the chain rule the right side of the identity minus the left is $\partial_q\big[\partial_ts+H(q,\partial_qs,t)\big]$. ∎ *(Formal, with the chain rule as a hypothesis: `hamilton_jacobi_gradient`, `hamilton_jacobi_iff`, and for several degrees of freedom `hamilton_jacobi_iff_pairs`; the chain rule for real functions, for one degree of freedom, `hamilton_jacobi_chain_rule`; the connected domain and the function of time, `hamilton_jacobi_function_of_time`. For several degrees of freedom: the chain rule, `hamilton_jacobi_chain_rule_several`; the gradient of the expression, `hamilton_jacobi_gradient_several`; that at a point of the graph the identity of the proof holds exactly when the expression has no gradient there, `graph_rate_under_flow`. Of the converse: that $(q,p)$ satisfies the canonical equations, `graph_curve_satisfies_canonical_equations`; the uniqueness, `integral_curves_eqOn_interval`; that a solution that is on the graph at one time stays on it, when $q$ exists on the whole interval of times and $s$ is given on all configurations and times, `graph_carried_into_itself`. By hand: the existence of the solutions, the continuation to the whole interval, and a domain that is not the whole space.)*

## Singular Legendre maps

**II.04.X01 (Counterexample: a momentum that vanishes identically; formal).** Let $L=\tfrac12v_1^2-V(q_1,q_2)$. Then $p_2=L_{v_2}=0$ for every rate: the Legendre map is not invertible. The Euler–Lagrange equations are $\ddot q_1=-\partial_1V$ and $0=-\partial_2V$: the second is a relation among configurations that contains no rate, that is, a constraint. No function $H(q,p)$ on all pairs reproduces these equations by II.04.T01. *(Elementary.)* *(Formal: `vanishing_momentum`; `legendre_map_not_injective`, that the map is not one-to-one; $p_1=v_1$ and the two equations, `constraint_from_vanishing_momentum`; the last clause, that no pair of functions of $(q,p)$, hence no pair of derivatives of an $H$, gives the equivalence of II.04.T01 (2), `no_hamiltonian_for_vanishing_momentum`.)*

**II.04.X02 (Counterexample: a Lagrangian of degree one; formal).** Let $L=\mu\sqrt{v\cdot v}$ on $v\ne0$. Then $p=\mu v/|v|$ depends only on the direction of $v$, so the map is not one-to-one; moreover, $p\cdot v-L=0$ identically. The action functional is invariant under a change of the parameter of the history, and the rate along the history is not fixed by the equations. *(Elementary.)* *(Formal: `degree_one_energy_zero`, `degree_one_momentum_direction`; that $p=L_v$, `degree_one_momentum`; the invariance of the action, `degree_one_action_reparametrization`; that with $q$ every history $q\circ\tau$, $\dot\tau>0$, solves the equations, `degree_one_rate_not_fixed`.)*

**The limitation.** II.04.T01 requires an invertible map $v\mapsto L_v$. Where the matrix $L_{vv}$ is singular the correspondence of this chapter does not apply: the equations can then contain relations without second derivatives (II.04.X01) or leave a rate undetermined (II.04.X02); these are two possible behaviours, not a classification (for $L=v^4/4$ the map $v\mapsto v^3$ is one-to-one and only its inverse fails to be differentiable at zero). Such systems are not treated in this paper. The Euler–Lagrange equation II.04.T02 does not need the map and remains valid for them.

## A potential from the cost of deformation

**II.04.T06 (Theorem; formal).** For $s\in\mathbb R^D$, $D\ge1$, and reciprocal blocks $F_i=\mathrm{diag}(e^{s_i},e^{-s_i})$, let $V(s)=\sum_ic_i\lVert F_i-I\rVert^2$ with $c_i\ge c_{\min}\ge0$, where $\lVert\cdot\rVert^2$ is the sum of the squares of the entries. Then

$$V(s)\ \ge\ c_{\min}\big(e^{|s|/\sqrt D}-1\big)^2 .$$

*Proof.* $\lVert F_i-I\rVert^2=(e^{s_i}-1)^2+(e^{-s_i}-1)^2\ge(e^{|s_i|}-1)^2$, and some coordinate has $|s_i|\ge|s|/\sqrt D$. ∎ *(Formal: `deformation_potential_lower`.)*

For $c_{\min}>0$ this is a potential that grows without bound in every direction, with one common lower bound. For $L=\tfrac12m|\dot s|^2-V(s)$ the motion in the scale coordinates is confined, by II.05.T03. It is an example of a source for the chosen action built from the scale blocks of I.21; it is not derived from the two principles.

## The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\frac{d}{dt}L_v=L_q$ | L1, L2: $L$ and $q$ of class $C^2$; end points fixed; variations arbitrary in the interior |
| $p=L_v$ | any $L$ of class $C^1$ in $v$ |
| $\dot q=\partial_pH$, $\dot p=-\partial_qH$ with $H=pv-L$ | $v\mapsto L_v$ invertible with differentiable inverse |
| $\partial_ts+H(q,\partial_qs,t)=0$ | $s$ and $H$ of class $C^2$, on a connected domain of configurations; up to a function of time |

**Data and uniqueness.** With $L_{vv}$ invertible the Euler–Lagrange equation can be solved for $\ddot q$, and a configuration and a rate at one time fix the solution locally when the right side is Lipschitz. The variational problem itself is posed with two end points; a stationary history between two given configurations need not exist and need not be unique. A stationary history need not be a minimizer.

**Units.** $S$ has the unit of energy times time; $p$ of $S$ over the unit of $q$.

## Conditions and open points of chapter 4

**Conditional.** The correspondence with the canonical form is proved for a Legendre map that is invertible with differentiable inverse.

**Representability alone.** The choice L3 of the action functional has this status: it is one functional with the given response.

**Not shown.**
- Systems with a singular Legendre map; they are stated as a limitation, with two examples (II.04.X01, II.04.X02).
- Existence of a stationary history between two given configurations; minimality.
- Variations that move the end points, beyond the boundary term displayed.
