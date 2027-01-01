# Conservation along Hamiltonian trajectories

*Paper II, chapter 5.*

## 1. The condition of conservation

$$\partial_tF+\{F,H\}=0 . \qquad\text{(II.05.T04)}$$

A differentiable observable $F(q,p,t)$ is constant along every solution of the canonical equations $\dot q=\partial_pH$, $\dot p=-\partial_qH$ exactly when this holds, provided that a solution passes through every point at every time; the bracket is $\{f,g\}=\partial_qf\,\partial_pg-\partial_pf\,\partial_qg$. The condition is the chain rule along a solution (II.05.T01),

$$\dot f=\partial_tf+\partial_qf\,\dot q+\partial_pf\,\dot p=\partial_tf+\{f,H\} .$$

The bodies of this chapter have the inertial response $m\ddot q$ with $m>0$ constant and a conservative force $-\nabla V(q)$, $V$ of class $C^1$; both are constitutive choices, and with them the equation of motion is that of the Lagrangian $\tfrac12m|v|^2-V$ of chapter 4 (II.04.T03). For $H=|p|^2/2m+V$ a pair of histories $(q,p)$ satisfies the canonical equations exactly when $p=m\dot q$ and $m\ddot q=-\nabla V$ (II.05.T01, II.05.D01), since $\partial_pH=p/m$ and $\partial_qH=\nabla V$. The equation of motion is an instance of the first principle: its solutions are the histories on which the two actions $q\mapsto m\ddot q$ and $q\mapsto-\nabla V(q)$ agree (II.05.P02, for a constant force). The form represents the law; the content of the law is in the two choices.

## 2. Energy, momentum and angular momentum

Each conserved quantity has its condition, and the condition is a property of $V$. For $V$ a function of the configuration alone, the energy is constant along every solution (II.05.T03),

$$\frac{d}{dt}\Big(\tfrac12m|\dot q|^2+V\Big)=0,\qquad\{H,H\}=0 .$$

For bodies at the places $\mathbf x_a$, the total momentum $\mathbf P=\sum_a\mathbf p_a$ is constant when $V$ depends only on the differences $\mathbf x_a-\mathbf x_b$, because $\dot{\mathbf P}=-\sum_a\nabla_aV$ and the invariance of $V$ under a common translation gives $\sum_a\nabla_aV=0$; the angular momentum $\mathbf L=\sum_a\mathbf x_a\times\mathbf p_a$ is constant when $V$ depends only on the distances $|\mathbf x_a-\mathbf x_b|$ (II.05.T04). For observables and $H$ of class $C^2$ the bracket and the product of two conserved observables are conserved.

## 3. The flow in the space of states

For $H$ of class $C^2$ the vector field of the canonical equations has divergence zero (II.05.T05),

$$\partial_q\partial_pH-\partial_p\partial_qH=0 .$$

By Liouville's theorem the flow, where it exists, preserves the volume of the space of states (phase space), and a density of class $C^1$ is transported by $\partial_tf+\{f,H\}=0$; the entropy $-\int f\ln f$ of a density is therefore constant under the flow, where the integral converges absolutely.

Appendix A.5 holds the proofs, the full conditions, the Newtonian energy reading from a clock rate (II.05.P01), the generator of a turning, where the step from first to second order (I.02.T02) is used (II.05.T06), the free rigid body (II.05.T07) and the orbit equation of the static family (II.05.C01).
