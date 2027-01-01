# Stationary action and the canonical equations

*Paper II, chapter 4.*

## 1. The stationary history

$$\frac{d}{dt}L_v(q,\dot q,t)=L_q(q,\dot q,t) . \qquad\text{(II.04.T02)}$$

$L(q,v,t)$ is a function of class $C^2$ of the configuration, the rate and the time, $L_q$ and $L_v$ are its partial derivatives, and $S[q]=\int_{t_0}^{t_1}L(q,\dot q,t)\,dt$ is the action functional on histories of class $C^2$. A history is stationary, $dS_q[\eta]=\frac{d}{d\epsilon}S[q+\epsilon\eta]\big|_{\epsilon=0}=0$ for every variation $\eta$ with $\eta(t_0)=\eta(t_1)=0$ (II.04.D01), exactly when the equation holds on $[t_0,t_1]$. A closed response is the differential of a functional on a star-shaped region (I.04.T06); the equation does not fix the functional (I.05.X04), and the functional is chosen. One integration by parts gives

$$dS_q[\eta]=\int_{t_0}^{t_1}\Big(L_q-\frac{d}{dt}L_v\Big)\eta\,dt+\Big[L_v\,\eta\Big]_{t_0}^{t_1} .$$

The boundary term is $p\,\eta$: on a stationary history the canonical momentum $p=L_v$ is the response of the action functional to a displacement of an end point. With the choice $L=\tfrac12m|v|^2-V(q)$, for which $V$ of class $C^1$ suffices because $L_v=m\dot q$, the momentum is $p=m\dot q$ and the equation is $m\ddot q=-\nabla V$ (II.04.T03).

## 2. The Legendre map and the canonical equations

At a fixed time $t$ let the map $v\mapsto p=L_v(q,v,t)$ be invertible for each $q$, with an inverse $v=\varphi(q,p,t)$ that is differentiable in $(q,p)$, and put $H(q,p,t)=p\,\varphi-L(q,\varphi,t)$. The pair of equations $p=L_v(q,\dot q,t)$, $\dot p=L_q(q,\dot q,t)$ holds at that time exactly when (II.04.T01)

$$\dot q=\partial_pH,\qquad\dot p=-\partial_qH .$$

These are the canonical equations of $H$; II.05.D01 defines them for any differentiable $H$, whether or not it comes from a Lagrangian. They follow from $dH=\varphi\,dp-L_q\,dq$ at fixed $t$, the terms in $d\varphi$ cancelling because $L_v=p$ along $\varphi$. For $L=\tfrac12mv^2-V$ the inverse is $\varphi=p/m$ and $H=p^2/2m+V$.

## 3. The Hamilton–Jacobi equation

For $H$ and $s(q,t)$ of class $C^2$, the flow of the canonical equations carries the graph $p=\partial_qs$ at one time into the graph at another exactly when $\partial_ts+H(q,\partial_qs,t)$ does not depend on $q$ on a connected domain of configurations; a function of time alone is absorbed into $s$ without changing the graph, which gives (II.04.T05)

$$\partial_ts+H(q,\partial_qs,t)=0 .$$

Appendix A.4 holds the proofs, the full conditions, the action functional of pairs, which needs no Legendre map (II.04.T04), two Lagrangians whose Legendre map is not invertible (II.04.X01, II.04.X02), and a potential from the cost of deformation of scale blocks (II.04.T06).
