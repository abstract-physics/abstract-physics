# Evolution after the removal of scale

*Paper I, chapter 16.*

## 1. The condition for a reduced evolution

$$\big(\exists\,V_t:\ P\,U_t=V_t\,P\big)\iff\big(PG_1=PG_2\Rightarrow P\,U_tG_1=P\,U_tG_2\big) . \qquad\text{(I.16.T01)}$$

For every admissible $t$ and all states $G_1$, $G_2$: a reduced evolution $V_t$ of the readings exists exactly when equal readings stay equal. $P$ is the map, onto its image, that removes the scale, and $U_t$ is the full evolution, with $U_{t+s}=U_tU_s$. This is the criterion of I.06.T05 with $P$ the removal of scale: $U_t$ must respect the fibres of $P$. If $V_t$ exists, equal readings evolve to $V_t$ of one reading; conversely $V_t$ is defined on a reading as the reading of the evolved state of any state with that reading, and the condition makes the choice of state immaterial. Then

$$V_{t+s}(PG)=P\,U_t(U_sG)=V_t(P\,U_sG)=V_tV_s(PG) .$$

The reduced evolution is unique on the image of $P$, and its datum is a reading: the criterion is exactly what makes a reading a sufficient datum. The class of admissible states and parameters is part of the statement; on a smaller class of states the condition is weaker.

## 2. A scale that cannot be removed

Let a state be a pair $(x,s)$ with $P(x,s)=x$ and (I.16.X01)

$$U(x,s)=(x+s,\,s) .$$

The states $(0,0)$ and $(0,1)$ have the reading $0$; after the evolution their readings are $0$ and $1$. One such pair refutes the reduction (I.16.T02), so no evolution of $x$ alone exists; with $s$ retained, $U$ is a well-defined evolution. Whether a set of readings is complete depends on the readings and on the dynamics together, not on the number of coordinates: under $\dot x=-ax+bs$, $\dot s=-cs$ with $b\neq0$ the reading $x$ fails and the pair $(x,\dot x)$ succeeds, since $s=(\dot x+ax)/b$ (I.16.X02).

## 3. A scale action under a linear aggregation

Let $F(r)=\sum_kr^kP_k$ be a scale action with complementary projections (chapter 21, I.21.C01), over an infinite field, and $A$ a linear aggregation. An induced action on the aggregated readings exists exactly when (I.16.T03)

$$P_k(\ker A)\subseteq\ker A\qquad\text{for every }k .$$

The fibres of a linear map are the translates of its kernel, so they are respected exactly when the kernel is kept by every $F(r)$, $r\neq0$. For $v$ in the kernel this is $\sum_kr^kAP_kv=0$ for infinitely many $r$, which makes every $AP_kv$ vanish.

Appendix A.16 gives the proofs, two populations whose equal mean and variance do not determine the later mean (I.16.X03), and a scale action without an induced action (I.16.X04).
