# Errors at finite resolution

*Paper I, chapter 19.*

## 1. From sampled points to a domain

Two Lipschitz readings that agree to the tolerance $\varepsilon$ on sampled points satisfy on the whole domain

$$\sup_{z\in D}d\big(O_1(z),\,O_2(Fz)\big)\le\varepsilon+(K_1+K_2)\,\delta . \qquad\text{(I.19.T02)}$$

$O_1$ on $Z_1$ and $O_2$ on $Z_2$ are readings with values in one metric space with distance $d$, $F:Z_1\to Z_2$ is a map, and $D\subseteq Z_1$ is the domain of observation; $Z_1$ carries a distance, in which the Lipschitz constants and $\delta$ are taken; $O_1$ and $O_2\circ F$ are Lipschitz with constants $K_1$, $K_2$ on a set containing $D$ and the sampled points, and every point of $D$ lies within $\delta$ of a sampled point. The readings agree to the tolerance $\varepsilon$ on $D$ when the supremum is at most $\varepsilon$ (I.19.D01); one uniform tolerance is a choice. The bound is the triangle inequality applied twice, through a sampled point $z'$ within $\delta$ of $z$:

$$d\big(O_1(z),O_2(Fz)\big)\le d\big(O_1(z),O_1(z')\big)+d\big(O_1(z'),O_2(Fz')\big)+d\big(O_2(Fz'),O_2(Fz)\big)\le K_1\delta+\varepsilon+K_2\delta .$$

A finite sample tests the sampled points only; without a bound of this kind it gives no information about the points between them. The Lipschitz condition is sufficient, not necessary: with moduli of continuity the same proof gives $\varepsilon+\omega_1(\delta)+\omega_2(\delta)$.

## 2. Tolerances under composition and observation

By the same inequality (I.19.T02), tolerances add under composition of comparisons, $\varepsilon_1+\varepsilon_2$, provided the second comparison holds on the image $F(D)$; a change of values with Lipschitz constant $K$ gives $K\varepsilon$; and if observed values lie within $\eta$ of the readings, agreement to $\varepsilon$ gives observed differences at most

$$\varepsilon+2\eta ,$$

while observed differences at most $\varepsilon'$ give agreement to $\varepsilon'+2\eta$.

## 3. Exact agreement and equivalence

Exact agreement on $D$ is the case $\varepsilon=0$ (I.19.T01):

$$O_1=O_2\circ F\quad\text{on }D ,$$

with no statement about points outside $D$. A bijection that preserves the readings and intertwines the actions gives exact agreement on every domain, also after the actions; the converse fails. Mathematical equivalence, agreement at finite resolution and empirical support are thus three judgments: the second relates two models to each other on a domain specified beforehand, in common units with a stated calibration, and the third requires compatibility of a model with independent data that have their own bounds, so that two models can agree with one another and both disagree with experiment.

Appendix A.19 gives the proofs, the rule of comparison in full (I.19.D01), and the three judgments.
