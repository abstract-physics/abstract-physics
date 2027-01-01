# Renormalization and closure under aggregation

*Paper IV, chapter 7.*

## 1. Successive changes of scale

$$\mathscr R_T(S)=-\ln T(e^{-S}),\qquad\mathscr R_{T_{32}}\big(\mathscr R_{T_{21}}S\big)=\mathscr R_{T_{32}T_{21}}S . \qquad\text{(IV.07.T01)}$$

$S$ is a functional on a finite set and $T$ a kernel with positive entries from a finer to a coarser set; $\mathscr R_T$ is the map that carries a functional of the finer description to that of the coarser one under the aggregation $T$. The composition is one line:

$$e^{-\mathscr R_{T_{21}}S}=T_{21}\,e^{-S}\ \Longrightarrow\ e^{-\mathscr R_{T_{32}}(\mathscr R_{T_{21}}S)}=T_{32}T_{21}\,e^{-S}.$$

A change of scale given as an aggregation thus composes by construction, and a reading that depends only on the coarsest description has the same weighted mean at every finer level, when the weight of a cell is the sum of the weights in it. What is not settled by this is whether the parameters of a model of fixed form are carried to parameters of the same form.

## 2. Decimation of a chain of two-valued variables

For a chain of variables $\pm1$ with weight $e^{Kss'}$ for neighbours, $K$ real, keeping every $b$-th variable, $b\ge1$, gives, up to a constant factor, a weight of the same form (IV.07.C03):

$$\tanh K_b=\tanh^bK ,$$

because $e^{Kss'}=\cosh K\,(1+ss'\tanh K)$, and in the product of $b$ bonds, summed over the variables between the ends, only $1+s_0s_b\tanh^bK$ remains, up to a constant factor. A change by the factor $a$ followed by a change by the factor $b$ is the direct change by the factor $ab$. Changes by integer factors alone define no derivative in the scale; for $K>0$ the continuation $t_l=t^{\,e^l}$ of $t=\tanh K$, with $l$ the logarithm of the factor, is the only one that is defined for every positive factor, composes and is continuous, and that changes by other than integer factors exist is an additional input. That a rule composes is necessary, and not sufficient, for it to be the change of scale of the model: the rule $K\mapsto K/b$ composes but is not the change of the chain (IV.07.X01).

## 3. The average over an unobserved coupling

In the two-mode model (section E.6) the coupling $g$ enters the connected correlation through a phase $e^{-ig\theta}$, with $\theta$ the time divided by the action constant, and the average with equal weights over the unobserved couplings $g_0\pm d$ is (IV.07.T02)

$$\tfrac12\big(e^{-i(g_0+d)\theta}+e^{-i(g_0-d)\theta}\big)=\cos(d\theta)\,e^{-ig_0\theta}.$$

A phase has modulus one; where $\lvert\cos(d\theta)\rvert<1$ no single real coupling gives the averaged phase at that $\theta$. The aggregation of the readings composes, but at such $\theta$ the coarser description is not a model of the same form with a changed parameter.

Appendix A.7 holds the proofs, the Gaussian parameters that close (IV.07.C01, IV.07.C02), and the condition under which a scale action passes to aggregated readings (IV.07.T03).
