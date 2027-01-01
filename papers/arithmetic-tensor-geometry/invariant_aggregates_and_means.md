# Invariant means under transformations

*Topical paper, chapter 11.*

## 1. The criterion for an invariant mean

$$M(f\circ R)=M(f)\ \ (R\in\mathcal R)\ \text{ has a solution }M\ \iff\ \text{no }b\in B\text{ has }\inf_Xb>0 . \qquad\text{(ATG.11.T02)}$$

$X$ is a non-empty set, $\mathcal R$ a family of self-maps of $X$, with no inverse, angle or period assumed, $M$ a linear functional on the bounded real functions of $X$ with $M(1)=1$ and $M(f)\ge0$ for $f\ge0$, and $B=\mathrm{span}\{f-f\circ R\}$ the space of differences. That the observations are the bounded real functions and the means are positive linear functionals is a choice. An invariant mean vanishes on $B$, so that $b\ge\varepsilon>0$ would give $M(b)\ge\varepsilon$; conversely, since $B=-B$, the condition gives $\sup b\ge0$ for every $b\in B$, the zero functional on $B$ lies below the supremum, which is sublinear, and the Hahn–Banach theorem extends it to $M\le\sup$ on all bounded functions. Applied to $f$ and $-f$ this gives $\inf f\le M(f)\le\sup f$, so that $M$ is positive and $M(1)=1$.

One self-map $R$, with or without an inverse, always has an invariant mean (ATG.11.T03), since

$$g-g\circ R\ge\varepsilon>0\ \Longrightarrow\ g(x)-g(R^nx)\ge n\varepsilon$$

contradicts the boundedness of $g$.

## 2. The mean of a square

For finitely many real values $\varphi$ with positive weights of total one (ATG.11.T04, which restates I.17.T04),

$$M(\varphi^2)=M(\varphi)^2\iff\varphi\ \text{is constant on the support} ,$$

because the difference of the two sides is $M\big((\varphi-M(\varphi))^2\big)$. Hence an average of characters is multiplicative exactly when, for each argument, the characters agree on the support. A direct average over the actions therefore does not in general produce the evaluations of chapter 12.

Appendix A.11 gives the proofs, the factorization of an invariant map (ATG.11.T01), and two maps without a common mean (ATG.11.X01).
