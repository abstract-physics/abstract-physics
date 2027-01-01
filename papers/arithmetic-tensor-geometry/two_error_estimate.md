# Stability under errors of norm and divisibility

*Topical paper, chapter 15.*

## 1. A norm error and a divisibility error

$$(1-\alpha-\beta)\big(\mathcal P(Y)-\mathcal P(Z)\big)\le(\alpha+\beta)\,\mathrm{diam}(S)\log_2D_Y+\Delta(S)\log_23 .\qquad\text{(ATG.15.C01)}$$

$Y$ is a product of shared labels on a finite set $S$ of the plane (C2), with $D_Y$ entries, and $Y=Z+G+L$, the entries of $Z$ in $2^{-b}\mathbb Z$ and those of $G$ in $2^q\mathbb Z$, $b\ge0$ and $q\ge1$ integers, and $L$ the error of norm; $\alpha=\log_2(1+3\|L\|_F/\|Y\|_F)$ and $\beta=b/(b+q)$, with $\alpha+\beta<1$; $\Delta(S)$ is the half-perimeter, and $\mathcal P$ the supremum of the values, in logarithms to the base two, of the compatible planar spectral systems of ATG.13.K01. The estimate is conditional on the cited inequality of OpenAI (2026a) (ATG.15.K01): with $\theta=1-\alpha-\beta$, $d=\mathcal P(Y)-\mathcal P(Z)$ and $K_A=\max(0,\mathcal P(A)-\mathcal P(Y))$,

$$\theta d\le\alpha K_L+\beta K_G+\Delta(S)\,h_2(\theta,\alpha,\beta).$$

The cited work bounds the two correction terms, $K_L,K_G\le\mathrm{diam}(S)\log_2D_Y$, since moving all legs to one point of $S$ costs at most that much; and the entropy $h_2$ of three classes, to the base two with $0\log_20=0$, is at most $\log_23$.

## 2. The lower bound for tensor powers

Let $Y$ be fixed and $Z_n$ approximate $Y^{\otimes n}$ with $\alpha_n\to0$ and $\beta_n\to0$. If the estimate holds for every $n$, then for every $\varepsilon>0$ (ATG.15.C02)

$$\frac{\mathcal P(Z_n)}n\ge\mathcal P(Y)-\varepsilon\qquad\text{for all large }n,$$

because $\log_2D_{Y^{\otimes n}}=n\log_2D_Y$ and $\mathcal P(Y^{\otimes n})=n\mathcal P(Y)$.

Appendix A.15 holds the proofs, the steps of the proof of the cited inequality in that work, and the monotonicity used in its reduction (ATG.15.T01).
