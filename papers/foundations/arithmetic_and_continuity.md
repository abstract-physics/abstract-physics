# Discrete and continuous representations

*Paper I, chapter 21.*

## 1. Readouts with equal fibres

$$P_c=T\,P_d\ \text{ with } T \text{ a bijection}\quad\iff\quad P_d \text{ and } P_c \text{ have the same fibres} . \qquad\text{(I.21.T01)}$$

$P_d$ and $P_c$ are two readouts of one family onto their images, a discrete and a continuous one; such a $T$ is unique. If an evolution $U$ of the family induces evolutions $U_d$, $U_c$ of both readouts, then

$$T\,U_d=U_c\,T ,$$

which is a case of the relation $D\,T_d=T_c\,D$, in which a map $D$ from discrete to continuous data intertwines a discrete action $T_d$ with a continuous one $T_c$; here $D=T$, $T_d=U_d$ and $T_c=U_c$. It holds whenever both actions are induced from one evolution of common data. Two models are fully equivalent when a correspondence of their states reaches every state on both sides, preserves every reading and is preserved by every action (I.21.D01); this holds exactly when there is a bijection of the operational quotients, the sets of states modulo equality of all readings after every finite sequence of actions, that keeps every reading and intertwines every action. Finite checks do not establish it (I.21.X01).

## 2. Integral weights of a scale action

Let $F(r)=\sum_{k\in s}r^kP_k$ be the response of a scale action to the ratio $r$: matrices over a field of characteristic zero, $s$ a finite set of integers, with $F(1)=1$ and $F(rt)=F(r)F(t)$ for all $r$, $t$ of one infinite set of non-zero ratios. This is condition A; it does not follow from the two principles. Then (I.21.C01)

$$P_iP_j=\delta_{ij}P_i,\qquad\sum_kP_k=1,\qquad X=\sum_kk\,P_k ,$$

because $F(r)F(t)=\sum_{i,j}r^it^jP_iP_j$ and $F(rt)=\sum_k(rt)^kP_k$ agree for infinitely many $r$ and $t$, so that the coefficients of $r^it^j$ agree. The generator $X$ is $r\,\frac{d}{dr}F$ at $r=1$; its eigenvalues are the integers $k$ with $P_k\neq0$, the weights, and each projection is the Lagrange polynomial of $X$ at its weight. This is the known weight decomposition of a representation of the multiplicative group. The weights with their projections and the response at all ratios determine each other without any averaging. Composition alone does not give integral weights: $r\mapsto r^{\sqrt2}$ satisfies the law of composition and has none (I.21.X02).

## 3. Exponents of primes and the logarithm

For finitely supported families of integers $n=(n_p)$ on the primes (I.21.T04),

$$D(n)=\sum_pn_p\ln p$$

is additive and injective, and its image is dense in the line: it carries the multiplication of positive rational ratios to the addition of logarithms, and factorization inverts it on its image. No single exponent $n_p$ is a continuous function of the ratio, since the ratios $(p^n+1)/p^n$ tend to one while their exponent of $p$ is $-n$.

Appendix A.21 gives the proofs, the binary records with their isometry onto the unit interval (I.21.T03), and, under cited hypotheses, the response on a dense set of scales (I.21.C02).
