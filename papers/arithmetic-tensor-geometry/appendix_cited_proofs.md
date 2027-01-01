# Appendix C: the proofs of the cited theorems, restated

This appendix restates, largely in the notation of this paper (powers are written without the tensor sign, and symbols not defined here are those of the sources), how the cited works prove the three results on which chapters 14 and 15 rest: the height estimate (ATG.14.K01), the passage to all algebraic numbers and all scales (ATG.14.K03), and the inequality (D) (ATG.15.K01). It is a guide to the mechanisms. Nothing in it is a result of this paper, nothing in it is verified here, and no statement of the paper depends on it: the statements depend on the cited theorems themselves. The sources are the authority for every step.

## C.1 The height estimate (H)

The source is OpenAI (2026b), Sections A3 to A6. Suppose that the decompositions forbidden by (H) exist for arbitrarily large $m$.

**Step 1: the error is made small at all places together.** A bound on the displacement of points allows the positions to be approximated by rational ones at a cost of $m$ times an arbitrarily small constant; a positive gap is kept, and the points are dilated to integral ones. With
$$
2\eta=-\frac{\sum_\Sigma n_va_v}{\sum_\Sigma n_v}>0
$$
the vector $(-m(a_v+2\eta))_v$ has weighted sum zero. The theorem of the units for the $\Sigma$-units gives one unit $u$ whose logarithmic sizes approximate this vector up to a bounded error. The full rank needed here is more than the product formula: the units of Dirichlet span the lattice of the infinite places, and the finiteness of the class group makes a power of each chosen prime ideal principal, which gives the finite directions. All decompositions are multiplied by $u$; geometric values and integrality outside $\Sigma$ are kept. Writing $T_*$ for the scaled left side,
$$
\log F_v(E_v)\le-\eta m,\qquad\log F_v(Z_v)\le Cm,
$$
$$
H(E_v)\le H(T_*)+W(S)\log2,\qquad H(Z_v)\le H(T_*)-m\delta .
$$
For a rational $0<\gamma<\eta/(2(C+\eta))$, in products of the decompositions the terms with a fraction of factors $Z$ at most $\gamma$ have a mean logarithmic norm at most $-\eta m/2$, and those with a fraction at least $\gamma$ have a mean geometric cost at most $H(T_*)+W(S)\log2-\gamma m\delta$.

**Step 2: the two savings are separated.** A blocked comparison $X\preceq Y$ (Definition A.2) asks that, for every integral accuracy, every rate and every bounded partition of seeds, $X^n$ be approximated for large $n$ by few integral block restrictions of $Y^n$, up to errors that are divisible by a high power of two and small at every infinite place. The chosen modular spectral functional is monotone for this order. About $J^2$ copies of $T_*$, scaled by $1/J$, are placed in a unit square, with shared labels along the two directions that fix the positions; here the planar spectrum enters. Lemmas A.7, A.8 and Corollary A.9 give boundary tensors $C_*$, $D_*$, $Y_*$ and an integer $m_0$, independent of $J$, with
$$
H(Y_*)<H(D_*),\qquad D_*^J\preceq R_J=G_J^{m_0}C_*^J,\qquad R_J^n=\mathcal F_v+\mathcal C_v,\quad F_v(\mathcal F_v)\le e^{-10J^2n}.
$$
The terms of low fraction form $\mathcal F_v$. After the hidden positions are contracted, the blocks of the terms of high fraction admit a simulation from $Y_*^{Jn}$ at an arbitrarily small positive rate. The exponents of the error of low fraction grow with the area, while the accuracy needed on the boundary grows with the length.

**Step 3: the local simulations are joined into one global test.** Maps at an infinite place can enlarge $\mathcal F_v$, so it cannot simply be discarded. In a finite extension one lift of each infinite place approximates the original maps; at the other lifts a centred random rounding in an integral basis controls the squared norms. The order of the choices is: the block maps and a fraction of error, then an exponent of approximation, then the degree of the extension, then the length of the chunks. A union bound gives one lift for all places. The trace of the lifted output to the field, $U$, satisfies $U=V_v+O_v(e^{-10J^2n})$ at the chosen finite places and $U=P+A_v+O_v(2^{-hn})$ at the infinite ones, with $V_v$ and $A_v$ simulated from the high fraction. The Chinese remainder theorem approximates all finite coefficients of the $V_v$ by one $V$, keeping integrality elsewhere; a simultaneous rounding treats the infinite places. The rule of batching then gives $D_*\preceq Y_*$, against $H(Y_*)<H(D_*)$.

*What this uses.* The square, the comparison of blocks and the estimates of lifting are technical results of the source. The two principles and the product formula supply none of them.

## C.2 From one number field to all algebraic numbers and all scales

The source is OpenAI (2026b), Sections A7 to A9, together with the proof of Theorem 1.3 of OpenAI (2026c).

**Additive evaluations (Lemma A.10).** The multiplicities of mixed products are taken as variables. Homogeneity on powers allows rational multiplicities; subadditivity on products gives convexity; the extraction of a non-zero coordinate $a$ gives $\log|a|_v\le p(x+[A])-p(x)\le p_v(A)$, a Lipschitz bound in finite dimension. At interior points of differentiability the substitution of products gives the additivity of the coordinates of the gradient, and the grouping of $(A+B)^n$ by binomial counts gives the bound of an ordinary sum for them. Compactness serves all finitely many requirements.

**Shared bits (Lemma A.11).** $M$ copies are arranged in a large box with local checks of parity. A formula for the rank of cuts in a direction keeps the geometric value $MH(T)$. Integral checks do not raise the cost at the finite places. At infinity random signs remove the cross terms and random flips of a bit halve the expected squared norm at each interior check; there are $o(M)$ checks on the boundary. Markov's inequality and a union bound over the subexponentially many terms of the short decompositions give a saving of the logarithmic norm of at least $k\log2/2-o(1)$ per copy.

**All algebraic numbers (the proof of Theorem 1.3).** The algebraic numbers are exhausted by an increasing sequence of totally imaginary fields. At each level the values of a functional lie in compact intervals and the conditions are closed, so the space of admissible data is compact and, by countably many evaluations at rational placements, metrizable. (1) The geometric functionals are restricted to each level and a diagonal subsequence is taken. (2) At each prime the law of the pair of a place and a functional is put on the first coordinates, and a diagonal subsequence is taken over the primes. (3) The compatibility of two levels holds eventually with probability one and is closed, so the support of the limit consists of coherent families; the tower formula for local degrees keeps the weights. (4) For each integral tensor and each $\varepsilon>0$ the late laws are concentrated on the closed set $P(T)\le H(T)+\varepsilon$, hence so is the limit; this is done on one support for all tensors. (5) The inequality passes to the limit for finite sets of primes by bounded continuous evaluations, and then to all primes because the losses are non-negative.

**Every scale.** With one law per prime, $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$ keeps products and integral restrictions, and block sums by ATG.14.T03; the result at scale one for the rescaled positions, multiplied by $\lambda$, is the result at scale $\lambda$, by the homogeneity of degree one of $H$.

## C.3 The inequality (D)

The source is OpenAI (2026a), Sections 7 and 8. Write $w_*$ for the value of $Y$ enlarged by the probes of the next paragraph, and $d=\mathcal P(Y)-\mathcal P(Z)$. If $Z=0$, every non-zero entry of $Y$ differs from $G$ by at least one, against $\alpha<1$; the case $d\le0$ is immediate. Suppose (D) fails strictly; by ATG.15.T01 it fails by a margin $\eta>0$ for all fractions $p_L\le\ell$, $p_G\le u$ with $\ell>\alpha$, $u>\beta$ close.

**Probes.** Lemma 8.2 adjoins common probe wires $P$ for $Z$, $L$, $G$ and probes $P_0$ for the binary selector, such that at every non-expanding image the values are within $\delta$ of the bounds. The probes are added to both sides and cancel in the end.

**The box.** With a formal lattice on the positions, one tile is put at each centre of a box of side $R$, with ports at the neighbouring centres divided by $R$; for every shared label the symbols at its ports are required to add to zero modulo the size of its alphabet, and missing ports become external legs. This is repeated $t=R^3$ times. For a direction that separates the points of each label, a sweep in decreasing projection shows that the other inputs determine the port of largest projection: the ideal boundary has entries $0,\pm1$ and its support projects bijectively onto the incoming words. The count of the projections gives the flux $Nw_*$ with $N=tR^{r-1}$, and Lemma 7.1 forces every uniform spectral upper bound of an approximation of the boundary, within the errors allowed, to be at least the flux minus $o(N)$.

**The two errors.** With $\epsilon=\|L\|_F/\|Y\|_F$, expand $Y=(Y-L)+L$. Independent signed permutations make the expected Gram matrix of the input a multiple of the identity at each step, and the part with more than $\ell n$ occurrences of $L$ is bounded by $2^{A/2}[(1+3\epsilon)2^{-\ell}]^n$ with $A=O(N)$ input bits: this is the origin of $\alpha$. Then expand $Y-L=Z+G$: terms with more than $un$ copies of $G$ have a binary valuation at least $n(uq-(1-u)b)>0$: this is the origin of $\beta$.

**The count.** The $t$ copies at each centre are grouped by the three counts; a multinomial coefficient is at most $2^{th_2(p)}$. The cost per tile of a pattern of counts is at most $w_*-p_Zd+p_LK_L+p_GK_G+\Delta(S)h_2(p)+3\delta\le w_*-3\eta/4$. Moving the external legs to a fixed mesh and transmitting the pattern along a spanning tree cost $o(N)$ and $\eta N/4$ at most. The upper bound then falls short of the flux by at least $\eta N/4-o(N)$, against Lemma 7.1.
