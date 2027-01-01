# Appendix M: mathematics

This appendix gives the steps by hand that the chapters refer to, and the numbers of the paper with the way each is recomputed.

## M.1 The grouping by types (ATG.12.T06)

Let $T=\bigoplus_{i=1}^mT_i$ with all $T_i\ne0$. The power $T^{\otimes n}$ is the block sum, over the words $i_1\dots i_n$, of the products $T_{i_1}\otimes\dots\otimes T_{i_n}$. Two words with the same numbers $\nu_i$ of occurrences differ by a permutation of the copies; since every block carries its label at every site, the permutation is a local relabelling at each site, under which $P$ is unchanged. The words of the type $\nu$ therefore form $n!/\prod_i\nu_i!$ blocks that are each equivalent to $\bigotimes_iT_i^{\otimes\nu_i}$ and are labelled by a common index, that is, the product $B_\nu=D_S(n!/\prod_i\nu_i!)\otimes\bigotimes_iT_i^{\otimes\nu_i}$.

*Lower bound.* The projection onto the blocks of one type does not increase $P$: $P(B_\nu)\le nP(T)$.

*Upper bound.* The block sum over the types is, after padding by zeros, an ordinary sum of at most $(n+1)^m$ terms, so it costs at most $C\,m\log(n+1)=o(n)$ more than its largest term.

*The value of a type.* By additivity and ATG.12.T05, $P(B_\nu)=w\log\frac{n!}{\prod_i\nu_i!}+\sum_i\nu_iP(T_i)$. For $t_i=\nu_i/n$,
$$
\Big|\frac1n\log\frac{n!}{\prod_i\nu_i!}-h(t)\Big|\le\frac{m\log(n+1)}n ,
$$
because $\frac{1}{(n+1)^m}e^{nh(t)}\le\frac{n!}{\prod_i\nu_i!}\le e^{nh(t)}$: the upper bound is the multinomial theorem applied to $1=(\sum_it_i)^n$, and the lower bound holds because the type $\nu$ is a most probable type among the at most $(n+1)^m$ types under the law $t$. The frequencies $\nu/n$ are dense in the simplex and $t\mapsto\sum_it_iP(T_i)+w\,h(t)$ is continuous, so dividing by $n$ and letting $n$ grow gives the maximum over the simplex, which is $\mathrm{soft}_w(P(T_i))$ by ATG.12.T04 (3). For $w=0$ the maximum is the largest term.

## M.2 The envelope (ATG.14.T01)

*Subadditivity.* If $T=\sum_iU_i$ and $T'=\sum_jU'_j$, then $T\otimes T'=\sum_{i,j}U_i\otimes U'_j$ with $c_v(U_i\otimes U'_j)=c_v(U_i)+c_v(U'_j)$, since $H$ adds and $F_v$ multiplies on products; the soft maximum of the costs of the products is the sum of the two soft maxima. Taking infima, $r_v(T\otimes T')\le r_v(T)+r_v(T')$.

*Bounds.* The decomposition into one term gives $r_v(T)\le c_v(T)$. For any decomposition, $F_v(T)\le\sum_iF_v(U_i)$ (at a finite place even the maximum), $H(U_i)\ge0$ and $w\ge1$ give $\log F_v(T)\le\log\sum_ie^{\log F_v(U_i)}\le w\log\sum_ie^{c_v(U_i)/w}$; the last step uses $\sum_ix_i\le(\sum_ix_i^{1/w})^w$ for $x_i\ge0$ and $w\ge1$.

*The limit.* The sequence $m\mapsto r_v(T^{\otimes m})$ is subadditive and bounded below by $m\log F_v(T)$; Fekete's lemma gives the limit of $r_v(T^{\otimes m})/m$, which is $p_v(T)$ and equals the infimum.

*Short decompositions.* Fix $\varepsilon>0$ and a decomposition of $T^{\otimes k}$ into $N$ terms with soft maximum at most $k(p_v(T)+\varepsilon)$. Its $j$-th power is a decomposition of $T^{\otimes kj}$ into the $N^j$ products of its terms. Group them by type, at most $(j+1)^N$ types; add the terms of one type. A type with $M$ terms of the same cost $c$ has, after the addition, $H\le c_H+W(S)\log M$ and $\log F_v\le c_F+\log M$, so its cost is at most $c+w\log M$, which is the contribution of the type to the soft maximum of the $j$-th power. Hence each of the at most $(j+1)^N$ terms costs at most $kj(p_v(T)+\varepsilon)$. Remainders of the exponent modulo $k$ are filled by copies of $T$. Zero terms are left out. For $\varepsilon=1/r$ choose thresholds $m_1<m_2<\dots$ such that for $m\ge m_r$ the logarithm of the number of types and the cost of the remainder, both divided by $m$, are below $1/r$, and use the decomposition of index $r$ for $m_r\le m<m_{r+1}$: this gives $e^{o(m)}$ terms of cost at most $mp_v(T)+o(m)$.

## M.3 The numbers of the paper

| Number | Statement | How it is recomputed |
|---|---|---|
| $3/2$ against $1$ on the unit triangle | ATG.13.D01, ATG.13.T01 | numerical integral of the directional width; the diameter from the three distances (Q01) |
| $2\log2$ against $\log2$ | ATG.02.X01 | the Lean statement `changed_normalization` |
| $1,2,4,8$ | ATG.01.X02 | exact Kronecker products (Q01) |
| eigenvalues $3/2,1/2$ and $2,1/2,1/2$ | ATG.13.X01 | Jacobi rotations on the arrays (Q01) |
| determinant $2$, $e=2$, $f=1$ for $1+i$ | ATG.02.T03 | exact arithmetic (Q02) |
| $\log(4/3)<\tfrac12\log5$ for $\mathrm{diag}(1,2)$ | ATG.02.T05 | from the invariant factors (Q02) |
| invariant factors $1,25$ of $5Q$ | ATG.17.X02 | the Smith normal form by exact row and column operations (Q02) |
| $u\approx1.15791748$, $\lvert y\rvert\approx0.29187878$ | ATG.03.T03 | bisection of the level function, 200 steps (Q03) |
| $200$ J, $1/3$ J/K | ATG.03.C05 | exact; the Lean statement `two_reservoir_example` and Q03 |
| $\log\frac{2}{1+5^{-2\lambda}}$ | ATG.17.X02 | from the invariant factors (Q02) |
| $\log\frac{2}{1+2^{-\lambda}}$ and its slope | ATG.03.C06 | from the exponents of the prime two in the diagonal entries (Q03) |
| periods $\pi/(2\omega)$, $\pi/\omega$, $2\pi/\omega$, and the table of five angles | ATG.03.C06 | the periods at 60 times and the table at its five angles, from the closed form of the state (Q03); minimality in Lean |
| $49/32$, $40/32$, $\log\frac{49}{40}$ | ATG.03.C08 | exact sums (Q06) |
| the four matrices: first returns $1,3,5,4$ and $\sigma h/e^2=1,\ 1/3,\ 2/5,\ 1/2$ | ATG.04.C07 | exact arithmetic (Q04) |
| common label $2$ of the labels $4$ and $6$; least common multiple $12$ | ATG.05.X01, ATG.05.T05 | exact (Q05); the first also the Lean statement `four_then_six` |
| $0.218$, $0.069$, $0.035$ of $T_F$; $E_F/8$, $E_F/32$, $E_F/72$ | ATG.06.C01, ATG.06.C02 | from the formulas and $\zeta(3/2)$ (Q07) |
| $0.10$ eV and $8.6\times10^{13}$ per cm$^2$ at $300$\ K | ATG.06.C03 | from the constants (Q07) |
| $h/2e=2.068\times10^{-15}$ Wb, $3h/e^2=77\,438.4\ \Omega$ | Appendix O | from $h$ and $e$ (O04) |
| $716.8^\circ$ against $720^\circ$ and $360^\circ$: $0.8$ and $94$ standard errors | Appendix O | from the measured value (O03) |
| $15$, $11$, $9$, $8$ motions of the scale model | ATG.07.C01 | a count of local motions among fields with polynomial components of low degree (Q08) |
| $n^2-1$ parts of the label $n$; linking $pq/g^2$ | ATG.08.C01, ATG.08.C03 | exact, on the closed space; the integral of Gauss (Q08) |
| $1728$, $2240$, $\frac{13}{36}$; readings $1.36$, $1.10$, $1.02$, $1.00$ | ATG.09.T01, ATG.09.C03 | exact determinants and response; a cubic lattice with three steps (Q09) |
| weight $1/\pi\varrho^5$; first harmonic $0.019$ for the radii $2^j$ | ATG.09.T04 | the Lean statement `weight_of_inverse_distance`; numerical sums (Q14, Q15) |
| thresholds $8t$, $16t$, $18t$; $14.4t$ of the form of the fourth degree; $7.37t$ and $7.87t$ at the densities $0.10$ and $0.02$ | ATG.09.C06 | the Lean statements `square_threshold`, `triangle_threshold`, `triangle_local` (below $18t$; at $18t$ by factoring the bracket), `quartic_form_threshold` (from the coefficients, which are by hand and are compared in Q15 with the closed form of the level, itself by hand); searches over the field and over all states on small cells, and the instability on the square lattice at finite density, outside premise MV (Q15) |
| the integers $3$, $12$, $10$ of a cascade; determinants $-5$, $7$ | ATG.10.C02, ATG.10.T07 | the Lean statements `golden_integer`, `silver_integer`, `golden_fifth`, `network_two_lines`, `network_three_lines`; Q11 |
| strengths $0.62$, $0.976$, $0.9987$ and the three further rows | ATG.10.C03 | means over 20000 places, with exact labels for the large ones (Q11) |
| constants $2\pi^2\tau/5=6.39$ and $\pi^2\sqrt2/4=3.49$; ratios from $1.0008$ (golden) and $1.0003$ (silver) | ATG.10.C04 | all pairs of 140 and of 111 lines (Q13) |
| strengths $1/729$ and $1/16$; one over the denominator at thirteen labels | ATG.10.C05, ATG.10.C06 | means over 69984 places (Q12) |
| angles $21.79^\circ$, $27.80^\circ$, $13.17^\circ$ and $36.87^\circ$, $22.62^\circ$, $28.07^\circ$ | chapter 10, remark on turned lattices | from the elements of the norms $7$, $13$, $19$ and $5$, $13$, $17$ (Q13) |

## M.4 Further proofs of statements with a formal part

The other steps by hand are in the chapters, at the statements concerned.

*On ATG.12.T01, last part.* Let $N'\ne0$ be a subspace of $V=\bigotimes_xV_x$ kept by every $\bigotimes_xf_x$. Take $v\in N'$ with a non-zero coefficient at the basis vector $\bigotimes_xe_{j_x}$. The local maps $f_x=e_{k_x}e_{j_x}^{*}$ send $v$ to that coefficient times $\bigotimes_xe_{k_x}$, for any choice of the $k_x$. So $N'$ contains every vector of the product basis. (Formal, for tensors given by their coefficients: `invariant_under_local_maps`; that the coefficients represent the tensor space: `coefficients_of_restriction`.)

*On ATG.13.T02 (3).* A real symmetric positive semidefinite matrix $B$ of rank $r$ has a factorization $B=XX^{\mathsf T}$ with $X$ of $r$ columns (from its eigenvalues and eigenvectors); conversely $XX^{\mathsf T}$ is positive semidefinite of rank at most the number of columns. With (1) and (2) of the statement this is the criterion for the plane, $r\le2$.

*On ATG.03.C06, the least periods* (formal: `occupation_least_period`, `entropy_least_period`, `vector_least_period`). If $\cos^2(\theta+\tau)=\cos^2\theta$ for all $\theta$ with $0<\tau<\pi$, then at $\theta=0$, $\sin\tau=0$, which is impossible. If the entropy repeats with $0<\tau<\pi/2$, then at $\theta=0$ the entropy of the occupation $\cos^2\tau\in(0,1)$ would be zero, while it is positive there. If $\cos(\theta+\tau)=\cos\theta$ for all $\theta$ with $0<\tau<2\pi$, then $\cos\tau=1$, which is impossible.

*On ATG.03.C06, the entropy of the reduced state.* The state is $\cos\theta\,|1\rangle|0\rangle-i\sin\theta\,|0\rangle|1\rangle$, already in the form of a Schmidt decomposition; the reduced state of each channel is diagonal with the entries $p=\cos^2\theta$ and $1-p$. (Formal: `two_channel_reduced_states`.)
