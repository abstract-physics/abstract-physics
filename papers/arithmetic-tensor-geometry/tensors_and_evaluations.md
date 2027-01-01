# Additive values of tensor products

*Topical paper, chapter 12.*

## 1. The logarithmic law

$$H=w\log\varphi,\qquad H(T\otimes U)=H(T)+H(U) .\qquad\text{(after ATG.12.T03)}$$

Under condition C1, $T\otimes U$ is the product of independent composition, and an evaluation $\varphi$ is a non-negative real function of the tensors on supports of at least two sites with $\varphi(0)=0$, $\varphi(1)=1$, which is additive on block sums, multiplicative on products and does not increase under restriction by local linear maps; $w\ge0$ is a constant. For tensors with $\varphi>0$ the law holds because $\varphi$ multiplies on products, and up to the constant $w$ it is the only non-decreasing function of $\varphi$ with this property, since the values of $\varphi$ contain the positive integers (ATG.12.T05) and are closed under products; on all positive reals a non-decreasing function on the positive reals with

$$g(xy)=g(x)+g(y)\quad\text{is}\quad g(x)=w\log x,\qquad w=g(e)\ge0 \qquad\text{(ATG.12.T03)}$$

with no continuity assumed. Since $\varphi$ adds on block sums, for $w>0$ $H\big(\bigoplus_jT_j\big)=w\log\sum_je^{H(T_j)/w}$, the soft maximum $\mathrm{soft}_w$ of the values $H(T_j)$.

## 2. Shared labels and block sums

A shared label of $d$ values on a set $I$ of sites is $D_I(d)=\sum_{j\le d}\bigotimes_{x\in I}e_j$. On its own support it is a block sum of $d$ units, so that for the evaluation of section 12.1 $\varphi(D_I(d))=d$ and $H(D_I(d))=w\log d$. For any additive value $H$ that does not decrease in $d$ and is unchanged by trivial factors at further sites (from ATG.12.T05),

$$H(D_I(d))=W(I)\log d ,$$

with a weight $W(I)\ge0$ of the support; chapter 13 gives it in the plane.

The law of block sums holds without being assumed (ATG.12.T06): if $P$ adds on independent products, is unchanged by local permutations, relabellings and padding by zeros, does not increase under block projections, and the value of an ordinary sum of $k$ terms exceeds the largest value of a term by at most $C\log k$, then for non-zero $T_i$, with the $w$ of the shared labels, $h(t)=-\sum_it_i\log t_i$ and $\mathrm{soft}_0$ the maximum,

$$P\Big(\bigoplus_{i=1}^mT_i\Big)=\max_{t_i\ge0,\ \sum t_i=1}\Big\{\sum_it_iP(T_i)+w\,h(t)\Big\}=\mathrm{soft}_w\big(P(T_i)\big) ,$$

because the powers of a block sum group by types, and the words of one type form a shared label whose number of values is the multinomial coefficient.

Appendix A.12 gives the proofs, the objects of condition C1, and the rank as the only evaluation at two sites (ATG.12.T02).
