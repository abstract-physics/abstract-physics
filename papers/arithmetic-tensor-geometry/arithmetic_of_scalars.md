# Prime exponents and logarithmic loss

*Topical paper, chapter 2.*

## 1. The balance over the primes

$$\sum_p\lambda\,v_p(m)\log p=\lambda\log m . \qquad\text{(ATG.02.T01)}$$

$m$ is a positive integer, $v_p(m)$ the exponent of the prime $p$ in $m$, and $\lambda>0$ the arithmetic scale; $\lambda\,v_p(m)\log p$ is the loss of $m$ at $p$. The balance is the factorization into primes (I.21.T04) with the loss of $p$ calibrated to $\log p$, which is a choice; conversely, coefficients $c_p$ with $\sum_pv_p(m)\,c_p=\lambda\log m$ for every positive integer $m$ are $c_p=\lambda\log p$.

Each loss is of first degree in the scale (ATG.02.X03): as $\lambda$ tends to zero the losses of every positive integer tend to zero, and the slopes

$$v_p(m)\log p$$

at all primes determine the integer; $12$ has the slopes $2\log2$ and $\log3$, and $18$ has $\log2$ and $2\log3$. The common zero is a zero of a reading in the sense of I.20.X01.

## 2. The product formula of a number field

For $x\ne0$ in a number field $K$ of degree $d$, with the theory of Dedekind (ATG.02.K01),

$$\sum_vn_v\log|x|_v=0 \qquad\text{(ATG.02.T03)}$$

the sum over all places $v$, with $n_v=e_vf_v/d$ at a finite place above $p$, where $e_v$, the depth of $p$ at $v$, is the ramification index and $p^{f_v}$ the number of elements of the residue field, and $n_v=[K_v:\mathbb R]/d$ at an infinite one; $|x|_v=p^{-r_v(x)/e_v}$ at a finite place, with $r_v(x)$ the depth (valuation) of $x$, and the usual absolute value at an infinite one. It follows by counting one quotient in two ways: for integral $a\ne0$ the size of $\mathcal O_K/a\mathcal O_K$ is $\prod_vp^{f_vr_v(a)}$ over the finite places by the factorization of ideals, and, as the index of a lattice, $|\det M_a|=\prod_\sigma|\sigma(a)|$ over the embeddings, $M_a$ the multiplication by $a$. The logarithms, divided by $d$, give the formula for $a$, and quotients give it for every $x\ne0$.

Appendix A.2 gives the proofs, examples in which the conditions on the scalars fail, and the comparison of loss and height for integer matrices (ATG.02.T05).
