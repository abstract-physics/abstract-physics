# Planar and arithmetic bounds for each copy of a tensor

*Topical paper, chapter 16.*

## 1. Powers of a tensor from the two principles

$$G_n=T^{\otimes n},\qquad\rho_n(G_n)\in\bigotimes_{x\in S}V_x^{\otimes n} .\qquad\text{(ATG.16.C01)}$$

For every tensor $T$ admitted by C1 there is a joint realization of the two principles, the second with the source $K=T^2$, whose term $G_n$ of index $n$ is the $n$-th tensor power of $T$; the regrouping $\rho_n$ makes it a tensor on the sites $x\in S$, with the space $V_x^{\otimes n}$ at the site $x$ (ATG.01.T02, ATG.01.T04). The regrouping permutes the basis, so that divisibility, largest absolute value and Euclidean norm of the coefficients are unchanged.

## 2. The planar value and the prime losses of each copy

Under C2, on the cited theorems ATG.13.K01 and ATG.15.K01 and with the bounds of the correction terms assumed in ATG.15.C01 for every power, let $T=Y$ be a product of shared labels with supports $I_\nu$ and alphabets $d_\nu$, with approximants $Z_n$ as in ATG.15.C02. Then

$$\mathcal P(\rho_n(G_n))=n\sum_\nu\Delta(I_\nu)\log_2d_\nu,\qquad\liminf_{n\to\infty}\frac{\mathcal P(Z_n)}n\ge\sum_\nu\Delta(I_\nu)\log_2d_\nu .$$

Under C3, on the cited comparison ATG.14.K03, for $T$ non-zero and integral and $U_n=\rho_n(G_n)$,

$$0\le\frac1n\sum_p\mathbb E_{\lambda,p}\big[H(U_n)-P_\lambda(U_n)\big]\le\lambda\,h_\infty(T),$$

with one law for each prime on the functionals at scale one, the same for all $T$ and $n\ge1$ and carried to every $\lambda>0$ by $P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda)$. The three values add on the powers, $H(U_n)=nH(T)$, $P_\lambda(U_n)=nP_\lambda(T)$, $h_\infty(U_n)=nh_\infty(T)$, and the comparison for $U_n$ is divided by $n$.

## 3. One realization for each tensor

Taking $n=1$ returns the comparison for an arbitrary admissible $T$, because a realization is constructed for each $T$; one realization covers only the terms it generates. The two estimates enter as cited theorems of the theory of spectra and of heights and are not consequences of the two principles; the realization does not use them.

Appendix A.16 holds the proof and a table of what is proved, cited or conditional in the paper (ATG.16.P01).
