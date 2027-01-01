# Contact and collective couplings read from correlations

*Paper III, chapter 10.*

## 1. The initial slope of the connected signal

$$i\hbar\,D_c'(0)=\gamma+\int w\,|u|^2|v|^2\,dx . \qquad\text{(III.10.T03)}$$

Two species of bosons are prepared in $\Phi=a_1^\dagger(u)\,a_2^\dagger(v)\,\Omega$, with $u$ and $v$ unit vectors in the form domain of $h_0$ and $\Omega$ the vector without particles. The connected part of the correlation of the pair, called here the connected signal, is

$$D_c(t)=\langle\Phi,U(t)\Phi\rangle-\langle u,e^{-ith_0/\hbar}u\rangle\,\langle v,e^{-ith_0/\hbar}v\rangle ,$$

$w\ge0$ is the bounded weight of the contact term between the species, and $\gamma\ge0$ the strength of the only collective term, $\gamma N_1N_2$; the evolution $U$ is that of chapter 7 with $2s>d$. The slope, taken as $i\hbar\,D_c'(0)$, is a difference of values of forms of the energy: $\langle\Phi,U(t)\Phi\rangle=\int e^{-ite/\hbar}\,d\mu_\Phi(e)$, where $\mu_\Phi$ is the spectral measure of $\Phi$, with $\int e\,d\mu_\Phi=\widetilde q[\Phi]<\infty$, so that $i\hbar$ times the derivative at zero is $\widetilde q[\Phi]$; the same holds for the two factors without contact, and the difference of the forms is the right side. The statement is of first order in $t$ at $t=0$.

## 2. Two distances separate the couplings

For $d=1$, Gaussian packets $u(x)=(\pi\sigma^2)^{-1/4}e^{-x^2/2\sigma^2}$ and $v=u(\cdot-\ell)$, and a constant weight $w_0$, the slope $S(\ell)=i\hbar\,D_c'(0)$ is $\gamma+L\,e^{-\ell^2/2\sigma^2}$ with $L=w_0/(\sqrt{2\pi}\,\sigma)$. A positive reading at one distance is given by different pairs $(\gamma,L)$, while the reading zero is given only by $\gamma=L=0$; two distances with $r_j=e^{-\ell_j^2/2\sigma^2}$, $r_1\ne r_2$, determine both (III.10.T04):

$$L=\frac{S(\ell_1)-S(\ell_2)}{r_1-r_2},\qquad\gamma=\frac{r_1S(\ell_2)-r_2S(\ell_1)}{r_1-r_2} ,$$

and a third distance tests the model. With $L=\gamma>0$ the ratio $S(2\sigma)/S(0)$ is $(1+e^{-2})/2\approx0.568$; a contact term alone gives $e^{-2}\approx0.135$, a collective term alone $1$. These values are predictions of the model, which assumes a collective term exactly independent of the distance, a constant contact weight and packets of known shape.

## 3. Direct and spectral evaluation of correlations

A correlation of finite order, with smeared insertions $a(f_j)$, $a^\dagger(f_j)$ in a fixed order and a preparation with finitely many particles, is evaluated in two ways: with the evolution $U(t)$ itself, or with $U_\Lambda(t)=\sum_je^{-ite_j/\hbar}P_H(I_j)$, a sum over disjoint bins $I_j$ that cover $[0,\Lambda]$, with representatives $e_j\in I_j$, where $P_H$ are the spectral projections of $H$ and the mesh is the greatest width of a bin. For every vector $\xi$ (III.10.C02)

$$\lVert(U_\Lambda(t)-U(t))\xi\rVert\le\frac{|t|\cdot\mathrm{mesh}}{\hbar}\lVert\xi\rVert+\lVert P_H((\Lambda,\infty))\xi\rVert ,$$

so that $U_\Lambda(t)\xi\to U(t)\xi$ as the mesh tends to zero and $\Lambda$ to infinity. Both evolutions conserve the number of particles, so finitely many insertions reach only finitely many sectors, on which they are bounded (III.10.C01). With the factors replaced one at a time, the spectral value converges to the direct one, for the same preparation, generator and order of insertions.

Appendix A.10 gives the conditions and proofs, the correlations of the two modes (III.10.T01), the compression of the continuum to them (III.10.T02) and the convergence of finite-mode calculations (III.10.C03).
