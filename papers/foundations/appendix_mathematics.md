# Appendix M: mathematics

This appendix contains the proofs that are too long for the chapters; the text refers to them. Short proofs are given at the statement or in section M.9. This appendix gives the proofs and counterexamples of the reconstruction of an action, the selection of dimensions, the geometric maps and the projection of scale; the last two are short and stand in section M.9.

## M.1 A closed response has an action on a star-shaped region (I.04.T06)

Let $\alpha$ be a one-form of class $C^1$ on an open region star-shaped about $c_0$, with $D\alpha_c[u](v)=D\alpha_c[v](u)$ for all $u$, $v$ (closedness). Put $h=c-c_0$ and

$$S[c]=\int_0^1\alpha_{c_0+\tau h}(h)\,d\tau .$$

*Claim.* $dS_c(v)=\alpha_c(v)$.

*Proof.* Vary $c$ in the direction $v$; then $h$ varies by $v$ and the base point $c_0+\tau h$ by $\tau v$:

$$dS_c(v)=\int_0^1\Big(\alpha_{c_0+\tau h}(v)+\tau\,D\alpha_{c_0+\tau h}[v](h)\Big)\,d\tau .$$

By closedness $D\alpha[v](h)=D\alpha[h](v)$, so the integrand is

$$\alpha_{c_0+\tau h}(v)+\tau\,D\alpha_{c_0+\tau h}[h](v)=\frac{d}{d\tau}\Big[\tau\,\alpha_{c_0+\tau h}(v)\Big].$$

Integrating from $0$ to $1$ gives $\alpha_{c_0+h}(v)=\alpha_c(v)$. ∎

*Uniqueness up to a constant.* If $dS=dS'$ on a connected region then $S-S'$ has differential zero and is constant.

*Periods.* For two homotopic closed curves the difference of the integrals of $\alpha$ is the integral of $d\alpha=0$ over the surface between them. If all periods vanish, $S(c)=\int_{c_0}^c\alpha$ does not depend on the path; conversely $\oint dS=0$.

*The angle form (I.04.X02).* $\partial_x\big(x/(x^2+y^2)\big)=(y^2-x^2)/(x^2+y^2)^2=\partial_y\big(-y/(x^2+y^2)\big)$, so the form is closed. On the unit circle $(\cos t,\sin t)$ it is $(\sin^2t+\cos^2t)\,dt=dt$, with integral $2\pi$.

## M.2 The period of the response of a particle on a circle (I.05.T07)

For $u$, $v$ periodic together with their rates: $D\alpha_q[u](v)=\int_0^T\big(f'(q)\,uv+m\,\dot u\dot v\big)\,dt$ after one integration by parts; this is symmetric, so the response is closed. Along the loop $q+s$ the direction is $v=1$, and $\int_0^Tm\ddot q\,dt=0$ for a closed history. The period is

$$\int_0^{2\pi}\!\!\int_0^Tf(q(t)+s)\,dt\,ds=T\oint f .$$

With $F'=f$ on the line, $F(q+2\pi)-F(q)=\oint f$: the local action jumps by $T\oint f$ round the loop. One integration by parts, with $v$ and $\dot q$ periodic, gives $dS_q(v)=\int_0^T\big(f(q)\,v+m\,\dot q\,\dot v\big)\,dt=\alpha_q(v)$ for the local action, whatever the value of $\oint f$; the condition $\oint f=0$ serves only to make $S$ single-valued on the circle. If $\alpha_q(v)=0$ for every $v$, periodic variations $v\ge0$ of small support give $m\ddot q=f(q)$ at every time.

## M.3 Theorem T (I.09.C01)

*Statement.* Let $E$ be a non-zero real normed space of finite dimension and $C\subseteq E$ closed with $C\cap(-C)=\{0\}$ and $C\cup(-C)=E$. Then $\dim E=1$.

*Proof.* Suppose two vectors $u$, $w$ are linearly independent. For an angle $\theta$ put $v(\theta)=\cos\theta\,u+\sin\theta\,w$, which is never zero, and let $A=\{\theta:\ v(\theta)\in C\}$, a subset of the circle. $A$ is closed, because $C$ is closed and $v$ is continuous. Since $v(\theta+\pi)=-v(\theta)$, the set $A+\pi$ is $\{\theta:\ v(\theta)\in-C\}$. Totality gives $A\cup(A+\pi)=$ the whole circle; pointedness and $v\neq0$ give $A\cap(A+\pi)=\emptyset$. Neither set is empty, since each is the translate of the other. So the circle is the disjoint union of two non-empty closed sets, which contradicts its connectedness. Hence any two vectors are dependent, and the dimension is at most one; it is at least one because $E\neq0$. ∎

*Where closedness is used.* Closedness is used only to show that $A$ is closed. For the lexicographic order of the plane the corresponding set is a half-open arc, and the argument fails, as it must (I.09.X02).

## M.4 Theorem X (I.09.C02)

*Statement.* Let $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ be bilinear with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$. Then $d=3$ and $B=\gamma\,u\times v$ with $\gamma\neq0$.

*Proof.* Write $e_i$ for the basis vectors and $s_{ab}$ for the diagonal matrix with $-1$ at the two places $a\neq b$ and $1$ elsewhere; this matrix is a rotation. Equivariance on the pair $(e_i,e_j)$, in the component $k$, reads

$$s_{ab}(i)\,s_{ab}(j)\,B(e_i,e_j)_k=s_{ab}(k)\,B(e_i,e_j)_k .$$

Let $i\neq j$.

(a) Take $(a,b)=(i,j)$ and $k=i$ or $k=j$: the left side is $B(e_i,e_j)_k$ and the right side is its negative. So $B(e_i,e_j)$ has no component in the plane of the pair.

(b) For $k\notin\{i,j\}$ and $d\ge4$, choose $l\notin\{i,j,k\}$ and $(a,b)=(k,l)$: the left side is $B(e_i,e_j)_k$ and the right side its negative. So for $d\ge4$ every $B(e_i,e_j)$ vanishes, and $B=0$ by bilinearity, which is excluded. For $d\le2$ there is no $k$ outside the pair, so (a) alone gives $B=0$. Hence $d=3$.

(c) In three dimensions (a) gives $B(e_0,e_1)=\gamma\,e_2$. The cyclic permutation $e_0\to e_1\to e_2\to e_0$ is a rotation, and equivariance gives $B(e_1,e_2)=\gamma\,e_0$ and $B(e_2,e_0)=\gamma\,e_1$. From $B(u+v,u+v)=0$ follows $B(v,u)=-B(u,v)$. These nine values are those of $\gamma\,(e_i\times e_j)$, and two bilinear maps that agree on a basis are equal. If $\gamma=0$ then $B=0$, which is excluded. ∎

*Existence.* For a rotation $R$ of three dimensions, $R\,\mathrm{adj}\,R=\det R\cdot1=1$ and $R^{\mathsf T}R=1$ give $R^{\mathsf T}=\mathrm{adj}\,R$: each entry of $R$ is its own cofactor. The components of $(Ru)\times(Rv)$ are $\sum_k\mathrm{cof}(R)_{ik}(u\times v)_k$ identically, which is $\sum_kR_{ik}(u\times v)_k$.

*What the proof uses.* Of all rotations, the proof uses only the diagonal matrices with two entries $-1$ and one cyclic permutation. With the diagonal matrices alone, three dimensions admit a three-parameter family, one constant for each cyclic position; the cyclic permutation reduces it to one.

## M.5 Theorem S (I.09.C03)

*Statement.* Let $S$ be a set of complex $n\times n$ matrices, $n\ge1$, with no common invariant subspace other than zero and the whole space, and let $Z$ be self-adjoint and commute with every matrix of $S$. Then $Z=c\,I$ with $c$ real.

*Proof.* A complex matrix of size at least one has an eigenvalue $\mu$; its eigenspace $W$ is not zero. For $A\in S$ and $w\in W$: $Z(Aw)=A(Zw)=\mu\,Aw$, so $W$ is invariant under $S$. By hypothesis $W$ is the whole space, so $Z=\mu I$. Self-adjointness gives $\bar\mu=\mu$. ∎

The proof does not use that $S$ is closed under adjoints or is an algebra; self-adjointness of $Z$ is used only for the coefficient to be real.

## M.6 A continuous additive reading of dilations is a logarithm (I.09.T01)

Put $b(v)=f(e^v)$. Then $b$ is additive and continuous on the line. Additivity gives $b(nv)=n\,b(v)$ for integers and then $b(qv)=q\,b(v)$ for rational $q$; continuity and the density of the rationals give $b(v)=v\,b(1)$. With $v=\ln r$: $f(r)=b(1)\ln r$. For two strictly increasing calibrations $t_1$, $t_2$ of one direction, $t_i(x)=x\,t_i(1)$ with $t_i(1)>0$, so $t_2=(t_2(1)/t_1(1))\,t_1$.

## M.7 The contracted identity (I.12.T04)

At a point choose coordinates in which the first derivatives of the metric vanish there. Then the covariant derivative of the curvature at that point is

$$\nabla_eR_{abcd}=\tfrac12\big(\partial_e\partial_b\partial_cg_{ad}+\partial_e\partial_a\partial_dg_{bc}-\partial_e\partial_b\partial_dg_{ac}-\partial_e\partial_a\partial_cg_{bd}\big),$$

and the cyclic sum $\nabla_eR_{abcd}+\nabla_cR_{abde}+\nabla_dR_{abec}$ vanishes, because third derivatives are symmetric: the twelve terms cancel in six pairs. Contract with $g^{ac}g^{bd}$ and use the antisymmetry of the curvature in each pair of indices:

$$\nabla_eR-\nabla^aR_{ae}-\nabla^bR_{be}=0,\qquad\text{that is}\qquad\nabla_eR=2\,\nabla^aR_{ae}.$$

This holds in any dimension and signature. The contraction is the formal statement `contracted_bianchi`; the existence of the coordinates is a standard fact, which is used without a formal proof.

*From the null source law to the constant.* From $R_{ab}-\kappa T_{ab}=f\,g_{ab}$ it follows that $\kappa\,\nabla^aT_{ab}=\nabla^aR_{ab}-\nabla_bf=\tfrac12\nabla_bR-\nabla_bf=-\tfrac12\nabla_b(2f-R)$. Hence, for $\kappa\neq0$, the source is conserved exactly when $2f-R$ has gradient zero (I.12.C04).

## M.8 Where each longer argument of the paper stands

| Subject | Statement | Proof |
|---|---|---|
| replacement of equivalent actions by one structure | I.01.T02 | A.1 |
| the bridge and its two reverse steps | I.02.T02 to I.02.T04 | A.2 |
| the second-order form for a twisted product rule | I.03.T05 | A.3 |
| the tangent equation | I.20.T01 | A.20 |
| reconstruction of an action: multiplier, original variables, reduction | I.05.T02 to I.05.T07, I.05.C01 | A.5 (T03, T04, C01); M.2 (T07); M.9 (T02, T05, T06) |
| statistical generation | I.13.T03 | A.13 |
| the largest entropy at fixed mean | I.13.T05 | A.13 |
| joint labels of commuting operators | I.14.T02, I.14.T03 | A.14 |
| the update singled out by two conditions | I.15.C01 | A.15 |
| integral weights of a scale action under condition A | I.21.C01 | A.21 |
| selection of dimensions | I.09.C01 to I.09.C03 | M.3 to M.5 |
| the lift and its failure to be unique | I.11.T03 | M.9; formal statements |
| the pullback, at fixed time and along a history | I.10.T01, I.10.T02 | by substitution, A.10 (T01); M.9 (T02); formal statements |
| the contracted identity and the constant | I.12.T04, I.12.C04 | M.7 |
| the criterion of reduction | I.16.T01 | A.16 |

## M.9 Short proofs of statements given in Appendix A with their formal names only

**I.03.T02, the two failures.** On one member: for integers, $g\mapsto g+1$ followed by $g\mapsto2g$ gives $2g+2$, and in the other order $2g+1$. On two members: $(g_1,g_2)\mapsto(g_1+g_2,g_2)$ followed by $(g_1,g_2)\mapsto(g_1,g_2+1)$ gives $(g_1+g_2,g_2+1)$, and in the other order $(g_1+g_2+1,g_2+1)$. ∎

**I.03.X02.** By induction on the number of members: if the first $n$ aggregate to $(W,\,W^{-1}\sum_{i\le n}w_ix_i)$ with $W=\sum_{i\le n}w_i$, then adding $(w,x)$ gives the total $W+w$ and the value $(\sum_{i\le n}w_ix_i+wx)/(W+w)$; associativity makes every bracketing equal to this one. The aggregate does not determine its members: $(1,0)\oplus(1,2)=(2,1)=(1,1)\oplus(1,1)$. ∎

**I.04.T02.** If $Ag=Bg$ and $P(g)$, then $A\sigma g=\sigma Ag=\sigma Bg=B\sigma g$ and $P(\sigma g)$. ∎

**I.05.T02.** If $p(F(X),Y)=0$ for every $Y$ then $F(X)=0$, because $p$ separates points; the converse is clear. $S[X,Y]=p(F(X),Y)$ is affine in $Y$ because $p$ is linear in its second argument, and its variation in a direction $Y'$ is $p(F(X),Y')$. ∎

**I.05.T05.** (1) $DA(u)=D\hat A(I(u))\circ DI(u)$, which vanishes when $D\hat A(I(u))=0$. (2) $DA_{\rm eff}(u)=D_u\hat A+D_w\hat A\cdot Dw_*(u)$ and the second term vanishes on the branch; so $A_{\rm eff}$ is stationary at $u$ exactly when $\hat A$ is stationary at $(u,w_*(u))$. ∎

**I.05.T06.** (1) Integration by parts, with no boundary term and with $\hbar$ real, gives $\int\langle v,i\hbar\dot u\rangle dt=\int\langle i\hbar\dot v,u\rangle dt$; with the symmetry of $T$ and the real part, $\alpha_u(v)=\alpha_v(u)$. (2) $\alpha_{\tau c}(c)=\tau\,\alpha_c(c)$ and $\int_0^1\tau\,d\tau=\tfrac12$; the derivative of $\tfrac12\alpha_c(c)$ in the direction $h$ is $\tfrac12(\alpha_h(c)+\alpha_c(h))=\alpha_c(h)$. (3) Put $w=i\hbar\dot c-Tc$, a continuous function. If $w(t_0)\ne0$ at a time of the open set, take $v=\chi\,w(t_0)$ with a smooth $\chi\ge0$, $\chi(t_0)>0$, supported where $\mathrm{Re}\langle w(t_0),w(t)\rangle>0$; then $\alpha_c(v)>0$. ∎

**I.08.T02.** (1) A change of unit multiplies both readings by one factor, which cancels. (2) $(E+C)/(E_1+C)$ varies with $C$ when $E\ne E_1$; in $(E-E_0)/(E_1-E_0)$ an additive constant cancels in each difference and a unit in the ratio. (3) With $q_i=u_i\hat q_i$, $\hat q_1=k\,(u_2^{\,p}/u_1)\,\hat q_2^{\,p}$. (4) Substitute. ∎

**I.08.C01.** (1) $\nabla_{\mathbf k}\omega=c^2\mathbf k/\omega$, and $c^2|\mathbf k|/\omega=c\,\big(1+\Omega^2/c^2|\mathbf k|^2\big)^{-1/2}<c$ for $\mathbf k\ne0$, with limit $c$ as $|\mathbf k|\to\infty$. (2) Along a direction $\omega''=c^2/\omega-c^4k^2/\omega^3$, which is $c^2/\Omega$ at $k=0$; the readings of I.08.D03 give $m=a/\omega''(0)$ and $E^{\rm rest}=C+a\Omega=C+mc^2$. (3) Subtract. ∎

**I.06.T06.** $U_{c(a+b)}=U_{ca+cb}=U_{ca}\circ U_{cb}$. ∎

**I.07.C01.** $V$ with $\langle u,v\rangle_V=\langle u,v\rangle+q(u,v)$ is complete; for $f$ in the space, $v\mapsto\langle v,f\rangle$ is bounded on $V$, so there is a unique $Rf$ in $V$ with $\langle v,Rf\rangle_V=\langle v,f\rangle$; $R$ is bounded, self-adjoint, injective, $0\le R\le1$, and $H=R^{-1}-1$ on the range of $R$ is the operator. For the sum, $q(u,u)\le\tilde q(u,u)\le q(u,u)+\lVert B\rVert\lVert u\rVert^2$ gives equivalent norms, and $x=\tilde Rf$ exactly when $x=R(f-Bx)$, so the domain is unchanged and $\tilde H=H+B$. Commutation of $H$ and $B$ is nowhere used. ∎

**I.13.T01.** (1) Expand $\varphi((X+\lambda)^*(X+\lambda))\ge0$ for $\lambda=1$ and $\lambda=i$: the imaginary parts give $\varphi(X^*)=\overline{\varphi(X)}$. Then $\varphi(X^*Y)$ is Hermitian, and positive by the definition of a state. (2) $\Gamma(X,Y)=\varphi(X^*Y)-\overline{\varphi(X)}\varphi(Y)$ is additive in each argument; and $\sum_{ij}\bar c_ic_j\Gamma(X_i,X_j)=\Gamma(Z,Z)=\varphi((Z-\varphi(Z))^*(Z-\varphi(Z)))\ge0$ with $Z=\sum_ic_iX_i$. (3) By (2), the mean of $N$ elements has variance $N^{-2}\sum_{ij}\Gamma(X_i,X_j)$, which is $\sigma^2/N$ in the first case and $\Gamma(X,X)$ in the second. ∎

**I.13.T02.** $Z_N=N^{-1}\sum_{i<N}(X_i-\varphi(X_i))$, so $\varphi(Z_N^*Z_N)=N^{-2}\sum_{i,j<N}\Gamma(X_i,X_j)$. ∎

**I.13.P01.** After the Fourier transform $e^{-\beta h_0}$ is the multiplication by the continuous function $g(k)=e^{-\beta(\epsilon+\kappa|k|^{2s})}$, whose level sets are spheres and so null: it has no eigenvector. A compact self-adjoint operator that is not zero has one, and an operator with a trace is compact; so there is no trace. On a periodic box of side $L$ the trace is $\sum_kg(k)$ over a lattice of spacing $2\pi/L$, which is finite, and divided by $L^d$ it tends to $(2\pi)^{-d}\int g$. For $H=h_0+c\ln(1+|x|)$ take a smooth unit vector $\psi$ supported in the open unit cube and its translates $\psi_n$, $n\in\mathbb Z^d$, which are orthonormal. Then $\langle\psi_n,H\psi_n\rangle\le C+c\ln(1+|n|)$ with $C$ independent of $n$, and by convexity $\mathrm{Tr}\,e^{-\beta H}\ge\sum_ne^{-\beta\langle\psi_n,H\psi_n\rangle}\ge e^{-\beta C}\sum_n(1+|n|)^{-\beta c}$, which diverges for $\beta c\le d$. ∎

**I.13.T04.** (1) $w/Z$ is non-negative with integral one exactly when $0<Z<\infty$. (2) With $Q$, $Q'$ and $w$ measurable, the products are measurable, and $|QQ'|w\le\tfrac12(Q^2+Q'^2)w$; the means exist because $|Q|w\le\tfrac12(Q^2+1)w$. (3) $\int e^{-bx^2}dx=\sqrt{\pi/b}$ for $b>0$ and is infinite for $b\le0$. (4) A constant has infinite integral over the line; a continuous function is bounded on a closed box. (5) $\int dx/(1+x^2)=\pi$, while $x^2/(1+x^2)\to1$ at infinity. ∎

**I.13.C01.** With $J_{ij}=W_{ij}p_j-W_{ji}p_i$ and $\dot p_i=\sum_jJ_{ij}$: $\dot S=-\sum_i\dot p_i\ln p_i$ and $\beta\dot Q=\beta\sum_i\dot p_iE_i$, so by antisymmetry of $J$ and detailed balance $\dot S-\beta\dot Q=\tfrac12\sum_{ij}J_{ij}\ln\frac{W_{ij}p_j}{W_{ji}p_i}$. Each term is of the form $(x-y)\ln(x/y)\ge0$, zero exactly when $x=y$. With all rates positive, $J=0$ for every pair is $p_i/p_j=W_{ij}/W_{ji}=e^{-\beta(E_i-E_j)}$: the Gibbs weights, at which every bracket vanishes. That the weights are positive for $t>0$: the total is kept by the antisymmetry of $J$. Put $a_i=\min(p_i,0)$ and $\lambda_i=\sum_jW_{ji}$. Since $a_ip_i=a_i^2$ and $a_ip_j\le a_ia_j$, the function $\sum_ia_i^2$ has the derivative $2\sum_ia_i\dot p_i\le2\sum_{ij}W_{ij}a_ia_j\le2\big(\sum_{ij}W_{ij}\big)\sum_ia_i^2$; it is zero at the start and so remains zero, and the weights stay non-negative. With total one, and with the sums taken over all $j$, the term $j=i$ with a positive $W_{ii}$ included (it cancels in the equation), $\frac{d}{dt}\big(p_ie^{\lambda_it}\big)=e^{\lambda_it}\sum_jW_{ij}p_j>0$, so $p_i(t)>0$ for $t>0$. If no jump leads into or out of a level $k$, the weights $p_i=ce^{-\beta E_i}$ for $i\ne k$ with any $p_k$ also make every bracket vanish. For the joint step: on the support of a symmetric kernel that keeps the total energy and number, the weight of the reservoir before, times the weight of the system, is the same read in both directions; sum over the states of the reservoir. ∎

**I.13.X01, the product over modes stated after it.** With $q_j=e^{-\beta\epsilon_j}<1$: $\prod_j(1-q_j)^{-1}\ge\prod_j(1+q_j)\ge1+\sum_jq_j$, so a finite product gives a finite sum. ∎

**I.14.T01.** The elements with $\varphi(x^*x)=0$ form a subspace by the inequality $|\varphi(x^*y)|^2\le\varphi(x^*x)\varphi(y^*y)$; on the quotient $\langle[x],[y]\rangle=\varphi(x^*y)$ is an inner product, and $\mathcal H_\varphi$ is the completion. (2) $\lVert[1]\rVert^2=\varphi(1)=1$ and $\langle[1],[a]\rangle=\varphi(a)$. (3) holds by construction. (4) $\varphi(x^*ay)=\varphi((a^*x)^*y)$. ∎

**I.14.T04.** If $x\,\psi(x)=c\,\psi(x)$ almost everywhere, then $\psi=0$ where $x\ne c$, that is, almost everywhere. ∎

**I.14.T05.** If $K$ and its orthogonal complement are both not zero, $(e+f)/\sqrt2$ with unit vectors $e\in K$, $f\in K^\perp$ has the weight $\tfrac12$; conversely a unit vector with a weight strictly between zero and one has non-zero parts in both. For the last statement take the square-integrable functions of the line with the scale action $S(r)=r\cdot1$: the zero operator is of pure point type, multiplication by $x$ of continuous type (I.14.T04), and multiplication by $\min(x,0)$ mixed, its level zero having the eigenspace of the functions that vanish for $x<0$ and the rest having no eigenvector. All three are self-adjoint, the multiplications by real functions on their maximal domains, and commute with the scale action. ∎

**I.14.X01.** If the joint labels resolve the space there is a common basis of eigenvectors, and then the operators commute; two readings of a two-component system along directions that are not collinear have no common eigenvector, since an eigenvector of $n\cdot\sigma$ with $|n|=1$ has the means $\langle\sigma\rangle=\pm n$ and so determines $n$ up to its sign. ∎

**I.14.X03.** For two components $s_i\cdot s_j=\tfrac12P_{ij}-\tfrac14$ with the exchange $P_{ij}$, so the invariant is $\tfrac34+\sum_{i<j}P_{ij}$: $\tfrac{15}4$ on the symmetric block, where every $P_{ij}=1$, and $\tfrac34$ on the mixed block, where the sum is zero. The symmetric block is irreducible: on it the component $S_3$ of the whole action has the four distinct values $\pm\tfrac32$, $\pm\tfrac12$, and $S_1\pm iS_2$ join the vectors of neighbouring values. (On the mixed block the sum commutes with all permutations, so it is a multiple of the identity on the irreducible two-dimensional action, in which each exchange has trace zero.) One exchange $P_{ij}$ commutes with the whole action. Its trace is four on the whole space and four on the symmetric block, so zero on the mixed block, where it therefore has the values $1$ and $-1$, each on a subspace of dimension two kept by the action. These two subspaces are the two copies that it separates; another exchange separates the block into another pair, since the division of a block into copies is not unique. ∎

**I.14.T06.** For $A$ in the family $APv=PAv$ lies in the range of $P$; and $Cv=CPv=cPv=cv$ for $v=Pv$. ∎

**I.15.T01.** (1) $\mathrm{Tr}(\rho B^\dagger B)=\mathrm{Tr}(B\rho B^\dagger)$, and $B\rho B^\dagger\ge0$. (3) $P_b=P_b\big(\sum_aP_a\big)P_b=P_b+\sum_{a\ne b}P_bP_aP_b$; each term of the sum is positive semidefinite, so each is zero, and $P_bP_aP_b=(P_aP_b)^\dagger(P_aP_b)$. ∎

**I.15.T03.** (1) $P_a\rho P_a=(\rho^{1/2}P_a)^*(\rho^{1/2}P_a)\ge0$, and its trace is $\mathrm{Tr}(P_a\rho)$ by $P_a^2=P_a$. (2) $P_a^2=P_a$. (3) Projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\ne a$: from $P_a=P_a\sum_bP_bP_a$ one gets $\sum_{b\ne a}(P_bP_a)^*(P_bP_a)=0$, a sum of positive terms. (4) A sum of positive matrices is positive, and $\sum_a\mathrm{Tr}(P_a\rho)=\mathrm{Tr}\,\rho$. ∎

**I.15.T05.** For (1) and for the trace, write out the sums over indices. For the positivity, let $v$ be a vector; then $\langle v,(\mathrm{tr}_2\rho)v\rangle=\sum_k\langle v\otimes e_k,\rho\,(v\otimes e_k)\rangle\ge0$. (3) follows by writing out the indices; a product of positive matrices on the two parts is positive, and its trace is the product of the traces. (4) Conjugation by a unitary keeps positivity and trace; then apply (2). ∎

**I.15.T06.** The first sentence is the definition of $\Gamma$; in a product vector state $\varphi(XY)=\varphi(X)\varphi(Y)$ for elements of the two parts. For the example without self-adjointness, $C=2A_1$ and $\varphi(A_1)=\tfrac12(1+4-1)=2$. For $C^2$: expand, using $A_i^2=B_j^2=1$ and that the two parts commute; the squares give $4$ and the cross terms $-[A_1,A_2][B_1,B_2]$. If $[A_1,A_2]=0$, $C$ is self-adjoint with $C^2=4$, and $\varphi(C)^2\le\varphi(C^2)$ by I.13.T01. For the vector named, $\varphi(\sigma_z\otimes\sigma_z)=\varphi(\sigma_x\otimes\sigma_x)=1$ and $\varphi(\sigma_z\otimes\sigma_x)=0$, so $\varphi(C)=\tfrac45+\tfrac45+\tfrac35+\tfrac35=\tfrac{14}5$. ∎

**I.15.T07.** If $\psi_{ij}=a_ib_j$ the minors vanish. Conversely, choose $(k,l)$ with $\psi_{kl}\ne0$ and put $a_i=\psi_{il}$, $b_j=\psi_{kj}/\psi_{kl}$; the vanishing minors give $\psi_{ij}=a_ib_j$. For a sum of products $\sum_m\rho_m\otimes\tau_m$ of positive matrices, the transpose of one part is $\sum_m\rho_m\otimes\tau_m^{\mathsf T}$, and $\tau_m^{\mathsf T}$ is positive. ∎

**I.15.T08.** In the common basis $\rho Q$ is diagonal with the entries $p_iq_i$. ∎

**I.21.T01.** Call two states indistinguishable when every test after every finite sequence of actions, the empty one included, agrees on them, and, for partial actions, every such sequence is defined at both or at neither. States related to one state are indistinguishable, so a full equivalence induces a bijection of the quotients, and conversely; a map $T$ with $P_c=TP_d$ exists exactly when each fibre of $P_d$ lies in a fibre of $P_c$, is one-to-one exactly when the fibres agree, and is unique because $P_d$ is onto; and $TU_dP_d=TP_dU=P_cU=U_cP_c=U_cTP_d$. ∎

**I.21.T02.** (1) The rank of a word $b_1\dots b_n$ is $\sum_jb_j2^{n-j}$; prepending $i$ adds $i\,2^n$. The relative rank is the rank divided by $2^{\text{length}}$, so it becomes $(i\,2^n+\text{rank})/2^{n+1}=(i+R)/2$. (2) $r_n=\sum_{j\le n}b_j2^{-j}$ is non-decreasing and $R-r_n=\sum_{j>n}b_j2^{-j}\le2^{-n}$. (3) Two records with the same first $n$ symbols have the same $r_n$, and both readings lie in $[r_n,r_n+2^{-n}]$. ∎

**I.21.T03.** Let two different strings first differ at position $n$, say with symbols $0$ and $1$; then $R(\eta)-R(\omega)=2^{-n}+\sum_{j>n}(\eta_j-\omega_j)2^{-j}\ge2^{-n}-2^{-n}=0$, with equality exactly when $\omega_j=1$ and $\eta_j=0$ for all $j>n$. Every number of the unit interval has a binary expansion, so the reading is onto; on the quotient it is one-to-one by the first part, and it keeps the distance by the definition of $d_*$. ∎

**I.21.T04.** Additivity is the rule of exponents; $D(n)=0$ means $\prod_pp^{n_p}=1$, so $n=0$ by unique factorization; the image is the set of logarithms of the positive rationals, dense in the line; and the ratios $(2^n+1)/2^n$ tend to one while their exponent of two is $-n$. ∎

**I.09.P01.** A traceless self-adjoint $x$ of size two has the eigenvalues $\pm|x|/\sqrt2$, and $Q(x)=x+(w/\sqrt2)\,1$. The smaller eigenvalue is positive exactly when $w>|x|$, that is $|x|^2<\tfrac12$, and zero at equality, where the rank is one. For size three $Q(x)=x+\sqrt{(1-|x|^2)/3}\;1$; for the $x$ named, $|x|^2=\tfrac6{10}$ and the multiple is $\sqrt{2/15}$. The eigenvalues of $x$ are $2/\sqrt{10}$ and twice $-1/\sqrt{10}$, those of $-x$ are $-2/\sqrt{10}$ and twice $1/\sqrt{10}$; since $1/\sqrt{10}<\sqrt{2/15}<2/\sqrt{10}$, the first sum is positive definite and the second is not. The set of admissible $x$ is unchanged by every unitary conjugation, and among real symmetric $x$ by every orthogonal conjugation; if it were a ball, its centre, which a ball determines, would commute with every unitary matrix, or in the real case with every orthogonal matrix, and, being traceless, would be zero, and the ball would contain $-x$ with $x$. ∎

**I.09.T02.** (1) $\langle u,VV^{\mathsf T}u\rangle=\lVert V^{\mathsf T}u\rVert^2\ge0$, zero exactly when $u$ is orthogonal to every column. Conversely a positive semidefinite $R$ is $VV^{\mathsf T}$ with $V=R^{1/2}$. (2) $\mathrm{Tr}\,Q(x)^2=\mathrm{Tr}\,x^2+n\cdot\frac{1-\mathrm{Tr}\,x^2}{n}=1$, the cross term vanishing because $x$ is traceless; the traceless part of $Q(x)$ is $x$. (3) $R\mapsto e^uR$, so $r\mapsto e^ur$ and $Q$ is unchanged. ∎

**I.11.T01.** $b-P_Kb$ is orthogonal to $K$, so $\langle b,b-P_Kb\rangle=\langle b-P_Kb,b-P_Kb\rangle\ge0$, zero exactly when $b=P_Kb$. ∎

**I.11.T03.** At $s=s_0$ the exponentials are one. For $b\ne b'$ and $s\ne s_0$, $e^{2b(s-s_0)}\ne e^{2b'(s-s_0)}$. In the general construction, at $s=f$: $g=S^{\mathsf T}S=g_*$, and the pullback of I.10.T01 adds $h_0\,pp^{\mathsf T}$, which gives $q_0$. If $E_1^{\mathsf T}E_1\ne E_2^{\mathsf T}E_2$ at some $\sigma$, the two $g$ differ there because $S$ is invertible. ∎

**I.10.P01.** Under $s=s(u)$ the entry $h$ becomes $h\,s'(u)^2$, whose root is $\sqrt h\,\lvert s'(u)\rvert$, so the measure $\sqrt h\,\lvert ds\rvert$ is kept, also for a decreasing $s(u)$, and $\rho$ and the reading are scalars. In the example $\int_0^1(1+s)\,ds=\tfrac32$ and $\int_0^1s(1+s)\,ds=\tfrac56$, with ratio $\tfrac59$; $\int_0^1s\,ds=\tfrac12$ and $\int_0^1u^2\,du=\tfrac13$. ∎

**I.10.T02.** In the model $R=\rho\,Q(x)$ up to the fixed factor, and the squared length of a displacement is $\mathrm{Tr}(dR^2)=\rho^2\,\mathrm{Tr}(dQ^2)+d\rho^2$, the cross term vanishing because $\mathrm{Tr}(Q\,dQ)=\tfrac12d\,\mathrm{Tr}\,Q^2=0$. With $Q=x+w\cdot1/\sqrt n$, $w=\sqrt{1-|x|^2}$: $\mathrm{Tr}(dQ^2)=|dx|^2+dw^2=|dx|^2+(x\cdot dx)^2/(1-|x|^2)$. Finally $d\rho=\rho_t\,dt+\nabla\rho\cdot dx$ along a history. ∎

**I.10.T03.** Expand the square on the right and use $\sum_i\mu_i=1$. ∎

**I.10.T04.** $P_i^{\mathsf T}F(r)^{\mathsf T}g_0F(r)P_j=r^{i+j}P_i^{\mathsf T}g_0P_j$, because $F(r)P_j=r^jP_j$. If $g_0$ joins only opposite weights, every block has $i+j=0$ and is kept. Conversely, if $F(r)^{\mathsf T}g_0F(r)=g_0$ for infinitely many $r$, then $(r^{i+j}-1)P_i^{\mathsf T}g_0P_j=0$ for those $r$, and for $i+j\ne0$ only finitely many $r$ have $r^{i+j}=1$. ∎

**I.12.C01.** (1) $(RJR)J=\begin{pmatrix}a^2-bc&b(a-d)\\c(d-a)&d^2-bc\end{pmatrix}=1$ gives $a^2=d^2=1+bc$ and $b(a-d)=c(a-d)=0$; so $(\det J)^2=1$, and if $a\ne d$ then $b=c=0$, $a=-d=\pm1$, $\det J=-1$. On the branch with $\det J=1$: $d=a$ and $a^2-bc=1$. (2) The diagonal entries of $J_2J_1$ are $a_2a_1+b_2c_1$ and $c_2b_1+a_2a_1$; they are equal by (1) for the product. With one member having $c_0\ne0$, put $K=b_0/c_0$; then $b=Kc$ for every member. (3) Multiply two members. ∎

**I.12.C02.** $J(\eta)=\exp(\eta\,B/\lambda)$ (the parameter $\eta$ is $\lambda$ times the parameter in which $B$ is the derivative at zero) with $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, since $B^2=pq\cdot1=\lambda^2$: the series gives $\cosh\eta+(B/\lambda)\sinh\eta$, and $p/\lambda=1/c_*$, $q/\lambda=c_*$. The law of composition is that of the exponential. ∎

**I.12.T02.** Insert the entries of $J(\eta)$ and use $\cosh^2\eta-\sinh^2\eta=1$. For (2), $\omega'\,dt'-k'\,dx'$ is the pairing of $J^{-\mathsf T}$ of the dual vector with $J$ of the increment. ∎

**I.12.T03.** $F_b^{-1}F_b=1$ in the middle; transports along either order are $F_{\rm end}F_{\rm start}^{-1}$. ∎

**I.12.C03.** With $dx=u\,dt$: $dt_2=dt_1(\cosh\eta+(u/c_*)\sinh\eta)$ and $\omega_2=\omega_1\cosh\eta+c_*k\sinh\eta$ (the dual vector $(\omega,-k)$ transforms by the inverse transpose, so the pair $(\omega,k)$ transforms by the transpose of the map). Hence $\omega_1\,dt_2-\omega_2\,dt_1=dt_1\,(\sinh\eta/c_*)\,(\omega_1u-c_*^2k)$, which for $\eta\ne0$ and $dt_1\ne0$ vanishes exactly when $k=\omega_1u/c_*^2$; this includes $\omega_1=0$. In three dimensions a direction of comparison is a unit vector $\mathbf n$, along which the map acts while the components across it are kept: $dt_2=dt_1\big(\cosh\eta+(\mathbf n\cdot\mathbf u/c_*)\sinh\eta\big)$ and $\omega_2=\omega_1\cosh\eta+c_*(\mathbf n\cdot\mathbf k)\sinh\eta$, hence $\omega_1\,dt_2-\omega_2\,dt_1=dt_1\,(\sinh\eta/c_*)\,\mathbf n\cdot(\omega_1\mathbf u-c_*^2\mathbf k)$, which vanishes for every $\mathbf n$ exactly when $\mathbf k=\omega_1\mathbf u/c_*^2$. ∎

**I.12.C05.** By the product rule $\nabla_c(\mu u^cu^b)=\big(\nabla_c(\mu u^c)\big)u^b+\mu a^b$ with $a^b=u^c\nabla_cu^b$, and compatibility with the metric gives $g(u,a)=\tfrac12u^c\nabla_cg(u,u)=0$. If the divergence vanishes, the pairing with $u$ gives $-\nabla_c(\mu u^c)=0$, and then $\mu a=0$. Conversely, if both vanish, so does the divergence. Where $\mu\ne0$, $a=0$: the lines of $u$ are geodesics. ∎

**I.16.T03.** Let the field be infinite and the weights finitely many distinct integers. For infinitely many non-zero ratios the vectors $(r^{k})_k$ span the space of coefficients, since otherwise a non-zero Laurent polynomial would vanish at infinitely many points; hence the $P_k$ are linear combinations of finitely many $F(r_i)$ and keep every subspace that all $F(r)$ keep; the converse is clear; and an induced action exists exactly when the kernel of $A$ is kept, by I.06.T05. ∎

**I.17.C01.** In the state without quanta, $a_j^\dagger$ creates the state with one quantum in mode $j$, of energy $\epsilon_j$, and $a_2^\dagger a_1^\dagger$ the state with one in each, of energy $\epsilon_1+\epsilon_2+g$; the evolution multiplies them by $e^{-i\theta\epsilon_j}$ and $e^{-i\theta(\epsilon_1+\epsilon_2+g)}$. The spectral sums have these single terms. For a diagonal mixture the occupation $(n,m)$ contributes $p_{nm}$ times a phase times $(n+1)$ to a two-point function and times $(n+1)(m+1)$ to $D$; the series are summable under the two conditions of the statement. ∎

**I.17.C02.** In $e^{-itH}\rho\,e^{itH}=\sum_{E,E'}e^{-it(E-E')}P_E\rho P_{E'}$ the mean over $0\le t\le T$ of each term with $E\ne E'$ tends to zero as $T\to\infty$. So $\bar\rho=\sum_EP_E\rho P_E$; this and $\sigma=\sum_E(w_E/d_E)P_E$ both have the weights $w_E$ in the sectors, which gives (1); and $\mathrm{Tr}((\bar\rho-\sigma)A)=\sum_E\mathrm{Tr}\big(P_E\rho P_E\,(P_EAP_E-c_EP_E)\big)$ with $c_E=\mathrm{Tr}(P_EA)/d_E$ vanishes for all $\rho$ exactly when each $P_EAP_E=c_EP_E$. That $\sigma$ has the largest entropy among the states $\tau$ with the weights $w_E$: where $w_E=0$, $\tau\ge0$ and $\mathrm{Tr}(\tau P_E)=0$ give $\tau P_E=0$, so that $\ln\sigma$ is needed only on the sectors with $w_E>0$, and $\mathrm{Tr}\,\tau\ln\sigma=\sum_{E:w_E>0}w_E\ln(w_E/d_E)=\mathrm{Tr}\,\sigma\ln\sigma$, so $S(\sigma)-S(\tau)$ is the relative entropy of $\tau$ to $\sigma$, which is non-negative and zero only for $\tau=\sigma$. ∎

**I.17.T03.** (1) Both sides sum the weights over the preimage of a point under the composite. (2) $\sum_c W_c\big(W_c^{-1}\sum_{i\in c}w_ix_i\big)=\sum_iw_ix_i$, with $W_c$ the total of the cell $c$; divide by the total. ∎

**I.18.T02.** If the compression keeps norms then $U$ and $U^{-1}$ map $K$ into itself, hence onto itself, and a unitary that maps $K$ onto itself maps its orthogonal complement onto itself. ∎
