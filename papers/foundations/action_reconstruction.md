# Stationarity of the quadratic equation

*Paper I, chapter 5.*

## 1. The action functional of the second principle

$$\delta S_0=0\iff\mathcal L(X)+\mathcal R(X^2)=K,\qquad S_0[X]=\tfrac12\,g(X,\mathcal LX)+\tfrac16\,t(X,X,X)-g(K,X) . \qquad\text{(I.05.C01)}$$

The residual $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ takes its values in the algebra, $g$ is a symmetric, non-degenerate bilinear form on the algebra, and $t(U,V,W)=g(\mathcal R(UV+VU),W)$. The equivalence holds for $\mathcal L$, $\mathcal R$ linear, $\mathcal L$ self-adjoint for $g$, $t$ invariant under cyclic permutation, and $2\neq0$, $3\neq0$ in the field of scalars. The expansion is exact:

$$S_0[X+\epsilon Y]=S_0[X]+\epsilon\,g(F(X),Y)+\epsilon^2\big[\tfrac12g(Y,\mathcal LY)+\tfrac12t(X,Y,Y)\big]+\tfrac16\epsilon^3\,t(Y,Y,Y) .$$

Self-adjointness makes the linear coefficient of $g(X,\mathcal LX)$ equal to $2g(\mathcal LX,Y)$, and the symmetry of $t$ makes that of $t(X,X,X)$ equal to $6g(\mathcal R(X^2),Y)$; with the factors $\tfrac12$ and $\tfrac16$ the first variation is $g(F(X),Y)$, and non-degeneracy gives $F(X)=0$. The conditions on $\mathcal L$ and $t$ express the symmetry of the response: over the real numbers, where one of them fails, no functional has the first variation $g(F(X),Y)$.

## 2. The multiplier form

The product realization $DB+B^2=K$ of chapter 2 is generally outside these conditions: for a pairing invariant under the derivation, $g(DX,Y)=-g(X,DY)$, so that $D$ is skew, and for a non-degenerate $g$ a skew $D\neq0$ is not self-adjoint. For it, and for every residual with a first variation, the multiplier action

$$S[X,Y]=p(F(X),Y)$$

remains, with $p$ a chosen bilinear pairing that separates the points of the space of values: the first members of its stationary pairs are exactly the solutions of $F(X)=0$, and over every solution the multiplier $Y=0$ is stationary (I.05.T03). The squared residual cannot replace the multiplier action: $\tfrac12(y^2-1)^2$ is stationary at $y=0$, where the residual is $-1$ (I.05.X02).

## 3. Histories of a symmetric generator and of a force on a circle

For histories $c(t)$ of class $C^1$ with compact support in time, with values in a complex inner product space, a real constant $\hbar$ and a bounded symmetric operator $T$, the response $\alpha_c(v)=2\,\mathrm{Re}\int\langle v,\,i\hbar\dot c-Tc\rangle\,dt$ is linear in the history with a symmetric derivative, and the radial integral of chapter 4 gives its action (I.05.T06):

$$S[c]=\mathrm{Re}\int\langle c,\,i\hbar\dot c-Tc\rangle\,dt,\qquad \alpha_c(v)=0\ \text{ for all interior tests } v\iff i\hbar\dot c=Tc \ \text{ there} .$$

The interior tests are the smooth ones supported in a given open set of times, and *there* refers to this set; compact support removes the boundary term from the symmetry. A closed response can have a non-zero period. For a particle on a circle with a force $f(q)$ of class $C^1$ and period $2\pi$, and closed histories of class $C^2$ and of duration $\tau_0$ (written $T$ in Appendix A.5), periodic together with their rate, with variations of the same class, the period of the response $\alpha_q(v)=\int_0^{\tau_0}(f(q)-m\ddot q)\,v\,dt$ round the loop of histories $q+s$, $0\le s\le2\pi$, is $\tau_0\oint f\,dq$ (I.05.T07). A single-valued action exists exactly when $\oint f=0$; the condition $\alpha_q=0$ is the equation $m\ddot q=f(q)$ in either case.

Appendix A.5 gives the proofs, the conditions in full, stationarity under reduction with its failing converse (I.05.T05), and an example in which the response does not fix the action (I.05.X04).
