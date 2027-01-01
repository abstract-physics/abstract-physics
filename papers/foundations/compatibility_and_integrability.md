# Closed responses and action functionals

*Paper I, chapter 4.*

## 1. The action of a closed response

$$d\alpha=0\quad\Longrightarrow\quad\alpha=dS,\qquad S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau . \qquad\text{(I.04.T06)}$$

A response is a one-form $\alpha$ on a space of configurations: $\alpha_c(v)$ is the response at $c$ in the direction $v$. An action functional for it, in chapters 4 and 5 called its action, is a function $S$ with $dS=\alpha$. The statement holds for $\alpha$ of class $C^1$ on every open region that is star-shaped about a point $c_0$, and the action is unique up to a constant. It follows by differentiating the radial integral in a direction $v$,

$$dS_c(v)=\int_0^1\Big(\alpha_{c_0+\tau h}(v)+\tau\,D\alpha_{c_0+\tau h}[v](h)\Big)\,d\tau,\qquad h=c-c_0 ,$$

and using closedness, $D\alpha[v](h)=D\alpha[h](v)$, which makes the integrand the derivative in $\tau$ of $\tau\,\alpha_{c_0+\tau h}(v)$.

## 2. Periods

The statement is local. On a connected open domain $d\alpha=0$ is necessary for $\alpha=dS$ and is sufficient when the domain is simply connected; in general a closed form is exact exactly when its periods $\oint\alpha$ over generators of the first homology vanish (I.04.K01, the theorem of de Rham in degree one, cited). On the plane without the origin the form $(-y\,dx+x\,dy)/(x^2+y^2)$ is closed with period $2\pi$ round the origin: the angle is an action on the plane cut along a half-line and jumps by the period across the cut (I.04.X02). The condition $\alpha_c=0$ is meaningful whether or not the periods vanish, and on every simply connected part it is the stationarity of an action there.

## 3. Closedness from two first-order relations

For two maps $D_1$, $D_2$ of a commutative ring with the product rule, and an invertible $G$ with $D_1D_2G=D_2D_1G$ (I.04.T05),

$$D_1G=B_1G,\quad D_2G=B_2G\quad\Longrightarrow\quad D_1B_2=D_2B_1 ,$$

since $D_1D_2G=(D_1B_2+B_2B_1)\,G$ and $D_2D_1G=(D_2B_1+B_1B_2)\,G$. Each relation may have invertible solutions separately; their joint compatibility needs this condition.

Appendix A.4 gives the proofs, the existence, joint compatibility and closure of common solution sets (I.04.T01), and the transport of solutions and sources by a realization (I.04.T03).
