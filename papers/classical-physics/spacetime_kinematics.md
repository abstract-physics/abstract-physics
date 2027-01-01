# Reciprocal scale transformations

*Paper II, chapter 2.*

## 1. A change of scale on time and length

$$u'=e^{\sigma}u,\qquad v'=e^{-\sigma}v,\qquad u'v'=uv . \qquad\text{(II.02.T06)}$$

$u=y+\xi$ and $v=y-\xi$ are the two readings formed from a converted increment of time $y=c_*\,\Delta t$ and an increment of length $\xi$ along one direction; $c_*>0$ is the constant that converts time into length, identified in section 2.2 as the characteristic constant of the family, and $\sigma$ is the scale parameter, any real number. A change of scale acts on a pair of directions of weights $1$ and $-1$ by the reciprocal block $\mathrm{diag}(e^\sigma,e^{-\sigma})$ and keeps their pairing (I.10.T04); the assignment of the sum and the difference to the two directions is a choice and is not derived (II.02.C05). The half sum and the half difference give

$$y'=\cosh\sigma\,y+\sinh\sigma\,\xi,\qquad\xi'=\sinh\sigma\,y+\cosh\sigma\,\xi,\qquad y'^2-\xi'^2=y^2-\xi^2 .$$

The actions compose by addition of $\sigma$, and the inverse has the parameter $-\sigma$. A rate of place does not enter the definition of the family: for the line $\xi=0$ of the first description it is the derived ratio $\xi'/\Delta t'=c_*\tanh\sigma$ of two transformed increments, less than $c_*$ in absolute value.

## 2. The generator and its three branches

For a one-parameter group $J(\eta)=e^{\eta B}$ of maps of the increments $(dt,dx)$ that the reflection $R=\mathrm{diag}(1,-1)$ of the direction inverts, $R\,J(\eta)\,R=J(\eta)^{-1}$ (II.02.T01),

$$B=\begin{pmatrix}0&p\\q&0\end{pmatrix},\qquad B^2=pq\cdot I .$$

Differentiation of $RJ(\eta)R=J(-\eta)$ at $\eta=0$ gives $RBR=-B$, which holds exactly when the diagonal of $B$ vanishes. The sign of $pq$ is a datum and distinguishes three branches (II.02.T02): for $pq>0$ the hyperbolic members (II.02.C01), with the characteristic constant $c_*=\sqrt{q/p}$, which keep $c_*^2dt^2-dx^2$; for $pq=0$ the shears, which keep $dt$ or $dx$; for $pq<0$ the circular members, which keep $c_*^2dt^2+dx^2$ with $c_*=\sqrt{-q/p}$. The transformation of section 2.1 is the hyperbolic member with parameter $\sigma$, where, with $\lambda=\sqrt{pq}$, $\sigma=\lambda\eta$ for $p,q>0$ and $\sigma=-\lambda\eta$ for $p,q<0$. The constant $c_*$ is a property of one family; two families of actions may have different constants.

## 3. Frequency and wave number

Let a process have the frequency $\omega_0\ne0$ in the description in which it stays at one place and the pair $(\omega,k)$, $k\ne0$, in another, the pair being defined by the phase, $\omega\,dt-k\,dx=\omega_0\,dt_0$ for all increments. Let $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ be the map of $(dt,dx)$ from the former description to the latter. Under reciprocity, $(RJR)\,J=1$, its inverse is $RJR$, so that $dt_0=a\,dt-b\,dx$; comparison with the phase gives $a=\omega/\omega_0$ and $b=k/\omega_0\ne0$, and then $d=a$. Hence $dt=(\omega/\omega_0)\,dt_0$ along the process, which stays at one place in the former description; for $\omega/\omega_0>0$ the length, along the direction, of a body at rest in the former description, read at one time of the latter, is multiplied by $\omega_0/\omega$, lengths across the direction being taken as unchanged. Under closure (II.02.C02) the ratio $(\omega^2-\omega_0^2)/k^2$ is one constant of the family, and in the hyperbolic branch (II.02.T05)

$$\omega^2=\omega_0^2+c_*^2k^2 .$$

The characteristic constant is a ratio between a temporal and a spatial spectral scale; no velocity enters its definition.

Appendix A.2 holds the proofs, the full conditions, the composition of rates (II.02.T03), the matching of a clock with a process (II.02.C03) and three directions with one constant (II.02.C04).
