# Rotation labels and scale coordinates

*Topical paper, chapter 7.*

## 1. The lattice of a body

$$\theta\ \text{leaves a body unchanged}\iff\langle n,\theta\rangle\in\mathbb Z\ \ \text{for every}\ n\in\Lambda(S) . \qquad\text{(ATG.07.T02)}$$

A turn of a system is a one-parameter family of transformations that returns every reading to itself after a full circle; $\theta=(\theta_1,\dots,\theta_r)$ are the angles of $r$ commuting turns, counted in full circles, and $\langle n,\theta\rangle=\sum_in_i\theta_i$. A part has the label $n\in\mathbb Z^r$ if the turn by $\theta$ multiplies it by $e^{2\pi i\langle n,\theta\rangle}$. A body is a sum of parts, $S$ is the set of the labels whose part is not zero, and $\Lambda(S)$, the group that they generate, is the lattice of the body (ATG.07.D01). The body may have finitely many parts, or infinitely many whose sum converges in a norm that the turns keep.

Parts with different labels are linearly independent, so the body is unchanged exactly when each part is; for infinitely many parts the mean of the turned body over all $\theta$ with the factor $e^{-2\pi i\langle n,\theta\rangle}$ is the part of the label $n$, which gives the same conclusion. The $n$ with $\langle n,\theta\rangle\in\mathbb Z$ form a group, which contains $S$ exactly when it contains $\Lambda(S)$. Two distinct turns whose difference satisfies the condition have the same outcome on the body, an instance of the first principle. A composite, a product of parts with the labels $n_1,\dots,n_k$, has the one label

$$n_1+\dots+n_k .$$

A sum of parts has the labels of all its parts, and a composite has the sum of the labels of its factors; so the charge of a composite, its label for the turn of the phase, is the net number of units of charge in it. A turn need not be a rotation in space: the change of the phase is one. For one turn the condition is that of ATG.05.T01: the lattice of a body generalizes the common label of a coherent state to several turns.

## 2. Generators with two labels or three

Let $J$ be the generator of a turn on a complex space, the derivative at zero with respect to the angle in radians, with $Jv=in\,v$ on a part of the label $n$. From $J^2v=-n^2v$ and $J^3v=-in^3v$,

$$J^2=-1\ \Longrightarrow\ n^2=1,\qquad J^3=-J\ \Longrightarrow\ n^3=n . \qquad\text{(ATG.07.T03)}$$

In the first case the labels are among $1$ and $-1$, in the second among $-1$, $0$, $1$. In three dimensions the turn about a direction $\hat k$, $J=\hat k\times$, is of the second kind, and $\hat k$ has the label zero. The equation gives the labels that are allowed; which of them occur depends on the system.

## 3. The scale as a coordinate

Let time and place change with the scale $s$ by one and the same factor $e^{as}$, $a\ne0$, with a flat metric of place, a constant clock rate at one scale and a constant coefficient of the scale, and let the three be joined in one quadratic form in which the time has the sign opposite to that of place and scale (premise SC; Paper I allows these choices in the lift of I.11.T03 and does not require them, and the joint form is added). With $z=e^{-as}$ the joint form is, up to a constant factor and a change of units,

$$\frac{-dt^2+d\mathbf x^2+dz^2}{z^2} . \qquad\text{(ATG.07.C01)}$$

Three of its motions, which commute in pairs, are used: $T_{ts}$, of time with scale, $T_{xs}$, of place with scale, and $T_x$, of place. In the six coordinates $T=t/z$, $X_i=x_i/z$ and $U$, $V$ with $U+V=1/z$, $U-V=(\mathbf x^2+z^2-t^2)/z$ the model is a part of the quadric $U^2+T^2-\mathbf X^2-V^2=1$, on which the three are the rotations of the planes $(U,T)$, $(X_1,V)$ and $(X_2,X_3)$. On the quadric each is the identity after a full circle and none before; a motion along $T_{ts}$ leaves the model within the circle, since $1/z=U+V$ vanishes there.

Appendix A.7 gives the proofs, the three motions in coordinates, the parts that change sign after a full circle, and the primes two and three as turns (ATG.07.T04).
