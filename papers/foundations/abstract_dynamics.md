# Evolution and its generator

*Paper I, chapter 6.*

## 1. The generator of an evolution

$$\partial_bG_b=X_bG_b,\qquad X_b=(\partial_bU_{b,a})\,U_{b,a}^{-1} . \qquad\text{(I.06.T04)}$$

$U_{b,a}$ takes the object at parameter $a$ to the object at parameter $b$, $G_b=U_{b,a}G_a$; the parameter is real, and the family is a two-way evolution, $U_{c,b}U_{b,a}=U_{c,a}$ for all parameters, of linear maps of a normed space, differentiable in the norm or on each vector. Differentiating $G_b=U_{b,a}G_a$ in $b$ gives the first relation, and the generator $X_b$ does not depend on the start $a$. This is the first-order relation of chapter 2, read for a generated evolution. A two-way evolution is exactly a ratio of frames, $U_{b,a}=V_bV_a^{-1}$ with $V_a$ invertible (I.06.T01), for example $V_a=U_{a,o}$ with a fixed $o$, and so

$$(\partial_bU_{b,a})\,U_{b,a}^{-1}=(\partial_bV_b)\,V_a^{-1}V_aV_b^{-1}=(\partial_bV_b)\,V_b^{-1} .$$

Where the product rule holds for $X_bG_b$, for example for bounded $X_b$ differentiable in the operator norm, the evolution satisfies $\partial_b^2G_b=(\partial_bX_b+X_b^2)\,G_b$ (I.02.T02), and the second principle reads $\partial_bX_b+X_b^2=K_b$ for an independently given source $K_b$.

## 2. Composable evolution

A two-way evolution is a family $U_{b,a}$ for all pairs of parameters with (I.06.D01)

$$U_{a,a}=\mathrm{id},\qquad U_{c,b}\,U_{b,a}=U_{c,a} ;$$

an ordered evolution has these for $a\le b\le c$ only, need not be invertible, and is the form of an irreversible evolution. The law of composition is a condition on the family and does not follow from $G_b=U_{b,a}G_a$ on one history. A generator is a further condition: $U_{b,a}x=(f(b)/f(a))\,x$ is composable for every function $f$ without zeros, differentiable or not. Existence of an evolution from a given generator is a matter of the realization; for a self-adjoint $H$ on a Hilbert space it is the unitary group $U(t)=\exp(-itH/\hbar)$ (I.06.K01, cited). Composition does not fix the unit of the parameter (I.06.T06), and the parameter is read as time only in a realization that supplies a clock reading.

## 3. Evolution of readings

An evolution descends to the readings of a readout $P$ exactly when equal readings stay equal: for a map $\hat U$ of the full objects, a map $U$ with $U(PG)=P\,\hat UG$ exists exactly when $PG_1=PG_2$ implies $P\hat UG_1=P\hat UG_2$ (I.06.T05). This is the criterion of chapter 3 (I.03.T02); chapter 16 applies it to the removal of scale, and chapter 18 uses it for maps between representations.

Appendix A.6 gives the proofs, the constraints that an evolution carries (I.06.T01), and the data that determine an evolution in each case.
