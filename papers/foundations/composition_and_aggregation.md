# Composition and aggregation

*Paper I, chapter 3.*

## 1. Descent of an action to a coarser level

$$\kappa\circ T_1=T_2\circ\kappa\quad\Longrightarrow\quad\big(\kappa g=\kappa g'\ \Rightarrow\ \kappa(T_1g)=\kappa(T_1g')\big) . \qquad\text{(I.03.T02)}$$

$\kappa$ is a map from the objects of one level to those of another, $T_1$ an action on the first level and $T_2$ an action on the second; $T_1$ is then said to descend to $T_2$ along $\kappa$ (I.03.D01). Objects with the same image keep the same image after the action, because

$$\kappa(T_1g)=T_2(\kappa g)$$

depends on $g$ through $\kappa g$ only. This is the first appearance of the criterion of chapters 16 and 18 (I.16.T01): an action descends to a coarser description exactly when it respects the fibres of the map to that description; for a partial action this includes that it is defined either on a whole fibre or nowhere on it. Within one level, two actions, each of which reads and changes one member of a family only, commute when the members are different; on the same member they need not.

## 2. The weighted mean

The aggregation that carries a weight (I.03.X02),

$$(w_1,x_1)\oplus(w_2,x_2)=\Big(w_1+w_2,\ \frac{w_1x_1+w_2x_2}{w_1+w_2}\Big),$$

exists when the total weight is not zero; for positive weights it is associative and commutative and gives the weighted mean of a family in every bracketing. The aggregate does not determine the members. This aggregation is an example; the theory imposes none. A change of values $\varphi$ that is applied to every member and keeps the weights commutes with this aggregation for all positive weights and all families exactly when $\varphi$ is affine on the convex set of values (I.03.P01):

$$\varphi\big(\lambda x+(1-\lambda)y\big)=\lambda\,\varphi(x)+(1-\lambda)\,\varphi(y),\qquad 0\le\lambda\le1 .$$

The weighted mean is thus a map between levels along which, among the collective actions that apply one change of values to every member, exactly the affine ones descend. For a collective action that is not affine, the aggregate of the changed members is not in general the change of the aggregate.

## 3. The second-order relation for a discrete step

Let $D$ be additive on a ring with the twisted product rule $D(xy)=D(x)\,y+\sigma(x)\,D(y)$. Then (I.03.T05)

$$DG=BG\ \Longrightarrow\ D^2G=D(BG)=D(B)\,G+\sigma(B)\,D(G)=\big(DB+\sigma(B)\,B\big)\,G .$$

With $\sigma$ the identity this is the relation of chapter 2 (I.02.T02). With $D$ the difference of a sequence and $\sigma$ the shift, the one-step generation $G_{n+1}=(1+B_n)\,G_n$ has the quadratic term $B_{n+1}B_n$. One identity covers the differentiable and the discrete product rule; the discrete case is limited to this one relation.

Appendix A.3 gives the proofs, the actions induced on wholes (I.03.T03), the laws of the weighted aggregation (I.03.X02), and the commutation forced by a product of one-parameter groups (I.03.T06).
