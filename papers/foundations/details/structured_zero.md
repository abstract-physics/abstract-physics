# The structured zero: an equality action and its reading

**Original forms used.** The comparison has the following form. Let $Z=\mathcal E_\lambda(AG,BG)$ retain the internal comparison data, and let $F=P_\lambda(Z)$ read out the compatibility. The zero set of $F$ must represent the declared relation faithfully. One may vary $G$, the actions $A,B$, the correspondence, or these together. A finite transformation needs a source, a target and an admissible transition.

**Proven results taken from other chapters.** This chapter uses the declared equivalence of chapter 1 (I.01.D03).

**Choices introduced in this chapter.** (i) The propositions of Appendix A.20 (Conditions for the reading to stay zero) use one real parameter for the rule. (ii) In I.20.T03 the class of an object is its orbit under a group; other notions of class are possible.

**Notation.** $\mathcal E_\lambda$ is the *equality action*: it takes the two outcomes $AG$, $BG$ to the comparison data $Z$. $P_\lambda$ is the *readout rule*; $F=P_\lambda(Z)$ is the *reading*. $\lambda$ is a parameter on which both may depend. $\delta$ denotes a first variation along a differentiable path, that is, a path along which the outcomes $AG$, $BG$, the comparison $Z$ and the parameter $\lambda$ are differentiable.

## The equality action and its reading

**I.20.D01 (Definition).** The comparison of two outcomes is the element $Z=\mathcal E_\lambda(AG,BG)$. Compatibility is the vanishing of the reading $F=P_\lambda(Z)$. The zero set of $F$ must represent the declared relation faithfully.

The last sentence is a requirement on the model, not something proved about it: a readout whose zero set is larger or smaller than the declared relation describes another relation.

**I.20.X01 (Example, the structured zero; formal).** Let $Z=(u-v,\,u+v)$ and let only the first component be read. Along $u=v=t$ the reading is zero for every $t$, while the second component has derivative $2$. *(Formal: `structured_zero`.)*

A zero of the reading is therefore not the absence of structure: the comparison data continue to change while the reading stays at zero. This is the meaning of the word *structured*. A second example is the moving origin: on the real line with origin $z$, addition is $x+_zy=x+y-z$ and the neutral element is $0_z=z$. As $z$ moves, the coordinate of zero changes while $x+_z0_z$ does not. The origin and the addition rule compensate each other. *(Formal: `moving_origin_derivatives`.)*

**Equality and the zero action.** Where the actions can be subtracted, the comparison is their difference, and $AG=BG$ holds exactly when $(A-B)\,G=0\,G$, where $0$ is the zero action, which sends every object to the origin. The objects on which $A$ and $B$ agree, their equalizer, form the kernel of $A-B$; and the kernel of an action $F$ is the set of objects on which $F$ agrees with the zero action. The equality of two outcomes and agreement with the zero action are thus one relation, in which zero is an action and not a fixed number (Mac Lane (1998), chapter VIII). Where no subtraction is given, the comparison is the equality action $\mathcal E_\lambda$ of I.20.D01. *(Formal, for linear actions: `agree_iff_difference_eq_zero_action`, `agreement_eq_kernel_of_difference`, `kernel_eq_agreement_with_zero_action`.)*

## Admissible variations and the tangent equation

**I.20.D02 (Definition).** An *admissible variation* is a change of $G$, of the actions $A$, $B$, of the correspondence, or of these together, that has a source, a target and an admissible transition, and under which $AG$, $BG$, $\mathcal E_\lambda$ and $P_\lambda$ stay defined. A derivative requires smooth structure in addition.

**I.20.T01 (Theorem, the tangent equation; formal).** Let $\mathcal E$ and $P$ be differentiable, jointly in their arguments and in $\lambda$. Along a differentiable path on which the reading vanishes,

$$0=D_ZP_\lambda[\delta Z]+(\partial_\lambda P_\lambda)[\delta\lambda],\qquad \delta Z=D_1\mathcal E_\lambda[\delta(AG)]+D_2\mathcal E_\lambda[\delta(BG)]+(\partial_\lambda\mathcal E_\lambda)[\delta\lambda].$$

The first term is the change of the argument of the rule; the second is the change of the rule itself.

*Proof.* The reading is the constant zero along the path, so its derivative vanishes; the chain rule for $P_\lambda(\mathcal E_\lambda(AG,BG))$ gives the two displayed equations. ∎ *(Formal: `tangent_parts_general` for two spaces of outcomes and a space of parameters, the reading vanishing near the point; `compatible_tangent_parts` for a real parameter.)*

**The limit of the tangent equation.** The tangent equation is a necessary condition on the first-order changes that keep compatibility. It does not assert stationarity: stationarity under arbitrary admissible tests requires a separate check and is the subject of chapter 5.

In the matrix realization $X=UY$ of a correspondence the same split reads $\delta X=U\,\delta Y+(\delta U)\,Y$, and the variation of the residual $AG-UBG$ is $(A-UB)\,\delta G+(\delta A-U\,\delta B)\,G-(\delta U)\,BG$: the three terms are the changes of the object, of the actions and of the correspondence. *(Formal: `first_variation_product`, `tangent_condition`.)*

## Conditions for the reading to stay zero

**I.20.T02 (Theorem; formal).**

1. Along a differentiable path over an interval of parameters, with $P$ jointly differentiable, the reading stays zero exactly when it is zero at one parameter and the rate of I.20.T01 vanishes at every parameter. The condition at one parameter alone is necessary and not sufficient. On a set of parameters that is not an interval the statement fails.
2. If a change of argument $\varphi$ and a changed rule $P'$ satisfy $P'\circ\varphi=\psi\circ P$ with $\psi(r)=0$ exactly when $r=0$, then $z$ is a zero of $P$ exactly when $\varphi(z)$ is a zero of $P'$. If $\varphi$ is onto, the zero set of $P'$ is the image of that of $P$; otherwise $P'$ may have further zeros outside the image of $\varphi$.

*Proof.* (1) A differentiable function on an interval with vanishing derivative is constant. On $(0,1)\cup(2,3)$ the function equal to $0$ on the first part and $1$ on the second has vanishing derivative. (2) $P'(\varphi z)=\psi(Pz)$ vanishes exactly when $Pz$ does. ∎ *(Formal: for (1), `reading_stays_zero_iff` for a real function on the whole line, `reading_stays_zero_on_interval` for a real function on any convex set of parameters with any base parameter, `reading_zero_negative_clauses` for the two negative clauses; for (2), `zero_set_invariant`, `zero_set_image_of_surjective`, and `zero_set_grows` for further zeros. For the reading along a path, with a jointly differentiable $P$ and values in any normed space, that it is differentiable with the rate of I.20.T01 as its derivative, and the equivalence of (1) on an interval with interior points, `composite_reading_stays_zero_iff`.)*

**I.20.X02 (Counterexample; formal).** Two ways in which the zero set grows. (a) *A change of argument that is not onto.* For $P(z)=z$, $\varphi=\exp$ and $\psi(r)=e^{2r}-1$, which vanishes only at $0$, the changed rule is $P'(w)=w^2-1$: it has the zero $-1$ outside the image of $\varphi$. (b) *A $\psi$ with a further zero.* For $P=\varphi=\mathrm{id}$ and $\psi(r)=r(r-1)$, $P'(w)=w(w-1)$ vanishes at $1$, where $P$ does not. *(Formal: `zero_set_grows`.)*

## Readings that depend only on the class

**I.20.T03 (Theorem; formal).** Let a group act on the descriptions, and call two descriptions equivalent when one is carried to the other by the action.

1. A functional is unchanged by the action exactly when it depends only on the class.
2. If $S$ depends only on the class and the path $G_s$ stays in the class of $G_0$, then $S(G_s)=S(G_0)$ for every $s$ and the variation of $S$ along the path vanishes. No differentiability of the path is used.

*Proof.* (1) is the definition of an orbit, read in both directions. (2): $S$ is constant on a class. ∎ *(Formal: `orbit_invariant_respects`, `orbit_invariant_respects_converse`, `class_invariant_stationary`.)*

**I.20.X03 (Counterexample at the limit of the condition; formal).** Invariance along the class does not give stationarity in every direction. On the plane with the classes the vertical lines, $S(a,b)=a^2$ is invariant under every vertical translation; its derivative in the horizontal direction is $2a$, which is not zero for $a\neq0$. *(Formal: `class_invariance_counterexample`.)*

For a differentiable $S$, full stationarity follows from class invariance if the class directions span the admissible tangent space; where they do not, full stationarity is a further condition. *(By hand.)*

## The equations of chapter 20, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $Z=\mathcal E_\lambda(AG,BG)$, $F=P_\lambda(Z)$ | $AG$, $BG$ defined; the zero set of $F$ represents the declared relation |
| tangent equation (I.20.T01) | $\mathcal E$, $P$ differentiable; a differentiable path on which the reading vanishes |
| the reading stays zero (I.20.T02 (1)) | an interval of parameters |
| $P'\circ\varphi=\psi\circ P$ (I.20.T02 (2)) | $\psi$ vanishing only at zero |
| $S(g\cdot x)=S(x)$ exactly when $S$ depends only on the class | the classes are the orbits of a group |

## Conditions and open points of chapter 20

**Conditional results.** I.20.T01 needs differentiability. I.20.T02 (1) needs an interval, a differentiable path and $P$ jointly differentiable. I.20.T03 holds for classes that are orbits of a group.

**Representability alone.** That the zero set of a reading represents the declared relation faithfully is a requirement on each model. It is not derived here.

**Missing steps.**
- Stationarity under arbitrary admissible tests is not a consequence of anything in this chapter (I.20.X03).
