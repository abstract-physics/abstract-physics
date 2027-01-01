# Reconstruction of an action from a response

**Original forms used.** The chapter uses the second principle with its residual $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ (chapter 2). One caution applies to every variational step: stationarity under arbitrary admissible tests requires a separate check.

**Proven results taken from other chapters.** This chapter uses the local statement on closed responses (I.04.T06), the cited theorem on periods (I.04.K01), and the difference of two solutions of the second principle (I.04.T04).

**Choices introduced in this chapter.** (i) We choose a bilinear pairing $p$ between the space $V$ in which the residual takes its values and a space of multipliers. (ii) Appendix A.5 (An action in the original variables) assumes a symmetric bilinear form $g$ and symmetry conditions on $\mathcal L$ and $\mathcal R$; where these conditions fail the original relation is retained. (iii) In Appendix A.5 (The response on a linear space of histories) the histories have values in a complex inner product space, with a symmetric generator.

**Notation.** $\alpha_c(v)$ is the response at $c$ in the direction $v$. $S$ is an action. $F$ is a residual, and $D_x$ its first variation at $x$.

## The exact variation of the residual

**I.05.T01 (Theorem; formal).** Let $\mathcal L$, $\mathcal R$ be linear and $\epsilon$ a central scalar. Then, exactly,

$$F(X+\epsilon Y)=F(X)+\epsilon\big[\mathcal L(Y)+\mathcal R(XY+YX)\big]+\epsilon^2\,\mathcal R(Y^2).$$

*Proof.* $(X+\epsilon Y)^2=X^2+\epsilon(XY+YX)+\epsilon^2Y^2$, with $XY$ and $YX$ kept apart, and linearity. ∎ *(Formal: `residual_variation`.)*

This is a polynomial identity; no topology and no limit is used.

## The multiplier form

**I.05.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* Let the pairing $p$ separate the points of $V$. Then $F(X)=0$ exactly when $p(F(X),Y)=0$ for every $Y$. The function $S[X,Y]=p(F(X),Y)$ is affine in $Y$, and it is stationary in $Y$ in every direction exactly when $F(X)=0$.

*(Formal: `residual_eq_zero_iff_weak`, `multiplier_variation`, `multiplier_stationary_iff`.)*

We now show that the stationary pairs of the multiplier action project onto the solutions. A pair $(x,y)$ is *stationary* when $p(F(x),y')=0$ for every $y'$ and $p(D_xh,y)=0$ for every $h$.

**I.05.T03 (Theorem; formal).**

1. *Projection.* If the pairing separates the points of $V$, the set of first members of stationary pairs is exactly the set of solutions of $F(x)=0$.
2. *Existence.* Over every solution the multiplier $y=0$ satisfies the second equation.
3. *Uniqueness.* If $D_x$ is onto and the pairing separates the multipliers, $y=0$ is the only multiplier.

*Proof.* (1): the first condition is $F(x)=0$ by I.05.T02, and (2) supplies a second member. (3): $p(D_xh,y)=0$ for all $h$ with $D_x$ onto gives $p(v,y)=0$ for all $v$. ∎ *(Formal: `multiplier_projection`, `multiplier_zero_stationary`, `multiplier_unique`.)*

**I.05.X01 (Counterexample; formal).** Where the first variation is not onto, the multiplier need not be unique: for $F(x)=x^2$ at $x=0$, $y\,x^2$ is stationary in $x$ for every $y$. Without separation the projection can be larger than the solution set: for the zero pairing it is the whole space. *(Formal: `multiplier_not_unique_example`, for the first sentence; `zero_pairing_projection_is_everything` and `zero_pairing_projection_larger`, for the second.)*

"Existence" and "uniqueness" refer here to the multiplier over a given solution, not to the solutions. Integrability in the original variables is a separate matter (Appendix A.5 (An action in the original variables)).

## Why the squared residual is not a substitute

**I.05.X02 (Counterexample; formal).** The squared residual of $y^2-1$, that is $\tfrac12(y^2-1)^2$, is stationary at $y=0$, where the residual is $-1$. A stationary point of a squared residual need not be a solution. *(Formal: `residual_counterexample`, `squared_residual_and_hessian`.)*

**I.05.T04 (Theorem; formal).** For a *linear* residual $R_0(G)=MG$ with a real matrix $M$ the stationary points of $\tfrac12\lVert MG\rVert^2$ are exactly the solutions: $M^{\mathsf T}MG=0$ exactly when $MG=0$.

*Proof.* $\langle G,M^{\mathsf T}MG\rangle=\lVert MG\rVert^2$. ∎ *(Formal: `linear_residual_stationary_iff`; `squared_residual_first_variation`, that the derivative in a direction $H$ is the pairing of $H$ with $M^{\mathsf T}MG$. That its vanishing in every direction means $M^{\mathsf T}MG=0$, and so $MG=0$: `pairing_with_every_direction_zero_iff`, `squared_residual_stationary_iff`.)*

The failure in I.05.X02 thus comes from the non-linearity. On a constraint set that is not a linear space, or for a residual $MG-b$, the statement does not hold in this form.

## An action in the original variables

**I.05.C01 (Conditional theorem; formal).** Let the residual take its values in the algebra itself, let $g$ be a symmetric bilinear form on it, let $\mathcal L$ and $\mathcal R$ be linear and $\mathcal L$ self-adjoint for $g$, and let $t(U,V,W)=g(\mathcal R(UV+VU),W)$ be invariant under cyclic permutation. Let $2\neq0$ and $3\neq0$ in the field of scalars. For

$$S_0[X]=\tfrac12\,g(X,\mathcal LX)+\tfrac16\,t(X,X,X)-g(K,X)$$

one has exactly

$$S_0[X+\epsilon Y]=S_0[X]+\epsilon\,g(F(X),Y)+\epsilon^2\big[\tfrac12g(Y,\mathcal LY)+\tfrac12t(X,Y,Y)\big]+\tfrac16\epsilon^3\,t(Y,Y,Y).$$

Hence the first variation is $g(F(X),Y)$, and if $g$ is non-degenerate, stationarity of $S_0$ at $X$ is equivalent to $F(X)=0$.

*Proof.* Expand the quadratic and the cubic term by bilinearity and trilinearity; self-adjointness makes the linear coefficient of the first $2g(\mathcal LX,Y)$; $t$ is symmetric in its first two arguments by definition, so cyclic invariance makes it fully symmetric, and this makes the linear coefficient of the second $3t(X,X,Y)=6g(\mathcal R(X^2),Y)$. ∎ *(Formal: `intrinsicAction_expansion`, `intrinsic_stationary_iff`, `first_variation_quadratic_residual`.)*

In this setting the conditions express the symmetry of the response. Over the real numbers, where the self-adjointness of $\mathcal L$ or the cyclic invariance of $t$ fails, no functional has the first variation $g(F(X),Y)$. On a subspace of finite dimension such a functional would have polynomial derivatives, so that its second derivative would be symmetric; this requires the derivative $g(\mathcal LH+\mathcal R(XH+HX),Y)$ to be symmetric in $H$ and $Y$; at $X=0$ this is the self-adjointness of $\mathcal L$, and the rest is the symmetry of $t$. *(This converse is by hand.)* The original relation is then retained, and the multiplier form of Appendix A.5 (The multiplier form) is always available.

*An instance.* The first model of I.02.X01 satisfies the conditions: on the real numbers with $g(x,y)=xy$, $\mathcal L=\mathrm{id}$, $\mathcal R(Y)=-Y$ and $K=0$, $t(U,V,W)=-2UVW$ is cyclic, $S_0=\tfrac12X^2-\tfrac13X^3$, and $\delta S_0=0$ is $X-X^2=0$, with exactly the solutions $0$ and $1$. *(By hand.)*

*The product realization is generally outside this theorem.* For a derivation $D$ and a pairing that is invariant under it, such as the integrated trace of histories that are periodic or vanish at the ends, $g(DX,Y)=-g(X,DY)$: $D$ is skew, and for a non-degenerate $g$ a skew $D\ne0$ is not self-adjoint *(by hand)*. The theorem therefore gives no action functional in the original variable for $DB+B^2=K$, the main realization of the second principle in chapter 2; for this relation we give the multiplier form.

## Stationarity under reduction

**I.05.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $\hat A$ be an action on an ambient space and $A=\hat A\circ I$ its reduction along a map $I$.

1. If $I$ is differentiable at $u$ and $\hat A$ at $I(u)$, a stationary point $I(u)$ of $\hat A$ gives a stationary point $u$ of $A$.
2. If the omitted equations $D_w\hat A(u,w_*(u))=0$ are solved differentiably first and $A_{\mathrm{eff}}(u)=\hat A(u,w_*(u))$, with $\hat A$ differentiable, then $DA_{\mathrm{eff}}=D_u\hat A$, and stationarity holds in both directions on that branch.

*(Formal: `reduced_stationarity`, `two_way_stationarity_condition`.)*

**I.05.X03 (Counterexample; formal).** The converse of (1) fails. For $\hat A(u,w)=u^2+w$ restricted to $w=0$, the reduced action is stationary at $u=0$ while the derivative in $w$ is one everywhere: there is no stationary point in the ambient space. *(Formal: `reduction_counterexample`, `reduced_stationary_counterexample`.)*

## The response on a linear space of histories

**I.05.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* Let the histories be of class $C^1$ with compact support in time, with values in a complex inner product space, let $\hbar$ be a real constant, and let $T$ be a bounded symmetric operator; $\alpha_c(v)=2\,\mathrm{Re}\int\langle v,\,i\hbar\dot c-Tc\rangle\,dt$.

1. The response is linear in the history over the real numbers, and its derivative is symmetric: $\alpha_u(v)=\alpha_v(u)$.
2. The radial integral gives the action, $S[c]=\int_0^1\alpha_{\tau c}(c)\,d\tau=\mathrm{Re}\int\langle c,\,i\hbar\dot c-Tc\rangle\,dt$, and $DS[c](h)=\alpha_c(h)$.
3. If $\alpha_c(v)=0$ for all smooth tests $v$ supported in an open set of times, then $i\hbar\dot c=Tc$ there. The history itself needs no compact support.

*(Formal: `response_linear_in_history`, `response_symmetric`, `action_radial_integral`, `action_variation_is_response`, `interior_tests_recover_equation`.)*

Compact support is what removes the boundary term $2\,\mathrm{Re}\,[i\hbar\langle v,u\rangle]$ from the symmetry of statement 1. For fixed endpoints that are not zero the action is reconstructed relative to a reference history with the same endpoints, the differences having vanishing ends; this case, and an unbounded $T$ with its domain, are not proved here. Here the response is linear in the history, so $\alpha_{\tau c}(c)=\tau\,\alpha_c(c)$ and the radial integral gives the action directly, with $dS=\alpha$ by the symmetry of statement 1; and stationarity under interior tests is the original equation.

## A response with a non-zero period

**I.05.T07 (Theorem; formal).** *(Proof: Appendix M.2.)* Consider a particle on a circle with a force $f(q)$ of class $C^1$ and period $2\pi$, and closed histories of duration $T>0$, of class $C^2$ and periodic together with their rate, with variations of the same class. The response $\alpha_q(v)=\int_0^T(f(q)-m\ddot q)\,v\,dt$ is closed. Round the loop of histories $q+s$, $0\le s\le2\pi$, its period is $T\oint f\,dq$. A single-valued action exists exactly when $\oint f=0$: if $\oint f=0$ the primitive $F$ of $f$ has period $2\pi$ and $S[q]=\int_0^T\big(F(q)+\tfrac12m\dot q^2\big)dt$ has $dS=\alpha$; conversely the integral of $dS$ round a loop is zero. (This direct argument is used because the theorem on periods I.04.K01 is cited in finite dimension only.) Otherwise the local action is many-valued and jumps by $T\oint f$ round the loop, and the condition $\alpha_q=0$ is still the equation $m\ddot q=f(q)$.

*(Formal: the period, `response_period_of_force`; that $F$ has the period $2\pi$ exactly when $\oint f=0$, `force_primitive_periodic_iff`; the jump of the local action, `local_action_jump_round_loop`; that a single-valued action forces $\oint f=0$, `single_valued_action_zero_period`; the closedness of the response, as the symmetry of its derivative in two directions, `circle_response_closed`; $dS=\alpha$ for the action displayed, along every periodic variation, `circle_action_differential`; that $\alpha_q=0$ is the equation of motion, `circle_stationarity_iff_equation`.)*

**I.05.X04 (Example; uniqueness is not presumed; formal).** On a circle the histories with given ends fall into classes by the winding number $w$, counted from chosen lifts of the two ends to the line, and each class is contractible. The response fixes the action up to one constant for each class: two histories of one class differ by a variation that vanishes at both ends, and along the straight line between them the difference of two actions with the same response has derivative zero. The constants of different classes are independent: $S$ and $S+\varphi(w)$ have the same response for any function $\varphi$ of the integer $w$. A term $a(q)\,\dot q$ with a differentiable periodic $a$ added to the Lagrangian has Euler–Lagrange expression zero, and adds to the action $w\oint a$ along a history that advances by $w$ periods. *(Formal: `added_action_of_winding`, `closed_term_euler_lagrange`; that every continuous history on the circle is given by one function on the line, which determines $w$, `circle_history_has_lift`; for these functions, that each class is convex and kept by variations vanishing at the ends, and that $S+\varphi(w)$ changes as $S$ does, `winding_classes_and_constants`; that the class of the continuous histories on the circle with given ends and winding number (`circleHistoryClass`), with the topology of uniform convergence, is contractible, `circle_history_class_contractible`; the one constant for each class, for actions on any real vector space of histories that have only a derivative along each straight line, `one_constant_from_directional_derivatives`, for actions differentiable in a norm, `one_constant_for_each_class`, and on an open star-shaped region `action_unique_up_to_constant`.)*

## The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $F(X)=0\Leftrightarrow p(F(X),Y)=0$ for all $Y$ | the pairing separates the points of $V$ |
| stationary pairs of $p(F(x),y)$ project onto $\{F=0\}$ | the same; the multiplier is unique if $D_x$ is onto and the pairing separates the multipliers |
| $\delta S_0[X;Y]=g(F(X),Y)$ | $g$ symmetric; $\mathcal L$ self-adjoint; $t$ cyclic; $2,3\ne0$ |
| $S[c]=\int_0^1\alpha_{\tau c}(c)\,d\tau$ | a closed response of class $C^1$ on an open region star-shaped about zero |
| stationarity under interior tests $\Leftrightarrow$ the equation of motion | histories of class $C^1$; tests supported in the interior |
| a single-valued action exists | all periods of the closed response vanish |

**Boundary and variation conditions.** Tests vanish at the ends of the interval of time, or have compact support in its interior; in Appendix A.5 (A response with a non-zero period) the histories and the tests are periodic together with their rates, and the boundary terms cancel. With free ends, boundary terms appear; they are not treated here. We add a caution, which is not proved here: a varying scale or a varying equality rule does not by itself become a stationary field; a free variation needs a compatible response in that direction on all branches of solutions.

## Conditions and open points of chapter 5

**Conditional results.** An action in the original variables exists under the symmetry conditions of I.05.C01. Two-way stationarity under reduction is guaranteed when the omitted equations are solved first (I.05.T05 (2)). A single-valued action for a closed response needs vanishing periods (I.05.T07).

**Representability alone.** That an equation *can* be written as the stationarity of some functional says little: the multiplier form does it for every residual. The content lies in which action is selected and why; the response does not fix it (I.05.X04).

**Missing steps.**
- Periods of responses on spaces of field histories are not claimed.
- Free ends and their boundary terms are not treated.
