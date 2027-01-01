# The two principles and the bridge between them

**Original forms used.** The first and the second principle of the main text are called here A0 and A1; their names are the Abstract Equivalence Equation and the Abstract Generative Equation. (The core forms of the two theories described before chapter 10 are others.) They are two candidate relations of equal standing:

$$\text{A0:}\quad AG\doteq BG,\quad A\neq B; \qquad\qquad \text{A1:}\quad \mathcal L(X)+\mathcal R(X^2)=K .$$

A0 expresses the equivalence of the outcomes of distinct actions or compositions, and A1 expresses the combined contribution of an action on an object and an action on its quadratic composition. Neither is derived here. In A1, $\mathcal L(X)$ is the direct action on the element, $\mathcal R(X^2)$ the action on its self-composition $X^2=X\cdot X$ under a chosen associative product, and $K$ a source or constraint. 

**Proven results taken from other chapters.** This chapter uses the definition of an instance of A0 (I.01.D02).

**Choices introduced in this chapter.** The chapter chooses the *product realization*: an associative algebra $\mathfrak A$ with a map $D$ obeying the product rule, in which $\mathcal L=D$, $\mathcal R$ is the identity and $X=B$. The choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$ is a selected realization; its justification is open (statement I.02.Q01). Everything proved in Appendix A.2 (From the first-order relation to the second-order relation) and after holds in this realization and is not claimed outside it.

**Notation.** $D$ is an additive map of $\mathfrak A$ with $D(ab)=D(a)b+aD(b)$. On a left module $\mathsf M$ of $\mathfrak A$, $\nabla$ is an additive map with $\nabla(aG)=D(a)G+a\nabla G$. For functions of one real variable $D$ is the derivative and is written with a prime.

## The two principles, separately

**I.02.F01 (Original form A0).** $AG\doteq BG$ with $A\neq B$, as in chapter 1.

**I.02.F02 (Original form A1).** $\mathcal L(X)+\mathcal R(X^2)=K$.

The two principles are related as follows. In the product realization the first-order relation, an instance of the first, leads to the second-order form of the second by the bridge (I.02.T02). The reverse steps need conditions, and with a source given beforehand the two relations can come apart: in the product realization the first-order relation can hold while the second principle with the given source fails (I.02.X03), and the second principle can hold while the first-order relation fails (I.02.X04). In a realization that has only algebraic operations, both can hold on a set of solutions although no rule of generation is present:

**I.02.X01 (Example; formal).** On the real numbers take $A(g)=g$, $B(g)=g^2$, $X=g$, $\mathcal L(X)=X$, $\mathcal R(Y)=-Y$, $K=0$. Both forms select exactly $0$ and $1$. Take instead $A(g)=3g$, $B(g)=g^2+2$, $\mathcal L(X)=3X$, $\mathcal R(Y)=-Y$, $K=2$. Both forms select exactly $1$ and $2$. In the first, every multiplicative bijection fixes $0$ and $1$. These models have distinct actions, solutions and exclusions, but use no scale, no rotation and no continuity (over the field of three elements the same equations have the same solutions): none of scale, rotation and continuum is entailed by the two principles alone. *(Formal: `first_model_solutions`, `second_model_solutions`, `model_solutions_mod_three`, `multiplicative_bijection_fixes`.)*

**I.02.X02 (Example; formal).** A0 has instances in which both actions are invertible. In real two-by-two matrices with the matrix product,

$$G=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad A=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad B=\begin{pmatrix}1&0\\0&2\end{pmatrix}:\qquad AG=BG=G,\quad A\neq B .$$

*(Formal: `matrix_witness`; `matrix_witness_invertible`, that both actions are invertible.)*

**I.02.T01 (Theorem; formal).** Let the action be the product of a monoid. If $G$ is right-cancellable, that is, if $TG=T'G$ implies $T=T'$, then A0, read with equality of the products (I.01.D02), has no instance at $G$. In particular it has none at a $G$ with a right inverse.

*Proof.* If $G$ is right-cancellable and $AG=BG$ then $A=B$ by definition. If $GG'=I$ then $T=T(GG')=(TG)G'=(T'G)G'=T'$. ∎ *(Formal: `no_instance_of_right_cancel`, `right_cancel_of_right_inverse`.)*

So instances of A0 under a product occur at objects that cannot be cancelled. The obstruction concerns the object and not the actions, as I.02.X02 shows.

## From the first-order relation to the second-order relation

The central proposition of the chapter is the following; for functions of one real variable it is written $G'=XG\Rightarrow G''=(X'+X^2)G$.

**I.02.T02 (Theorem, the bridge; formal).** Let $\nabla G=BG$ for some $B\in\mathfrak A$ and $G\in\mathsf M$. Then

$$\nabla^2G=(DB+B^2)\,G .$$

In particular, if $DB+B^2=K$ then $\nabla^2G=KG$. No inverse of $G$ is used.

*Proof.* $\nabla^2G=\nabla(BG)=D(B)\,G+B\,\nabla G=D(B)\,G+B(BG)=(DB+B^2)\,G$: the rule for $\nabla$ with $a=B$, then $\nabla G=BG$, then associativity of the module action. No division occurs at any step. ∎ *(Formal: `bridge`; in the algebra acting on itself, `second_derivative_of_first_order`.)*

*How the two principles meet here.* The relation $\nabla G=BG$ is an instance of A0 when the two actions on $G$, the map $\nabla$ and left multiplication by $B$, both additive maps of $\mathsf M$, are distinct. (If $\nabla$ is itself left multiplication by $B$, the relation holds for every $G$ and is no instance.) The relation $DB+B^2=K$ is A1 in the product realization, with $X=B$. In this setting the object $X$ of the second principle is the second action of the first. A0 alone does not imply this bridge for an arbitrary composition or an arbitrary action.

## The first reverse step: cancelling $G$

From $\nabla^2G=KG$ and $\nabla G=BG$ the bridge gives $(DB+B^2-K)\,G=0$. To conclude $DB+B^2=K$ one must cancel $G$ on the right.

**I.02.T03 (Theorem; formal).** In the algebra acting on itself, let $DG=BG$ and let $G$ be invertible. Then $DB+B^2=K$ holds exactly when $D^2G=KG$.

*Proof.* One direction is I.02.T02. For the other, $(DB+B^2-K)G=0$, and multiplication on the right by $G^{-1}$ gives the claim. ∎ *(Formal: `riccati_iff_second_order`.)*

**I.02.X03 (Counterexample; formal).** Cancellation fails when $G$ is not right-cancellable. In real two-by-two matrices depending on $t$, let

$$X=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad G(t)=\begin{pmatrix}e^{t}&0\\0&0\end{pmatrix},\qquad K=\begin{pmatrix}1&0\\0&2\end{pmatrix}.$$

Then $G'=XG$, and $X'+X^2=X$. So $G''=XG=KG$, because $(X-K)G=0$; but $X'+X^2=X\neq K$. The second-order relation holds with a source $K$ that does not satisfy the second principle. *(Formal: `not_cancellable`, the algebra; `not_cancellable_derivatives`, the derivatives $G'=XG$ and $(XG)'=KG$, entry by entry.)*

## The second reverse step: recovering the first-order relation

**I.02.T04 (Theorem; formal).** For real functions with $X$ differentiable, let $G''=(X'+X^2)G$ and put $Y=G'-XG$, the *defect*. Then $Y'=-XY$. On the line, with $X$ continuous, if $Y(t_0)=0$ at one $t_0$, then $Y=0$ for all $t$.

*Proof.* $Y'=G''-X'G-XG'=(X'+X^2)G-X'G-XG'=-X(G'-XG)$. With $P$ a primitive of the continuous $X$, $(e^{P}Y)'=0$, so $e^PY$ is constant and vanishes at $t_0$. ∎ *(Formal, on the line: `defect_equation`, `defect_vanishes_diff`. On an interval the same argument applies; by hand.)*

*Remark (a factorization, proved by hand).* In every product realization, ${(\nabla+B)(\nabla-B)G}=\nabla^2G-(DB+B^2)G$, since $\nabla(BG)=(DB)G+B\,\nabla G$. So with the defect $Y=\nabla G-BG$ the second-order relation $\nabla^2G=(DB+B^2)G$ holds exactly when $\nabla Y=-BY$. The bridge I.02.T02 is the case $Y=0$, and the equation of the defect in I.02.T04 holds in every such realization; only the step from a zero at one parameter to a zero throughout uses the real line.

If the first-order relation holds at one parameter, it therefore holds throughout. The derivation uses that $X$ is differentiable and $G$ twice differentiable; the uniqueness step uses only the continuity of $X$.

**I.02.X04 (Counterexample; formal).** Without the condition at one parameter the second-order relation does not select a first-order relation. With $B=0$, $K=0$ and $G(t)=t$: $DB+B^2=K$ and $D^2G=KG$, while $DG=1\neq0=BG$. *(Formal: `no_converse` in real polynomials; `second_order_extra_solution` for real functions.)*

## The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| A0: $AG\doteq BG$, $A\ne B$ | chapter 1 |
| A1: $\mathcal L(X)+\mathcal R(X^2)=K$ | $X$ in a set with an associative product; $\mathcal L$, $\mathcal R$ maps from it into one commutative group, written additively; $K$ an element of that group, a source, not necessarily constant |
| product realization of A1: $DB+B^2=K$ | an associative algebra with a map $D$ obeying the product rule |
| bridge: $\nabla G=BG\Rightarrow\nabla^2G=(DB+B^2)G$ | any $G$, invertible or not |
| $DB+B^2=K\Leftrightarrow D^2G=KG$, given $DG=BG$ | the algebra acting on itself; $G$ invertible |
| $G''=(X'+X^2)G$ and $Y(t_0)=0\Rightarrow G'=XG$ | real functions on an interval; $X$ differentiable |

The data of the first-order relation $G'=XG$ on an interval are a value $G(t_0)$; existence and uniqueness for continuous $X$ are those of a linear equation of first order. The second-order relation needs two data, $G(t_0)$ and $G'(t_0)$; it agrees with the first-order relation exactly on the data with $G'(t_0)=X(t_0)G(t_0)$ (I.02.T04).

## Conditions and open points of chapter 2

**Conditional results.** The statements I.02.T02, I.02.T03, I.02.X03, I.02.T04 and I.02.X04 hold in the product realization. I.02.T03 assumes $G$ invertible, which suffices for the cancellation (what the proof uses is that $aG=0$ implies $a=0$); I.02.T04 holds for real functions on an interval, with $X$ differentiable.

**Representability alone.** That A1 takes the form $DB+B^2=K$ is a substitution, true for every map $D$; its content lies in the choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$. That a given $K$ is an independent source and not one defined from the solution is a condition on the use of the form: a $K$ that is defined only after $G$ has been chosen supplies no prediction.

**Missing steps.**
- The reason for the quadratic form and for the choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$ in the product realization. *(Open question I.02.Q01.)*
- The two principles are not shown to imply one another in general, and I.02.X01 shows that no generation, scale or rotation follows from them alone.
