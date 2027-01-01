# Appendix A: derivations in detail

The sections of this appendix carry the numbers of the chapters. Each gives every statement of its chapter in full, with its conditions, its proof or the place of its proof, the examples and counterexamples, and the formal declarations.

## A.1 Actions and observable equivalence

**Original forms used.** The first principle of the theory is the Abstract Equivalence Equation, called A0:

$$AG \doteq BG, \qquad A \neq B .$$

Two distinct actions on one object have equivalent outcomes. It is a principle of the theory; it is not derived here and is not a statement to be proved. The second principle, A1, is the subject of chapter 2.

**Proven results taken from other chapters.** This chapter uses no result of another chapter.

**Choices introduced in this chapter.** (i) In the propositions below, actions are binary and single-valued; other arities and multivalued operations are admitted by the theory but are not treated here. (ii) Where the action is partial, an equality $AG=BG$ is read as: both sides are defined and equal. (iii) The precise notion of a map between two structures of actions (statement I.01.D07) is a form proposed here for our notion of a realization.

**Notation.** $S$ is the type of actions, $M$ of objects, $N$ of outcomes. $c:S\times M\rightharpoonup N$ is a partial map. $AG$ stands for $c(A,G)$ where this is defined. We also write $AG=\Phi(A,G)$. $\doteq$ is the abstract equality action (chapter 20): the comparison of the two outcomes gives zero. In this chapter the outcomes themselves are compared, or a declared observation of them (I.01.D03).

### The action

**I.01.D01 (Definition).** Let $S$, $M$, $N$ be types and let $c:S\times M\rightharpoonup N$ be a possibly partial operation on a specified domain of admissibility. The notation $AG$ means $c(A,G)$; $BG$ means $c(B,G)$. A single carrier with a partial binary operation is an equally valid model, in which $A$, $B$ and $G$ may all be transformations.

An action thus has two *inputs*, an element $A$ of $S$ and an object $G$ of $M$ in the domain of admissibility, and one *output*, the element $AG$ of $N$. The single carrier is the case $S=M=N$.

**What is not presupposed.** Adjacent symbols denote the specified combination or action, not necessarily ordinary multiplication. A0 requires no primitive time, space, derivative, linearity, associativity, commutativity, unit, inverse, or scalar field. The actions $A$ and $B$ are abstract actions or compositions, which may themselves take the place of objects. No split between action and state is therefore built into the definition: one element may stand in the place of an action in one instance and in the place of an object in another.

**I.01.D02 (Definition).** An *instance* of the first principle is a triple $(A,B,G)$ with $A,B\in S$, $G\in M$, such that $AG$ and $BG$ are both defined, $AG=BG$ in $N$, and $A\neq B$. Two undefined outcomes do not form an instance: both combinations must exist. 

### Composition

The allowed composition separates two things that the notation $AG$ can hide: the *combination* $c$, which need not be associative, and the *composition of the maps of objects* that actions induce, which always is.

**I.01.T01 (Theorem; formal in part).** Let $A$ take objects of $M$ to $N$ and $B$ take objects of $N$ to a third type, each a partial map.

1. The composite of $B$ after $A$ is defined at $G$ exactly when $A$ is defined at $G$ and $B$ is defined at $AG$.
2. Composition of partial maps is associative wherever it is defined.
3. A composite is a partial map of objects. It need not be an element of $S$.

*Proof.* A composite of partial maps is defined at a point exactly when each step is, and associativity is that of composition of relations. As for (3), no closure of $S$ under composition has been assumed. ∎ *(Formal: `pcomp_isSome_iff`, `pcomp_assoc` for one type; `tcomp_isSome_iff`, `tcomp_assoc` for different types of objects and outputs.)*

**I.01.X01 (Example; formal).** The combination itself need not be associative, and coexisting actions need not commute. On the integers with $c(a,g)=a-g$: $(a-b)-g\neq a-(b-g)$ in general, while the maps $g\mapsto a-g$ compose associatively, as every family of maps does. The maps $g\mapsto a-g$ and $g\mapsto b-g$ do not commute for $a\ne b$: the composites are $g\mapsto a-b+g$ and $g\mapsto b-a+g$. *(Formal: `operation_need_not_be_associative`, `subtraction_maps_not_commute`; also `actions_need_not_commute`, for the pair $x\mapsto2x$, $x\mapsto x+1$.)*

Ordinary composition of functions is associative; a combination that is not associative must therefore be modelled as a distinct operation.

### Readings and equivalence

**I.01.D03 (Definition).** If physical equivalence is weaker than mathematical equality, an equivalence relation or a map of observation is defined explicitly, and equality of the classes or of the outputs is used; exact equality is not silently replaced by approximate agreement.

In symbols, let $\sim$ be an equivalence relation on $N$, or let $o:N\to N'$ be a map of observation. The first principle is then read as $AG\sim BG$, respectively $o(AG)=o(BG)$. With $o$ declared, the triple $(A,B,G)$ is an instance, in the sense of I.01.D02, for the action $o\circ c$. The weaker reading is therefore the same definition applied to another map, and not a second definition. 

**I.01.D04 (Definition).** A *reading* is a map from outcomes to values. Two readings are *equivalent on a set* of outcomes when each is a function of the other on that set; they then identify and separate the same outcomes.

**I.01.D05 (Definition).** Let $K\subseteq M$ be a class of objects. Two actions $A\neq B$ are *equivalent on $K$* when $AG=BG$ for every $G\in K$. 

The content of the principle lies in the class over which the equivalence is asserted. The next theorem says what such an assertion gives and what it excludes.

**I.01.T02 (Theorem; formal).** Let the action be total, and write $A\sim_K B$ when $AG=BG$ for every $G\in K$.

1. $\sim_K$ is an equivalence relation on the actions. Two distinct actions are equivalent on $K$ exactly when they lie in one class.
2. *Replacement.* The classes act on the objects of $K$ by $[A]\,G=AG$, and the original action on $K$ factors through this action of the classes.
3. *The replacement is complete.* The action of the classes is faithful on $K$: two classes with the same outcome on every object of $K$ are equal.
4. *What is excluded.* If $A\sim_K B$, then $o(AG)=o(BG)$ for every object $G$ of $K$ and every map $o$ of the outcomes. No observation of the outcomes on an object of the class distinguishes the two actions.
5. *Strength.* If $K\subseteq K'$ then $A\sim_{K'}B$ implies $A\sim_K B$. The assertion on the larger class is the stronger.

For a partial action the same holds for the actions that are defined on every object of $K$; an action that is equivalent on $K$ to another is necessarily defined on all of $K$.

*Proof.* (1), (2), (4), (5) follow from the definitions. (3): two actions with the same outcomes on all of $K$ are in one class. ∎ *(Formal: `classSetoid`, `equivOn_iff_class`, `classAct`, `classAct_mk`, `classAct_injective`, `equivOn_excludes`, `classSetoid_mono`, `Action.EquivOn.definedOn`; (4) and (5) for partial actions, `partial_equivOn_excludes`, `partial_equivOn_mono`, `partial_classSetoid_mono`.)*

### Realizations

**I.01.D06 (Definition).** A *realization* of an abstract physical structure consists of a mathematical representation, which preserves the specified operations on their domains, and a physical interpretation, which assigns to the represented objects their observable meaning, units, admissible states and operational tests. Two realizations are *equivalent* when the specified structure and the relevant observables are preserved; similarity of the form of their equations is not sufficient. 

**I.01.D07 (Definition; a form proposed here for the mathematical part of I.01.D06).** Let $\alpha:S\times M\rightharpoonup N$ and $\beta:S'\times M'\rightharpoonup N'$ be two structures of actions. A *map* $f:\alpha\to\beta$ is a triple of maps $f_S$, $f_M$, $f_N$ such that whenever $TG$ is defined with outcome $n$, $f_S(T)\,f_M(G)$ is defined with outcome $f_N(n)$. Maps compose, and the identity is a map. The physical interpretation, which is part of a realization, is not formalized.

**I.01.T03 (Theorem; formal).** Let $f:\alpha\to\beta$ be a map, and write $E(A,B)$ for the set of objects on which $A$ and $B$ are defined and agree.

1. *Agreement is preserved.* If $AG=BG$ then $f_S(A)f_M(G)=f_S(B)f_M(G)$.
2. *Instances are preserved when the actions stay distinct.* If $(A,B,G)$ is an instance and $f_S(A)\neq f_S(B)$, its image is an instance.
3. $f_M\big(E(A,B)\big)\subseteq E(f_SA,f_SB)$; and if $A$, $B$ are equivalent on a class $K$ and their images are distinct, the images are equivalent on $f_M(K)$.
4. *Reflection.* If $f_N$ is injective and $f$ reflects definedness, agreement is reflected. If moreover $f_S$ is injective, $(A,B,G)$ is an instance exactly when its image is.

*Proof.* (1) to (3) follow from the definition. (4): the two outcomes in $\alpha$ exist because definedness is reflected; their images are the common outcome in $\beta$; injectivity of $f_N$ makes them equal. ∎ *(Formal: `image_equalizer`, `agree_reflect`, `isInstance_iff`, `Hom.agree`, `Hom.isInstance`, `Hom.equivOn`.)*

Part (4) singles out the *faithful* realizations: those for which a triple is an instance exactly when its image is.

**I.01.X02 (Example; a preserved and a lost equivalence; formal).** Reduction of the integers modulo 6 is a map of the structures of multiplication. The instance $2\cdot 0=3\cdot 0$ of the integers is carried to an instance. The instance $2\cdot 3=4\cdot 3$ of the integers modulo 6 is not the image of an instance of the integers: a map need not reflect instances. *(Formal: `mod6_does_not_reflect_instances`; that $2$ and $3$ stay distinct modulo 6, so that the first image is an instance, `mod6_image_is_instance`.)* A preserved equivalence is the following: on the integers, congruence modulo 5 (the difference is a multiple of 5) is an equivalence preserved by addition and by multiplication, with $2\doteq7$ *(formal: `mod5_congruence_add_mul`)*; it identifies outcomes that strict equality separates.

### The equations of chapter 1, with their domains and conditions

| Relation | Domain |
|---|---|
| $AG=c(A,G)$ | the pairs $(A,G)$ in the domain of admissibility of $c$ |
| instance of the first principle: $AG=BG$, $A\ne B$ | $AG$ and $BG$ both defined; equality in $N$, or of the declared observation $o$ |
| equivalence on a class: $AG=BG$ for all $G\in K$ | a class $K\subseteq M$ that is specified independently of the equality |
| composite of $B$ after $A$ at $G$ | $A$ defined at $G$ and $B$ defined at $AG$ |

This chapter contains no evolution, and hence no question of data or uniqueness arises.

### Conditions and open points of chapter 1

**Conditional results.** I.01.T02 is stated for a total action, and for a partial action on the actions defined on the whole class. I.01.T03 (4) needs injectivity of $f_N$ and reflection of definedness.

**Representability alone.** That a given physical structure *is* a structure of actions in the sense of I.01.D01 is a matter of its realization (I.01.D06), which is specified where the structure is treated. Nothing in this chapter says that a particular class $K$ is admissible as the scope of the principle.

**Missing steps.**
- Which classes $K$ are admissible as scopes, and what gives an assertion of equivalence on a class its content, are open questions. A class obtained from the equality itself gives no content; the scope must be specified independently. *(Open question I.01.Q01.)*
- Actions of higher arity and multivalued operations, which we admit, are not treated in the propositions.
- The theory allows $A$ and $B$ to lie in different types with a declared common embedding, and a typed family of operations; the statements here take one type $S$ and one map $c$, which is the special case.
- The physical interpretation that is part of a realization is not formalized.

## A.2 From first to second order

**Original forms used.** The first and the second principle of the main text are called here A0 and A1; their names are the Abstract Equivalence Equation and the Abstract Generative Equation. (The core forms of the two theories described before chapter 10 are others.) They are two candidate relations of equal standing:

$$\text{A0:}\quad AG\doteq BG,\quad A\neq B; \qquad\qquad \text{A1:}\quad \mathcal L(X)+\mathcal R(X^2)=K .$$

A0 expresses the equivalence of the outcomes of distinct actions or compositions, and A1 expresses the combined contribution of an action on an object and an action on its quadratic composition. Neither is derived here. In A1, $\mathcal L(X)$ is the direct action on the element, $\mathcal R(X^2)$ the action on its self-composition $X^2=X\cdot X$ under a chosen associative product, and $K$ a source or constraint. 

**Proven results taken from other chapters.** This chapter uses the definition of an instance of A0 (I.01.D02).

**Choices introduced in this chapter.** The chapter chooses the *product realization*: an associative algebra $\mathfrak A$ with a map $D$ obeying the product rule, in which $\mathcal L=D$, $\mathcal R$ is the identity and $X=B$. The choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$ is a selected realization; its justification is open (statement I.02.Q01). Everything proved in Appendix A.2 (From the first-order relation to the second-order relation) and after holds in this realization and is not claimed outside it.

**Notation.** $D$ is an additive map of $\mathfrak A$ with $D(ab)=D(a)b+aD(b)$. On a left module $\mathsf M$ of $\mathfrak A$, $\nabla$ is an additive map with $\nabla(aG)=D(a)G+a\nabla G$. For functions of one real variable $D$ is the derivative and is written with a prime.

### The two principles, separately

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

### From the first-order relation to the second-order relation

The central proposition of the chapter is the following; for functions of one real variable it is written $G'=XG\Rightarrow G''=(X'+X^2)G$.

**I.02.T02 (Theorem, the bridge; formal).** Let $\nabla G=BG$ for some $B\in\mathfrak A$ and $G\in\mathsf M$. Then

$$\nabla^2G=(DB+B^2)\,G .$$

In particular, if $DB+B^2=K$ then $\nabla^2G=KG$. No inverse of $G$ is used.

*Proof.* $\nabla^2G=\nabla(BG)=D(B)\,G+B\,\nabla G=D(B)\,G+B(BG)=(DB+B^2)\,G$: the rule for $\nabla$ with $a=B$, then $\nabla G=BG$, then associativity of the module action. No division occurs at any step. ∎ *(Formal: `bridge`; in the algebra acting on itself, `second_derivative_of_first_order`.)*

*How the two principles meet here.* The relation $\nabla G=BG$ is an instance of A0 when the two actions on $G$, the map $\nabla$ and left multiplication by $B$, both additive maps of $\mathsf M$, are distinct. (If $\nabla$ is itself left multiplication by $B$, the relation holds for every $G$ and is no instance.) The relation $DB+B^2=K$ is A1 in the product realization, with $X=B$. In this setting the object $X$ of the second principle is the second action of the first. A0 alone does not imply this bridge for an arbitrary composition or an arbitrary action.

### The first reverse step: cancelling $G$

From $\nabla^2G=KG$ and $\nabla G=BG$ the bridge gives $(DB+B^2-K)\,G=0$. To conclude $DB+B^2=K$ one must cancel $G$ on the right.

**I.02.T03 (Theorem; formal).** In the algebra acting on itself, let $DG=BG$ and let $G$ be invertible. Then $DB+B^2=K$ holds exactly when $D^2G=KG$.

*Proof.* One direction is I.02.T02. For the other, $(DB+B^2-K)G=0$, and multiplication on the right by $G^{-1}$ gives the claim. ∎ *(Formal: `riccati_iff_second_order`.)*

**I.02.X03 (Counterexample; formal).** Cancellation fails when $G$ is not right-cancellable. In real two-by-two matrices depending on $t$, let

$$X=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad G(t)=\begin{pmatrix}e^{t}&0\\0&0\end{pmatrix},\qquad K=\begin{pmatrix}1&0\\0&2\end{pmatrix}.$$

Then $G'=XG$, and $X'+X^2=X$. So $G''=XG=KG$, because $(X-K)G=0$; but $X'+X^2=X\neq K$. The second-order relation holds with a source $K$ that does not satisfy the second principle. *(Formal: `not_cancellable`, the algebra; `not_cancellable_derivatives`, the derivatives $G'=XG$ and $(XG)'=KG$, entry by entry.)*

### The second reverse step: recovering the first-order relation

**I.02.T04 (Theorem; formal).** For real functions with $X$ differentiable, let $G''=(X'+X^2)G$ and put $Y=G'-XG$, the *defect*. Then $Y'=-XY$. On the line, with $X$ continuous, if $Y(t_0)=0$ at one $t_0$, then $Y=0$ for all $t$.

*Proof.* $Y'=G''-X'G-XG'=(X'+X^2)G-X'G-XG'=-X(G'-XG)$. With $P$ a primitive of the continuous $X$, $(e^{P}Y)'=0$, so $e^PY$ is constant and vanishes at $t_0$. ∎ *(Formal, on the line: `defect_equation`, `defect_vanishes_diff`. On an interval the same argument applies; by hand.)*

*Remark (a factorization, proved by hand).* In every product realization, ${(\nabla+B)(\nabla-B)G}=\nabla^2G-(DB+B^2)G$, since $\nabla(BG)=(DB)G+B\,\nabla G$. So with the defect $Y=\nabla G-BG$ the second-order relation $\nabla^2G=(DB+B^2)G$ holds exactly when $\nabla Y=-BY$. The bridge I.02.T02 is the case $Y=0$, and the equation of the defect in I.02.T04 holds in every such realization; only the step from a zero at one parameter to a zero throughout uses the real line.

If the first-order relation holds at one parameter, it therefore holds throughout. The derivation uses that $X$ is differentiable and $G$ twice differentiable; the uniqueness step uses only the continuity of $X$.

**I.02.X04 (Counterexample; formal).** Without the condition at one parameter the second-order relation does not select a first-order relation. With $B=0$, $K=0$ and $G(t)=t$: $DB+B^2=K$ and $D^2G=KG$, while $DG=1\neq0=BG$. *(Formal: `no_converse` in real polynomials; `second_order_extra_solution` for real functions.)*

### The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| A0: $AG\doteq BG$, $A\ne B$ | chapter 1 |
| A1: $\mathcal L(X)+\mathcal R(X^2)=K$ | $X$ in a set with an associative product; $\mathcal L$, $\mathcal R$ maps from it into one commutative group, written additively; $K$ an element of that group, a source, not necessarily constant |
| product realization of A1: $DB+B^2=K$ | an associative algebra with a map $D$ obeying the product rule |
| bridge: $\nabla G=BG\Rightarrow\nabla^2G=(DB+B^2)G$ | any $G$, invertible or not |
| $DB+B^2=K\Leftrightarrow D^2G=KG$, given $DG=BG$ | the algebra acting on itself; $G$ invertible |
| $G''=(X'+X^2)G$ and $Y(t_0)=0\Rightarrow G'=XG$ | real functions on an interval; $X$ differentiable |

The data of the first-order relation $G'=XG$ on an interval are a value $G(t_0)$; existence and uniqueness for continuous $X$ are those of a linear equation of first order. The second-order relation needs two data, $G(t_0)$ and $G'(t_0)$; it agrees with the first-order relation exactly on the data with $G'(t_0)=X(t_0)G(t_0)$ (I.02.T04).

### Conditions and open points of chapter 2

**Conditional results.** The statements I.02.T02, I.02.T03, I.02.X03, I.02.T04 and I.02.X04 hold in the product realization. I.02.T03 assumes $G$ invertible, which suffices for the cancellation (what the proof uses is that $aG=0$ implies $a=0$); I.02.T04 holds for real functions on an interval, with $X$ differentiable.

**Representability alone.** That A1 takes the form $DB+B^2=K$ is a substitution, true for every map $D$; its content lies in the choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$. That a given $K$ is an independent source and not one defined from the solution is a condition on the use of the form: a $K$ that is defined only after $G$ has been chosen supplies no prediction.

**Missing steps.**
- The reason for the quadratic form and for the choice $\mathcal L=D$, $\mathcal R=\mathrm{id}$ in the product realization. *(Open question I.02.Q01.)*
- The two principles are not shown to imply one another in general, and I.02.X01 shows that no generation, scale or rotation follows from them alone.

## A.3 Composition and aggregation

**Original forms used.** The chapter uses the action of chapter 1 (I.01.D01), with two remarks: an action may stand in the place of an object when roles and types permit, and a decomposition may be multivalued or undefined.

**Proven results taken from other chapters.** This chapter uses the condition for a composite of partial maps to be defined, and its associativity (I.01.T01); and the bridge of chapter 2 (I.02.T02), which is generalized here.

**Choices introduced in this chapter.** (i) In Appendix A.3 (Actions on wholes) a whole is represented as a weight on a set of elements. This is one representation, chosen here; it presupposes the set of elements, which the statistics path (chapter 17) does not require. (ii) The aggregation that carries a weight is an example. The theory imposes no aggregation.

**Notation.** A family is $(G_i)_{i\in I}$ with $I$ finite. $f_*w$ is the image of the weight $w$ under a map $f$ of the elements. $\kappa$ is a map from the objects of one level to those of another.

### Composition

**I.03.T01 (Theorem; formal).**

1. $T_2\circ T_1$ exists at $G$ exactly when $T_1$ is defined at $G$ and $T_2$ at $T_1G$, and composition is associative wherever defined (I.01.T01).
2. An action has a left inverse on its range exactly when it is injective on its domain.
3. Two coexisting actions need not commute.

*Proof.* (1) is I.01.T01. (2): a left inverse on the range sends $T G$ back to $G$, which is well defined exactly when $TG=TG'$ implies $G=G'$. (3) follows from the example of I.01.X01. ∎ *(Formal: `pcomp_assoc`, `actions_need_not_commute`, `pcomp_isSome_iff`, `left_inverse_iff_injective`; for a partial action, `partial_left_inverse_iff_injective`.)*

### Local, collective, self and cross-scale actions

**I.03.D01 (Definitions).**

- A *local* action changes one member of a family by a map of that member alone.
- A *collective* action changes every member.
- A *self-action* is $G\mapsto c(G,G)$, defined where the object is admissible as an action.
- A *cross-scale* action is given with a map $\kappa$ from the objects of one level to those of another. An action $T_1$ on the first level *descends* to an action $T_2$ on the second when $\kappa\circ T_1=T_2\circ\kappa$.

**I.03.T02 (Theorem; formal).**

1. Two local actions on different members commute. On the same member they need not. A change of one member that depends on another member need not commute with a change of that other member.
2. If $T_1$ descends to $T_2$ along $\kappa$, objects with the same image under $\kappa$ keep the same image after the action.

*Proof.* (1): the two changes act on different coordinates of the family. (2): $\kappa(T_1g)=T_2(\kappa g)$ depends on $g$ through $\kappa g$ only. ∎ *(Formal: `local_actions_commute`, `localAct_comm`, `cross_scale_descends`; the two failures of commutation, with the maps of Appendix M.9, `local_actions_same_member_fail`, `dependent_change_fails_to_commute`.)*

The condition of (2) is the first appearance of a criterion that returns in chapters 16 and 18: an action descends to a coarser description exactly when it respects the fibres of the map to that description. For a partial action this includes that the action is defined either on a whole fibre or nowhere on it.

### Actions on wholes

In the representation of a whole as a finitely supported real weight on a set of elements (signed weights allowed), an action on elements is a map $f$ of the set, and the action that it induces on wholes sends a weight to its image under that map.

**I.03.T03 (Theorem; formal).** $(g\circ f)_*=g_*\circ f_*$ and $\mathrm{id}_*=\mathrm{id}$. Every rule of composition of actions on elements, a second iterate $f\circ f$ and a succession of local actions among them, therefore holds for the induced actions on wholes. The total weight is kept.

*Proof.* The weight of an element after $g_*f_*$ is the sum of the weights of the elements that $g\circ f$ sends to it. ∎ *(Formal: `whole_action_comp`, `whole_action_id`, `whole_action_total`.)*

**I.03.X01 (Example; formal).** Not every action on weights is carried over from one map of the set: no map of two elements sends the whole "all on the first" to the whole "half on each". This is a fact about the representation. It gives no criterion for separating the two paths of chapter 17, because a mixing is itself a weighted combination of maps of elements, and with a second factor the same mixing is induced by a map of an enlarged set. *(Formal: `mixing_not_from_elements`, `mixing_from_elements_of_a_larger_set`, `induced_keeps_concentration`.)*

### Aggregation

**I.03.D02 (Definition).** An *aggregation* is an operation from finite families to objects. It is in general partial: it exists on a declared domain of families, and that domain is part of its definition. Its laws (associativity, commutativity, invertibility) are to be stated for each choice.

**I.03.X02 (Example; formal).** The mean of two values is not associative. The aggregation that carries a weight,

$$(w_1,x_1)\oplus(w_2,x_2)=\Big(w_1+w_2,\ \frac{w_1x_1+w_2x_2}{w_1+w_2}\Big),$$

exists when the total weight is not zero. For positive weights it is associative and commutative, and it gives the weighted mean of a family in every bracketing. It is not invertible: a decomposition of an aggregate is not unique. *(Formal: `mean_not_associative`; over every ordered field, in particular over the real numbers, `waggIn_assoc_comm`, associativity and commutativity, `bracketing_aggregate`, the weighted mean of a family of any size in every bracketing, and `waggIn_not_injective`; over the rational numbers also `wagg_assoc`, `wagg_comm`, `wagg_fold`, `wagg_not_injective`.)*

**I.03.P01 (Proposition; formal).** A change of values $\varphi$ that is applied to every member and keeps the weights commutes with the weighted aggregation for all positive weights and all families of values exactly when $\varphi$ is affine on the convex set of values. A family of equal values shows that the map of the aggregates can only be $\varphi$ itself. The weighted mean is thus a cross-scale map under which, among the collective actions that apply one change of values to every member, exactly the affine ones descend. *(Formal, for a law on a convex set of values in a real vector space: `mean_commutes_on_convex_set_iff_affine`; that the map of the aggregates can only be $\varphi$, `aggregate_map_eq_law_on_set`; that one exists exactly for an affine $\varphi$, `mean_descends_on_convex_set_iff_affine`. For real values: `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`, `aggregate_map_eq_law`, `mean_descends_iff_affine`; on a convex set of the line, `mean_commutes_on_convex_iff_affine`, `mean_descends_on_convex_iff_affine`.)*

*Proof.* If $\varphi$ commutes for all positive weights, then $\varphi(\lambda x+(1-\lambda)y)=\lambda\varphi(x)+(1-\lambda)\varphi(y)$ for every $\lambda$ between $0$ and $1$, which is affinity. The converse is direct. ∎ 

This is the precise sense in which acting before aggregation and acting after it differ: for a collective action that is not affine, the aggregate of the changed members is not in general the change of the aggregate.

### The second-order form from composition alone

The bridge of chapter 2 used a product rule. Part of that bridge needs composition only.

**I.03.T04 (Theorem; formal).** Let $T$, $b$, $b'$ be maps of the objects that satisfy the rule of exchange $T\circ b=b'\circ T$. If $TG=bG$ then $T(TG)=b'(bG)$. If $T$ commutes with $b$ the second-order coefficient is exactly $b$ applied twice.

*Proof.* $T(TG)=T(bG)=b'(TG)=b'(bG)$. ∎ *(Formal: `second_order_from_composition`, `second_order_commuting`.)*

**I.03.T05 (Theorem; formal).** Let $D$ be additive on a ring with the twisted product rule $D(xy)=D(x)\,y+\sigma(x)\,D(y)$. If $DG=BG$ then

$$D^2G=\big(DB+\sigma(B)\,B\big)\,G .$$

With $\sigma$ the identity this is the bridge I.02.T02. With $D$ the difference of a sequence and $\sigma$ the shift it is the discrete identity: for the one-step generation $G_{n+1}=(1+B_n)G_n$ the quadratic term is $B_{n+1}B_n$.

*Proof.* $D^2G=D(BG)=D(B)G+\sigma(B)D(G)=D(B)G+\sigma(B)BG$. ∎ *(Formal: `twisted_generator_identity`, `discrete_generator_identity`, `discrete_minus_differentiable`; `difference_shift_twisted`, that the difference with the shift satisfies the twisted rule, and `discrete_identity_from_twisted`, the discrete identity derived from the twisted one.)*

One identity therefore covers the differentiable and the discrete product rule. The discrete case is limited to this one bridge; it is not a rule for discrete realizations in general.

### Coexisting actions

**I.03.T06 (Theorem; formal).** Let $U$, $V$ be one-parameter groups in a group. If their product $t\mapsto U(t)V(t)$ is again a one-parameter group, then $U(t)$ and $V(s)$ commute for all $s$, $t$.

*Proof.* $U(s+t)V(s+t)$ equals $U(s)V(s)U(t)V(t)$ by hypothesis and $U(s)U(t)V(s)V(t)$ by the two group laws; cancel $U(s)$ on the left and $V(t)$ on the right. ∎ *(Formal: `product_group_forces_commuting`.)*

Read in the other direction: where two actions do not commute, the product of their evolutions is not a one-parameter group, and an evolution generated by their sum, which has to be constructed separately (I.07.C01), is not that product. A realization in which a local and a collective action coexist without commuting is given in Paper III (bosonic fields, III.07.C03).

### The ratio of a reading under a family of actions

**I.03.T07 (Theorem; formal).** Let a monoid of actions act on a non-empty set of states and let $h$ be a positive reading. If $h(gy)=r(g)\,h(y)$ with $r(g)$ the same for all states, then $r(gk)=r(g)\,r(k)$ and $r(1)=1$. If the ratio depends on the state, $r(g,y)=h(gy)/h(y)$ satisfies $r(gk,y)=r(g,ky)\,r(k,y)$ and need not define a global factor (I.03.X03).

*Proof.* $h(gky)=r(g)\,h(ky)=r(g)\,r(k)\,h(y)$, with $r(g,ky)\,r(k,y)$ in place of $r(g)\,r(k)$ in the second case, and $h(y)>0$. ∎ *(Formal: `reading_ratio_multiplicative`, `reading_ratio_cocycle`; `no_global_factor` for the example.)*

**I.03.X03 (Example; formal).** For $h(y)=y^2+1$ under multiplication the ratio for $g=2$ is $5/2$ at $y=1$ and $37/10$ at $y=3$, so there is no global factor. *(Formal: `ratio_depends_on_state`, the two values; `no_global_factor`, that no constant factor exists.)*

### The equations of chapter 3, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $T_2\circ T_1$ at $G$ | $T_1$ defined at $G$, $T_2$ defined at $T_1G$ |
| descent: $\kappa\circ T_1=T_2\circ\kappa$ | a map $\kappa$ between two levels |
| $(g\circ f)_*=g_*\circ f_*$ | wholes as finitely supported weights on a set |
| $(w_1,x_1)\oplus(w_2,x_2)$ | total weight not zero; associative and commutative for positive weights |
| $D^2G=(DB+\sigma(B)B)G$ | a ring with an additive $D$ obeying the twisted product rule; $DG=BG$ |
| $r(gk)=r(g)r(k)$ | a monoid acting on states; a positive reading whose ratio does not depend on the state |

### Conditions and open points of chapter 3

**Conditional results.** I.03.T03 and I.03.X01 hold in the representation of wholes as weights on a set. I.03.P01 holds for the weighted aggregation with positive weights. I.03.T05 in its discrete reading applies to the bridge by one-step generation.

**Representability alone.** The weighted aggregation is an example of an aggregation with a declared domain. No aggregation is imposed by the theory, and no theorem is stated about aggregations in general.

**Missing steps.**
- Wholes that are not weights on a set of elements are not treated.
- Results on cross-scale actions in particular realizations are in chapters 9 to 12 and 16; self-actions are defined and not developed.
- The realization of non-commuting coexisting actions is developed in Paper III, not here.

## A.4 Closed responses and action functionals

**Original forms used.** The chapter uses the two principles (chapter 2), each read as a relation on the objects.

**Proven results taken from other chapters.** This chapter uses the theorem on what a map of structures preserves and reflects (I.01.T03).

**Choices introduced in this chapter.** A relation is rendered as a subset of the objects. The statements on integrability are for a one-form of class $C^1$; the cited theorem on periods (I.04.K01) is used on a connected open domain of a finite-dimensional space. Histories are treated directly in I.05.T06 and I.05.T07; forms on spaces of field histories are not treated.

**Notation.** $R_i$ are relations on the set of objects, $S=\bigcap_iR_i$ their common solution set. $\alpha$ is a one-form; $\oint\alpha$ its integral over a closed curve.

**Known results.** The relation between closed forms, their periods and integrability used in this chapter is the theorem of de Rham (1931) in degree one.

### The common solution set

**I.04.D01 (Definitions).** For relations $R_i$ on the objects:

- the *common solution set* is $S=\bigcap_iR_i$;
- *existence of each*: $R_i\neq\emptyset$ for every $i$;
- *joint compatibility*: $S\neq\emptyset$;
- *closure* under a set of operations: each operation maps $S$ into $S$;
- a map $\sigma$ *preserves* the relations when $R_i(g)\Leftrightarrow R_i(\sigma g)$ for every $i$.

**I.04.T01 (Theorem; formal).**

1. Joint compatibility can fail although every relation has solutions, and joint compatibility does not imply closure.
2. A preserving map satisfies $g\in S\Leftrightarrow\sigma g\in S$. So $\sigma^{-1}(S)=S$, and $\sigma(S)=S$ if $\sigma$ is onto.
3. Preserving maps are closed under composition, and the invertible ones form a group. A preserving map need not be invertible.

*Proof.* (2): an intersection is preserved when each member is. (3): a composite of maps preserving a relation in both directions preserves it; so does the inverse of a bijective one. The map of $\{0,1,2,3\}$ sending $0,1$ to $0$ and $2,3$ to $2$ preserves $\{0,1\}$ in both directions and is not invertible. (1) follows from I.04.X01. ∎ *(Formal: `common_solutions_preserved`, `existence_without_closure`, `modulo_seven_example`; `preserving_map_set_equalities`, the two equalities of (2); `preserving_maps_closed`, `preserving_map_not_invertible` for (3).)*

**I.04.X01 (Example; formal).** Modulo seven, the relations $g\equiv1$ and $g\equiv2$ each have solutions but have none in common. The set $\{g:g^2\equiv1\}$ is closed under multiplication and not under addition. *(Elementary; a program tests examples of the same kind, Appendix R.)* *(Formal: `modulo_seven_example`.)*

For the two principles the statement becomes the following theorem.

**I.04.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $A$, $B$ be maps of the objects and $P$ a further relation. A bijection $\sigma$ that commutes with $A$ and with $B$ and preserves $P$ in both directions sends joint solutions of $Ag=Bg$ and $P$ to joint solutions. *(Formal: `commuting_maps_joint_solutions`.)*

The group of such maps may act trivially on the solutions: in the first countermodel of chapter 2 (I.02.X01) every multiplicative bijection fixes both solutions.

### Preservation under a realization

**I.04.T03 (Theorem; formal).** Let $f$ be a map of structures of actions (I.01.D07) and $E(A,B)$ the set where $A$ and $B$ agree. Then $f_M(E(A,B))\subseteq E(f_SA,f_SB)$, and when $f$ is faithful a triple $(A,B,G)$ is an instance exactly when its image is (I.01.T03). For the second principle: let $h$ be a homomorphism of algebras and $\psi$ linear with $\psi\circ\mathcal L=\mathcal L'\circ h$ and $\psi\circ\mathcal R=\mathcal R'\circ h$. Then

$$\mathcal L'(hX)+\mathcal R'\big((hX)^2\big)-\psi K=\psi\big(\mathcal L(X)+\mathcal R(X^2)-K\big),$$

so a solution $X$ for the source $K$ is carried to a solution $hX$ for the source $\psi K$; and if $\psi$ is injective, $X$ is a solution exactly when $hX$ is.

*Proof.* Use $h(X^2)=(hX)^2$ and the two intertwining relations. ∎ *(Formal: `image_equalizer`, `agree_reflect`, `residual_map`, `solution_map`, `solution_reflect`, `Hom.isInstance_iff`.)*

A realization therefore transports the operations, the two maps and the source together, and then transports the equation.

### The solution set of the second principle

**I.04.T04 (Theorem; formal).** For $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ with $\mathcal L$, $\mathcal R$ linear:

1. $F(X+H)-F(X)=\mathcal L(H)+\mathcal R(XH+HX+H^2)$; the source cancels.
2. If $X$ is a solution for $K$, then $X+H$ is a solution for the same source exactly when $\mathcal L(H)+\mathcal R(XH+HX+H^2)=0$.
3. In the product realization, if $DB_1+B_1^2=K=DB_2+B_2^2$ then $E=B_1-B_2$ satisfies the linear equation $DE+B_1E+EB_2=0$.
4. If $X$ is a solution for $K$ and for $K'$, then $K=K'$.

*Proof.* (1): $(X+H)^2=X^2+XH+HX+H^2$. (3): $B_1^2-B_2^2=B_1(B_1-B_2)+(B_1-B_2)B_2$. (4): $K=\mathcal L(X)+\mathcal R(X^2)=K'$. ∎ *(Formal: `residual_difference`, `solution_iff_difference`, `riccati_difference`, `source_unique`.)*

Part (4) says that a solution determines its source. Where the source is defined afterwards, as $\mathcal L(X)+\mathcal R(X^2)$ of the solution chosen, the second principle is an identity and restricts nothing; it can have content only when the source, or a law for the source, is given independently of the solution.

### An obstruction for two first-order relations

**I.04.T05 (Theorem; formal).** Let $D_1$, $D_2$ be two maps of a commutative ring with the product rule and $B_1$, $B_2$ two coefficients with $D_1B_2\neq D_2B_1$. Then no invertible $G$ satisfies both $D_1G=B_1G$ and $D_2G=B_2G$ with $D_1D_2G=D_2D_1G$.

*Proof.* From the two relations, $D_1D_2G=(D_1B_2+B_2B_1)G$ and $D_2D_1G=(D_2B_1+B_1B_2)G$. Their equality and the invertibility of $G$ give $D_1B_2=D_2B_1$. ∎ *(Formal: `row_system_obstruction`.)*

Each of the two relations may have invertible solutions separately. Their joint compatibility, for an invertible common solution on which the two derivations commute, needs the condition $D_1B_2=D_2B_1$, which is the closedness of the pair $(B_1,B_2)$. This connects the first half of the chapter with the second.

### Integrability of a response

A *response* is a one-form $\alpha$ on a space of configurations: $\alpha_c(v)$ is the response at $c$ in the direction $v$. An *action* for it is a function $S$ with $dS=\alpha$.

**I.04.T06 (Theorem; the local statement; formal).** *(Proof: Appendix M.1.)* Let $\alpha$ be of class $C^1$ and closed. Then on every open region that is star-shaped about a point $c_0$ the radial integral

$$S[c]=\int_0^1\alpha_{c_0+\tau(c-c_0)}(c-c_0)\,d\tau$$

is an action for it, unique up to a constant.

*(Formal, on an open region of any real normed space and for a differentiable form whose derivative is symmetric: `radial_integral_is_action`; the uniqueness, `action_unique_up_to_constant`. For the response of the theory on a linear space of histories: `response_symmetric`, `action_radial_integral`, `action_variation_is_response`; see chapter 5.)*

**I.04.K01 (Known result; cited).** On a connected open domain, $d\alpha=0$ is necessary for $\alpha=dS$. It is sufficient on a simply connected domain. In general a closed form is exact exactly when its periods over generators of the first homology vanish. *(The standard theorem of de Rham in degree one; cited, not proved here.)*

**I.04.X02 (Counterexample, a closed form without a primitive; formal).** On the plane without the origin,

$$\alpha=\frac{-y\,dx+x\,dy}{x^2+y^2}$$

is closed, and its period round the origin is $2\pi$. Hence no single-valued action exists. The angle is an action on the plane cut along a half-line, and it jumps by the period across the cut. *(Formal: `angle_form_closed`, `angle_form_no_primitive`, `angle_form_period`, on the unit circle; the plane cut along the half-line of the non-positive $x$, `angle_is_action_on_cut_plane`, `angle_jumps_by_period_across_cut`.)*

**What the periods do not obstruct.** The condition $\alpha_c=0$ is meaningful whether or not the periods vanish, and on every simply connected part it is the stationarity of an action there. Existence of solutions, closure of the solution set and integrability of the response are three different questions.

### The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $S=\bigcap_iR_i$ | relations on one set of objects |
| $g\in S\Leftrightarrow\sigma g\in S$ | $\sigma$ preserves every $R_i$ in both directions |
| $D_1B_2=D_2B_1$ | necessary for a common invertible solution of two first-order relations with commuting $D_1$, $D_2$ |
| $d\alpha=0$ | necessary for $\alpha=dS$; sufficient on a simply connected domain |
| $\oint\alpha=0$ over generators of the first homology | necessary and sufficient, with $d\alpha=0$, on a connected open domain |

### Conditions and open points of chapter 4

**Conditional results.** I.04.T05 holds for a commutative ring and an invertible $G$. I.04.T06 is local. The global statement is the cited theorem I.04.K01.

**Representability alone.** Rendering a relation as a subset, and a response as a one-form, are representations chosen for these statements.

**Missing steps.**
- Integrability is treated for a one-form only; the theorem on periods is cited and not proved here.
- Periods of responses on spaces of field histories are not claimed.

## A.5 Stationarity of the quadratic equation

**Original forms used.** The chapter uses the second principle with its residual $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ (chapter 2). One caution applies to every variational step: stationarity under arbitrary admissible tests requires a separate check.

**Proven results taken from other chapters.** This chapter uses the local statement on closed responses (I.04.T06), the cited theorem on periods (I.04.K01), and the difference of two solutions of the second principle (I.04.T04).

**Choices introduced in this chapter.** (i) We choose a bilinear pairing $p$ between the space $V$ in which the residual takes its values and a space of multipliers. (ii) Appendix A.5 (An action in the original variables) assumes a symmetric bilinear form $g$ and symmetry conditions on $\mathcal L$ and $\mathcal R$; where these conditions fail the original relation is retained. (iii) In Appendix A.5 (The response on a linear space of histories) the histories have values in a complex inner product space, with a symmetric generator.

**Notation.** $\alpha_c(v)$ is the response at $c$ in the direction $v$. $S$ is an action. $F$ is a residual, and $D_x$ its first variation at $x$.

### The exact variation of the residual

**I.05.T01 (Theorem; formal).** Let $\mathcal L$, $\mathcal R$ be linear and $\epsilon$ a central scalar. Then, exactly,

$$F(X+\epsilon Y)=F(X)+\epsilon\big[\mathcal L(Y)+\mathcal R(XY+YX)\big]+\epsilon^2\,\mathcal R(Y^2).$$

*Proof.* $(X+\epsilon Y)^2=X^2+\epsilon(XY+YX)+\epsilon^2Y^2$, with $XY$ and $YX$ kept apart, and linearity. ∎ *(Formal: `residual_variation`.)*

This is a polynomial identity; no topology and no limit is used.

### The multiplier form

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

### Why the squared residual is not a substitute

**I.05.X02 (Counterexample; formal).** The squared residual of $y^2-1$, that is $\tfrac12(y^2-1)^2$, is stationary at $y=0$, where the residual is $-1$. A stationary point of a squared residual need not be a solution. *(Formal: `residual_counterexample`, `squared_residual_and_hessian`.)*

**I.05.T04 (Theorem; formal).** For a *linear* residual $R_0(G)=MG$ with a real matrix $M$ the stationary points of $\tfrac12\lVert MG\rVert^2$ are exactly the solutions: $M^{\mathsf T}MG=0$ exactly when $MG=0$.

*Proof.* $\langle G,M^{\mathsf T}MG\rangle=\lVert MG\rVert^2$. ∎ *(Formal: `linear_residual_stationary_iff`; `squared_residual_first_variation`, that the derivative in a direction $H$ is the pairing of $H$ with $M^{\mathsf T}MG$. That its vanishing in every direction means $M^{\mathsf T}MG=0$, and so $MG=0$: `pairing_with_every_direction_zero_iff`, `squared_residual_stationary_iff`.)*

The failure in I.05.X02 thus comes from the non-linearity. On a constraint set that is not a linear space, or for a residual $MG-b$, the statement does not hold in this form.

### An action in the original variables

**I.05.C01 (Conditional theorem; formal).** Let the residual take its values in the algebra itself, let $g$ be a symmetric bilinear form on it, let $\mathcal L$ and $\mathcal R$ be linear and $\mathcal L$ self-adjoint for $g$, and let $t(U,V,W)=g(\mathcal R(UV+VU),W)$ be invariant under cyclic permutation. Let $2\neq0$ and $3\neq0$ in the field of scalars. For

$$S_0[X]=\tfrac12\,g(X,\mathcal LX)+\tfrac16\,t(X,X,X)-g(K,X)$$

one has exactly

$$S_0[X+\epsilon Y]=S_0[X]+\epsilon\,g(F(X),Y)+\epsilon^2\big[\tfrac12g(Y,\mathcal LY)+\tfrac12t(X,Y,Y)\big]+\tfrac16\epsilon^3\,t(Y,Y,Y).$$

Hence the first variation is $g(F(X),Y)$, and if $g$ is non-degenerate, stationarity of $S_0$ at $X$ is equivalent to $F(X)=0$.

*Proof.* Expand the quadratic and the cubic term by bilinearity and trilinearity; self-adjointness makes the linear coefficient of the first $2g(\mathcal LX,Y)$; $t$ is symmetric in its first two arguments by definition, so cyclic invariance makes it fully symmetric, and this makes the linear coefficient of the second $3t(X,X,Y)=6g(\mathcal R(X^2),Y)$. ∎ *(Formal: `intrinsicAction_expansion`, `intrinsic_stationary_iff`, `first_variation_quadratic_residual`.)*

In this setting the conditions express the symmetry of the response. Over the real numbers, where the self-adjointness of $\mathcal L$ or the cyclic invariance of $t$ fails, no functional has the first variation $g(F(X),Y)$. On a subspace of finite dimension such a functional would have polynomial derivatives, so that its second derivative would be symmetric; this requires the derivative $g(\mathcal LH+\mathcal R(XH+HX),Y)$ to be symmetric in $H$ and $Y$; at $X=0$ this is the self-adjointness of $\mathcal L$, and the rest is the symmetry of $t$. *(This converse is by hand.)* The original relation is then retained, and the multiplier form of Appendix A.5 (The multiplier form) is always available.

*An instance.* The first model of I.02.X01 satisfies the conditions: on the real numbers with $g(x,y)=xy$, $\mathcal L=\mathrm{id}$, $\mathcal R(Y)=-Y$ and $K=0$, $t(U,V,W)=-2UVW$ is cyclic, $S_0=\tfrac12X^2-\tfrac13X^3$, and $\delta S_0=0$ is $X-X^2=0$, with exactly the solutions $0$ and $1$. *(By hand.)*

*The product realization is generally outside this theorem.* For a derivation $D$ and a pairing that is invariant under it, such as the integrated trace of histories that are periodic or vanish at the ends, $g(DX,Y)=-g(X,DY)$: $D$ is skew, and for a non-degenerate $g$ a skew $D\ne0$ is not self-adjoint *(by hand)*. The theorem therefore gives no action functional in the original variable for $DB+B^2=K$, the main realization of the second principle in chapter 2; for this relation we give the multiplier form.

### Stationarity under reduction

**I.05.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $\hat A$ be an action on an ambient space and $A=\hat A\circ I$ its reduction along a map $I$.

1. If $I$ is differentiable at $u$ and $\hat A$ at $I(u)$, a stationary point $I(u)$ of $\hat A$ gives a stationary point $u$ of $A$.
2. If the omitted equations $D_w\hat A(u,w_*(u))=0$ are solved differentiably first and $A_{\mathrm{eff}}(u)=\hat A(u,w_*(u))$, with $\hat A$ differentiable, then $DA_{\mathrm{eff}}=D_u\hat A$, and stationarity holds in both directions on that branch.

*(Formal: `reduced_stationarity`, `two_way_stationarity_condition`.)*

**I.05.X03 (Counterexample; formal).** The converse of (1) fails. For $\hat A(u,w)=u^2+w$ restricted to $w=0$, the reduced action is stationary at $u=0$ while the derivative in $w$ is one everywhere: there is no stationary point in the ambient space. *(Formal: `reduction_counterexample`, `reduced_stationary_counterexample`.)*

### The response on a linear space of histories

**I.05.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* Let the histories be of class $C^1$ with compact support in time, with values in a complex inner product space, let $\hbar$ be a real constant, and let $T$ be a bounded symmetric operator; $\alpha_c(v)=2\,\mathrm{Re}\int\langle v,\,i\hbar\dot c-Tc\rangle\,dt$.

1. The response is linear in the history over the real numbers, and its derivative is symmetric: $\alpha_u(v)=\alpha_v(u)$.
2. The radial integral gives the action, $S[c]=\int_0^1\alpha_{\tau c}(c)\,d\tau=\mathrm{Re}\int\langle c,\,i\hbar\dot c-Tc\rangle\,dt$, and $DS[c](h)=\alpha_c(h)$.
3. If $\alpha_c(v)=0$ for all smooth tests $v$ supported in an open set of times, then $i\hbar\dot c=Tc$ there. The history itself needs no compact support.

*(Formal: `response_linear_in_history`, `response_symmetric`, `action_radial_integral`, `action_variation_is_response`, `interior_tests_recover_equation`.)*

Compact support is what removes the boundary term $2\,\mathrm{Re}\,[i\hbar\langle v,u\rangle]$ from the symmetry of statement 1. For fixed endpoints that are not zero the action is reconstructed relative to a reference history with the same endpoints, the differences having vanishing ends; this case, and an unbounded $T$ with its domain, are not proved here. Here the response is linear in the history, so $\alpha_{\tau c}(c)=\tau\,\alpha_c(c)$ and the radial integral gives the action directly, with $dS=\alpha$ by the symmetry of statement 1; and stationarity under interior tests is the original equation.

### A response with a non-zero period

**I.05.T07 (Theorem; formal).** *(Proof: Appendix M.2.)* Consider a particle on a circle with a force $f(q)$ of class $C^1$ and period $2\pi$, and closed histories of duration $T>0$, of class $C^2$ and periodic together with their rate, with variations of the same class. The response $\alpha_q(v)=\int_0^T(f(q)-m\ddot q)\,v\,dt$ is closed. Round the loop of histories $q+s$, $0\le s\le2\pi$, its period is $T\oint f\,dq$. A single-valued action exists exactly when $\oint f=0$: if $\oint f=0$ the primitive $F$ of $f$ has period $2\pi$ and $S[q]=\int_0^T\big(F(q)+\tfrac12m\dot q^2\big)dt$ has $dS=\alpha$; conversely the integral of $dS$ round a loop is zero. (This direct argument is used because the theorem on periods I.04.K01 is cited in finite dimension only.) Otherwise the local action is many-valued and jumps by $T\oint f$ round the loop, and the condition $\alpha_q=0$ is still the equation $m\ddot q=f(q)$.

*(Formal: the period, `response_period_of_force`; that $F$ has the period $2\pi$ exactly when $\oint f=0$, `force_primitive_periodic_iff`; the jump of the local action, `local_action_jump_round_loop`; that a single-valued action forces $\oint f=0$, `single_valued_action_zero_period`; the closedness of the response, as the symmetry of its derivative in two directions, `circle_response_closed`; $dS=\alpha$ for the action displayed, along every periodic variation, `circle_action_differential`; that $\alpha_q=0$ is the equation of motion, `circle_stationarity_iff_equation`.)*

**I.05.X04 (Example; uniqueness is not presumed; formal).** On a circle the histories with given ends fall into classes by the winding number $w$, counted from chosen lifts of the two ends to the line, and each class is contractible. The response fixes the action up to one constant for each class: two histories of one class differ by a variation that vanishes at both ends, and along the straight line between them the difference of two actions with the same response has derivative zero. The constants of different classes are independent: $S$ and $S+\varphi(w)$ have the same response for any function $\varphi$ of the integer $w$. A term $a(q)\,\dot q$ with a differentiable periodic $a$ added to the Lagrangian has Euler–Lagrange expression zero, and adds to the action $w\oint a$ along a history that advances by $w$ periods. *(Formal: `added_action_of_winding`, `closed_term_euler_lagrange`; that every continuous history on the circle is given by one function on the line, which determines $w$, `circle_history_has_lift`; for these functions, that each class is convex and kept by variations vanishing at the ends, and that $S+\varphi(w)$ changes as $S$ does, `winding_classes_and_constants`; that the class of the continuous histories on the circle with given ends and winding number (`circleHistoryClass`), with the topology of uniform convergence, is contractible, `circle_history_class_contractible`; the one constant for each class, for actions on any real vector space of histories that have only a derivative along each straight line, `one_constant_from_directional_derivatives`, for actions differentiable in a norm, `one_constant_for_each_class`, and on an open star-shaped region `action_unique_up_to_constant`.)*

### The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $F(X)=0\Leftrightarrow p(F(X),Y)=0$ for all $Y$ | the pairing separates the points of $V$ |
| stationary pairs of $p(F(x),y)$ project onto $\{F=0\}$ | the same; the multiplier is unique if $D_x$ is onto and the pairing separates the multipliers |
| $\delta S_0[X;Y]=g(F(X),Y)$ | $g$ symmetric; $\mathcal L$ self-adjoint; $t$ cyclic; $2,3\ne0$ |
| $S[c]=\int_0^1\alpha_{\tau c}(c)\,d\tau$ | a closed response of class $C^1$ on an open region star-shaped about zero |
| stationarity under interior tests $\Leftrightarrow$ the equation of motion | histories of class $C^1$; tests supported in the interior |
| a single-valued action exists | all periods of the closed response vanish |

**Boundary and variation conditions.** Tests vanish at the ends of the interval of time, or have compact support in its interior; in Appendix A.5 (A response with a non-zero period) the histories and the tests are periodic together with their rates, and the boundary terms cancel. With free ends, boundary terms appear; they are not treated here. We add a caution, which is not proved here: a varying scale or a varying equality rule does not by itself become a stationary field; a free variation needs a compatible response in that direction on all branches of solutions.

### Conditions and open points of chapter 5

**Conditional results.** An action in the original variables exists under the symmetry conditions of I.05.C01. Two-way stationarity under reduction is guaranteed when the omitted equations are solved first (I.05.T05 (2)). A single-valued action for a closed response needs vanishing periods (I.05.T07).

**Representability alone.** That an equation *can* be written as the stationarity of some functional says little: the multiplier form does it for every residual. The content lies in which action is selected and why; the response does not fix it (I.05.X04).

**Missing steps.**
- Periods of responses on spaces of field histories are not claimed.
- Free ends and their boundary terms are not treated.

## A.6 Evolution and its generator

**Original forms used.** The first-order relation $\nabla G=BG$ of chapter 2 is used as the form of a generated evolution, together with the bridge to the second-order relation (I.02.T02).

**Proven results taken from other chapters.** This chapter uses the composition of maps (I.01.T01) and the criterion of descent along a map (I.03.T02), which becomes here the criterion for an evolution on a quotient.

**Choices introduced in this chapter.** The parameters form an ordered set; in the statements on generators they are real numbers and the maps are linear. A family of maps with two indices is one representation of an evolution; a single map with an additive parameter, $U_{t+s}=U_t\circ U_s$ with $U_0$ the identity, is the special case in which the maps depend only on the difference.

**Notation.** $U_{b,a}$ takes the object at parameter $a$ to the object at parameter $b$. $C_a$ is the set of admissible objects at $a$. $V_a$ is a family of invertible maps (a *frame*).

### Composable evolution, ordered and two-way

**I.06.D01 (Definitions).**

- An *ordered* evolution is a family of maps $U_{b,a}$ for $a\le b$ with $U_{a,a}$ the identity and $U_{c,b}U_{b,a}=U_{c,a}$ for $a\le b\le c$.
- A *two-way* evolution has $U_{b,a}$ for all pairs, with $U_{a,a}$ the identity and the law of composition for all triples.
- *Constraints* are subsets $C_a$ of admissible objects, one for each parameter. An evolution *carries* a constraint when $U_{b,a}(C_a)\subseteq C_b$.

**I.06.T01 (Theorem; formal).**

1. A two-way evolution is invertible, $U_{a,b}U_{b,a}=\mathrm{id}$, and factors through any reference parameter, $U_{b,a}=U_{b,o}U_{o,a}$.
2. It is exactly of the form $U_{b,a}=V_bV_a^{-1}$ for a family of invertible maps $V_a$, determined up to one common factor on the right.
3. An ordered evolution need not be invertible.
4. If each step carries a constraint, so do composites. One composable evolution can carry some constraints and not others.
5. A family depending on two parameters need not be composable.

*Proof.* (1): $U_{a,b}U_{b,a}=U_{a,a}$ and $U_{b,o}U_{o,a}=U_{b,a}$. (2): with $V_a=U_{a,o}$, $U_{b,a}=V_bV_a^{-1}$; another choice of $o$ multiplies every $V_a$ by one map on the right, and if $V_bV_a^{-1}=V'_bV_a'^{-1}$ for all $a$, $b$, then $V_a'^{-1}V_a$ does not depend on $a$. Conversely $V_cV_b^{-1}V_bV_a^{-1}=V_cV_a^{-1}$. (3): the family equal to $(x,y)\mapsto(x,0)$ for $a<b$ and to the identity for $a=b$ satisfies the law and is not injective. ∎ *(Formal: `propagator_of_frames`, `propagator_of_frames_id`, `propagator_inverse`, `propagator_factor`, `ordered_evolution_composes`, `ordered_evolution_not_injective`, `constraint_transported`, `non_composable_example`, `propagator_is_ratio_of_frames`, `frames_unique_up_to_right_factor`. The equivalence of (2) with the freedom of the frames, `two_way_iff_ratio_of_frames`; the second sentence of (4), `evolution_carries_one_constraint_not_other`.)*

The ordered case is the form of an irreversible evolution. It is defined here and developed only in the realizations (Paper II, chapter 8; Paper III, chapter 9).

**The law on one history is not the law on all objects.** The relation $G_b=U_{b,a}G_a$ for one history gives the law of composition on that history only. The law for all objects is a condition on the family. On a single object the coefficients compose with a twist:

**I.06.T02 (Theorem, the cocycle on an object; formal).** *(Proof: $T_s(b(t)G)=\sigma_s(b(t))\,b(s)\,G$.)* Let $T_s$ be maps of a module with $T_{s+t}=T_s\circ T_t$ and $T_s(ax)=\sigma_s(a)\,T_s(x)$. If $T_sG=b(s)\,G$ for every $s$, then

$$b(s+t)\,G=\big(\sigma_s(b(t))\,b(s)\big)\,G .$$

*(Formal: `cocycle_on_object`.)*

**I.06.T03 (Theorem; formal).** A positive factor $\varphi(b,a)$ with two indices composes, $\varphi(c,a)=\varphi(c,b)\,\varphi(b,a)$, exactly when it is a ratio $g(b)/g(a)$ of values of one function.

*Proof.* Put $g(b)=\varphi(b,o)$ for a fixed $o$; the converse is direct. ∎ *(Formal: `cocycle_is_ratio`, `ratio_is_cocycle`.)*

This is the scalar case of I.06.T01 (2).

### Generators are a further condition

**I.06.T04 (Theorem; formal).**

1. Composability does not imply differentiability: $U_{b,a}x=(f(b)/f(a))\,x$ is composable for every function $f$ without zeros, differentiable or not.
2. For a two-way family of linear maps of a normed space that is differentiable, in the norm or only on each vector, the generator $X_b=(\partial_bU_{b,a})\,U_{b,a}^{-1}$ does not depend on the start $a$.

*Proof.* (2): $(\partial_bU_{b,a})U_{b,a}^{-1}=(\partial_bV_b)V_a^{-1}V_aV_b^{-1}=(\partial_bV_b)V_b^{-1}$. ∎ *(Formal: for (1), `composable_ratio` and `composable_not_differentiable`, with $f(b)=\lvert b\rvert+1$; for (2), `propagator_derivative`, the first equality, and `generator_independent_of_start`, the second as an identity of matrices with the derivatives as symbols; the two joined, `generator_of_frames_independent_of_start`, and for every two-way family, `generator_of_two_way_family_independent_of_start`, in a normed algebra with the derivative taken in the norm; for linear maps of a normed space, not assumed bounded, that are differentiable on each vector, `generator_on_vectors_independent_of_start`. Maps that are defined only on a part of the space are not two-way families in the sense of I.06.D01 and are not treated.)*

Where a generator exists the evolution satisfies the first-order relation $\partial_bG_b=X_bG_b$, and, where the product rule holds for $X_bG_b$ (for example for bounded maps $X_b$ that are differentiable in the operator norm), it satisfies by the bridge the second-order relation $\partial_b^2G_b=(\partial_bX_b+X_b^2)\,G_b$ (I.02.T02). *(Formal, the first-order relation for $G_b=U_{b,a}G_a$ with $G_a$ an element of the normed algebra, `evolution_first_order_relation`, and with $G_a$ a vector, `evolution_first_order_relation_on_vectors`; the application of the second-order relation to $G_b$ is by hand.)* The second principle then reads $\partial_bX_b+X_b^2=K_b$ for an independently given source $K_b$.

**I.06.K01 (Known result; cited).** For a self-adjoint operator $H$ on a Hilbert space and a constant $\hbar>0$, $U(t)=\exp(-itH/\hbar)$ is a strongly continuous one-parameter unitary group; the limit of $(U(t)\psi-\psi)/t$ at zero exists exactly for $\psi$ in the domain of $H$, and $U(t)$ maps that domain to itself. *(Teschl (2009), Theorems 3.7 and 5.1.)*

An existence theorem for an evolution from a given generator is thus a matter of the realization. None is given at the level of the foundation.

### Evolution on a quotient

**I.06.T05 (Theorem; formal).** Let $P$ be a readout and $\hat U$ a map of the full objects. A map $U$ on the readings with $U(PG)=P\hat UG$ exists exactly when $PG_1=PG_2$ implies $P\hat UG_1=P\hat UG_2$. For a family $\hat U_t$ with $\hat U_{t+s}=\hat U_t\hat U_s$ the criterion is applied for each $t$, and on the image of $P$ (in the formal statement, for $P$ onto) the reduced maps then compose in the same way.

*Proof.* Define $U$ on a reading by the reading of the evolved object; the hypothesis makes this independent of the object chosen. Then $U_{t+s}(PG)=P\hat U_{t+s}G=U_t(P\hat U_sG)=U_tU_s(PG)$. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes`.)*

In other words, if $G\sim H$ implies $TG\sim TH$, then $[G]\mapsto[TG]$ does not depend on the representative. The same result applies to the projection that removes scale (chapter 16) and to maps between representations (chapter 18).

### The parameter

**I.06.T06 (Theorem, for a real parameter; formal).** *(Proof: Appendix M.9.)* If $U$ composes additively, $U_{a+b}=U_a\circ U_b$, then so does the relabelled family $a\mapsto U_{ca}$ for every constant $c$. *(Formal: `relabelled_composition`.)*

Composition alone does not fix the unit of the parameter, and nothing above uses the assumption that the parameter is time. The parameter is read as time only in a realization that supplies a clock reading (chapter 9); it is read as scale in chapter 16, where the same law of composition holds for the maps between scales.

### The equations of chapter 6, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $G_b=U_{b,a}G_a$ | $a\le b$ for an ordered evolution; all pairs for a two-way evolution |
| $U_{c,b}U_{b,a}=U_{c,a}$ | a condition on the family; it is not implied by its validity on one history |
| $U_{b,a}=V_bV_a^{-1}$ | exactly the two-way evolutions |
| $X_b=(\partial_bU_{b,a})U_{b,a}^{-1}$ | linear, two-way, differentiable; independent of $a$ |
| $U(PG)=P\hat UG$ | exactly when $\hat U$ respects the fibres of $P$ |

**Data and uniqueness.** For an evolution given as a composable family, the datum is the object at one parameter, and the evolved object is determined. For an evolution given by a generator, existence and uniqueness are those of the realization: for continuous coefficients in finite dimension they are those of a linear equation of first order; for a self-adjoint generator they follow from I.06.K01.

### Conditions and open points of chapter 6

**Conditional results.** The generator needs differentiability and linearity. The unitary group of a self-adjoint generator is the cited theorem I.06.K01.

**Representability alone.** Writing an evolution as $G_b=U_{b,a}G_a$ for one history is always possible and says nothing about composition.

**Missing steps.**
- No existence theorem for an evolution from a given generator is given at this level.
- Ordered evolutions are defined and not developed.
- The parameter is not interpreted here.

## A.7 Field strength and the conservation of its source

**Original forms used.** We use the following vocabulary: an action involving several objects is an *interaction*, and its number of inputs is its *arity*; a *collective structure* is an object formed of many objects and considered as a whole. An illustrative decomposition is $H=H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$.

**Proven results taken from other chapters.** This chapter uses the preservation of a relation and of its solution set (I.04.T01), composable evolution and its generator (I.06.T01, I.06.T04), and the theorem that a product of one-parameter groups which is again a one-parameter group forces commutation (I.03.T06).

**Choices introduced in this chapter.** (i) A relation is a subset; a conservation hypothesis is rendered as $Q\circ U_{b,a}=Q$. (ii) The additive realization of Appendix A.7 (Coexistence is not commutation) is for bosonic fields under the conditions of III.07.C03 (a bounded non-negative self-adjoint term in each sector); it is one realization, and the theory does not require it. (iii) The field strengths of Appendix A.7 (Sources and their conservation in one realization) are antisymmetric arrays built from commuting additive maps, the electromagnetic realization.

**Notation.** $X$ is an index set; $M_x$ the set of values at the index $x$. $G=(G_x)$ is a family, $J=(J_x)$ a source. $\tau$ is a bijection of the index, $g=(g_x)$ a family of maps of the values.

**Known results.** The passage from a closed semibounded form to its self-adjoint operator (I.07.C01) is the representation theorem for such forms (Friedrichs (1934); Kato (1966), chapter VI).

### Families, sources, interaction

**I.07.D01 (Definitions).**

- A *family* is a map $x\mapsto G_x$ on an index set $X$ with $G_x\in M_x$; the sets $M_x$ are its *domain*.
- A *source* is a second family $J_x$ that enters the relation. A transformation acts on the pair $(G,J)$.
- An *interaction* is an action with several inputs; its number of inputs is its arity. Whether its inputs sit at one index (a contact term) or at several (a non-local or collective term) is a separate distinction; so is the question whether a term with several inputs splits into terms with one input.

The index is not interpreted as a position until a realization supplies that interpretation (chapter 9), just as the parameter of chapter 6 is not interpreted as time.

### Transformations and their composition

A bijection $\tau$ of the index acts on a family by $(\tau G)_x=G_{\tau^{-1}x}$. A family of maps $g_x$ of the values acts by $(gG)_x=g_x(G_x)$.

**I.07.T01 (Theorem; formal).** Let the types of values be the same along each orbit of $\tau$, so that $(\tau G)_x=G_{\tau^{-1}x}$ is again a family, and let a pair act by $(\tau,g)G=g(\tau G)$.

1. $\tau(gG)=(\tau\cdot g)(\tau G)$ with $(\tau\cdot g)_x=g_{\tau^{-1}x}$.
2. Pairs therefore compose as $(\tau,g)(\tau',g')=(\tau\tau',\ g\,(\tau\cdot g'))$: a semidirect product.
3. When every coordinate takes at least one value, $\tau$ and $g$ commute on every family exactly when $g$ is constant along the orbits of $\tau$.

*Proof.* $(\tau(gG))_x=g_{\tau^{-1}x}(G_{\tau^{-1}x})=((\tau\cdot g)(\tau G))_x$. The two commute on all families exactly when $g_{\tau^{-1}x}=g_x$ for every $x$. ∎ *(Formal, for types of values that are the same along each orbit and may differ from one orbit to another: (1), `index_fibre_exchange_types`; (2), `index_fibre_semidirect_types`; (3), `index_fibre_commute_iff_types`. For one type of values at all indices: `index_fibre_exchange`, `index_fibre_commute`, `index_fibre_need_not_commute`, `index_fibre_semidirect`, `index_fibre_commute_iff`.)*

A transformation of the values that depends on the index is the abstract form of a gauge transformation. It is treated in selected branches in Paper III.

### Compatibility and conservation

**I.07.D02 (Definition).** A transformation is *compatible* with a relation when it preserves the relation in both directions; it then carries solutions to solutions (I.04.T01). A reading $Q$ is *conserved* by an evolution $U_{b,a}$ when $Q\circ U_{b,a}=Q$. For a continuous linear reading and a bounded linear generator $H$ this is $Q(Hv)=0$ for every $v$. *(Formal, the last sentence, on a complete normed space: `conserved_iff_generator`.)*

**I.07.X01 (Counterexample; formal).** Conservation is a hypothesis on the interaction and not a consequence of the form. For $Q(v)=v_1+v_2$, $H_1v=(v_2,0)$ and $H_2v=(0,-v_2)$: $Q((H_1+H_2)v)=0$, while $Q(H_1v)=v_2$ and $Q(H_2v)=-v_2$. A reading can be conserved by a non-zero sum of two interactions and by neither of the two. *(Formal: `conserved_by_sum_not_by_parts`.)*

### Coexistence is not commutation

Two interactions can occur in one relation, as in $H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$, without commuting.

**I.07.T02 (Theorem; formal).** If the three evolutions are one-parameter groups in one additive parameter and the evolution of a sum is the product of the two evolutions at all parameters, the two evolutions commute, and for bounded terms the two terms commute, by differentiating the commutation of the two groups at zero (for unbounded terms that step needs their domains and is not made here). *(Formal: `product_group_forces_commuting`, `factorization_forces_commuting`; I.03.T06.)*

So when the two evolutions do not commute (for bounded terms: when the terms do not commute), the evolution of the sum is not obtained by composing the separate evolutions, and the sum must be given a meaning of its own. The following theorem gives one realization in which this is done.

**I.07.C01 (Conditional theorem; formal in part).** *(Proof: Appendix M.9.)* Let $q$ be a closed, non-negative, densely defined form with form domain $V$, and $B$ a bounded non-negative self-adjoint operator. Then:

1. *The operator of a form.* There is a unique self-adjoint operator $H$ with $q(v,u)=\langle v,Hu\rangle$ for $v\in V$ and $u$ in its domain; it is obtained from the identity $q(v,Rf)+\langle v,Rf\rangle=\langle v,f\rangle$ with $R=jj^*$ for the inclusion $j$ of $V$.
2. *The operator of the sum.* The form $\tilde q=q+\langle\cdot,B\,\cdot\rangle$ is closed on the same domain, with an equivalent form norm, and its operator is $\tilde H=H+B$ on the domain of $H$.
3. No commutation relation between $H$ and $B$ is used.

*(Formal: `form_identity`, `operator_unique`, `operator_of_sum`, `H_selfadjoint`, `form_norms_equivalent`; for the bounded non-negative term, the equivalence of the two form norms, `form_norms_comparable`, the completeness of the new form space, `new_form_space_complete`, and $\tilde H=H+B$ on the domain of $H$, `ham_of_sum_nonneg`. That a closed form is given by a continuous map with dense range from a complete space is by hand. The spectral theorem and the unitary group are the cited I.06.K01.)*

The additive decomposition is illustrative. It is available here because one term is bounded; for two unbounded terms the sum is not defined by this argument.

### Sources and their conservation in one realization

**I.07.T03 (Theorem; formal).** Let the indices range over a finite set, let $D_i$ be commuting additive maps and $F$ an antisymmetric array, $F_{ji}=-F_{ij}$.

1. *The source is conserved identically.* With $J_j=\sum_iD_iF_{ij}$: $\sum_jD_jJ_j=0$, in an abelian group without 2-torsion.
2. *A potential gives the homogeneous relations identically.* For $F_{ij}=D_iP_j-D_jP_i$: $D_iF_{jk}+D_jF_{ki}+D_kF_{ij}=0$.

*Proof.* (1): $\sum_{i,j}D_jD_iF_{ij}$ is the finite contraction of a symmetric with an antisymmetric array. (2): the six terms cancel in pairs by commutation. ∎ *(Formal: `source_conserved`, `potential_closed`, in the module of field identities.)*

In this realization the conservation of the source is a consequence of the antisymmetry of the field strength and is not a separate hypothesis. This is the electromagnetic realization; at the level of the foundation conservation remains a hypothesis (I.07.X01).

### The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $(\tau G)_x=G_{\tau^{-1}x}$, $(gG)_x=g_x(G_x)$ | $\tau$ a bijection of the index; $g_x$ a map of $M_x$ |
| $(\tau,g)(\tau',g')=(\tau\tau',g(\tau\cdot g'))$ | all such pairs, the types of values being the same along each orbit |
| $Q\circ U_{b,a}=Q$ | a hypothesis on the interaction |
| $\tilde H=H+B$ | $q$ closed, non-negative, densely defined; $B$ bounded, non-negative, self-adjoint |
| $\sum_jD_jJ_j=0$ for $J_j=\sum_iD_iF_{ij}$ | $D_i$ commuting and additive; $F$ antisymmetric; no 2-torsion |

**Data and uniqueness.** For the evolution generated by $\tilde H$ the datum is a vector of the Hilbert space; existence and uniqueness are those of the unitary group of a self-adjoint operator (I.06.K01).

### Conditions and open points of chapter 7

**Conditional results.** The operator of a sum of a closed form and a bounded term is determined under the conditions of I.07.C01.

**Representability alone.** The additive decomposition $H_0+H_{\mathrm{loc}}+H_{\mathrm{coll}}$ represents coexisting actions in one realization, for bosonic fields. It does not follow from the two principles, which fix no support, no law of composition and no generator.

**Missing steps.**
- No conservation law is derived at the level of the foundation; it is shown in the electromagnetic realization only.
- Sources and coupling are defined, not studied here. Their development is in Paper II, chapters 6 and 7.

## A.8 Mass, energy and charge as spectral readings

**Original forms used.** The first principle is read as an *abstract constitutive relation*: intrinsic response parameters constrain the outcome of an action. Different structures may share the same charge or mass.

**Proven results taken from other chapters.** This chapter uses the definition of a reading and of equivalent readings (I.01.D04).

**Choices introduced in this chapter.** (i) The readings of Appendix A.8 (Three readings: rest energy, mass, charge) are taken on a branch of modes with a spectral relation $\omega(\mathbf k)$ that depends on $\lvert\mathbf k\rvert$ only and is twice differentiable at rest with $\omega''(0)\neq0$. (ii) The rule that a force changes $a\mathbf k$ at its own rate is an input for every branch except that of the wave functional (Paper III), where it is derived for the means. (iii) Two spectral relations are used: the square-root relation, which is an input, and the quadratic relation, a chosen example.

**Notation.** $G$ is a structure, $J$ a response. $C(G,J)=0$ is a constitutive relation; $q_a=O_a(G,J)$ a reading on its solutions. $a$ is the action constant of a branch, $\omega(\mathbf k)$ its spectral relation. The frequency and the wave number are the pair of the phase $\omega\,dt-\mathbf k\cdot d\mathbf x$ (chapters 10 and 12). The *rate of place* of a packet is defined as $\nabla_{\mathbf k}\omega$. No velocity is taken as a basic quantity.

### Constitutive relation and reading

**I.08.D01 (Definition).** A *constitutive relation* is a relation $C(G,J)=0$ between a structure and a response. The abstract constitutive relation $AG=BG$, with $A$ independently defined as a response or measurement map and $B$ a fixed parameter, is the case $C(G,J)=J-BG$ with $J=AG$. A *reading* is a map $q_a=O_a(G,J)$ on the solutions. 

An example is scalar elasticity, where $G$ is a strain, $A$ assigns to a strain the stress measured, and $B$ is multiplication by the modulus; $AG=BG$ is the law of the material.

**I.08.T01 (Theorem; formal).** Let the set of values of the response be non-empty. A response factors through a reading $r$, that is, there is a map $Q$ with $\mathrm{resp}(x)=Q(r(x))$ for every state, exactly when states with the same value of $r$ give the same response.

*Proof.* If the response factors, equal readings give equal responses. Conversely define $Q$ on the values of $r$ by the response of any state with that value; the hypothesis makes this well defined. ∎ *(Formal: `response_factors_iff`.)*

**I.08.X01 (Example; formal).** A reading need not be one-to-one: two different pairs of integers have the same sum. Distinct structures may share a reading, and a further reading may separate them. *(Formal: `reading_not_injective`.)*

### Units and calibration

**I.08.D02 (Definition).** A *unit* of a reading is a positive factor by which its value is divided. Fixing it by setting the reading to one on a reference solution on which it is positive is its *calibration*.

**I.08.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. For *a reading with a fixed zero* (mass, charge, a difference of energies), the ratio to a non-zero reference does not depend on the unit.
2. For *a reading with a free zero* (energy), the ratio of two different values depends on the zero. The ratio of differences $(E-E_0)/(E_1-E_0)$, with $E_1\ne E_0$, depends neither on the zero nor on the unit. Two references are therefore needed.
3. A power law $q_1=k\,q_2^{\,p}$ between positive readings keeps its form under changes of the two units, with the constant multiplied by $u_2^{\,p}/u_1$: the constant carries units.
4. If $q_1=k_{12}q_2$ and $q_2=k_{23}q_3$ hold on a class of solutions, then $q_1=k_{12}k_{23}\,q_3$.

*(Formal: `calibrated_reading_unit_free`, `ratio_depends_on_zero`, `ratio_not_shift_invariant`, `affine_reading_invariant`, `power_law_constant`, `power_law_constant_rpow`, `conversion_constants_compose`. That among measurable relations with one multiplicative constant exactly the power laws keep their form under every change of units is a standard result on functional equations; it is cited from Aczél (1966) and is not formalized.)*

When two readings are calibrated independently, the value of a constant relating them is a quantity to be measured. It is a prediction only where the theory derives it.

<!-- keep: 9 -->

### Three readings: rest energy, mass, charge

For a branch with spectral relation $\omega(\mathbf k)$ and action constant $a\neq0$:

**I.08.D03 (Definitions; none uses a relation between energy and mass).**

- The *rest energy* is $E^{\mathrm{rest}}=a\,\omega(0)$, up to an additive constant $C$.
- The *inertia at rest*, or mass, is $m=a/\omega''(0)$: a force $\mathbf F$ changes the wave number at the rate $\mathbf F/a$, and the rate of place of a packet is $\nabla_{\mathbf k}\omega$; hence a packet at rest is accelerated by $\omega''(0)\,\mathbf F/a$ *(formal: `packet_acceleration`, the chain rule; `packet_acceleration_at_rest`, with the second derivative at rest taken as $\omega''(0)$ times the identity, which follows from the dependence on $\lvert\mathbf k\rvert$ only: for the rate of place $f'(\lvert\mathbf k\rvert)\,\mathbf k/\lvert\mathbf k\rvert$ with $f'(0)=0$ and $f''(0)=\omega''(0)$, `radial_rate_derivative_at_rest`, `packet_acceleration_at_rest_radial`; that this rate is the gradient of $f(\lvert\mathbf k\rvert)$, `radial_relation_gradient`; that $f'(0)=0$ follows because $\omega$ is differentiable at $\mathbf k=0$ as a function of the vector, `radial_profile_rate_zero_at_rest`, `radial_relation_gradient_of_differentiable`)*. *At rest* names the point $\mathbf k=0$ of the branch. The two readings are the value and the curvature of the branch there; the curvature is fixed by the branch on every neighbourhood of that point, so that the readings describe the structure of the branch at its zero of wave number (I.20.X01) and do not assume a mode or a packet whose wave number or rate of place is exactly zero.
- The *charge* $q$ is read from the response to a field: $a\,\dot{\mathbf k}=q\,\mathbf E$.

| Reading | What fixes its unit | Reference | Degeneracy |
|---|---|---|---|
| rest energy | the units of $a$ and of frequency | a zero and a unit: fixed up to the additive constant $C$ | two species with one rest level and different inertia have one rest energy and different masses |
| mass | the units of $a$, frequency and length | a unit only; it does not depend on $C$ | branches with equal action constant and equal $\omega''(0)$ have equal mass and may differ in charge |
| charge | only the product $q\mathbf E$ is read: the unit of charge is fixed together with that of the field | a unit only; signed; a neutral solution cannot be the reference | equal charge with different mass or rest energy is not excluded |



Three calibrations are independent: one action constant, one reference for the zero of energy, and one unit of charge with the field.

**I.08.C01 (Conditional theorem; formal).** *(Proof: Appendix M.9.)* In the square-root branch $\omega=\sqrt{c^2\lvert\mathbf k\rvert^2+\Omega^2}$ with $\Omega>0$, the frequency at rest, $c>0$, and with the force rule as input:

1. the rate of place is $c^2\mathbf k/\omega$; it stays below $c$ in size, and $c$ is the bound it approaches at large wave numbers;
2. $\omega''(0)=c^2/\Omega$, hence $m=a\,\Omega/c^2$ and $E^{\mathrm{rest}}=C+mc^2$;
3. for two such branches with one $a$, one $c$ and one reference $C$: $m_1-m_2=a(\Omega_1-\Omega_2)/c^2$, and the masses differ exactly when the rest energies differ.

*(Formal: `inertia_at_rest`, `rate_gap`, `mass_difference_from_readings`, `rate_of_place`, `rate_below`, `rate_gap_tends_to_zero`, `rest_energy_with_reference`, `mass_difference_preserved`, `rate_of_place_space`, `rate_gap_space`, `sqrt_branch_along_unit`, `norm_sq_along_unit`; in any dimension the derivative $c^2/\Omega$ of the rate of place at rest, `sqrt_branch_rate_derivative_at_rest`, the mass and the rest energy, `sqrt_branch_mass`, and that the size of the rate of place tends to $c$ at large wave numbers, `sqrt_branch_rate_norm_tends_to_bound`, and stays below $c$, `sqrt_branch_rate_norm_lt`.)*

In this paper the square-root relation is an input; its derivation from a scalar action, under a condition on the action, is not given here. In the hyperbolic branch of chapter 12 the relation is derived: $\omega^2-c_*^2k^2$ is kept (I.12.T02), so a mode with the frequency $\Omega$ at rest has $\omega^2=\Omega^2+c_*^2k^2$ in every other description of the family (II.02.T05), and $c$ is then the constant $c_*$ of the family. The absence of an additive constant in the frequency is an input: neither the inertia nor the bound depends on such a constant. The square-root relation, multiplied by the action constant, has the form of the relativistic relation between energy and momentum, when $a\omega$ and $a\mathbf k$ are read as these: the relation between rest energy and mass is contained in that input, and the theorem makes it explicit. It expresses that one constant $c^2$ multiplies $\lvert\mathbf k\rvert^2$ in the relation, at rest and at large wave numbers alike. Since a reading of energy has a free zero (I.08.T02), the rest energy is meaningful relative to the reference in which the relation has no additive constant. The constant $c$ is the bound of the rate of place *in this branch*. No universal bound is asserted.

**I.08.X02 (Counterexample, a rest level that carries no mass; formal).** For the branch $a\omega=b\lvert\mathbf k\rvert^2+V$ with $a\ne0$, $b\ne0$, the inertia is $a^2/(2b)$ whatever the level $V$. Two species with one action constant $a$, one $b$, a common reference of energy and different $V$ have different rest energies and the same mass. *(Formal in any dimension: `quadratic_branch_any_dimension`; along one direction of the wave number, with the value $V/a$ at rest: `rest_level_carries_no_mass`, `quadratic_branch_along_unit`, `norm_sq_along_unit`; that $a\omega$ at rest is $V$, and that different levels give different rest energies with one reference, `quadratic_branch_rest_energy_levels`.)*

A proportionality between rest energy and mass is thus a property of a branch and is not assumed: it holds in the square-root branch with reference $C=0$ and fails in the quadratic branch. The conversion of differences of energy into differences of mass therefore requires independently calibrated rest branches.

### The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $C(G,J)=0$; $q_a=O_a(G,J)$ | the solutions of the relation |
| $\mathrm{resp}=Q\circ r$ | exactly when equal readings give equal responses |
| $(E-E_0)/(E_1-E_0)$ | invariant under change of zero and of unit; $E_1\ne E_0$ |
| $m=a/\omega''(0)$ | a branch twice differentiable at rest with $\omega''(0)\ne0$; the force rule |
| $E^{\mathrm{rest}}=C+mc^2$ | shown for the square-root branch; not a relation between rest energy and mass in the quadratic branch, where species with different $V$ and one $b$ have one mass (I.08.X02) |
| $a\,\dot{\mathbf k}=q\,\mathbf E$ | the response of a branch to a field; fixes the product $q\mathbf E$ |

### Conditions and open points of chapter 8

**Conditional results.** The relation between rest energy and mass, and the statement that the masses differ exactly when the rest energies differ, hold in the square-root branch with one action constant, one bound and one reference (I.08.C01).

**Representability alone.** Writing a law as $AG=BG$ with $B$ fixed represents it as a constitutive relation; it does not derive the law. The value of a constant that carries a unit is a quantity to be measured, except where the theory derives it.

**Missing steps.**
- Reading phase, charge and mass together in one branch is not done here, and it is open in Paper IV as well (chapter 1).
- For charge against mass or energy no proportionality is stated.
- The table of Appendix A.8 (Three readings: rest energy, mass, charge) is assembled by hand from the formal statements cited; it is not itself a formal statement.

## A.9 One direction of time, three of space, one of scale

**Starting point.** The two principles do not select a dimension. The chapter gives three selection results and one matrix realization. The count of directions prescribes neither $n=2$ nor a number of dimensions; the selections are choices added to the two principles.

**Proven results taken from other chapters.** This chapter uses the two principles and their countermodels (I.02.X01), which show that no geometry follows from the two principles alone; composable evolution (I.06.T01); and the ratio of a reading (I.03.T07).

**Choices introduced in this chapter.** Each of the following is a choice added to the two principles, and none is derived:

1. histories are totally comparable: the forward increments form a closed, pointed, total set in a real space of finite dimension;
2. the ordinary directions carry a non-zero alternating bilinear operation with values among the directions, equivariant under all rotations;
3. the actions generate one full complex matrix block;
4. the traceless directions of that block are read as positions, and its central weight is independently measurable.

**Notation.** $E$ is a real space of history readings and $C\subseteq E$ its set of forward increments. $a_j$ are local vectors; $R=\sum_ja_ja_j^\dagger$ their aggregate; $r=\sqrt{\mathrm{Tr}(R^2)}$; $Q=R/r$; $s=\ln(r/r_*)$ with $r_*$ a reference; $x$ the traceless part of $Q$.

**Known results.** That a continuous additive function is of first degree (behind I.09.T01, and behind the power laws of chapter 8) is the classical result on Cauchy's functional equation (Aczél (1966)). Theorem S (I.09.C03) is Schur's lemma for a self-adjoint element that commutes with an irreducible set (Lang (2002)). That a rotation-equivariant alternating product of directions exists only in three dimensions and is there a multiple of the cross product (I.09.C02) is a classical fact. The last two are used here, each under its stated condition, to select a number of directions; the first fixes the form of the reading of scale.

### The forms alone select no dimension

**I.09.X01 (Example; formal).** For every $m$ the pair $A=I$, $B=\mathrm{diag}(1,\dots,1,2)$ of size $m+1$, acting on column vectors, has a solution space of $AG=BG$ of dimension $m$, and its projector satisfies the second principle with $\mathcal L=I$, $\mathcal R=-I$, $K=0$. The two principles do not select a dimension. *(Formal, the solution space and its dimension: `no_dimension_selected`, `no_dimension_selected_dim`; the projector, `solution_projector_second_form`.)*

Whatever selects a dimension must therefore be a further condition. The three conditional theorems below name three such conditions.

### Time: complete comparability

**I.09.C01 (Conditional theorem T; formal).** *(Proof: Appendix M.3.)* Let $E$ be a non-zero real normed space of finite dimension with a closed set $C$ such that $C\cap(-C)=\{0\}$ and $C\cup(-C)=E$. Then $E$ has dimension exactly one.

*(Formal: `theorem_T_finrank`.)*

*Reading.* If every two histories can be compared, one being a forward increment of the other, and the forward increments form a closed pointed set, then the readings of history form a line: there is one direction of accumulation. This is the sense in which time is *temporal accumulation*.

**I.09.X02 (Counterexamples; the limits of the condition; formal).** Without closedness the lexicographic order of the plane is a counterexample: a total pointed set of forward increments in dimension two. If the order is only partial, the forward set need not be total: an orthant of dimension two or more is closed and pointed. *(Formal: `lexicographic_cone`; the orthant, `orthant_closed_pointed_not_total`.)*

**I.09.T01 (Theorem; formal).** *(Proof: Appendix M.6.)* A continuous additive reading of positive dilations is a multiple of the logarithm: if $f(rq)=f(r)+f(q)$ on the positive numbers and $f$ is continuous, then $f(r)=c\ln r$. Two continuous additive strictly increasing calibrations of one history direction differ by a positive factor. *(Formal: `additive_reading_is_log`, `calibration_unique_up_to_scale`.)*

Along the one direction of accumulation the reading is thus fixed up to its unit. A clock rate that depends on position has no potential that is independent of position, and the elapsed reading between the same endpoints depends on the path. *Proof, for a rate $N(t,\mathbf x)$ of class $C^1$ and histories that admit local spatial variations with fixed endpoints.* For $\mathbf x_\epsilon=\mathbf x+\epsilon\mathbf v$, with $\mathbf v$ zero at the endpoints, the derivative of $\int N(t,\mathbf x_\epsilon)\,dt$ at $\epsilon=0$ is $\int\nabla N\cdot\mathbf v\,dt$, which is positive for a history that passes at an interior time a place where $\nabla N\ne0$, with $\mathbf v=\chi(t)\nabla N$ and a function $\chi\ge0$, not identically zero, supported near that time. ∎ *(By hand.)*

### Space: an equivariant alternating operation

**I.09.C02 (Conditional theorem X; formal).** *(Proof: Appendix M.4.)* Let $d$ be any natural number and $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ bilinear, with $B(u,u)=0$, not identically zero, and $B(Ru,Rv)=R\,B(u,v)$ for every rotation $R$. Then $d=3$, and there is $\gamma\neq0$ with $B(u,v)=\gamma\,u\times v$. Conversely the cross product satisfies the conditions.

*(Formal: `theorem_X`; the converse, `cross_equivariant`, `cross_alternating_nonzero`, the cross product being bilinear by its definition.)*

*Reading.* If two ordinary directions combine, antisymmetrically and equivariantly under rotations, into a third direction of the same kind, there are three such directions.

**I.09.X03 (Example, the limits of the condition; formal).** If the output is a bivector, such operations exist in every dimension at least two. If reflections are admitted and the output is polar, the operation vanishes. The number three is selected by the requirement that the output be again a direction, with equivariance under proper rotations. *(Formal: the bivector $uv^{\mathsf T}-vu^{\mathsf T}$, `bivector_operation_exists`; with reflections admitted, `equivariant_under_reflections_is_zero`; that an odd bilinear map is zero, `odd_bilinear_is_zero`; the number three is I.09.C02.)*

Of all rotations, the proof of I.09.C02 uses only the diagonal matrices with two entries $-1$ and one cyclic permutation of the axes; the conclusion holds already when equivariance is required for these alone. *(By hand; the formal statement assumes equivariance under all rotations.)*

### Scale: one central direction

**I.09.C03 (Conditional theorem S; formal).** *(Proof: Appendix M.5.)* Let $S$ be a set of complex $n\times n$ matrices, $n\ge1$, with no common invariant subspace other than zero and the whole space. A self-adjoint matrix that commutes with every matrix of $S$ is a real multiple of the identity.

*(Formal: `theorem_S_irreducible`.)*

*Reading.* In one full matrix block there is exactly one self-adjoint central direction. It is the direction of *relative scale*: the overall factor, which the normalized state does not see. When the actions generate a direct sum of $k$ full matrix blocks, the centre has $k$ such directions, so that one independent scale is the case of a single block.

### One realization: positive matrices

**I.09.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. *Positivity of the aggregate.* For local vectors forming the columns of $V$, the aggregate $R=VV^{\mathsf T}$ is positive semidefinite, and positive definite exactly when the columns span. Conversely every positive semidefinite real matrix is such an aggregate. The same holds for complex vectors and complex positive semidefinite matrices, with the conjugate transpose in place of the transpose; so do statements 2 and 3.
2. *The reading of scale and its inverse.* With $r=\sqrt{\mathrm{Tr}\,R^2}$, $Q=R/r$, $s=\ln(r/r_*)$ and $x$ the traceless part of $Q$: for traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$,
$$Q(x)=x+\sqrt{\frac{1-\mathrm{Tr}\,x^2}{n}}\;I$$
has $\mathrm{Tr}\,Q^2=1$ and traceless part $x$. So $(x,s)\mapsto R=r_*e^{s}Q(x)$ inverts the readings on the aggregates $R\ne0$: the central part of $R/r$ is positive because its trace is, which fixes the sign of the root, and $Q(x)$ is positive semidefinite exactly when the least eigenvalue of $x$ is at least $-\sqrt{(1-\mathrm{Tr}\,x^2)/n}$ (for $n=2$ and $x=\mathrm{diag}(0.6,-0.6)$ the bound on the trace holds and positivity fails).
3. *The scale acts alone.* $a_j\mapsto e^{u/2}a_j$ gives $s\mapsto s+u$ at fixed $Q$.

*(Formal, for real matrices: `aggregate_positive_iff`, `aggregate_factor_exists`, `model_inverse`, `aggregate_posSemidef`; `transpose_kernel_trivial_iff_columns_span`, `aggregate_positive_iff_columns_span` for the columns; `model_readings_inverted` for the sign of the root and the inversion; `model_reading_not_positive` for the example; `shifted_posSemidef_iff_eigenvalues` for the criterion by the least eigenvalue of $x$; `scale_acts_alone` for (3). For complex matrices: `complex_aggregate_posSemidef`, `complex_aggregate_posDef_iff_columns_span`, `complex_aggregate_factor_exists` for (1); `model_form_complex`, `model_readings_inverted_complex`, `shifted_posSemidef_iff_eigenvalues_general` for (2); `scale_acts_alone_complex` for (3).)*

**I.09.P01 (Proposition; the domain of the inverse; formal).** *(Proof: Appendix M.9.)* For traceless self-adjoint $x$ put $\lvert x\rvert^2=\mathrm{Tr}\,x^2$. For $n=2$ the eigenvalues of $Q(x)$ are $(w\pm\lvert x\rvert)/\sqrt2$ with $w=\sqrt{1-\lvert x\rvert^2}$, and $Q(x)$ is positive definite exactly for $\lvert x\rvert^2<\tfrac12$ and positive semidefinite exactly for $\lvert x\rvert^2\le\tfrac12$: the domain of the inverse on the aggregates is the closed ball, a rank-one aggregate lying on its boundary. For $n=3$ the domain is not a ball: for $x=\mathrm{diag}(2,-1,-1)/\sqrt{10}$, with $|x|^2=\tfrac35$, the added multiple of the identity is $\sqrt{2/15}$, which lies between $1/\sqrt{10}$ and $2/\sqrt{10}$, so $Q(x)$ is positive definite and $Q(-x)$ has a negative eigenvalue. *(Formal, for two components: the eigenvalues for real symmetric $x$, `model_eigenvalues_two`, and for complex self-adjoint $x$, `model_eigenvalues_two_complex`, `traceless_selfAdjoint_two_form`; for both, the definite and the semidefinite case as statements on the matrix, and the aggregate of one vector on the boundary, `model_domain_two_matrix`, with the criterion `shifted_posDef_iff_eigenvalues_general`; also `model_domain_two`, `model_posSemidef_two_iff`. For three components: the example, `model_domain_three_not_ball`; that the domain is not a ball about any centre, closed or open, among real symmetric $x$, `model_domain_three_not_any_ball`, and among complex self-adjoint $x$, `model_domain_three_not_any_complex_ball`.)*

The figure shows the two eigenvalues for two components.

<!-- figure: positivity_domain -->

**The count.** The count is made for *complex* self-adjoint matrices, the block of condition 3: the traceless self-adjoint complex matrices of size $n$ form a real space of dimension $n^2-1$, which is three exactly for $n=2$. (Real symmetric traceless matrices of size two form a space of dimension only two; the real case of I.09.T02 does not give the count.) For $n=2$ they obey the relations of the cross product and are fully equivariant; for $n=3$ there are eight directions without full equivariance. With one direction of history (I.09.C01), three traceless directions and one central direction, the local model has $1+3+1$ directions. *(Formal, for $n=2$: the dimension three, `directions_dimension_three`; the bracket, `dirMatrix_bracket`, `bracket_operation_on_directions`; its equivariance, `bracket_operation_equivariant`. By hand: the dimension $n^2-1$ for other $n$, and the statement on $n=3$.)*

**I.09.P02 (Proposition, one system that meets the three hypotheses together; formal).** Take as the system the pairs of a real number and a complex matrix of size two, $\mathbb R\times M_2(\mathbb C)$, with the following structures.

1. *History.* The reading space is $\mathbb R$ with the forward increments $[0,\infty)$, a closed, pointed and total set. The hypothesis of Theorem T (I.09.C01) holds, and its conclusion, dimension one, is seen directly.
2. *Directions.* The traceless self-adjoint matrices, $X=\sum_ix_i\sigma_i$ with real $x$ and $\sigma_1,\sigma_2,\sigma_3$ the Pauli matrices, form a real space of dimension three with the inner product $\tfrac12\mathrm{Tr}(XY)$; since $\mathrm{Tr}\,X^2=2\sum_ix_i^2$, the bound $\mathrm{Tr}\,x^2\le\tfrac12$ of I.09.P01 is $\sum_ix_i^2\le\tfrac14$ in these coordinates. The operation $B(X,Y)=[X,Y]/2i$ takes values in the same space, is bilinear and alternating, is not zero, and satisfies $B(UXU^\dagger,UYU^\dagger)=U\,B(X,Y)\,U^\dagger$ for every unitary $U$ of determinant one; conjugation by such $U$ gives every rotation of the three coordinates (the rotation by the angle $\theta$ about a unit vector $n$ is that of $U=\cos\tfrac\theta2-i\sin\tfrac\theta2\,n\cdot\sigma$). The hypothesis of Theorem X (I.09.C02) holds. In coordinates $B$ is the cross product: $[\sigma_i,\sigma_j]/2i=\epsilon_{ijk}\sigma_k$.
3. *One block.* The three matrices $\sigma_i$ have no common invariant subspace other than zero and the whole space: a common invariant line would be spanned by a common eigenvector of $\sigma_1$ and $\sigma_3$, and there is none. The hypothesis of Theorem S (I.09.C03) holds; its conclusion is that the self-adjoint matrices commuting with the block are the real multiples of the identity, which form one central direction.
4. *Readings.* A positive form $Q$ of the block with $\mathrm{Tr}\,Q^2=1$ has the traceless part $x$ and is recovered from it by the inverse reading of I.09.T02; the size $r$ of an aggregate gives $s=\ln(r/r_*)$.

In this one system the three hypotheses thus hold together, with one direction of history, three traceless directions and one central direction. The direction of history is a separate factor: it is not obtained from the matrices, and nothing in the block relates it to them. That the traceless directions are positions, the central weight a scale and the real factor a clock are identifications; they are used in no step of the three proofs. *(Formal. Item 1: `history_half_line`. Item 2: that the $U$ displayed is unitary of determinant one and gives the rotation by $\theta$ about $n$, `axis_angle_conjugation_is_rotation`; that every rotation of three coordinates has an axis and an angle, `rotation_has_axis`, `rotation_has_axis_and_angle`, and so is given by such a conjugation, `every_rotation_is_conjugation`; the other clauses, `dirMatrix_selfAdjoint_traceless`, `traceless_selfAdjoint_is_direction`, `directions_dimension_three`, `directions_inner_product`, `bracket_operation_on_directions`, `bracket_operation_equivariant`, `cross_product_meets_hypothesis_X`, from `cross_equivariant`, `dirMatrix_bracket`. Item 3: `direction_matrices_irreducible`, `block_central_direction`, from `theorem_S_irreducible`, `central_element_is_scalar`, `central_selfadjoint_real`. Item 4: `block_reading_recovered`.)*

**I.09.T03 (Theorem; the four conclusions joined; formal).** *(Proof: this is the conjunction of I.09.C01, I.09.C02, I.09.C03 and I.09.T02 (2).)* The four conclusions are joined in one statement. A non-zero space of history readings (real, normed, of finite dimension) with a closed pointed total set of forward increments has dimension one; a non-zero alternating bilinear operation on $\mathbb R^d$, equivariant under rotations, forces $d=3$ and the cross product; a self-adjoint central element of an irreducible set of matrices is a real multiple of the identity; a real traceless reading $x$ with $\mathrm{Tr}\,x^2\le1$ in a block of size $m$ is the traceless part of the form $Q(x)=x+\sqrt{(1-\mathrm{Tr}\,x^2)/m}\cdot1$, which has $\mathrm{Tr}\,Q^2=1$ (the form with the opposite sign of the central part has the same two properties; where $Q(x)$ is positive is the separate statement I.09.P01). The four spaces and sizes are not related in this statement: it is a conjunction of four theorems, and it does not assert that one system meets the four hypotheses together. *(Formal: `common_generation`. The logarithmic reading of dilations is the separate statement I.09.T01.)*

That one system, the block together with a real factor for history (I.09.P02), satisfies the hypotheses of the three selection theorems together is formal item by item; this is not part of the formal statement I.09.T03.

### The equations of chapter 9, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\dim E=1$ | $E\ne0$ of finite dimension; forward increments closed, pointed, total |
| $d=3$, $B=\gamma\,u\times v$ | $B$ bilinear, alternating, non-zero, equivariant under all rotations, with values in $\mathbb R^d$ |
| $Z=cI$, $c$ real | $Z$ self-adjoint, commuting with an irreducible set of matrices |
| $R=\sum_ja_ja_j^\dagger$; $r=\sqrt{\mathrm{Tr}\,R^2}$; $s=\ln(r/r_*)$ | $R\ne0$ positive semidefinite; a reference $r_*>0$ |
| $Q(x)=x+\sqrt{(1-\mathrm{Tr}\,x^2)/n}\,I$ | traceless self-adjoint $x$ with $\mathrm{Tr}\,x^2\le1$; for $n=2$ positive semidefinite exactly for $\lvert x\rvert^2\le\tfrac12$, definite for $\lvert x\rvert^2<\tfrac12$ |

### Conditions and open points of chapter 9

**Conditional results.** One direction of time follows from complete comparability (I.09.C01), three ordinary directions follow from an equivariant alternating operation with values among the directions (I.09.C02), and one direction of scale follows from a single irreducible block (I.09.C03). Each condition is a choice added to the two principles; none is a consequence of the two principles (I.09.X01).

**Representability alone.** The positive matrix realization gives the readings of position and of scale in one block; the direction of history is not in the matrices, and I.09.T03 joins four theorems on spaces that it does not relate. One system that meets the hypotheses of the three selection theorems together is given in I.09.P02; it is formal item by item.

**Missing steps.**
- No reason for the three conditions is given; the theorems state what follows from them.
- Other dimensions remain possible under other conditions (I.09.X02, I.09.X03).

## A.10 Effective geometry on a configuration of scale

**Starting point.** The chapter uses the block form of the metric and the clock rate, and the reading on a configuration (C2 and C5 of the scale-dependent form). Restriction, averaging and normalization are three different operations and are treated separately.

**Proven results taken from other chapters.** This chapter uses, in Appendix A.10 (Along a history), the matrix model (I.09.T02) and, in Appendix A.10 (Isometry against deformation under a scale action), the scale action with its integral weights (I.21.C01).

**Choices introduced in this chapter.** The chapter chooses the block class of metrics, which chapter 11 uses as well. In the matrix model the squared length of an increment is chosen as $\mathrm{Tr}\,\big((dR)^2\big)$. In Appendix A.10 (Along a history) the statement for a configuration that depends on time is made in the positive matrix model of chapter 9.

**Notation.** $p=\nabla f$ is the gradient of the configuration. $\mathcal P$ with weights $\mu_i$ summing to one denotes an average. A *scale action* is a family of linear maps $F(r)$, indexed by ratios $r\neq0$, with $F(1)=1$ and $F(rt)=F(r)F(t)$; its form $\sum_kr^kP_k$ is that of condition A (I.21.C01). In the matrix model the dilation $a_j\mapsto e^{u/2}a_j$ acts on the aggregates as $R\mapsto rR$ with $r=e^u$, a scale action with the single weight one. $g_0$ is a reference pairing.

### The pullback at fixed time

**I.10.T01 (Theorem; formal).** For every displacement $v$ within the graph of a configuration, with scale increment $p\cdot v$:

$$v^{\mathsf T}g\,v+h\,(p\cdot v)^2=v^{\mathsf T}\big(g+h\,pp^{\mathsf T}\big)v .$$

If $g$ is positive on non-zero vectors and $h\ge0$, so is $g+h\,pp^{\mathsf T}$ (formal: `reduced_metric`). The clock rate on the graph is $N$ evaluated there.

*Proof.* Substitute $ds=p\cdot dx$. ∎ *(Formal: `effective_metric_on_graph`, `reduced_metric`.)*

The same substitution acts on dual vectors: on a graph with $ds=f_t\,dt+\nabla f\cdot dx$,

$$\omega\,dt-k\cdot dx-\kappa\,ds=(\omega-\kappa f_t)\,dt-(k+\kappa\nabla f)\cdot dx .$$

*(Formal: `effective_dual_vector_on_graph`.)* A frequency and a wave number read on a configuration are therefore shifted by the conjugate of the scale. Frequency and wave number are the basic readings here; no velocity enters.

### Along a history

When the configuration depends on time, $ds=f_t\,dt+\nabla f\cdot dx$, and the pullback acquires terms with $f_t$.

**I.10.T02 (Theorem; in the matrix model; formal).** *(Proof: Appendix M.9.)* In the positive matrix model with $\rho=\ell_*e^{f}$, $\ell_*$ a reference length (written $r_*$ in chapter 9), the squared length of a displacement of the state, for $\lvert x\rvert<1$, is

$$\rho^2\Big(\lvert dx\rvert^2+\frac{(x\cdot dx)^2}{1-\lvert x\rvert^2}\Big)+\big(\rho_t\,dt+\nabla\rho\cdot dx\big)^2 ,$$

so the term that mixes $dt$ and $dx$ is $2\rho_t\,(\nabla\rho\cdot dx)\,dt$, and there is a term $\rho_t^2\,dt^2$ in the temporal direction.

*(Formal: the identity for the squared length, `time_dependent_configuration`; that the displacement of the state has the components used in it, `displacement_components`; that the squared length $\mathrm{Tr}(dR^2)$ is the sum of the parts of the traceless and of the central component, `trace_sq_traceless_plus_central`; also tested exactly.)*

The fixed-time pullback of I.10.T01 is thus the part of the full pullback that does not contain $dt$. The terms that contain $dt$ belong to the history of the configuration and are not part of any of its fixed-time metrics.

### Slicing is not averaging, and not normalization

**I.10.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* For real $G_i$ and weights $\mu_i$ summing to one,

$$\sum_i\mu_iG_i^2-\Big(\sum_i\mu_iG_i\Big)^2=\sum_i\mu_i\Big(G_i-\sum_j\mu_jG_j\Big)^2 .$$

With positive weights the average of the squares equals the square of the average exactly when all $G_i$ are equal.

*(Formal: `restriction_is_not_average`, `average_equals_restriction_iff`.)*

**I.10.X01 (Example; formal).** At a fixed position the average of the metric of the matrix model over a distribution of scales is the metric of the slice with $e^{2\bar s}=\mathcal P(e^{2s})$. When the scale varies, this is neither the slice at the mean of $e^s$ nor the slice at the mean of $s$: for $e^s=1,3$ with equal weights, the three give $e^{2s}=5$, $4$ and $3$. *(Lengths $1$ and $3$ have mean $2$ and root mean square $\sqrt5$.)* *(Formal: the average as a slice, for finitely many scales with non-negative weights of total one, `average_of_slices_is_slice`; the three values, `three_slices`.)*

The three operations are:

- *Slicing* (restriction) evaluates the data on one slice or graph. It uses no weights.
- *Averaging* integrates the data against weights over the scale. It depends on the weights, and by I.10.T03 the average of the square of a scalar agrees with the square of its average only when the scalar does not vary over the support of the weights. An average may still be the value on some other slice (I.10.X01).
- *Normalization* divides by a total, as in $Q=R/r$ of chapter 9. It removes the overall factor and changes no ratio.

**I.10.P01 (Proposition; formal).** *(Proof: Appendix M.9.)* A measure on the scale of the form $\mu(ds)=Z^{-1}\rho\sqrt h\,ds$, with $0<Z=\int\rho\sqrt h\,ds<\infty$, is unchanged under a change of the coordinate of scale, with $\rho$ and the readout treated as scalars. An average taken with the bare $ds$ is not. For $h=(1+s)^2$, $\rho=1$ and the reading $s$ on $[0,1]$, the invariant average is $5/9$ against $1/2$ for uniform $ds$ (and $1/3$ for uniform $du$ in the coordinate $u$ with $s=u^2$). *(Formal: the invariance for every density and reading, without continuity, under every injective differentiable change of coordinate on a measurable set, `scale_measure_invariant_general`; for a continuous integrand, under an increasing change of coordinate, `scale_measure_invariant`, and a decreasing one, `scale_measure_invariant_decreasing`; the numbers, `scale_average_numbers`, and the first with the measure written as $\sqrt h\,ds$, `scale_average_invariant_value`, by `sqrt_scale_coefficient`.)*

### Isometry against deformation under a scale action

**I.10.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $F(r)=\sum_kr^kP_k$ be a scale action over an infinite field, with complementary projections, and $g_0$ a reference pairing. Then between the weight spaces $i$ and $j$ the transported pairing $F(r)^{\mathsf T}g_0F(r)$ is $r^{\,i+j}$ times the reference pairing. Hence every scale is an isometry of $g_0$ exactly when $g_0$ joins only weight spaces of opposite weights.

*(Formal: `pairing_scales`, `isometry_of_opposite_weights`, `opposite_weights_of_isometry`, `opposite_weights_of_isometry_on`.)*

Whether a change of scale *deforms* the measures or leaves them unchanged is thus decided by the relation of the pairing to the weights. A pairing that joins weights $i$ and $j$ with $i+j\neq0$ is rescaled; this is deformation. The pairing itself is a datum, and the question which pairing is physical is not decided here.

### The equations of chapter 10, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $d\Sigma^2=g_{ij}dx^idx^j+h\,ds^2$, $d\tau=N\,dt$ | the block class |
| $g_{\mathrm{eff}}=g+h\,pp^{\mathsf T}$ | a configuration at fixed time |
| mixed term $2\rho_t(\nabla\rho\cdot dx)\,dt$ | a configuration depending on time; the matrix model |
| $\mathcal P(G^2)-(\mathcal PG)^2=\sum_i\mu_i(G_i-\mathcal PG)^2$ | weights summing to one |
| $F(r)^{\mathsf T}g_0F(r)=g_0$ for all $r$ | exactly when $g_0$ joins only opposite weights |

### Conditions and open points of chapter 10

**Conditional results.** I.10.T02 holds in the positive matrix model. I.10.T04 holds for a scale action with complementary projections over an infinite field.

**Representability alone.** The block form of the metric is a class chosen for the statements.

**Missing steps.**
- The time-dependent pullback is formal in the matrix model only.

## A.11 Two spacetime geometries from one

**The two theories.** Their core forms are stated in the part *The deformation theory and its scale-dependent form*, which precedes chapter 10.



**Original forms used.** The definitions and premises of the two theories are used, each kept unchanged. The lift from the smaller description to the larger is a right inverse that is not unique, within the general metric class of the scale-dependent theory.

**Proven results taken from other chapters.** This chapter uses the local model with one temporal, three spatial and one scale direction, under its conditions (I.09.C01 to I.09.C03, I.09.T02); the descent of an action along a map (I.03.T02); the criterion for an evolution on a quotient (I.06.T05); and the pullback to a configuration (I.10.T01).

**Choices introduced in this chapter.** The chapter chooses the *block realization*: metric data $g_{ij}(t,x,s)$, a clock rate $N(t,x,s)$ and a coefficient $h(t,x,s)$ of the scale direction, with no cross terms between the scale and the other directions. It is one class of metrics; the theory does not require it.

**Notation.** $s$ is the coordinate of scale. A *slice* is a set $s=s_0$. A *configuration* is a function $s=f(t,x)$; its graph is the set of states actually occupied. $\mathcal P$ is the restriction to a slice or a graph and $\mathcal I$ a lift in the other direction.

### Three places for the scale

**I.11.D01 (Definitions).**

1. *Independent scale.* The scale is a coordinate of its own: the data $g$, $N$, $h$ depend on $(t,x,s)$. This is the scale-dependent description.
2. *Fixed slice.* The scale is held at a value $s_0$: the data are $g(t,x,s_0)$, $N(t,x,s_0)$.
3. *Configuration.* The scale is a function of place and time, $s=f(t,x)$; the data are read on the graph of $f$.

**I.11.T01 (Theorem; when the scale counts as an independent direction; formal).** *(Proof: Appendix M.9.)* In a complete real inner product space of readings (a Hilbert space, or finite dimension), let $K$ be the closed span of the responses already present and $b$ a candidate direction. The *gap* $\Delta=\lVert b-P_Kb\rVert^2$ equals $\langle b,\,b-P_Kb\rangle$, is non-negative, and vanishes exactly when $b$ lies in $K$.

*(Formal: `direction_gap`. In a complex Hilbert space, with $K$ a closed complex subspace, the same proof applies; by hand.)*

A positive gap thus indicates one further independent local direction; at zero gap the candidate lies in the closed linear span of the directions already present. The inner product is defined on the space of readings and carries no information about a signature.

### Reduction: from the larger description to the smaller

**I.11.T02 (Theorem; formal).** *(Proof: by substitution, as for I.10.T01.)* On the graph of a configuration at fixed time, where $ds=\partial_if\,dx^i$, the length $g_{ij}dx^idx^j+h\,ds^2$ is that of the *effective metric*

$$(g_{\mathrm{eff}})_{ij}=g_{ij}\big|_f+h\big|_f\,\partial_if\,\partial_jf,\qquad N_{\mathrm{eff}}=N\big|_f .$$

If $g$ is positive and $h\ge0$, so is $g_{\mathrm{eff}}$ (formal: `reduced_metric`).

*(Formal: `effective_metric_on_graph`, `reduced_metric`. The details and the case of a configuration that depends on time are in chapter 10.)*

Reduction is thus a map $\mathcal P$ from the data of the scale-dependent description to data of the deformation theory. In the block class, at fixed time, this map always exists. It discards the dependence on the scale away from the graph.

### Lift: from the smaller description to the larger

**I.11.T03 (Theorem, a right inverse that is not unique; formal).** *(Proof: Appendix M.9.)* For any prescribed positive metric $g_0$ and clock rate $N_0$ of the deformation theory, and any $a$, $b$, the lift

$$g(s)=e^{2b(s-s_0)}g_0,\qquad N(s)=e^{a(s-s_0)}N_0$$

returns $g_0$ and $N_0$ on the slice $s=s_0$. Two lifts with different $b$ differ on every other slice when $g_0\neq0$. More generally: let $q_0$ be the effective metric of the deformation theory on a configuration $s=f$ with gradient $p=\nabla f$, let $h_0>0$ be the coefficient of the scale direction, and suppose $g_*=q_0-h_0\,pp^{\mathsf T}$ is positive definite. For an invertible $S$ with $S^{\mathsf T}S=g_*$ and any smooth family of invertible matrices $E(\sigma)$ with $E(0)=1$, the data $g(s)=S^{\mathsf T}E(s-f)^{\mathsf T}E(s-f)S$, $h=h_0$, $N(s)=e^{a(s-f)}N_0$ reduce at $s=f$ to $q_0$ and $N_0$ by I.10.T01. Distinct families $E^{\mathsf T}E$ give distinct extensions, $S$ being invertible.

*(Formal: `right_inverse_of_lift` and `lifts_differ_off_the_slice` for the scalar form of the first lift; `lift_recovers_metric_any_root` for the general lift with any $S$, $S^{\mathsf T}S=g_*$, of which the first lift is the case $p=0$, $E(\sigma)=e^{b\sigma}I$; `lift_recovers_metric` for a symmetric root $S$; `distinct_families_distinct_lifts` for distinct families, and `lift_not_unique` for one pair of them, $E=1$ and $E^{\mathsf T}E=e^{\sigma}$.)*

Hence $\mathcal P\mathcal I=\mathrm{id}$: every pair $(g_0,N_0)$ of the deformation theory is the reduction of a state of the scale-dependent form. The lift is not determined: the deformation theory does not fix what happens off the slice. The construction does not place every lift in the matrix family of chapter 9, and it supplies no dynamics.

**I.11.T04 (Theorem, simultaneous realization; formal).** Let $(N_1,q_1)$ and $(N_2,q_2)$ be two positive clock rates and positive definite spatial metrics of the deformation theory on one domain of time and space, and let $s_1\ne s_2$. Then there is one set of data $(N,g,h)$ of the scale-dependent form whose reduction on the configuration $s=s_1$ is the first pair and on $s=s_2$ the second. No relation between the two pairs is required.

*Proof.* Put

$$w(s)=\frac{(s-s_1)^2}{(s-s_1)^2+(s-s_2)^2},\qquad N=(1-w)N_1+wN_2,\qquad g=(1-w)q_1+wq_2,\qquad h=1 .$$

The denominator is positive because $s_1\ne s_2$; $0\le w\le1$, $w(s_1)=0$ and $w(s_2)=1$. For a non-zero spatial vector $v$, $g(v,v)=(1-w)\,q_1(v,v)+w\,q_2(v,v)>0$, and $N>0$ in the same way. On a constant configuration the gradient of $f$ vanishes, so I.11.T02 gives $(N,g)$ at that value of $s$. ∎ *(Formal: `interpolation_weight`, `interpolation_positive`, `interpolation_slices`, for the clock rate; `interpolated_metric_positive`, for the metric at each point: symmetry, positivity on every non-zero vector, and the two slices; `effective_metric_on_graph` with gradient zero for the reduction.)*

The statement is: for every two prescribed pairs there is one set of data. It does not say that one set of data fixed beforehand realizes every pair. An explicit geometry for the kinematic and the gravitational branch of the deformation theory, constructed differently (one set of data, the slice $s=0$ and a graph over it), is given in II.03.T06 to II.03.T08.

### Existence, reduction and two-way equivalence

Existence, reduction and two-way equivalence are three statements of different strength.

1. *Existence.* There is one realization in which both descriptions are obtained from the same actions: the positive matrix realization of chapter 9, read on a configuration. The squared length of an increment of the matrix is chosen as $\mathrm{Tr}\,(dR)^2$; with $\rho=r_*e^s$ and orthonormal coordinates $x_i$ of the traceless part this is $\rho^2\big(|dx|^2+(x\cdot dx)^2/(1-|x|^2)+ds^2\big)$, a member of the block class with $g_{ij}=\rho^2\big(\delta_{ij}+x_ix_j/(1-|x|^2)\big)$ and $h=\rho^2$ on the positive definite interior (Appendix M.9, I.10.T02). This holds for the metric data, under the conditions of chapter 9; the direction of history is not in that realization (Appendix A.9 (Conditions and open points of chapter 9)).
2. *Reduction.* The map $\mathcal P$ exists, and a reduced evolution on its image exists exactly when the full evolution respects the fibres of $\mathcal P$ (I.06.T05; chapter 16).
3. *Two-way equivalence.* This requires more, namely three conditions: that $\mathcal P\mathcal I=\mathrm{id}$, that $\mathcal I\mathcal P\simeq\mathrm{id}$, and that the readout of the larger description factors through $\mathcal P$. In the second condition, equivalence allows only a redundancy that is declared unobservable.

**I.11.X01 (Counterexample; the lift is not an inverse; formal).** By I.11.T03 two different lifts have the same reduction. Hence $\mathcal I\mathcal P$ is not the identity on the data of the scale-dependent description, and the two descriptions are equivalent only if the difference of the lifts is unobservable, which is a further condition on the readings and on the dynamics. *(Formal: `lifts_differ_off_the_slice`, `right_inverse_of_lift`.)*

No two-way equivalence of the two theories is claimed.

### The equations of chapter 11, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| data $g(t,x,s)$, $N(t,x,s)$, $h(t,x,s)$ | the block class; $g$ positive, $h\ge0$ for the effective metric on a graph; $h>0$ for the line element with the scale direction to be positive on every non-zero increment |
| $(g_{\mathrm{eff}})_{ij}=g_{ij}\vert_f+h\vert_f\partial_if\partial_jf$, $N_{\mathrm{eff}}=N\vert_f$ | a configuration $s=f$ at fixed time |
| $g(s)=e^{2b(s-s_0)}g_0$, $N(s)=e^{a(s-s_0)}N_0$ | any $a$, $b$; a right inverse of the restriction to $s=s_0$ |
| $\mathcal P\mathcal I=\mathrm{id}$ | holds for every such lift |
| $\mathcal I\mathcal P\simeq\mathrm{id}$ | not implied; needed for two-way equivalence |

### Conditions and open points of chapter 11

**Conditional results.** The common realization exists, for the metric data and without the direction of history, under the conditions of chapter 9.

**Representability alone.** That the deformation theory can be *written* as a slice of the scale-dependent form does not make the two equivalent, and does not supply dynamics off the slice.

**Missing steps.**
- A two-way equivalence is not shown and is not claimed; the condition for it is named.
- The dynamics of the scale is not prescribed by the lift.

## A.12 Reciprocal transformations and the field equation

**Starting point.** The chapter uses the collinear transformations of the kinematics. The geometric dynamics has two inputs, which are named as such: the *null source law* and *conservation of the source*.

**Proven results taken from other chapters.** This chapter uses the one temporal and three spatial directions under their conditions (I.09.C01, I.09.C02); the effective metric and the clock rate on a configuration (I.10.T01), for the metric of I.12.D01; and composable evolution and its generator (I.06.T01, I.06.T04).

**Choices introduced in this chapter.** (i) *Reciprocity*: the transformation from the second description to the first is the reflection of the transformation from the first to the second, $J^{-1}=RJR$. (ii) *Closure*: the collinear transformations form a family closed under composition. (iii) The geometric dynamics takes a metric with its torsion-free connection as the effective geometry, the null source law, and conservation of the source. Each of these is a choice or an input. Alternatives are listed in Appendix A.12 (Conditions and open points of chapter 12).

**Standing rule.** The transformations are written by their matrix entries and by frequency and wave number. No velocity is taken as basic, and no universal bound of speed is asserted.

**Notation.** $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ maps the increments $(dt_1,dx_1)$ of one description to those of another. $K$ is the constant of a closed family. In a product with $J$, $R=\mathrm{diag}(1,-1)$ is the reflection. $(\omega,k)$ are frequency and wave number. $R_{ab}$, $R$ are the Ricci tensor and the scalar curvature of a metric $g_{ab}$; $T_{ab}$ is a source; $\kappa$ a coupling constant.

**Known results.** The derivation of a one-parameter family of kinematic maps from reciprocity and closure follows the route of von Ignatowsky (1910); the hyperbolic members are the transformations of Lorentz (1904) and Einstein (1905a). The route from horizons to a field equation is that of Jacobson (1995). The contracted identity of I.12.T04 is the contracted Bianchi identity, and the motion of a conserved pressureless source on geodesics (I.12.C05) is a standard consequence of conservation.

### Families of transformations

**I.12.C01 (Conditional theorem, under reciprocity and closure; formal).** *(Proof: Appendix M.9.)*

1. *Reciprocity.* If the inverse of $J$ is its reflection, $(RJR)\,J=1$ with $R=\mathrm{diag}(1,-1)$, then $(\det J)^2=1$. On the branch through the identity $\det J=1$ and $d=a$; where $a\ne0$, the ratio of the two readings of a clock at rest in the first description, $\varrho_t=a$, times the ratio of the two readings of a rod at rest there, taken at one instant of the second, $\varrho_x=\det J/a$, is one.
2. *Closure.* In a family of such maps with $\det J=1$ closed under composition, the equality of the diagonal entries of a product gives $b_2c_1=c_2b_1$. If some member has $c\neq0$, there is one constant $K$ with $b=Kc$ for every member.
3. The members are then $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$ with $a^2-Kc^2=1$, and they compose by $a_3=a_2a_1+Kc_2c_1$, $c_3=c_2a_1+a_2c_1$.

*(Formal: `reciprocity_gives_unit_product`, `closure_gives_K`, `collinear_group`, `reciprocity_gives_equal_diagonal`; the form of the members in (3), `collinear_member_form`.)*

**I.12.T01 (Theorem, the generator; formal).** For a one-parameter group of such maps, differentiable in the parameter, the generator $B$ satisfies $RBR=-B$ (differentiate $RJ(\eta)R=J(-\eta)$ at zero), which holds exactly when its diagonal vanishes: $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$. Then $B^2=pq\cdot I$.

*(Formal: `generator_form`, `generator_square`; $RJ(\eta)R=J(-\eta)$ and $RBR=-B$, `reflection_is_opposite_parameter`, `generator_odd_under_reflection`.)*

The relation $B^2=pq\cdot I$ is the second principle with $\mathcal L=0$, $\mathcal R=\mathrm{id}$ and the source $pq\cdot I$. The sign of $pq$ is a datum. It distinguishes three branches of the family:

| $pq$ | Branch | Members |
|---|---|---|
| positive | hyperbolic | $a=\cosh\eta$, $c=c_*\sinh\eta$ with $c_*=\sqrt{q/p}$, $K=1/c_*^2$ |
| zero | shear | $a=1$ |
| negative | circular | $a=\cos\theta$, not positive for all parameters |

The members of the hyperbolic branch are given in I.12.C02. The entries of the table for the shear and the circular branch follow from the exponential series of $B$. *(Formal: `shear_branch_members`, `circular_branch_members`, with $a=-1$ at $\theta=\pi$; that the group with the generator $B$ consists of the exponentials, `one_parameter_group_eq_exp`.)*

**I.12.C02 (Conditional theorem; the hyperbolic branch; formal).** *(Proof: Appendix M.9.)* For $p,q>0$ (for $p,q<0$ the family is the same with $\eta$ replaced by $-\eta$), with $\lambda=\sqrt{pq}$ and $c_*=\sqrt{q/p}$: $p/\lambda=1/c_*$ and $q/\lambda=c_*$, and the members are $J(\eta)=\begin{pmatrix}\cosh\eta&\sinh\eta/c_*\\c_*\sinh\eta&\cosh\eta\end{pmatrix}$ with $J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2)$. These are the Lorentz transformations along one direction, with $c_*$ in the place of the speed of light. *(Formal: `characteristic_constant`, `hyp_add`; $\exp(\eta B/\lambda)=J(\eta)$ by the matrix exponential, `hyperbolic_members_are_exponentials`, from `exp_neg_smul_mul_of_sq_eq_one`, `exp_smul_of_sq_eq_one`. That the group with the generator $B$ is that of the exponentials, `one_parameter_group_eq_exp`, and so has these members, `hyperbolic_group_members`; the case $p,q<0$, `hyperbolic_members_negative_entries`.)* All statements from here to the end of Appendix A.12 (Readings of clock and frequency) assume this sign of $pq$. The case $c=0$ for every member with some $b\ne0$ is not of the form of I.12.C01 (3); it is the second shear.

The constant $c_*$ is the *characteristic constant of this family*. It is one constant of the whole family by composition, and its value is that of any member with a non-zero parameter; closure alone selects no value. Nothing here says that two different families of actions have the same constant, and no common bound on rates is asserted.

### Readings of clock and frequency

**I.12.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* In the hyperbolic branch:

1. *Events.* $c_*^2\,dt'^2-dx'^2=c_*^2\,dt^2-dx^2$.
2. *Frequency and wave number*: the dual vector $(\omega,-k)$ transforms by the inverse transpose, and $\omega'^2-c_*^2k'^2=\omega^2-c_*^2k^2$. The phase is kept: $\omega'\,dt'-k'\,dx'=\omega\,dt-k\,dx$.

*(Formal: `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `hyperbolic_phase_kept`.)*

*Why these invariants.* The phase is kept because it is the pairing of an event increment with a dual vector, and a dual vector transforms by the inverse transpose of an invertible map of increments (core form C4 of the scale-dependent form). The quadratic invariants are then not chosen: they are what the closed family keeps.

**I.12.C03 (Conditional theorem, the matching condition; formal).** *(Proof: Appendix M.9.)* The ratio of two clock readings, $dt_2/dt_1$, and the ratio of two frequency readings, $\omega_2/\omega_1$, of one process, where the readings in the denominators are not zero (otherwise in the form $\omega_1dt_2=\omega_2dt_1$, with $dt_1\ne0$), agree for every direction of comparison and a parameter $\eta\ne0$ exactly when $k=\omega u/c_*^2$, with $u$ the rate of place of the process. *(Formal: `conservation_iff_matching`, `temporal_law_matched_modes`, `time_frequency_difference`; in the form $\omega_1dt_2=\omega_2dt_1$, with $\omega_1=0$ included, `matching_cross_multiplied`; in the same form with $dt_2$ and $\omega_2$ taken from the map and with unit vectors as directions of comparison, `matching_from_map_iff`, from `matching_readings_from_map`, `matching_unit_directions`; for the two ratios themselves, with denominators that are not zero, `matching_ratios_from_map_iff`, by `matching_ratio_form`.)*

So the conservation of the ratio of a time reading to a frequency reading of one process, $dt_2/\omega_2=dt_1/\omega_1$ for frequencies that are not zero, is a statement about *matched* processes; it is the temporal law of the deformation theory. It holds for a mode at rest and on a free branch with $\omega^2-c_*^2k^2$ constant, at its own rate of place; it is not a property of every pair of readings.

### Transport

**I.12.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* For frames $F_a$ at the labels of a discrete family, the transports $F_bF_a^{-1}$ compose, $(F_cF_b^{-1})(F_bF_a^{-1})=F_cF_a^{-1}$, and transports along two paths with the same first and last label agree. *(Formal: `transport_compose`, `transport_compatible`.)*

This is the two-way evolution of I.06.T01 read with the label as a scale or a place. It is exact for discrete labels; no limit is used.

### Effective geometry, sources, coupling, compatibility

**I.12.D01 (Definition; a selected realization).** The *effective geometry* is a metric $g_{ab}$ with its torsion-free metric connection (the Levi-Civita connection). On a configuration of scale that does not change in time it is formed from the clock rate and the spatial metric of I.10.T01,

$$g_{ab}\,dx^adx^b=(g_{\rm eff})_{ij}\,dx^idx^j-c_*^2N_{\rm eff}^2\,dt^2 ,$$

with the characteristic constant $c_*$ converting a reading of time into a length; that the two readings are joined in this way is part of the choice. The sign is opposite to that of the interval in I.12.T02, so that a history has a direction $u$ with $g(u,u)<0$. An example is the static family of II.03.T06; with the other sign this form is the $G_f$ of IV.01.T06. A *source* is a symmetric tensor $T_{ab}$. The *coupling* is a relation between the curvature of the geometry and the source.

**I.12.I01 (Input).** The *null source law*: $R_{ab}-\kappa T_{ab}=f\,g_{ab}$ for a function $f$. For a metric with one temporal direction this is equivalent to $R_{ab}k^ak^b=\kappa\,T_{ab}k^ak^b$ for every null direction $k$ at every point (II.03.T01), hence the name. A derivation from horizons to leading order, which is not given in this paper, supplies the origin of this law under further conditions of its own; here the law is taken as an input.

**I.12.I02 (Input).** *Conservation of the source* means that the divergence of $T_{ab}$ vanishes.

**I.12.T04 (Theorem, the contracted identity; formal in part).** *(Proof: Appendix M.7.)* For a metric of class $C^3$, of any signature and dimension, $\nabla_eR=2\nabla^aR_{ae}$. The proof rests on the existence, at each point, of coordinates in which the first derivatives of the metric vanish, and on the symmetry of third derivatives. *(Formal: `contracted_bianchi`, `second_bianchi_normal`, `contracted_bianchi_normal`, for the cyclic identity and the contraction; the existence of the coordinates, the expression of $\nabla_eR_{abcd}$ in them, and that contraction commutes with the covariant derivative are not formalized.)*

**I.12.C04 (Conditional theorem, compatibility; formal in part).** *(Proof: Appendix M.7.)* Given the null source law and the contracted identity, with $T$ symmetric and differentiable and $\kappa$ a non-zero constant: the source is conserved exactly when $2f-R$ has gradient zero. On a connected region $2f-R$ is then one constant, written $-2\Lambda$, and

$$R_{ab}-\tfrac12R\,g_{ab}+\Lambda\,g_{ab}=\kappa\,T_{ab} .$$

This has the form of Einstein's equation with a cosmological constant. The null source law already contains its trace-free part; the step to the constant by the contracted identity is known, and the derivation from a relation on horizons is of the kind given by Jacobson.

*(Formal: `conservation_iff_constant`, `constant_on_preconnected`, `field_equation`; that a vanishing gradient gives a locally constant function, `zero_gradient_locally_constant`. In `conservation_iff_constant` the rule $\nabla^a(h\,g_{ab})=\nabla_bh$ is a hypothesis; that it follows from the product rule and $\nabla g=0$ is, as algebra at a point, `contraction_of_scalar_times_metric`; that the covariant derivative has these two properties is by hand.)*

Either conservation of the source or constancy of $\Lambda$ may be assumed; the other then follows. The theory assumes conservation.

**I.12.C05 (Conditional theorem, motion of a pressureless source; formal in part).** *(Proof: Appendix M.9.)* For $T^{ab}=\mu u^au^b$ with differentiable $\mu$, $u$ and $g(u,u)=-1$, conservation holds exactly when the flux $\mu u$ is conserved and $\mu a=0$ with $a$ the acceleration of $u$. Where the density is not zero the lines of $u$ are geodesics. *(Formal: $g(u,a)=0$ from the normalization and the compatibility of the derivative along $u$ with $g$, which is a hypothesis, `normalized_velocity_orthogonal`; `dust_motion`, `dust_motion_iff`, from the identity $\nabla_a(\mu u^au^b)=(\nabla_a\mu u^a)u^b+\mu a^b$, which is proved by hand.)*

This result follows from conservation alone; the field equation adds nothing to it. It can be read as follows (this is an interpretation, not a consequence of the theorem): no gravitational force appears, and the motion is that of the source in the effective geometry. In the theory gravitation is treated as a phenomenon of the deformation of time and space, not as an independent force.

### The equations of chapter 12, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| members $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$, $a^2-Kc^2=1$ | reciprocity; closure; one direction; determinant one; some member with $c\ne0$ |
| $B^2=pq\,I$; three branches by the sign of $pq$ | a differentiable one-parameter group with reflection |
| $c_*=\sqrt{q/p}$ | the hyperbolic branch, $p,q>0$; a constant of the family |
| $\omega'^2-c_*^2k'^2=\omega^2-c_*^2k^2$; phase kept | the hyperbolic branch |
| $dt_2/\omega_2=dt_1/\omega_1$ | matched processes only: $k=\omega u/c_*^2$ |
| $R_{ab}-\tfrac12Rg_{ab}+\Lambda g_{ab}=\kappa T_{ab}$ | the null source law and conservation; a connected region |

**Data and uniqueness.** These belong to Paper II, chapter 3: the field equation is a system for the metric given a source, and its data and conditions of uniqueness are those of the realization. They are not treated at the level of the foundation.

### Conditions and open points of chapter 12

**Conditional results.** The conditional results are the form of a closed reciprocal family of determinant one with some member with $c\ne0$ (I.12.C01); the characteristic constant of the hyperbolic branch (I.12.C02); the matching condition for the conservation of the ratio of time to frequency (I.12.C03); the field equation with one constant, from the null source law and conservation (I.12.C04); and the geodesic motion of a pressureless source (I.12.C05).

**Representability alone.** The effective geometry is a selected realization (I.12.D01).

**Alternatives retained.**
- The shear and the circular branches of the generator remain admissible; which occurs is data (the sign of $pq$).
- A characteristic constant belongs to its family of actions. Whether two families share one is a matter of observation; none is imposed.
- The null source law is one source law. Other couplings between curvature and source are not excluded.
- A geometry that is not a metric with its torsion-free connection is not treated.

**Missing steps.**
- The null source law is not derived here. A route to it from horizons, to leading order and under further conditions, is in Paper II (II.03.C03).
- A body of finite size, a source with pressure, and the limit of a concentrated source are not treated.
- The existence of the coordinates used in the contracted identity, and the expression of $\nabla_eR_{abcd}$ in them, are not formalized.

## A.13 Statistical moments and fluctuations

**Original forms used.** We use the following vocabulary: an *evaluation* assigns to an object, in particular to a whole, a value; a *state* is a normalized evaluation. The second principle is used in its statistical realization (I.13.T03 below).

**Proven results taken from other chapters.** This chapter uses aggregation as a partial operation with a declared domain (I.03.D02), and the product realization of the second principle with the bridge (I.02.T02).

**Choices introduced in this chapter.** (i) A state is realized as a positive normalized linear functional on a unital complex algebra with an involution; for finitely many levels it is a list of weights $p_i$. (ii) The entropy functionals $-\sum p_i\ln p_i$ and $-\int\rho\ln\rho$ are *selected* representations of entropy. (iii) The rule that selects weights in Appendix A.13 (Aggregation, selection of weights, ensembles, exchange), the largest entropy at fixed mean energy, is a further rule; it does not follow from aggregation.

**Notation.** $\varphi$ is a state on an algebra $\mathfrak A$; $X_c=X-\varphi(X)I$; $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ the covariance. For levels $i$ with weights $w_i\ge0$: $p_i=w_i/Z$, $Z=\sum_kw_k$, $\langle Q\rangle=\sum_ip_iQ_i$.

**Known results.** The entropy functional and the weights selected by its maximum are those of Gibbs (1902) and Jaynes (1957); the inequality behind I.13.T05 is that of Gibbs and of Klein (1931); the statements on exchange rules in detailed balance are standard for master equations (Schnakenberg 1976).

### States, means, covariance

**I.13.D01 (Definition).** A *state* on a unital complex algebra with involution is a linear functional $\varphi$ with $\varphi(I)=1$ and $\varphi(X^*X)\ge0$. The *covariance* is $\Gamma(X,Y)=\varphi(X_c^*Y_c)$. For finitely many levels with non-negative weights $w_i$ of finite non-zero total, the state is $p_i=w_i/\sum_kw_k$ and $\langle Q\rangle=\sum_ip_iQ_i$. 

**I.13.T01 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. A state is Hermitian, $\varphi(X^*)=\overline{\varphi(X)}$; the form $\varphi(X^*Y)$ is Hermitian and positive semidefinite.
2. *Aggregation of the covariance.* For finite families, $\Gamma\big(\sum_iX_i,\sum_jY_j\big)=\sum_{i,j}\Gamma(X_i,Y_j)$, with no assumption of independence. Every matrix $[\Gamma(X_i,X_j)]$ is positive semidefinite.
3. *Variance of a mean.* If $\Gamma(X_i,X_j)=\sigma^2\delta_{ij}$, the mean of $N$ of them has variance $\sigma^2/N$. If all $X_i$ are the same element, the mean has variance $\Gamma(X,X)$ for every $N$: perfectly correlated copies with $\Gamma(X,X)\neq0$ do not concentrate.

*(Formal: `map_star`, `cov_sum_sum`, `gram_nonneg`, `cov_mean_orthogonal`, `cov_mean_identical`, `State.core`, `cov_conj`, `cov_self_im`.)*

**I.13.T02 (Theorem, the criterion of concentration; formal).** *(Proof: Appendix M.9.)* Let $C_N=\sum_{i,j<N}\Gamma(X_i,X_j)$ and $Z_N$ the centred mean of the first $N$ elements. Then $\varphi(Z_N^*Z_N)=C_N/N^2$, which tends to zero exactly when $C_N=o(N^2)$. *(Formal: `centred_mean_tendsto_iff`, `centred_mean_sq`, `centred_mean_sq_re`.)*

Concentration of a mean is thus a condition on correlations. Aggregation alone gives the identity of I.13.T01 (2); it gives neither independence nor concentration.

### The statistical realization of the second principle

**I.13.T03 (Theorem; formal).** For a state $\varphi$ and an element $X$, in formal power series in $t$, put $M(t)=\varphi(e^{tX})$, $\varphi_t(Y)=\varphi(Ye^{tX})/M(t)$ and $B=M'/M$. Then

$$B=\varphi_t(X),\qquad B'+B^2=\varphi_t(X^2),\qquad B'=\varphi_t(X^2)-\varphi_t(X)^2 .$$

*Proof.* Term by term in the series, $M'=\varphi(Xe^{tX})$ and $M''=\varphi(X^2e^{tX})$, so $B=M'/M=\varphi_t(X)$ and $M''/M=\varphi_t(X^2)$. By the bridge (I.02.T02) with $G=M$: $B'+B^2=M''/M$. ∎ *(Formal: `statistical_generation`, `derivative_tilt`.)*

This is the bridge of chapter 2 with the scalar generator $G=M$, $D=d/dt$ and $K=M''/M$: the logarithmic derivative of a generating function satisfies the second principle, and for a self-adjoint $X$ its rate is a variance. The variance and the square of the mean of a tilted state are the two terms of one relation. (Let $X$ be self-adjoint in a norm-closed algebra of bounded operators that contains the identity and all adjoints, and let $t$ be real. On the norm-closed commutative algebra generated by $X$ and the identity the tilted functional $Y\mapsto\varphi(Ye^{tX})/M(t)$ is a state and $B'$ its variance, because there $\varphi(Y^*Ye^{tX})=\varphi\big((Ye^{tX/2})^*Ye^{tX/2}\big)\ge0$ and $M(t)>0$; on the whole algebra it is only a normalized functional. This remark is by hand.)

### Domains

This section states the domains of sums, integrals and traces.

**I.13.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* On a set with a measure, let a *weight* be a non-negative measurable function $w$, and let the readings be measurable functions.

1. A weight defines a state, the normalized weight $w/Z$ with $Z=\int w$, exactly when it is integrable with $Z>0$.
2. A reading $Q$ has a mean in that state when $Qw$ is integrable; it has a variance when $Q^2w$ is integrable; two readings with variances have a covariance.
3. *A coordinate with a quadratic energy.* For Lebesgue measure on the line the weight $e^{-bx^2}$ is integrable exactly for $b>0$.
4. *A free coordinate.* For Lebesgue measure a non-zero constant weight on the line is not integrable; on a closed bounded box every continuous weight is.
5. *A state without a mean.* The weight $1/(1+x^2)$ is integrable on the line and the reading $x^2$ has no mean in it.

*(Formal: (1), `normalized_weight_state_iff`, `normalized_weight_integral`; (2), that for measurable readings with variances the means and the covariance exist, `covariance_exists_of_measurable`, from `correlation_integrable`; (3), `gaussian_weight_integrable_iff`; (4), `constant_weight_not_integrable`, `continuous_weight_integrable_on_box`, and for a box of any dimension `continuous_weight_integrable_on_closed_box`; (5), `mean_may_not_exist`.)*

**I.13.X01 (Example; the domain of an entropy; formal).** The entropy $-\int\rho\ln\rho$ of a normalized weight is subject to a condition of its own, namely that $\rho\ln\rho$ be integrable, which does not follow from the integrability of $\rho$: $\rho=1/(x\ln^2x)$ on $(0,1/e)$ has integral one and an entropy integral without finite value (with $u=-\ln x$ the integrals of $\rho$ and of $\rho\ln\rho$ are $\int_1^\infty u^{-2}du=1$ and $\int_1^\infty(u-2\ln u)\,u^{-2}du=\infty$). Its value is relative to the measure chosen: the uniform density on a box of length $L$ has entropy $\ln L$, which changes with the unit of length and is negative for $L<1$. *(Formal: the first example, that $\rho$ is positive with integral one on $(0,1/e)$ and that $\rho\ln\rho$ is not integrable there, `density_without_finite_entropy`, proved in the variable $x$, the substitution $u=-\ln x$ being the written calculation; the uniform density, `entropy_uniform_box`.)*

For sums over levels the condition is convergence. For $\beta>0$ and a mode with level spacing $\epsilon>0$ the sum over occupations converges; with spacing zero or negative it diverges. For infinitely many modes, each with $\epsilon_j>0$, the product of the one-mode sums is finite when the one-particle sum $\sum_je^{-\beta\epsilon_j}$ is (formal, for ratios bounded away from one), and only then (proved by hand, Appendix M.9). *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `infinite_modes_multipliable`.)*

**I.13.P01 (Proposition; formal in part).** *(Proof: Appendix M.9.)* *No trace for a free particle on the whole of space.* For one particle with $h_0=\epsilon+\kappa(-\Delta)^s$, $\kappa>0$, $s>0$, on the whole of $\mathbb R^d$, $d\ge1$, and $\beta>0$, the operator $e^{-\beta h_0}$ has no trace: in the frequency variables it is a multiplication operator without eigenvalues, and it is not compact. (This excludes the Gibbs state of the free particle on the whole of space, not states in general: every normalized wave still defines a state.) On a periodic box the trace is finite, and the quantity that has a limit as the box grows is the density per volume. The statement concerns this free operator only: for a harmonic oscillator on the whole of space the trace is finite, although confinement alone does not suffice (for $V=c\ln(1+\lvert x\rvert)$, $c>0$, there is no trace for $\beta\le d/c$). *(Formal: that the multiplication by $e^{-\beta(\epsilon+\kappa|k|^{2s})}$ has no eigenfunction, `boltzmann_multiplier_no_eigenfunction`, because its level sets are null, `boltzmann_multiplier_level_set_null`; from `multiplication_no_eigenfunction_of_null_levels` and `dispersion_level_set_null`. By hand: the Fourier transform, that the operator is not compact and has no trace, the periodic box, and the remarks on confined particles.)*

### Aggregation, selection of weights, ensembles, exchange

**Aggregation does not select the weights.** The identities of Appendix A.13 (States, means, covariance) hold for every state. Which state describes a system is a further question. The following theorem gives one rule that selects it.

**I.13.T05 (Theorem; formal).** Among strictly positive weights $q$ on finitely many levels with total one and a given mean energy, the Gibbs weights $p_i\propto e^{-\beta E_i}$ with that mean have the largest entropy $-\sum_iq_i\ln q_i$, and they are the only maximizer. Gibbs weights with a prescribed mean exist, with one $\beta$, exactly when the mean lies strictly between the least and the greatest level (the levels not all equal). (The mean $U(\beta)$ decreases strictly, $U'=-\mathrm{Var}(E)<0$, from the greatest level as $\beta\to-\infty$ to the least as $\beta\to+\infty$.) The same inequality shows, for $T=1/\beta>0$, that among all states the Gibbs state minimizes the free energy $\sum_ip_iE_i+T\sum_ip_i\ln p_i$, whose value there is $-T\ln Z$ (by substitution).

*Proof.* For $p_i>0$ and $q_i\ge0$ with equal totals (with $0\ln0=0$), $\sum_iq_i(\ln q_i-\ln p_i)\ge0$ with equality only for $q=p$; insert $\ln p_i=-\beta E_i-\ln Z$ and the equality of the mean energies. ∎ *(Formal: `gibbs_maximizes_entropy`, `gibbs_maximizer_unique`, `gibbs_minimizes_general`; the maximum among weights with zeros, `reservoir_gibbs_inequality`; `mean_energy_strictAnti`, `beta_of_mean_energy`, `finite_levels_assembled`; the value $-T\ln Z$, `gibbs_free_energy_at_weights`; uniqueness among weights with zeros, `gibbs_maximizer_unique_with_zeros`; one $\beta$ for every mean strictly between the least and the greatest level, `existsUnique_beta_of_mean_energy`; that the mean of Gibbs weights lies strictly between these levels, `mean_energy_strictly_between`, and has them as its limits, `mean_energy_tendsto_least`, `mean_energy_tendsto_greatest`.)*

The rule of the largest entropy at fixed mean is an input of this selection. Elsewhere in the paper a rule of largest entropy is used only in I.17.C02, where it is named, and where equilibrium weights are used they are named as such.

**I.13.T06 (Theorem; formal).** For finitely many levels with $Z(\beta)=\sum_ie^{-\beta E_i}$: $Z'=-\sum_iE_ie^{-\beta E_i}$, the mean energy is $U=-(\ln Z)'$, and $U'=-(\langle E^2\rangle-\langle E\rangle^2)$. *(Formal: `partition_deriv`, `mean_energy_from_log_partition`, `variance_from_mean_energy`, `moment_deriv`, `finite_levels_assembled`, `log_partition_second_derivative`.)*

This is I.13.T03 for the energy and the parameter $-\beta$.

**Ensembles and rules of exchange** are again separate. An ensemble fixes what is exchanged with a reservoir: energy, or energy and quanta. A rule of exchange specifies how it is exchanged. For the models used here the following holds.

**I.13.C01 (Conditional theorem; formal).** *(Proof: Appendix M.9.)* Let a system with finitely many levels exchange energy with a reservoir by jumps whose rates, constant in time, satisfy detailed balance relative to the Gibbs weights at the reservoir's $\beta$, all rates being positive. Then the Gibbs weights are stationary (for each pair of levels the two opposite jumps balance), and, with $S=-\sum_ip_i\ln p_i$, $\dot S-\beta\dot Q\ge0$ along every solution with positive weights (with all rates positive, a solution that starts from non-negative weights with total one has positive weights for every $t>0$), with equality exactly at the Gibbs weights; here $\dot Q=\sum_i\dot p_iE_i$ is the heat taken up by the system per unit time. With rates that leave a level isolated there are further points of equality. If system and reservoir take a joint step with a symmetric kernel that keeps the total energy and the total number, the reservoir being in the weights proportional to $e^{-\beta(E_R-\mu N_R)}$ and uncorrelated with the system before the step, the kernel of the system is in detailed balance for the weights $e^{-\beta(E-\mu N)}$.

*(Formal: `entropy_production_nonneg`, `reduced_kernel_detailed_balance`, `entropy_production_eq_zero_iff`, `reduced_kernel_grand_balance`; the balance along a solution, `entropy_heat_balance_rate`, `entropy_heat_balance_nonneg`, from `entropy_rate` and `split`, with the form of the sum displayed in the proof, `entropy_production_displayed_form`; the Gibbs weights, `gibbs_ratio`, `gibbs_weights_brackets_vanish`, `production_zero_iff_gibbs`; the logarithmic form of the balance, in which these declarations take it, `detailed_balance_log_form`; the bound from below for one weight, `positivity_kept_forward`; that the weights stay non-negative and are positive for $t>0$, `weights_stay_nonneg`, `weights_positive_after_start`; the case of an isolated level, `isolated_level_further_equality`.)*

Detailed balance is the condition here; irreversibility is its consequence in the model, and the statement that the entropy of the reservoir changes by $-\beta\dot Q$ is an identification that is introduced as an assumption. The processes themselves belong to Paper II, chapters 8 and 10, and Paper III, chapters 8 and 9.

### The equations of chapter 13, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $p_i=w_i/\sum_kw_k$; $\langle Q\rangle=\sum_ip_iQ_i$ | non-negative weights with finite non-zero total |
| $\rho=w/\int w$ | $w$ integrable with non-zero integral |
| $\Gamma(\sum X_i,\sum Y_j)=\sum\Gamma(X_i,Y_j)$ | every state; no independence assumed |
| $-\sum p_i\ln p_i$, with $0\ln0=0$, the limit of $x\ln x$ as $x$ tends to zero (the derivative of the term is unbounded there) | finitely many levels; for infinitely many, convergence |
| $-\int\rho\ln\rho$ | $\rho\ln\rho$ integrable; the value is relative to the measure |
| the trace of $e^{-\beta H}$ | finite dimension; in infinite dimension when $H$ has a complete orthonormal system of eigenvectors and the sum of $e^{-\beta E}$ over it converges; none for a free particle on the whole of space |
| Gibbs weights | the selection rule of I.13.T05, or detailed balance with a reservoir (I.13.C01) |

### Conditions and open points of chapter 13

**Conditional results.** Gibbs weights are selected by the largest entropy at fixed mean (I.13.T05); they are the stationary weights when the rates are positive and in detailed balance relative to them (I.13.C01). Neither condition is derived here.

**Representability alone.** The entropy functionals are selected representations. That a system is described by a state of the Gibbs form is not a consequence of aggregation.

**Missing steps.**
- Phase spaces of many coordinates are not treated beyond the examples.
- The statement that a free particle on the whole of space has no trace is proved by hand, apart from the absence of eigenfunctions (I.13.P01).
- Equilibrium and irreversibility are not derived at the level of the foundation; they appear in models, each with its condition.

## A.14 Amplitudes and joint quantum numbers

**Original forms used.** An *abstract quantum characteristic* of a quantum structure is a discrete spectral label, a continuous spectral parameter, a representation label or an invariant. Such labels need not belong to particles alone: they may characterize general abstract objects, fields and structures of action. Note that $Q u=q u$ covers eigenvectors only.

**Proven results taken from other chapters.** This chapter uses states and covariance (I.13.D01, I.13.T01), readings (I.01.D04, I.08.D01), and the preservation of a solution set by commuting maps (I.04.T02).

**Choices introduced in this chapter.** The algebra and the state are a selected realization; they are not derived from the two principles. Propositions on joint labels are proved in finite dimension; beyond it the spectral theorem is cited. An amplitude is defined here as an inner product of two vectors of the space of a state.

**Notation.** $\varphi$ is a state on an algebra $\mathfrak A$ with involution, $\mathcal H_\varphi$ its space, $[x]$ the class of $x$, and $\Omega=[1]$. $P_i$, $Q_j$ are projections. $E(B)$ is the spectral projection of a set $B$ of values.

**Known results.** The construction of an inner product space from a state is that of Gelfand and Naimark (1943) and Segal (1947). The spectral theorem and the unitary group of a self-adjoint operator are cited from Teschl (2009); that every strongly continuous unitary group has a self-adjoint generator is the theorem of Stone (1932), and the direct statement used here is in Teschl (2009). The decomposition into blocks and Schur's lemma are in Lang (2002).

### The inner product space of a state; amplitudes

**I.14.T01 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $\varphi$ be a state on a unital complex algebra with involution; no norm is assumed. There are a complete complex inner product space $\mathcal H_\varphi$ and a linear map $x\mapsto[x]$ of the algebra into it such that

1. $\langle[x],[y]\rangle=\varphi(x^*y)$;
2. with $\Omega=[1]$: $\lVert\Omega\rVert=1$ and $\varphi(a)=\langle\Omega,[a]\rangle$;
3. the classes $[x]$ are dense;
4. $\langle[x],[ay]\rangle=\langle[a^*x],[y]\rangle$.

*(Formal: `mean_eq_inner`, `inner_toHilbert`, `norm_omega`, `denseRange_toHilbert`, `inner_mul_left`, with the statements of the same module.)*

A state thus determines its own inner product, and no Hilbert space is postulated beforehand. Amplitudes and operator domains are therefore defined before composition.

**I.14.D01 (Definition).** An *amplitude* is an inner product $\langle u,v\rangle$ of two vectors of that space.

### Labels and readings

**I.14.D02 (Definition).** A *label* distinguishes reproducibly readable sectors of a specified compatible family of actions. It may be a discrete spectral label, a continuous spectral parameter, a representation label or an invariant. A *reading* is a map $q_a=O_a(G,J)$ on the solutions of a relation (I.08.D01).

In finite dimension a label is a value attached to the range of a projection, and the mean $\mathrm{Tr}(\rho A)$ is one reading. The two are different in kind: a label names a sector, whereas a reading assigns a number to every state, including states that lie in no single sector.

### Joint labels of commuting operators

**I.14.T02 (Theorem; formal).** Let $A=\sum_ia_iP_i$ and $B=\sum_jb_jQ_j$ with the $a_i$ pairwise distinct, the $b_j$ pairwise distinct, and each family of projections satisfying $P_iP_{i'}=\delta_{ii'}P_i$ and $\sum_iP_i=1$.

1. Every $P_i$ commutes with every $Q_j$ exactly when $A$ and $B$ commute.
2. In that case the products $P_iQ_j$ are projections, annihilate one another and add to the identity; on the range of $P_iQ_j$ the operators have the values $a_i$ and $b_j$.

A *joint label* is a pair $(a_i,b_j)$ with $P_iQ_j\neq0$; the rank of $P_iQ_j$ is its *degeneracy*.

*Proof.* (1) Each $P_i$ is a polynomial in $A$, the Lagrange polynomial at $a_i$, and each $Q_j$ one in $B$; polynomials in commuting operators commute. Conversely, $A$ and $B$ are linear combinations of the projections. (2) $P_iQ_jP_{i'}Q_{j'}=P_iP_{i'}Q_jQ_{j'}$, and $\sum_{ij}P_iQ_j=1$; on the range of $P_iQ_j$, $A=a_i$ and $B=b_j$. ∎ *(Formal: `joint_projection_idem`, `joint_projection_orthogonal`, `joint_projection_sum`, `joint_projection_reads_first`, `joint_projection_reads_second`, with the commutation of the projections as hypothesis; that hypothesis is (1), `projections_commute_iff_operators_commute`, from `commutes_with_projections`.)*

**I.14.T03 (Theorem; formal).** For self-adjoint commuting $A$, $B$ as above and a state $\rho$:

1. *Dependence on the weights.* The weights $w_{ij}=\mathrm{Tr}(\rho P_iQ_j)$ are non-negative and add to one, and for every polynomial $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)\,w_{ij}$. The mean of such a polynomial depends on the state only through the weights of the joint labels.
2. *Sharp readings.* A state carried by one joint projection reads $a_i$ and $b_j$ without spread.
3. *Selection rule.* An operator $T$ commuting with $A$ and $B$ satisfies $(P_iQ_j)\,T\,(P_{i'}Q_{j'})=0$ for different joint labels.
4. *Conservation.* An evolution $\rho\mapsto U\rho U^{-1}$ with $U$ commuting with $A$ and $B$ keeps every weight $w_{ij}$.
5. *Completeness.* The family is complete when every non-zero $P_iQ_j$ has rank one; then the joint label names the state up to a phase.

*Proof.* (1) Insert $1=\sum_{ij}P_iQ_j$; $\mathrm{Tr}(\rho P)\ge0$ for a projection $P$ and a state $\rho$. (2) In such a state one weight equals one and the others vanish. (3) $T$ commutes with the polynomials $P_i$, $Q_j$, so $P_iQ_jTP_{i'}Q_{j'}=TP_iQ_jP_{i'}Q_{j'}=0$. (4) $\mathrm{Tr}(U\rho U^{-1}P_iQ_j)=\mathrm{Tr}(\rho\,U^{-1}P_iQ_jU)$. (5) Two unit vectors of a range of dimension one differ by a phase. ∎ *(Formal: `joint_projection_reads_product`, `sharp_reading`, `joint_selection_rule`, `selection_rule`, `joint_weight_conserved`, `label_kept`, `complete_label_names_state_up_to_phase`, `sector_weights_determine_expectation`, `joint_projection_reads_first`, `joint_projection_reads_second`, `outcome_weight_nonneg`; the step from commutation with $A$, $B$ to commutation with the projections, `commutes_with_projections`. That the weights add to one, `joint_weights_sum`; a general polynomial, `joint_weights_read_polynomials`; the absence of spread, `sharp_reading_no_spread`; that an operator commuting with every $P_i$ and $Q_j$ commutes with $P_iQ_j$ (used in (4)), `commutes_with_joint_projection`; that $P_iQ_j$ is self-adjoint (used in (1)), `joint_projection_selfadjoint`; that a vector has the values $a_i$, $b_j$ exactly when $P_iQ_j$ leaves it unchanged, `joint_eigenspace_is_range`, so that `complete_label_names_state_up_to_phase` applies in (5) to the operator $P_iQ_j$ with the value one, whose eigenspace is the range of $P_iQ_j$ (`joint_projection_idem`).)*

**I.14.X01 (Counterexample; formal).** *(Proof: Appendix M.9.)* If $A$ and $B$ do not commute, the joint labels do not resolve the whole space. Common eigenvectors may still exist on a proper subspace; for the two readings of one two-component system along directions that are neither parallel nor opposite there are none. *(Formal: that maps whose common eigenvectors span the space commute, `commute_of_common_eigenvectors_span`; the shared eigenvector, `noncommuting_with_joint_label`; the two directions, `no_common_eigenvector_of_directions`.)*

### Continuous and mixed spectra

**I.14.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* On the square-integrable functions of the line, the operator of multiplication by the coordinate has no non-zero eigenvector. What is read is a set of values. For a unit vector $\psi$ the weight of a measurable set $B$ is $\int_B\lvert\psi\rvert^2$; it is additive over disjoint measurable sets and equals one for the whole line, and every single value has weight zero.

*(Formal: `multiplication_no_eigenfunction`, `multiplication_ae`; the weights of measurable sets, `weights_of_sets`.)*

This makes precise the remark that $Qu=qu$ covers eigenvectors only.

**I.14.X02 (Example, a mixed spectrum; formal in part).** The operator of multiplication by $\min(x,0)$ has the value zero with the weight $\int_{x>0}\lvert\psi\rvert^2$; this value has eigenvectors, and its multiplicity is infinite. Below zero the values are continuous. *(Formal, the eigenfunctions of the value zero and that no other value has one: `min_zero_eigenfunction`, `min_zero_eigen_support`, `min_zero_no_other_value`; infinitely many eigenfunctions of the value zero, linearly independent as functions, `min_zero_infinite_multiplicity`, and as elements of the space, where functions equal almost everywhere are identified, `min_zero_multiplicity_in_L2`; the weight $\int_{x>0}\lvert\psi\rvert^2$ as that of the projection on the closed span of the eigenvectors, `min_zero_weight_of_level_zero`. By hand, from the cited spectral theorem I.14.K01: that this is the spectral projection of the value zero, and the continuous values.)*

**I.14.K01 (Known result; cited).** A self-adjoint operator has a projection $E(B)$ for every measurable set $B$ of values. The weight of $B$ in the state $\psi$ is $\lVert E(B)\psi\rVert^2$; it is additive over disjoint sets and equals one for the whole line. A single value $\lambda$ has eigenvectors exactly when $E(\{\lambda\})\neq0$, and its multiplicity is the rank of that projection. *(The spectral theorem: Teschl (2009), Theorem 3.7.)* For two self-adjoint operators that commute strongly there is one projection-valued measure on the plane; the weights of measurable sets of joint values and the calculus of bounded functions are those of I.14.T03 with sums replaced by integrals; expectations of unbounded functions need integrability, and multiplicity in a continuous spectrum needs a separate theorem. *(Cited; not proved here.)*

**I.14.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* For a unit vector $\psi$ and a self-adjoint energy, with $K$ the closed span of the eigenvectors and $P_K$ its projection: the weight on levels is $\lVert P_K\psi\rVert^2$; the state is of *pure point* type when it is one, *continuous* when it is zero, *mixed* otherwise. An energy is of pure point type when the orthogonal complement of $K$ is zero, of continuous type when $K$ is zero, and mixed otherwise; equivalently, when every unit vector has weight one, when every one has weight zero, or when some unit vector has a weight strictly between. A scale action that commutes with the energy leaves the type open: on one space on which the scale action is a multiple of the identity there are energies of all three types.

*(Formal: the three criteria for $K$ the closed span of the eigenvectors of an operator with any domain, `energy_type_criteria`; for a closed subspace, `mixed_iff_partial_weight`, `all_weight_iff`, `no_weight_iff`; `atomic_weights_le` for an operator defined on the whole space. Of the last statement: `zero_energy_pure_point`, `scalar_scale_action_commutes`; for the multiplications by $x$ and by $\min(x,0)$ on the square-integrable functions of the line, with their domains (`multiplicationDomain`, `multiplicationOperator`), that the first is of continuous type, `multiplication_by_coordinate_continuous_type`, from `no_eigenvector_continuous_type`, and the second of mixed type, `multiplication_by_min_zero_mixed_type`; that the multiplication by any real measurable function, with this domain (`multiplicationPMap`), is densely defined and self-adjoint, `multiplication_domain_dense`, `multiplication_isSelfAdjoint`, and so are the three energies, `coordinate_and_min_zero_multiplications_selfAdjoint`.)*

### Symmetry and labels of representations

**I.14.K02 (Known result; cited).** Let a family of operators on a complex space of finite dimension be closed under adjoints. Then the space is the orthogonal sum of isotypic blocks $V_\lambda\otimes M_\lambda$, one for each class $\lambda$ of irreducible action that occurs. The *label of a representation* is the class $\lambda$; $\dim V_\lambda$ is the size of the carrier and $\dim M_\lambda$ the multiplicity. The family acts on $V_\lambda$, and the operators commuting with the family act on $M_\lambda$ alone. *(The decomposition of a completely reducible action and Schur's lemma; cited, not proved here.)*

**I.14.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* If $P$ is a projection commuting with every operator of a family and $CP=cP$, then every operator of the family maps the range of $P$ into itself and $C$ keeps the value $c$ there. The value $c$ labels the whole range of $P$, of whatever dimension; for $P$ the projection on an isotypic block this is the whole block. *(Formal: `label_of_block`.)*

**I.14.X03 (Example; formal in part).** *(Proof: Appendix M.9.)* The value of an invariant is a label of the representation only as far as it separates the blocks, and an invariant built from the action itself, such as the quadratic invariant, never separates the copies inside one block. For three two-component systems the quadratic invariant has the value $\tfrac{15}{4}$ on a block of dimension four and $\tfrac34$ on a block of dimension four made of two copies; a further operator that commutes with the whole action separates the two copies. *(Formal: the first sentence, for a block $V\otimes M$ of finite dimension on which the action is by operators $A\otimes1$, `built_from_action_acts_on_carrier`, `invariant_does_not_separate_copies`; $s_i\cdot s_j=\tfrac12P_{ij}-\tfrac14$, `spin_product_is_exchange`, and the invariant of three systems (`siteSpin`, `totalSpin`), `total_spin_square_is_quadInv`; the two values, `quadInv_symmetric`, `quadInv_mixed`; that every permutation of the systems commutes with the whole action, `total_spin_commutes_with_permutations`, and with the invariant, `exchange_commutes_with_quadInv`; that where the invariant is $\tfrac34$ the block is the direct sum of the parts on which one exchange is $1$ and $-1$, each kept by the action and not zero, `mixed_block_is_two_copies`, `exchange_separates_copies`; the dimension four of the two blocks (`invariantBlock`), `symmetric_block_dimension`, `mixed_block_dimension`, confirmed also by program; the dimension two of each part (`mixedPart`), `mixed_part_plus_dimension`, `mixed_part_minus_dimension`; that the two parts carry the same action, `copies_carry_same_action`; that no line in the block with the value $\tfrac34$ is kept by the action, `no_line_kept_in_mixed_block`. By hand: that each part, having dimension two, is therefore irreducible, and that the action on the block with the value $\tfrac{15}4$ is irreducible.)*

### Foundations for composition, many bodies, fields and exchange

The following foundations are named here and developed where they are used.

- *Composition.* For two systems the product space, the additive generator on it, and the restriction to a subsystem are the subject of chapter 15. If $Q_1u=q_1u$ and $Q_2v=q_2v$ then $(Q_1\otimes I+I\otimes Q_2)(u\otimes v)=(q_1+q_2)\,u\otimes v$.
- *Exchange.* A state of $n$ identical systems is a function of $n$ labels. If it changes sign under the exchange of two arguments it vanishes whenever those labels are equal: in the antisymmetric sector no mode is occupied twice. In the symmetric sector there is no such restriction. Which sector holds is a choice between the two and is not derived here; sectors other than these two are not considered. *(Formal: `exchange_sector`.)*
- *Operators of the two sectors.* The lowering and raising operators of one mode satisfy $[a,a^\dagger]=1$ in the symmetric sector, and for two modes of the antisymmetric sector the anticommutation relations hold. *(Formal: `ccr_same`, `car_two_modes`.)*
- *Fields.* A field of operators is an indexed family (chapter 7) of such operators; its domains are those of the realizations (Paper III, chapters 6, 7 and 10).

### The equations of chapter 14, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$ | any state on an algebra with involution |
| $Qu=qu$ | eigenvectors only; a continuous label has none |
| weight of a set $B$: $\lVert E(B)\psi\rVert^2$ | a self-adjoint operator (cited spectral theorem) |
| joint labels $(a_i,b_j)$ with $P_iQ_j\ne0$ | commuting diagonalizable operators with distinct values; finite dimension |
| $\langle p(A,B)\rangle=\sum_{ij}p(a_i,b_j)w_{ij}$ | self-adjoint commuting $A$, $B$; a state $\rho$ |
| $(P_iQ_j)T(P_{i'}Q_{j'})=0$ for different labels | $T$ commuting with $A$ and $B$ |

### Conditions and open points of chapter 14

**Conditional results.** The statements on joint labels hold in finite dimension. Beyond it they rest on the cited spectral theorem (I.14.K01). The decomposition into blocks is the cited I.14.K02.

**Representability alone.** The choice of the algebra and of the state is a selected realization. Nothing here derives that a physical system is described by a state on an algebra of operators.

**Missing steps.**
- Joint continuous spectra are cited only.
- Operator domains are specified in the realizations (Paper III, chapters 2 and 7), not here.
- Which of the two sectors of exchange holds is a choice and is not derived.
- Which quantum labels of matter, of spacetime and of their coupling exist, and how many are independent, are not fixed in advance by the theory and are not determined here.

## A.15 Outcome weights and the change of state

**Original forms used.** Events are represented by self-adjoint idempotents, or by effects; probabilities are additive on orthogonal alternatives and independent of the context. This is an input of the theory and is not derived. In the trace realization chosen below, additivity and independence of the context hold by the form $\mathrm{Tr}(\rho E)$ of the weights; what remains as an input there is the reading of a weight as a probability (I.15.I01).

**Proven results taken from other chapters.** This chapter uses the definition of a state as a positive normalized functional (I.13.D01, I.13.T01), the inner product space of a state (I.14.T01), and the absence of a trace for a free particle on the whole of space (I.13.P01).

**Choices introduced in this chapter.** The chapter chooses the trace realization in finite dimension: a state is a positive semidefinite matrix $\rho$ of trace one, and $\omega(Q)=\mathrm{Tr}(\rho Q)$. All theorems of this chapter are stated in finite dimension, except I.15.T06, which is for a state on a unital complex algebra with an involution (I.13.D01).

**Notation.** $\omega$ is a positive normalized functional; $\rho$ its density matrix. $E_j$ are effects, $P_a$ projections, $K_a$ the operators of an operation. $\mathrm{tr}_2$ is the partial trace over the second factor of a product.

**Known results.** The correspondence of weights and frequencies is that of Born (1926); the argument of I.15.T02, by an operator of relative frequency on many copies, is that of Finkelstein (1963) and Hartle (1968), and the statement is not claimed as new; the characterization of the projection update by conditions on operations (I.15.C01) is close to results of the literature on measurement, for example Herbut (1969), and is likewise not claimed as new; the projection update is that of Lüders (1951), which for non-degenerate outcomes agrees with that of von Neumann (1932); operations are treated in Kraus (1983). The bound for commuting readings is that of Clauser et al. (1969), after Bell (1964), and the bound $2\sqrt2$ is that of Cirel'son (1980); the criterion of the partial transpose is due to Peres (1996) and Horodecki et al. (1996).

### Weights of outcomes

**I.15.D01 (Definition).** An *effect* is a positive semidefinite self-adjoint matrix $E$; in a complete family each effect is at most the identity. In the trace realization $\omega(Q)=\mathrm{Tr}(\rho Q)$, and the weight of an effect $E_j$ is $p_j=\omega(E_j)$. A family of effects is *complete* when $\sum_jE_j=1$ (a resolution of the identity). *(Formal, that in a complete family each effect is at most the identity: `effect_le_one`.)*

**I.15.T01 (Theorem; formal).** *(Proof: Appendix M.9.)* For a state $\rho$ on a space of finite dimension:

1. *Positivity.* For an effect $E\ge0$, $\mathrm{Tr}(\rho E)\ge0$; with $E=B^\dagger B$ it equals $\mathrm{Tr}(B\rho B^\dagger)$.
2. *Normalization.* The weights of a complete family add to $\mathrm{Tr}\,\rho=1$.
3. Self-adjoint projections with $\sum_aP_a=1$ satisfy $P_bP_a=0$ for $b\neq a$; this is a consequence, not a further condition.

*(Formal: `effect_weight_nonneg`, `effect_weight_nonneg_general`, `outcome_weight_nonneg`, `outcome_weights_sum`, `complete_projections_orthogonal`, `effect_weight_cyclic`.)*

The three conditions are separate. Positivity uses $\rho\ge0$ and $E\ge0$. Normalization uses completeness and the trace of $\rho$. Neither uses any interpretation of the weights.

### The probability reading is an input

**I.15.I01 (Input).** That the weight $p_j$ of an effect of a complete family is read as a probability, that is, as the relative frequency of the outcome in repeated trials, is the correspondence of weight and probability. It is an input of the theory and is not part of I.15.T01.

Without this input the following can be stated.

**I.15.T02 (Theorem; formal).** Take $N$ copies of one normalized state $\psi$ and an outcome with projection $P$, $p=\lVert P\psi\rVert^2$. Let $F_N$ be the mean of the $N$ projections, each acting on one copy. Then

$$\big\lVert(F_N-p)\,\psi^{\otimes N}\big\rVert^2=\frac{p(1-p)}{N},$$

and the squared norm of the part of $\psi^{\otimes N}$ in which the frequency of the outcome differs from $p$ by more than $\delta>0$ is at most $p(1-p)/(N\delta^2)$. No reading of the weight as a probability is used.

*Proof.* The copies are independent, so the variance of the mean frequency is $p(1-p)/N$; the second statement is the inequality of Chebyshev. ∎

*(Formal: `frequency_mean_square`, `frequency_mean_square_div`, `wrong_frequency_weight`, for the sums; as norms in the product state, for every self-adjoint projection $P$, `frequency_deviation_norm` and `wrong_frequency_part_norm`, with $p=\lVert P\psi\rVert^2$, `projection_parts`, and with the parts of $\psi^{\otimes N}$ of definite frequency, `productVector_eq_sum_sectors`, `actOnCopy_sectorVector`; the same with the components written in an orthonormal basis in which $P$ is diagonal, `frequency_operator_norm_sq`, `wrong_frequency_part_norm_sq`.)*

For $0<p<1$ the part with a wrong frequency has, at fixed tolerance, a squared norm that tends to zero with $N$ and is in general not zero at finite $N$. What must still be assumed is therefore a rule for small weights, in the following asymptotic sense: for every fixed tolerance the frequency found lies within the tolerance of $p$ for all sufficiently large $N$, that is, the part with a wrong frequency, whose squared norm tends to zero, is not found in the limit. The rule is not assumed for every part of small weight, since each single sequence of outcomes also has a weight that tends to zero (for $0<p<1$), and one of them is found. For these preparations the assumption is the correspondence of weight and frequency in another form, and it is stronger than the rule for the weight zero. What is proved without it is the concentration of the weight; the input is separated from it and not removed. Moreover, the $N$ copies are prepared, not produced by the dynamics.

### The update after an outcome

**I.15.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $P_a$ be self-adjoint projections with $\sum_aP_a=1$.

1. Each $P_a\rho P_a$ is positive semidefinite with trace $\mathrm{Tr}(P_a\rho)$. So $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ is a state, where the weight is not zero.
2. A repetition of the same outcome changes nothing: $P_a\rho_aP_a=\rho_a$.
3. Another outcome is excluded: $P_b\rho_aP_b=0$ for $b\neq a$.
4. The mixture of the updates with their weights, $\sum_aP_a\rho P_a$, keeps positivity and trace; it is called the non-selective update.

*(Formal: `projection_update_posSemidef`, `normalized_update_state`, `projection_update_repeats`, `projection_update_excludes`, `nonselective_update_state`, `projection_update_trace`, `complete_projections_orthogonal`, `normalized_update_repeats_excludes`.)*

**I.15.C01 (Conditional theorem; on two conditions proposed here; formal).** An *operation* $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ keeps positive semidefiniteness for any matrices $K_a$, and keeps the trace when $\sum_aK_a^\dagger K_a=1$. Let an outcome with projection $P$ be described by such an operation. If its total weight is $\mathrm{Tr}(P\rho)$ for every state, and it leaves unchanged every state for which the outcome is certain (that is, $P\rho P=\rho$; formal with the two conditions asked of states only, `update_unique_of_states`), then it is $\rho\mapsto P\rho P$.

*Proof.* The weight condition for every state is $\sum_aK_a^\dagger K_a=P$. If $P=0$, every $K_a=0$ and the claim holds. Otherwise $K_a^\dagger K_a\le P$ and $K_a=K_aP$. A vector state $\psi$ in the range of $P$ is left unchanged, $\sum_aK_a\psi\psi^\dagger K_a^\dagger=\psi\psi^\dagger$, so each $K_a\psi$ is a multiple of $\psi$; a linear map that has every vector of a subspace as an eigenvector is a multiple of the identity there, so $K_aP=c_aP$, with $\sum_a|c_a|^2=1$ from the weight. ∎

This is the projection rule of Lüders, which agrees with that of von Neumann for projections of rank one. The second condition is close to the rule itself: it requires that an outcome which is certain change nothing.

*(Formal: `kraus_posSemidef`, `kraus_trace_preserved`, `weights_fix_effect`, `update_unique`.)*

The update is thus derived from two conditions on operations. For a projection of rank at least two, repeatability and exclusion alone do not single it out, since other operations with the same weights also have these properties; for rank one they do (exclusion puts the output in the range of the projection, which for rank one is the projection itself). *(These two remarks are by hand.)* The conditions of the result are the statement that the change after an outcome *is* an operation and the two conditions on it; they are proposed here and not derived.

### Restriction to a subsystem

**I.15.T05 (Theorem; formal).** *(Proof: Appendix M.9.)* With $(\mathrm{tr}_2\rho)_{ij}=\sum_k\rho_{(i,k),(j,k)}$:

1. *Local expectations are kept.* $\mathrm{Tr}\big((A\otimes1)\rho\big)=\mathrm{Tr}\big(A\,\mathrm{tr}_2\rho\big)$ for every operator $A$ on the first part.
2. $\mathrm{Tr}(\mathrm{tr}_2\rho)=\mathrm{Tr}\,\rho$, and the reduced matrix of a positive semidefinite matrix is positive semidefinite. The reduced matrix of a state is a state.
3. For a product, $\mathrm{tr}_2(A\otimes B)=\mathrm{Tr}(B)\,A$; the product of two states is a state.
4. The reduction of a joint unitary evolution of a product state is a state; it gives the reduced dynamics of a part in contact with another.

*(Formal: `partial_trace_local_expectation`, `partial_trace_trace`, `partial_trace_posSemidef`, `partialTrace_product`, `product_state`, `reduced_dynamics_state`.)*

Restriction is neither an update nor a reading of weights as probabilities: it uses no outcome and no interpretation.

**I.15.T06 (Theorem; formal).** *(Proof: Appendix M.9.)* *Product states have uncorrelated parts.* If $\varphi(X^*Y)=\overline{\varphi(X)}\,\varphi(Y)$ then $\Gamma(X,Y)=0$; in a product vector state, elements of the two parts have zero covariance. *Correlations of a composite can exceed the bound of classical models.* For self-adjoint $A_i$, $B_j$ with $A_i^2=B_j^2=I$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$: $C^2=4I-[A_1,A_2][B_1,B_2]$. $C$ is self-adjoint. If the $A_i$ commute, $C^2=4I$ and every state has $\lvert\varphi(C)\rvert\le2$, because $\varphi(C)^2\le\varphi(C^2)$. Without commutation, $\lvert\varphi(C)\rvert\le2\sqrt2$ for every state: the sum of squares $(\sqrt2A_1-(B_1+B_2))^2+(\sqrt2A_2-(B_1-B_2))^2=8-2\sqrt2\,C$ (formal: `two_pairs_sharp_identity`) has a non-negative mean, and so has the one with $-A_i$ in the place of $A_i$. In a $C^*$-algebra, moreover, $\lVert[A_1,A_2]\rVert\le2$ and $\lVert[B_1,B_2]\rVert\le2$ give $C^2\le8$. (Without self-adjointness the bound fails: for $A_1=A_2=\begin{pmatrix}1&4\\0&-1\end{pmatrix}$, $B_1=B_2=I$ and the state of the vector $(1,1)/\sqrt2$, $\varphi(C)=4$.) There is a state of two two-component systems with $\varphi(C)=14/5$: the vector $(e_0\otimes e_0+e_1\otimes e_1)/\sqrt2$ with $A_1=\sigma_z$, $A_2=\sigma_x$, $B_{1,2}=(4\sigma_z\pm3\sigma_x)/5$, for which $\varphi(A_1B_j)=4/5$ and $\varphi(A_2B_{1,2})=\pm3/5$. This is the inequality of Clauser, Horne, Shimony and Holt and its violation.

*(Formal: the first sentence, `cov_eq`; `prodState_cov`, `chsh_square`, `chsh_commuting`, `sq_mean_le`, `chsh_classical`; `chsh_selfAdjoint`; the bound $2\sqrt2$ in every state from the identity of the two squares, `state_selfAdjoint_im`, `chsh_expectation_le`, `chsh_quantum_bound`. In a $C^*$-algebra, the norms of the commutators, `commutator_norm_le_two`, and $C^2\le8$, `chsh_square_le_eight`; the value $14/5$, `chsh_value_fourteen_fifths`, and with the properties of the $A_i$ and $B_j$, `chsh_state_value_exceeds_two`. The separate values of $\varphi(A_iB_j)$, `chsh_separate_values`; the example without self-adjointness, `chsh_bound_fails_without_selfadjointness`.)*

**I.15.T07 (Theorem; formal).** *(Proof: Appendix M.9.)* *A criterion of entanglement.* A pure state of two parts with coefficients $\psi_{ij}$ is a product exactly when all its two-by-two minors vanish, $\psi_{ij}\psi_{kl}=\psi_{il}\psi_{kj}$. For mixed states there is a necessary condition: a sum of products of positive matrices remains positive under transposition of one part. *(Formal: `product_iff_minors`, `separable_partialTranspose`.)*

### The shared part of classical and quantum statistics

**I.15.T08 (Theorem; formal).** *(Proof: Appendix M.9.)* If $Q$ and $\rho$ are diagonal in one orthonormal basis, with entries $q_i$ and $p_i$, then $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$. *(Formal: `shared_basis_expectation`.)*

**I.15.X01 (Counterexample; formal).** For the state $\mathrm{diag}(1,0)$ and the quantity with rows $(0,1)$ and $(1,0)$, which do not commute: $\mathrm{Tr}(\rho Q^2)=\sum_ip_i(Q^2)_{ii}=1$, while $\sum_ip_iQ_{ii}^2=0$: the diagonal entries of $Q$ in the eigenbasis of the state cannot be used as its values. (The weights of the eigenvalues of $Q$ itself, $\mathrm{Tr}(\rho E_q)$ with $E_q$ the spectral projection of $Q$ at the value $q$, do give every function of $Q$.) *(Formal: `noncommuting_expectation_example`; the remark in parentheses for polynomial functions of $Q$, `spectral_weights_read_polynomials`, and for every function of $Q$, which on the finitely many values of $Q$ agrees with a polynomial, `spectral_weights_read_functions`.)*

With $U=\omega(H)$ one has $dU=(d\omega)(H)+\omega(dH)$: the change of the weights and the change of the energy structure are separate terms. Reading them as heat and work needs further conditions, which are those of Paper II, chapters 9 and 10.

### The equations of chapter 15, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\omega(Q)=\mathrm{Tr}(\rho Q)$ | $\rho\ge0$, $\mathrm{Tr}\,\rho=1$; finite dimension |
| $p_j=\omega(E_j)\ge0$, $\sum_jp_j=1$ | $E_j\ge0$, $\sum_jE_j=1$ |
| $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | only where $\mathrm{Tr}(P_a\rho)>0$ |
| $\rho\mapsto\sum_aK_a\rho K_a^\dagger$ keeps the trace | $\sum_aK_a^\dagger K_a=1$ |
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$ | a product of two spaces of finite dimension |
| $\mathrm{Tr}(\rho Q)=\sum_ip_iq_i$ | $\rho$ and $Q$ diagonal in one basis |

**Trace conditions.** In finite dimension every trace exists. In infinite dimension $e^{-\beta H}$ has a trace when $H$ has a complete orthonormal system of eigenvectors and the sum of $e^{-\beta E}$ over it converges; for a free particle on the whole of space it has none (I.13.P01). The Gibbs state of that particle is then not given by a density matrix, whereas other states, such as a normalized wave, are.

### Conditions and open points of chapter 15

**Conditional results.** The update is singled out under two conditions on operations (I.15.C01). Frequencies in repeated preparation follow from the product structure together with a rule for small weights (I.15.T02).

**Representability alone.** The trace realization represents a positive normalized functional in finite dimension. That weights are probabilities is an input (I.15.I01).

**Missing steps.**
- All statements are for finite dimension, apart from I.15.T06, which is for a state on an algebra with an involution.
- The correspondence of weight and probability is not derived. Frequencies are not derived from the dynamics alone.
- The two conditions that single out the update are proposals.

## A.16 Evolution after the removal of scale

**Original forms used.** The chapter uses the following criterion: a reduced evolution $V_t$ with $P\,U_t=V_t\,P$ exists exactly when $PG_1=PG_2$ implies $P\,U_tG_1=P\,U_tG_2$ for all admissible $t$. Completeness depends on observations and dynamics, beyond the number of coordinates.

**Proven results taken from other chapters.** This chapter uses the same criterion for one map (I.06.T05) and for the descent of an action (I.03.T02), the scale action with its projections (I.21.C01), and the criterion for a response to factor through a reading (I.08.T01).

**Choices introduced in this chapter.** The class of admissible initial states and of admissible parameters $t$ is part of the statement: the criterion refers to *every admissible* $t$. On a smaller class of states the condition is weaker.

**Notation.** $P$ is the projection that removes scale, onto its image. $U_t$ is the full evolution, $V_t$ the reduced one. A state is written $(x,s)$ where a model is given.

### Necessity and sufficiency

**I.16.T01 (Theorem; formal).** Let $P$ be a map onto its image and $U$ a map of the full states.

1. A map $V$ of the readings with $V(PG)=P\,UG$ for every $G$ exists exactly when $PG_1=PG_2$ implies $P\,UG_1=P\,UG_2$.
2. For a family with $U_{t+s}=U_t\circ U_s$: a reduced family $V_t$ with $P\circ U_t=V_t\circ P$ exists exactly when the condition of (1) holds for every admissible $t$; and then $V_{t+s}=V_t\circ V_s$.

*Proof.* *Necessity.* If $V$ exists and $PG_1=PG_2$, then $P\,UG_1=V(PG_1)=V(PG_2)=P\,UG_2$. *Sufficiency.* Define $V$ on a reading as the reading of the evolved state of any state with that reading; the condition makes this independent of the state chosen. *Composition.* $V_{t+s}(PG)=P\,U_{t+s}G=P\,U_t(U_sG)=V_t(P\,U_sG)=V_tV_s(PG)$. ∎ *(Formal: `reduced_evolution_iff`, `quotient_dynamics_family`, `factor_unique`, `reduced_family_composes`.)*

The condition says that $U$ respects the fibres of $P$. It is the same statement as I.06.T05; here $P$ is the removal of scale.

**I.16.T02 (Theorem; formal).** If two states have the same reading and their evolved states have different readings, then no map $V$ of the readings satisfies $P\,U=V\,P$ on both. *(Formal: `no_reduced_evolution_of_distinguishing_pair`.)*

This is the contrapositive of necessity, in the form in which it is used: one distinguishing pair refutes the reduction.

### A counterexample with lost scale information

**I.16.X01 (Counterexample; formal).** Let a state be a pair $(x,s)$, let $P(x,s)=x$, and let $U(x,s)=(x+s,\,s)$. The states $(0,0)$ and $(0,1)$ have the same reading $x=0$. After the evolution their readings are $0$ and $1$. So no evolution of $x$ alone exists. The lost information is $s$: when it is retained, $U$ is a well-defined evolution. *(Formal: `no_induced_evolution`.)*

**I.16.X02 (Counterexample with decay; formal).** Under $\dot x=-ax+bs$, $\dot s=-cs$, two states with the same initial $x$ have

$$x_1(t)-x_2(t)=b\,(s_1-s_2)\,\frac{e^{-ct}-e^{-at}}{a-c},$$

or $b(s_1-s_2)\,t\,e^{-at}$ at $a=c$. With $b\neq0$ and distinct initial scales, $x$ alone fails the criterion. Adding the reading $\dot x$ recovers the scale, $s=(\dot x+ax)/b$. *(Formal: `decaying_pair_solution` and `decaying_pair_separates`, for $a\ne c$; `decaying_pair_equal_rates`, for $a=c$; `scale_from_two_readings`; that the solution with given initial values is unique, `decaying_pair_unique`; the displayed difference of two solutions, `decaying_pair_difference` for $a\ne c$ and `decaying_pair_difference_equal_rates` for $a=c$.)*

In the second example the reduction fails for the reading $x$ and succeeds for the pair of readings $(x,\dot x)$. Whether a set of readings is complete therefore depends on the readings and on the dynamics together, and not on the number of coordinates.

**I.16.X03 (Counterexample at two scales; formal).** Two populations at two scales with the same initial mean and the same population variance evolve to different means: for $\dot x_1=-(a+b)x_1$, $\dot x_2=-(a-b)x_2$ with $a=2$, $b=1$ and $t=\ln2$, the initial pairs $(2,0)$ and $(0,2)$, both of mean $m_0=1$, give the means $1/8$ and $1/2$. The mean and the variance together are still not a complete reading. *(Formal: `two_scale_distinguishing_pair`, `two_scale_model_closed_form`.)*

### Reduction of a scale action under aggregation

**I.16.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* Let $F(r)=\sum_kr^kP_k$ be a scale action with complementary projections and $A$ a linear aggregation. The kernel of $A$ is kept by $F(r)$ for every non-zero $r$ of an infinite field (infinitely many ratios suffice) exactly when it is kept by every projection $P_k$. In that case, and only then, an induced action on the aggregated readings exists (I.06.T05 applied to each $F(r)$). The formal statements are over an infinite field.

*(Formal, for matrices: `kernel_invariant_iff_projections`; an infinite set of ratios, `kernel_invariant_on_infinite_ratios`; the induced action, `induced_scale_action_iff_projections`; for linear maps in any dimension, `kernel_invariant_iff_projections_linear`, `induced_action_on_readings_iff`, and for an infinite set of ratios `laurent_module_coefficients_zero_on`.)*

**I.16.X04 (Counterexample; formal).** For the reciprocal block $\mathrm{diag}(r,r^{-1})$ and the aggregation that adds the two components, no function of the sum gives the sum of the transformed vector, unless $r$ is its own inverse. *(Formal: `no_quotient_action`.)*

I.16.T03 is I.16.T01 for a linear $P$ and a linear family: the fibres of a linear map are the translates of its kernel, so the fibres are respected exactly when the kernel is kept.

### A response through a reading

**I.16.T04 (Theorem; formal).** *(Proof: this is I.08.T01.)* A response with a non-empty set of values factors through the reading without scale exactly when states with the same reading give the same response (I.08.T01). *(Formal: `response_factors_iff`.)*

The question whether a measured response depends on the scale is thus the same question, posed for a response instead of an evolution.

### The equations of chapter 16, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $V_t(PG)=P\,U_tG$ | on the image of $P$; exists exactly when $PG_1=PG_2\Rightarrow P\,U_tG_1=P\,U_tG_2$ for every admissible $t$ |
| $V_{t+s}=V_tV_s$ | follows when $U_{t+s}=U_tU_s$ |
| kernel of $A$ kept by every $P_k$ | necessary and sufficient for an induced scale action on $A$-readings |

**Data and uniqueness.** When the reduced evolution exists it is unique on the image of $P$: it is determined by the full evolution. The datum of the reduced problem is a reading, and the criterion is exactly what makes a reading a sufficient datum.

### Conditions and open points of chapter 16

**Conditional results.** There are none beyond the hypotheses stated, namely that $P$ is onto its image and, for statement 2 of I.16.T01, that the family composes. I.16.T03 is stated for a linear aggregation and a scale action with complementary projections over an infinite field.

**Representability alone.** Any evolution can be *written* in terms of readings together with enough further data. The content of the criterion is whether the readings chosen suffice.

**Missing steps.**
- Recovery in both directions, that is, reconstructing the full state from the readings, is a separate question and is not claimed. Exact reconstruction requires that $P$ be injective on the admissible states; the two-way equivalence of chapter 11 gives recovery only up to differences that are unobservable (I.11.X01).
- Where the reduction fails, the statistical treatment of the lost variable is the subject of chapter 17 and of Paper IV, chapter 7.

## A.17 Weighted averages and time averages

**Original forms used.** The theory names two paths of derivation from its common forms. The analysis path starts from given abstract elements and studies their properties, relations, interactions, transformations and compositions. The statistics path starts from abstract wholes and their statistical or aggregation properties. Neither is tied to particular mathematical tools, and a collective interaction alone does not define the statistics path.

**Proven results taken from other chapters.** This chapter uses actions on wholes and their composition (I.03.T03); the theorem that exactly the affine actions descend along the weighted mean (I.03.P01); the comparison of a restriction with an average (I.10.T03); the criterion of reduction (I.16.T01, I.16.T03); and states, weights and the selection of weights (I.13.T05).

**Choices introduced in this chapter.** The comparisons are made in specified models, each named where it is used: wholes as weights on a set; finite partitions with weights; finite-dimensional states with a self-adjoint generator; the two-mode model of Paper III. Neither path is identified with, or prescribes, specific mathematical tools.

**Notation.** $\mathcal A$ is an aggregation; $T$ an action on members; $\bar T$ an action on aggregates. *Acting first* is $\mathcal A\circ T$; *aggregating first* is $\bar T\circ\mathcal A$.

### The two paths

**I.17.D01 (Definition).** The *Abstract Analysis Path* starts from given abstract elements or subelements and studies their intrinsic properties, direct relations, interactions, transformations and possible compositions. It requires no explicit operation of decomposition or composition and no collective statistical quantity as a foundation. The *Abstract Statistics Path* starts from abstract wholes and their statistical or aggregation properties, and studies how collective modes, statistical properties and laws arise through differentiation across scales, structural characteristics and types of aggregation. It does not require the internal structure of subelements to be given in advance, and it is not restricted to conventional probability, averaging or entropy. 

The paths classify ways of derivation; they do not classify physical disciplines, symbols or mathematical tools, and both principles belong to both paths. A theory need not be derived on both; where both reach a law, the two results may be compared. 

**The two are treated equally.** Neither is taken as the foundation of the other in any statement below. In particular a statistical law is not treated as an approximation to an analytic one, nor the reverse.

### When the order can be changed: exact cases

**I.17.T01 (Theorem; composition is inherited; formal).** *(Proof: this is I.03.T03.)* In the representation of wholes as weights on a set, an action on elements induces an action on wholes, and $(g\circ f)_*=g_*\circ f_*$ (I.03.T03). Acting on elements and then forming the whole equals forming the whole and then acting with the induced action. Here the order can always be changed, because the induced action is defined so that it can. *(Formal: `whole_action_comp`; the exchange of acting and forming the whole, `whole_of_acted_elements`.)*

**I.17.T02 (Theorem; the mean and a law; formal).** *(Proof: this is I.03.P01.)* The weighted mean commutes with a change of values applied to every member, for all positive weights, exactly when the change is affine (I.03.P01). For a law that is not affine the mean of the transformed members is not in general the transform of the mean. *(Formal, for real values and every finite family: `mean_commutes_iff_affine`, `weighted_mean_affine`, `weighted_mean_not_square`, `mean_commutes_all_families_iff_affine`; for a law on a convex set of the line, `mean_commutes_on_convex_iff_affine`.)*

**I.17.T03 (Theorem; aggregation along two paths is consistent; formal).** *(Proof: Appendix M.9.)*

1. *Tower property.* Aggregating weights along a map and then along a second map gives the same result as aggregating along the composite.
2. *Path consistency.* For positive weights, averaging first inside the cells of a partition and then over the cells, with the totals of the weights as weights, gives the average over the whole.

*(Formal: `tower_property`, `aggregation_path_consistent`.)*

Two successive aggregations thus agree with one direct aggregation. It does not follow that a *reading transported* through an aggregation is multiplicative: in general the transported product of two readings is not the product of the transported readings.

**I.17.T04 (Theorem; an average against a restriction; formal).** *(Proof: this is I.10.T03.)* For positive weights $\mu_i$ summing to one, the average of $G^2$ equals the square of the average of $G$, $\sum_i\mu_iG_i^2=(\sum_i\mu_iG_i)^2$, exactly when $G$ does not vary over the support (I.10.T03). Forming the square before averaging thus gives the square of the average exactly for data that are constant on the support. An average may be the value on *some* slice (I.10.X01); whether it is the value on the slice at the mean scale depends on the function of the scale, and in general it is not. *(Formal: `average_equals_restriction_iff`.)*

**I.17.T05 (Theorem; a scale action and an aggregation; formal).** *(Proof: this is I.16.T03.)* For a linear aggregation, an induced scale action on the aggregate exists exactly when the kernel of the aggregation is kept by every weight projection (I.16.T03). *(Formal, over an infinite field: `induced_scale_action_iff_projections`, from `kernel_invariant_iff_projections`, and for linear maps in any dimension `induced_action_on_readings_iff`; that the induced maps are linear and form a scale action, `induced_scale_action`; an infinite set of ratios, `kernel_invariant_on_infinite_ratios`; `no_quotient_action`, an example in which no induced action exists.)*

### The two paths compared in specified models

**I.17.C01 (Conditional theorem; in one shared model; formal).** *(Proof: Appendix M.9.)* In the two-mode model with energies $E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$ of the states with $n$ quanta in the first mode and $m$ in the second, with lowering and raising operators $a_j$, $a_j^\dagger$ of the two modes, $[a_j,a_k^\dagger]=\delta_{jk}$, prepared in the state without quanta, the correlation functions $C_j=\langle a_j(t)a_j^\dagger\rangle$ and $D=\langle a_1(t)a_2(t)a_2^\dagger a_1^\dagger\rangle$ computed by the direct route (ordered products of evolved operators) and by the route of spectral sums agree: $C_j=e^{-i\theta\epsilon_j}$ and $D=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, with $\theta=t/\hbar$. For a diagonal mixture with weights $p_{nm}$ both routes give the same series, summable for the two-point functions when the mean occupations are finite and for the function $D$ when $\sum p_{nm}(n+1)(m+1)$ is finite; finite mean occupations alone do not suffice for $D$ (weights proportional to $j^{-3}$ on $n=m=j$ have finite means and a series that is not absolutely summable; it diverges at $\theta=0$ and whenever $g\theta$ is a multiple of $\pi$).

*(Formal: `two_point_value`, `four_point_value`, `mixture_two_point`, `two_routes`, `mixture_summable`, `two_point_value₂`; the direct-route terms for the second mode and for $D$ in every occupation state, `mixture_two_point_second`, `mixture_four_point`; the summability for $D$, `mixture_four_point_summable`; the summability for the second mode, `mixture_two_point_second_summable`; the counterexample at $\theta=0$, `mixture_four_point_counterexample`; when $g\theta$ is a multiple of $\pi$, that its series is not absolutely summable, `mixture_four_point_diverges`, and that its partial sums have no limit, `mixture_four_point_partial_sums_diverge`; the route by spectral sums from any occupation state (`sectorsFrom`) and its agreement with the direct route, `mixture_term_two_routes`; that for a diagonal mixture both routes give the same series for $C_1$, $C_2$ and $D$, `mixture_correlations_two_routes`, the correlation in the mixture being by definition the sum of those in the occupation states with the weights $p_{nm}$, `mixtureValue`.)*

The agreement holds within one shared model: the preparation, the evolution and the order of the insertions are common inputs. It is not a comparison of two independent theories.

**I.17.X01 (Counterexample; what the marginals do not fix; formal).** The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ have the same single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ by $e^{-i\theta\epsilon_1}(e^{-ig\theta}-1)/2$, which vanishes exactly when $g\theta$ is a multiple of $2\pi$, in particular for $g=0$, where the modes do not interact. Statistical data of the parts do not determine the reading of the whole. *(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`.)*

**I.17.C02 (Conditional theorem; a statistical state against a time average; formal).** *(Proof: Appendix M.9.)* Let $H$ be a self-adjoint generator on a space of finite dimension, with spectral projections $P_E$, $\rho$ a state, $\bar\rho$ its average over time, that is, the limit as $T\to\infty$ of the mean of $e^{-itH}\rho\,e^{itH}$ over $0\le t\le T$, and $\sigma$ the state of largest entropy with the same weights $w_E=\mathrm{Tr}(\rho P_E)$ in the sectors.

1. For every function of the label, $\mathrm{Tr}(\rho f(H))=\mathrm{Tr}(\bar\rho f(H))=\mathrm{Tr}(\sigma f(H))=\sum_Ef(E)w_E$. This follows from the shared weights alone and does not test the statistical law.
2. $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for every preparation exactly when every compression $P_EAP_E$ is a multiple of $P_E$.

*(Formal: the limit of the mean square over long times of a finite sum of oscillations with distinct frequencies, `tendsto_mean_square`; for the matrices $\sum_EP_E\rho P_E$ and $\sum_E(w_E/d_E)P_E$, with $\sum_Ef(E)P_E$ in the place of $f(H)$, statement 1, `state_reads_functions`, `dephase_reads_functions`, `statState_reads_functions`, and the two directions of statement 2, `agree_on_scalar_compressions`, `scalar_compressions_of_agree`; the largest entropy of equal weights on one sector, `entropy_max_uniform`. That $\bar\rho$ is the first matrix, entry by entry with the evolution in its spectral form, `time_average_tendsto_dephase`, and in the norm of matrices with the exponentials of $H$, `time_average_tends_to_dephase`, `spectral_exponential`; that $f(H)=\sum_Ef(E)P_E$, `spectral_weights_read_functions`. That $\sigma$ is the second matrix: this matrix is positive, `statState_posSemidef`, no state with the weights $w_E$ has a larger entropy, `entropy_le_statState`, and no other has the same, `statState_unique_largest_entropy`. Statement 2 as one equivalence, `agree_iff_scalar_compressions`.)*

*What is shared and what is added.* The two sides share the sectors of the generator, the trace, the observables, and the weights of the preparation in the sectors. Only the analytic side uses the values of the label and the whole of $\rho$. Only the statistical side uses the principle of largest entropy, which is not derived from the two principles. Both the removal of phases between sectors, $\rho\mapsto\bar\rho$, and the map to the uniform state in each sector, $\rho\mapsto\sigma$, commute with the evolution; inside a repeated sector the first keeps the state and the second replaces it by the uniform one (for $H=0$ on two dimensions they give $\rho$ and $\tfrac12$). *(Formal: that both maps commute with the evolution, `dephase_statState_commute_with_evolution`; that they differ for $H=0$, for $\rho=\mathrm{diag}(1,0)$, `dephase_ne_statState_example`.)*

### What does not define the statistical path

A collective interaction, that is, a term of a generator that involves many members at once, belongs to an analytic derivation as much as any other term: it is an action with several inputs (I.07.D01). The statistical path is characterized by its starting point, wholes and their properties of aggregation, and not by the presence of such a term. Nor is it characterized by the use of weights: in the representation of I.03.X01 a mixing is itself a weighted combination of maps of elements, and a derivation that uses it can also start from elements.

### The equations of chapter 17, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $(g\circ f)_*=g_*\circ f_*$ | wholes as weights on a set |
| mean of $\varphi(x_i)$ equals $\varphi$ of the mean | for all positive weights exactly when $\varphi$ is affine |
| $\mathcal A_{32}\mathcal A_{21}=\mathcal A_{31}$ | aggregation of weights along composable maps |
| $\mathrm{Tr}(\bar\rho A)=\mathrm{Tr}(\sigma A)$ for all preparations | exactly when each compression $P_EAP_E$ is a multiple of $P_E$ |
| two routes to a correlation agree | one shared model: preparation, evolution, order of insertions |

### Conditions and open points of chapter 17

**Conditional results.** The two routes to the correlations agree in one shared model (I.17.C01). A time average agrees with the state of largest entropy on a stated class of readings (I.17.C02).

**Representability alone.** That a derivation uses weights, or a collective term, does not place it on one path. An assignment of a derivation to a path records its starting point.

**Missing steps.**
- A general specification of the two paths, with their inputs, the order of operations and the common readings, and a criterion that decides to which path a derivation belongs. *(Open question I.17.Q01.)*
- Wholes that are not weights on a set of elements are not treated.
- The conditions for changing the order are given in the cases above, not in general.
- No statistical law with content of its own is confirmed by the analytic route beyond the class of readings of I.17.C02.

## A.18 Maps that keep evolution and readings

**Original forms used.** The notion of a realization and of equivalent realizations is that of I.01.D06.

**Proven results taken from other chapters.** This chapter uses maps of structures of actions (I.01.T03), the criterion of reduction (I.06.T05, I.16.T01), the criteria of full equivalence (I.21.T01), the exact inverse of the matrix reading (I.09.T02), and the actions that descend along the weighted mean (I.03.P01).

**Choices introduced in this chapter.** There are none beyond the two conditions. The criterion is a method for examining a proposed map; it is not an axiom of the theory.

**Notation.** $F:Z_1\to Z_2$ is a map between the states of two representations, $U_t$, $V_t$ are their evolutions, and $O_1$, $O_2$ are their readouts, with values in one set.

### The criterion

**I.18.T01 (Theorem; formal).** If $F\,U_t=V_t\,F$ for every $t$ and $O_1=O_2\,F$, then

$$O_1\,U_t=O_2\,V_t\,F\qquad\text{for every }t .$$

For a single step iterated $n$ times, $O_1(U^nx)=O_2(V^nFx)$ for every $n$.

*Proof.* $O_1(U_tx)=O_2(F\,U_tx)=O_2(V_t\,Fx)$; the first equality is the preservation of the readout, the second is the compatibility. ∎ *(Formal: `readings_agree_of_compatible`, `readings_agree_iterate`.)*

**I.18.X01 (Counterexample; the converse fails; formal).** There are maps $F$, evolutions $U$, $V$ and readouts $O_1$, $O_2$ on a set of four states such that the readouts agree, $O_1=O_2F$, and the readings agree after every number of steps, while $F\,U\neq V\,F$. The two evolutions differ in a component that is not read. For instance, let the states be pairs of bits, let $F$ and $U$ be the identity, let $V$ flip the second bit, and let both readouts read the first bit. *(Formal: `compatible_not_of_readings_agree`.)*

**I.18.X02 (Counterexample; equal readings do not make the map invertible; formal).** A map of two states onto one preserves a constant readout and is not injective. *(Formal: `equal_readings_not_injective`.)*

Agreement of readings is thus weaker than compatibility together with preservation of the readout, and a compatible map need not be invertible. Each of the three is a separate claim.

### Four kinds of map

<!-- caption: Kinds of map between two representations, with what holds for each and an example -->

| Kind | What holds | Example |
|---|---|---|
| invertible | $F$ is a bijection; its inverse is then again compatible; the two representations carry the same information for these readouts | the reading $(x,s)$ of a positive matrix and its inverse (I.09.T02; formal: `model_inverse`); the bijection $T$ between two readouts with the same fibres (I.21.T01; formal: `conjugacy_of_common_classes`) |
| one-way | $F$ is injective and not onto; there is no two-sided inverse | the map of a point of a finite set of at least two points to its weights: one-to-one, not onto the normalized weights (formal: `point_injective`, `mixture_not_point`) |
| quotient | $F$ is onto and identifies states, and $U_t$ respects the fibres of $F$, which is exactly when $V_t$ exists | the projected evolution of chapter 16 (formal: `reduced_evolution_iff`) |
| information-losing | $F$ identifies states that the evolution later separates; no compatible $V_t$ exists | the reading $x$ of $(x,s)$ under $(x,s)\mapsto(x+s,s)$ (I.16.X01); for a group of unitary evolutions in both directions of the parameter, a compression to a subspace that the group does not keep (by hand) |

**I.18.T02 (Theorem; a compression that keeps the evolution; formal).** *(Proof: Appendix M.9.)* Let $K$ be a closed subspace with orthogonal projection $P_K$ and let $U$ be unitary. The compression keeps norms on $K$ in both directions of time exactly when $P_K$ commutes with $U$. *(Formal: `compression_iff_commutes`.)*

When the projection does not commute with the evolution, some vector of the subspace leaves it in at least one direction of time: the lost part of a vector $v$ has the norm $\lVert(1-P_K)Uv\rVert$ (with $U^{-1}$ for the backward direction).

**I.18.T03 (Theorem; the mean as a map; formal).** *(Proof: this is I.03.P01.)* As a map from a family to a value, the weighted mean is compatible, for all families and all positive weights, with a law applied to every member exactly when the law is affine (I.03.P01). For every other law the mean is an information-losing map with respect to that law. *(Formal, for real values and a law on the line: `mean_commutes_iff_affine`, `mean_commutes_all_families_iff_affine`, `weighted_mean_affine`; with an arbitrary map of the means, `aggregate_map_eq_law`, `mean_descends_iff_affine`; for a law on a convex set of the line, `mean_commutes_on_convex_iff_affine`.)*

### How the criterion is used

To examine a proposed relation between two descriptions, four items are stated for the map: its domain; what it preserves; whether it is invertible; and what it loses, with an example. The maps between the branches of the theory are examined in this way in Paper IV. The criterion gives a conclusion only *from* a compatible map; it does not produce one, and by I.18.X01 agreement of readings found in an example does not show that a compatible map exists.

### The equations of chapter 18, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $F\,U_t=V_t\,F$ | every admissible $t$; every state of $Z_1$ |
| $O_1=O_2\,F$ | every state of $Z_1$ |
| $O_1\,U_t=O_2\,V_t\,F$ | follows from the two above |
| $P_KU=UP_K$ | exactly when the compression to $K$ keeps norms in both directions |

### Conditions and open points of chapter 18

**Conditional results.** No condition is used beyond the two stated.

**Representability alone.** Equal readings in examples, or even at every step, do not establish a compatible map (I.18.X01), and a compatible map need not be invertible (I.18.X02).

**Missing steps.** The maps between the branches of the theory are tabulated and examined in Paper IV, chapters 1 to 8; none is examined here.

## A.19 Errors at finite resolution

**Starting point.** The chapter uses three separate judgments and the rule of comparison of I.19.D01: mathematical equivalence requires a structure-preserving correspondence; observational equivalence compares outputs under common arrangements; empirical support requires in addition compatibility with independent data. The inequality of agreement is $\sup_{z\in D}d(O_1(z),O_2(Fz))\le\varepsilon$.

**Proven results taken from other chapters.** This chapter uses maps between representations and the criterion of chapter 18 (I.18.T01), and readings with units and calibration (I.08.D02, I.08.T02).

**Choices introduced in this chapter.** One uniform tolerance $\varepsilon$ is used in the propositions; the rule of comparison allows a tolerance for each reading and each point. The readings take values in one metric space.

**Notation.** $O_1$ on $Z_1$ and $O_2$ on $Z_2$ are readings with values in a metric space with distance $d$; $F:Z_1\to Z_2$ is a map; $D\subseteq Z_1$ is the domain of observation. In I.19.T02 (3) $Z_1$ carries a distance as well, in which the Lipschitz constants and $\delta$ are taken.

### The definition

**I.19.D01 (Definition).** *Comparable readings* are two readings with values in one metric space, together with a map $F$ between the two sets of states. They *agree to the tolerance $\varepsilon$ on $D$* when

$$\sup_{z\in D}d\big(O_1(z),\,O_2(Fz)\big)\le\varepsilon .$$

The rule of comparison in full requires: a domain $D$ specified beforehand; variables mapped to readings in common units with a stated calibration; calibration data kept apart from independent tests; and the inequality for each reading and each point. Finite samples test sampled points only; a claim over a whole domain needs an error bound.

For a finite non-empty domain the supremum is a maximum, and a least tolerance exists.

### Exact agreement is not mathematical equivalence

**I.19.T01 (Theorem; formal).**

1. *Exact agreement on $D$* is the case $\varepsilon=0$: $O_1=O_2\circ F$ on $D$, with no statement about points outside $D$.
2. A bijection that preserves the readings and intertwines the actions gives exact agreement on every domain, also after the actions.
3. The converse fails: exact agreement on a domain does not give such a bijection.

*Proof.* (2): if $e$ is a bijection with $O_1=O_2\circ e$ and $e\circ T_1=T_2\circ e$, then $O_1(T_1z)=O_2(e\,T_1z)=O_2(T_2\,ez)$. ∎ *(Formal: `agree_zero_iff`, `equivalence_gives_exact_agreement`, `exact_agreement_without_equivalence`, `agree_says_nothing_outside`, `exact_agreement_no_bijection`.)*

### How tolerances behave

**I.19.T02 (Theorem; formal).**

1. *Composition.* Tolerances add under composition of comparisons, provided the second comparison holds on the image $F(D)$.
2. *Change of the scale of values.* A change with Lipschitz constant $K$ changes the tolerance to $K\varepsilon$.
3. *From samples to a domain.* Let $Z_1$ be a metric space. If $O_1$ and $O_2\circ F$ are Lipschitz with constants $K_1$, $K_2$ on a set containing $D$ and the sampled points, and every point of $D$ lies within $\delta$ of a sampled point, then agreement to $\varepsilon$ on the samples gives agreement to $\varepsilon+(K_1+K_2)\,\delta$ on $D$.
4. *Observed values.* If observed values lie within $\eta$ of the readings, agreement to $\varepsilon$ gives observed differences at most $\varepsilon+2\eta$; and observed differences at most $\varepsilon'$ give agreement to $\varepsilon'+2\eta$.

*Proof.* Apply the triangle inequality once for (1), through the intermediate reading, and twice for (3) and for (4), with the Lipschitz bounds on the two outer segments. The Lipschitz condition is sufficient, not necessary: with moduli of continuity $\omega_1$, $\omega_2$ the same proof gives $\varepsilon+\omega_1(\delta)+\omega_2(\delta)$. ∎ *(Formal: `agree_comp`, `agree_mono`, `agree_lipschitz`, `agree_of_net`, `agree_observed`, `agree_of_observed`. Part (3) as worded, for a general $F$ and with the bounds on a set containing $D$ and the sampled points, is `agree_of_net_general`; the version with non-decreasing moduli of continuity is `agree_of_net_moduli`.)*

Part (3) is the error bound that the rule of comparison requires: without a bound of this kind a finite sample gives no information about the points between the samples.

### Three judgments

1. *Mathematical equivalence*: a structure-preserving correspondence. It implies exact agreement on every domain (I.19.T01).
2. *Agreement at finite resolution*: the inequality of I.19.D01 on a stated domain with a stated tolerance. It relates two models to each other.
3. *Empirical support*: compatibility of a model with independent data, with their own bounds. Two models can agree with one another and both disagree with experiment.

Part (4) of I.19.T02 relates the two models through observed values. It is not empirical support, which requires a comparison of each model with independent data that have their own bounds. No data are used in this paper and no empirical claim is made.

### The equations of chapter 19, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\sup_{z\in D}d\big(O_1(z),$ $O_2(Fz)\big)\le\varepsilon$ | a domain $D$ fixed beforehand; readings in one metric space; a stated calibration |
| tolerance of a composite $\le\varepsilon_1+\varepsilon_2$ | the second comparison holds on $F(D)$ |
| $\varepsilon+(K_1+K_2)\delta$ on $D$ | Lipschitz readings; a sample that is $\delta$-dense in $D$ |

### Conditions and open points of chapter 19

**Conditional results.** The passage from samples to a domain uses Lipschitz bounds (or a modulus of continuity) and a dense sample.

**Representability alone.** Agreement within a tolerance on a domain is a relation between two models. It carries no information outside the domain (formal: `agree_says_nothing_outside`).

**Missing steps.** Calibration in the full sense (units, bandwidth, resolution, calibration data apart from tests) and empirical support against independent data are defined and not carried out here, since no data are used.

## A.20 Variations at zero reading

**Original forms used.** The comparison has the following form. Let $Z=\mathcal E_\lambda(AG,BG)$ retain the internal comparison data, and let $F=P_\lambda(Z)$ read out the compatibility. The zero set of $F$ must represent the declared relation faithfully. One may vary $G$, the actions $A,B$, the correspondence, or these together. A finite transformation needs a source, a target and an admissible transition.

**Proven results taken from other chapters.** This chapter uses the declared equivalence of chapter 1 (I.01.D03).

**Choices introduced in this chapter.** (i) The propositions of Appendix A.20 (Conditions for the reading to stay zero) use one real parameter for the rule. (ii) In I.20.T03 the class of an object is its orbit under a group; other notions of class are possible.

**Notation.** $\mathcal E_\lambda$ is the *equality action*: it takes the two outcomes $AG$, $BG$ to the comparison data $Z$. $P_\lambda$ is the *readout rule*; $F=P_\lambda(Z)$ is the *reading*. $\lambda$ is a parameter on which both may depend. $\delta$ denotes a first variation along a differentiable path, that is, a path along which the outcomes $AG$, $BG$, the comparison $Z$ and the parameter $\lambda$ are differentiable.

### The equality action and its reading

**I.20.D01 (Definition).** The comparison of two outcomes is the element $Z=\mathcal E_\lambda(AG,BG)$. Compatibility is the vanishing of the reading $F=P_\lambda(Z)$. The zero set of $F$ must represent the declared relation faithfully.

The last sentence is a requirement on the model, not something proved about it: a readout whose zero set is larger or smaller than the declared relation describes another relation.

**I.20.X01 (Example, the structured zero; formal).** Let $Z=(u-v,\,u+v)$ and let only the first component be read. Along $u=v=t$ the reading is zero for every $t$, while the second component has derivative $2$. *(Formal: `structured_zero`.)*

A zero of the reading is therefore not the absence of structure: the comparison data continue to change while the reading stays at zero. This is the meaning of the word *structured*. A second example is the moving origin: on the real line with origin $z$, addition is $x+_zy=x+y-z$ and the neutral element is $0_z=z$. As $z$ moves, the coordinate of zero changes while $x+_z0_z$ does not. The origin and the addition rule compensate each other. *(Formal: `moving_origin_derivatives`.)*

**Equality and the zero action.** Where the actions can be subtracted, the comparison is their difference, and $AG=BG$ holds exactly when $(A-B)\,G=0\,G$, where $0$ is the zero action, which sends every object to the origin. The objects on which $A$ and $B$ agree, their equalizer, form the kernel of $A-B$; and the kernel of an action $F$ is the set of objects on which $F$ agrees with the zero action. The equality of two outcomes and agreement with the zero action are thus one relation, in which zero is an action and not a fixed number (Mac Lane (1998), chapter VIII). Where no subtraction is given, the comparison is the equality action $\mathcal E_\lambda$ of I.20.D01. *(Formal, for linear actions: `agree_iff_difference_eq_zero_action`, `agreement_eq_kernel_of_difference`, `kernel_eq_agreement_with_zero_action`.)*

### Admissible variations and the tangent equation

**I.20.D02 (Definition).** An *admissible variation* is a change of $G$, of the actions $A$, $B$, of the correspondence, or of these together, that has a source, a target and an admissible transition, and under which $AG$, $BG$, $\mathcal E_\lambda$ and $P_\lambda$ stay defined. A derivative requires smooth structure in addition.

**I.20.T01 (Theorem, the tangent equation; formal).** Let $\mathcal E$ and $P$ be differentiable, jointly in their arguments and in $\lambda$. Along a differentiable path on which the reading vanishes,

$$0=D_ZP_\lambda[\delta Z]+(\partial_\lambda P_\lambda)[\delta\lambda],\qquad \delta Z=D_1\mathcal E_\lambda[\delta(AG)]+D_2\mathcal E_\lambda[\delta(BG)]+(\partial_\lambda\mathcal E_\lambda)[\delta\lambda].$$

The first term is the change of the argument of the rule; the second is the change of the rule itself.

*Proof.* The reading is the constant zero along the path, so its derivative vanishes; the chain rule for $P_\lambda(\mathcal E_\lambda(AG,BG))$ gives the two displayed equations. ∎ *(Formal: `tangent_parts_general` for two spaces of outcomes and a space of parameters, the reading vanishing near the point; `compatible_tangent_parts` for a real parameter.)*

**The limit of the tangent equation.** The tangent equation is a necessary condition on the first-order changes that keep compatibility. It does not assert stationarity: stationarity under arbitrary admissible tests requires a separate check and is the subject of chapter 5.

In the matrix realization $X=UY$ of a correspondence the same split reads $\delta X=U\,\delta Y+(\delta U)\,Y$, and the variation of the residual $AG-UBG$ is $(A-UB)\,\delta G+(\delta A-U\,\delta B)\,G-(\delta U)\,BG$: the three terms are the changes of the object, of the actions and of the correspondence. *(Formal: `first_variation_product`, `tangent_condition`.)*

### Conditions for the reading to stay zero

**I.20.T02 (Theorem; formal).**

1. Along a differentiable path over an interval of parameters, with $P$ jointly differentiable, the reading stays zero exactly when it is zero at one parameter and the rate of I.20.T01 vanishes at every parameter. The condition at one parameter alone is necessary and not sufficient. On a set of parameters that is not an interval the statement fails.
2. If a change of argument $\varphi$ and a changed rule $P'$ satisfy $P'\circ\varphi=\psi\circ P$ with $\psi(r)=0$ exactly when $r=0$, then $z$ is a zero of $P$ exactly when $\varphi(z)$ is a zero of $P'$. If $\varphi$ is onto, the zero set of $P'$ is the image of that of $P$; otherwise $P'$ may have further zeros outside the image of $\varphi$.

*Proof.* (1) A differentiable function on an interval with vanishing derivative is constant. On $(0,1)\cup(2,3)$ the function equal to $0$ on the first part and $1$ on the second has vanishing derivative. (2) $P'(\varphi z)=\psi(Pz)$ vanishes exactly when $Pz$ does. ∎ *(Formal: for (1), `reading_stays_zero_iff` for a real function on the whole line, `reading_stays_zero_on_interval` for a real function on any convex set of parameters with any base parameter, `reading_zero_negative_clauses` for the two negative clauses; for (2), `zero_set_invariant`, `zero_set_image_of_surjective`, and `zero_set_grows` for further zeros. For the reading along a path, with a jointly differentiable $P$ and values in any normed space, that it is differentiable with the rate of I.20.T01 as its derivative, and the equivalence of (1) on an interval with interior points, `composite_reading_stays_zero_iff`.)*

**I.20.X02 (Counterexample; formal).** Two ways in which the zero set grows. (a) *A change of argument that is not onto.* For $P(z)=z$, $\varphi=\exp$ and $\psi(r)=e^{2r}-1$, which vanishes only at $0$, the changed rule is $P'(w)=w^2-1$: it has the zero $-1$ outside the image of $\varphi$. (b) *A $\psi$ with a further zero.* For $P=\varphi=\mathrm{id}$ and $\psi(r)=r(r-1)$, $P'(w)=w(w-1)$ vanishes at $1$, where $P$ does not. *(Formal: `zero_set_grows`.)*

### Readings that depend only on the class

**I.20.T03 (Theorem; formal).** Let a group act on the descriptions, and call two descriptions equivalent when one is carried to the other by the action.

1. A functional is unchanged by the action exactly when it depends only on the class.
2. If $S$ depends only on the class and the path $G_s$ stays in the class of $G_0$, then $S(G_s)=S(G_0)$ for every $s$ and the variation of $S$ along the path vanishes. No differentiability of the path is used.

*Proof.* (1) is the definition of an orbit, read in both directions. (2): $S$ is constant on a class. ∎ *(Formal: `orbit_invariant_respects`, `orbit_invariant_respects_converse`, `class_invariant_stationary`.)*

**I.20.X03 (Counterexample at the limit of the condition; formal).** Invariance along the class does not give stationarity in every direction. On the plane with the classes the vertical lines, $S(a,b)=a^2$ is invariant under every vertical translation; its derivative in the horizontal direction is $2a$, which is not zero for $a\neq0$. *(Formal: `class_invariance_counterexample`.)*

For a differentiable $S$, full stationarity follows from class invariance if the class directions span the admissible tangent space; where they do not, full stationarity is a further condition. *(By hand.)*

### The equations of chapter 20, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $Z=\mathcal E_\lambda(AG,BG)$, $F=P_\lambda(Z)$ | $AG$, $BG$ defined; the zero set of $F$ represents the declared relation |
| tangent equation (I.20.T01) | $\mathcal E$, $P$ differentiable; a differentiable path on which the reading vanishes |
| the reading stays zero (I.20.T02 (1)) | an interval of parameters |
| $P'\circ\varphi=\psi\circ P$ (I.20.T02 (2)) | $\psi$ vanishing only at zero |
| $S(g\cdot x)=S(x)$ exactly when $S$ depends only on the class | the classes are the orbits of a group |

### Conditions and open points of chapter 20

**Conditional results.** I.20.T01 needs differentiability. I.20.T02 (1) needs an interval, a differentiable path and $P$ jointly differentiable. I.20.T03 holds for classes that are orbits of a group.

**Representability alone.** That the zero set of a reading represents the declared relation faithfully is a requirement on each model. It is not derived here.

**Missing steps.**
- Stationarity under arbitrary admissible tests is not a consequence of anything in this chapter (I.20.X03).

## A.21 Discrete and continuous representations

**No universal equivalence is presumed or claimed.** Each correspondence below holds for one model, one family or one branch, under its own condition.

**Original forms used.** The chapter uses the model of binary records, the reading by relative rank and the criteria of full equivalence, and scale actions with their condition A.

**Proven results taken from other chapters.** This chapter uses readings and their equivalence (I.01.D04), the criterion for an evolution on a quotient (I.06.T05), and the ratio of a reading (I.03.T07).

**Choices introduced in this chapter.** (i) The binary model with its order and the reading by relative rank are choices. (ii) *Condition A* for scale actions requires finite dimension over a field of characteristic zero; entries that are finite Laurent polynomials in the ratio; and identity at ratio one and composition. It is a condition and not a consequence of the two principles. (iii) Arithmetic tensor geometry is used in two ways that are kept apart: as a source of ideas, and through theorems cited with their hypotheses. The cited theorems are taken from a preprint and are not verified here.

**Notation.** A *record* is an infinite binary string $\omega$; $r_n(\omega)$ is the relative rank of its first $n$ symbols and $R(\omega)$ its total reading. $F(r)$ is the response of a scale action to the ratio $r$. $D$ denotes a map from discrete to continuous data.

**Known results.** The decomposition of I.21.C01 is the weight decomposition of a representation of the multiplicative group. It is a known result and is used here to supply the discrete data of a scale action.

### Criteria of full equivalence

**I.21.D01 (Definition).** Two models with common names of actions and tests are *fully equivalent*, for these tests and all continuations, when there is a correspondence between their states that reaches every state on both sides, preserves every reading and is preserved by every action; for partial actions this includes that an action is defined on a state exactly when it is defined on the corresponding states. The *operational quotient* of a model is its set of states modulo indistinguishability: two states are indistinguishable when every test after every finite sequence of actions, the empty one included, agrees on them and, for partial actions, every such sequence is defined at both or at neither.

**I.21.T01 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. A full equivalence exists exactly when there is a bijection of the operational quotients that keeps every reading and intertwines every action.
2. *Common generating data.* For two readouts $P_d$, $P_c$ of one family onto their images, a bijection $T$ with $P_c=T\,P_d$ exists exactly when the two readouts have the same fibres. Such a $T$ is unique.
3. *Conjugacy.* If an evolution $U$ of the family induces evolutions of both readouts, then $T\,U_d=U_c\,T$ for the $T$ of (2).

*(Formal: `fullEquivalence_iff_quotient_bijection` for actions defined on every state; `partialFullEquivalence_iff_quotient_bijection` for partial actions, with the clause of I.21.D01 on definedness, from `partialIndist_iff`, `partial_correspondence_matches_records`, `partialIndist_act`; the two agree for actions defined on every state, `partialIndist_total_iff`, `partialFullEquivalence_total_iff`; `bijective_factor_iff_fibers`, `factor_unique`, `conjugacy_of_common_classes`.)*

Part (3) is the relation $D\,T_d=T_c\,D$ with $D=T$, $T_d=U_d$ and $T_c=U_c$: it holds whenever both actions are induced from one evolution of common data.

**I.21.X01 (Counterexample; the limits of finite checks; formal).** The strings that are eventually zero and all strings give the same records for every finite list of tests, each of which reads one coordinate, and differ in the complete records: finite checks match closures, not images. Two pairs of fair bits, $(B,B)$ and $(B,1-B)$, have the same law of each coordinate and different joint laws. *(Formal: `eventually_zero_strings_match_finite_checks`, `equal_marginals_not_joint`.)*

### One model in which the map is written

In the binary model a word $w$ of length $n$ has the rank $k(w)=\sum_jb_j2^{n-j}$ and the relative rank $r_n=k/2^n$.

**I.21.T02 (Theorem; formal).** *(Proof: Appendix M.9.)*

1. *The discrete action and the continuous one are intertwined.* Prepending a symbol $i$ to a word of length $n$ adds $i\,2^n$ to its rank. In relative ranks, prepending acts on readings as $R\mapsto(i+R)/2$.
2. *The total reading.* The relative ranks $r_n$ of an infinite string form a Cauchy sequence with limit $R=\sum_jb_j2^{-j}$, and $0\le R-r_n\le2^{-n}$.
3. *Continuity.* Two records that agree on their first $n$ symbols have readings within $2^{-n}$.

*(Formal: (1), `prefix_action_intertwines`, on relative ranks `prefix_action_relative_rank`, and on the readings of infinite records `prefix_action_on_reading`; (2), `partial_readings_tendsto`, with `partial_reading_eq_relative_rank`, and `reading_bound`; (3), `reading_close`. Statement (2) uses the completeness of the real numbers.)*

**I.21.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* The distance $d_*(\omega,\eta)=\lvert R(\omega)-R(\eta)\rvert$ is zero exactly when the strings are equal or form a pair $(w0111\ldots,\ w1000\ldots)$. On the quotient by this relation the reading is a bijection onto the unit interval and an isometry. *(Formal: the first sentence, `reading_eq_iff_equal_or_boundary`; the second, `reading_on_quotient_bijective_isometry`, with `reading_surjective_on_unit_interval`; at finite levels, `boundary_pair_adjacent`, `neighbours_iff_boundary`; also `boundary_pair_same_reading`, `reading_mem`.)*

In this model the map $D=R$ thus has a stated domain (records modulo boundary pairs), a stated invariant (the distance), and an inverse (the binary expansion). The map loses exactly the distinction between the two members of a boundary pair, and it is one-to-one once these members are identified.

### A scale action: integral weights against the continuous response

**I.21.C01 (Conditional theorem, under condition A; formal).** Let $F(r)=\sum_{k\in s}r^kP_k$ be a family of matrices over a field of characteristic zero, with $s$ a finite set of integers, and let $F(rt)=F(r)F(t)$ for all $r$, $t$ of an infinite set of non-zero ratios, with $F(1)=1$. Then:

1. the coefficients are complementary projections: $P_iP_j=\delta_{ij}P_i$ and $\sum_kP_k=1$;
2. the generator is $X=\sum_kk\,P_k$, and its eigenvalues are the integers $k$ with $P_k\ne0$, the *weights*;
3. *inversion.* Each projection is recovered from the generator as the Lagrange polynomial of $X$ at its weight.

*Proof.* $F(r)F(t)=\sum_{i,j}r^it^jP_iP_j$ and $F(rt)=\sum_k(rt)^kP_k$ agree for infinitely many $r$ and $t$, so the coefficients of $r^it^j$ agree: $P_iP_j=\delta_{ij}P_i$; $F(1)=1$ is $\sum_kP_k=1$. The generator is the formal derivative $r\,\frac{d}{dr}F$ of the Laurent polynomial $F$ at $r=1$. On the range of $P_k$ the polynomial $\prod_{j\ne k}(X-j)/(k-j)$ is one and on the range of every other $P_j$ it is zero. ∎ *(Formal: `projections_of_composition_on`, `scaleFamily_coefficients_unique_on`, `projection_from_generator`, `sum_projections_of_unit`; the eigenvalues of the generator, `scaleGenerator_eigenvalues`; the generator as the derivative, for real matrices, `scaleGenerator_is_derivative`, and as the formal derivative over any field, `scaleGenerator_is_formal_derivative`, where the exponents are first shifted to natural numbers.)*

Here the discrete data are the weights with their projections, and the other datum is the response $F(r)$ for all ratios, which is continuous in the ratio when the ratios are positive real numbers. Each determines the other without any averaging. The correspondence respects composition; it relates the parameters of one action, and it involves no evolution of a system.

**I.21.X02 (Counterexample; the condition is not a consequence of composition; formal).** The response $r\mapsto r^{\sqrt2}$ satisfies the law of composition and has no integral weight. Integral weights follow from condition A as a whole (I.21.C01), in particular from the entries being finite Laurent polynomials, and not from composition alone. *(Formal: `sqrt_two_response`; against the form that condition A gives in one dimension by I.21.C01 (1), a finite sum $\sum_kc_kr^k$ with complementary idempotent coefficients, `sqrt_two_not_laurent`.)*

### A ratio: exponents against the logarithm

**I.21.T04 (Theorem; formal).** *(Proof: Appendix M.9.)* For finitely supported families of integers $n=(n_p)$ on the primes, put $D(n)=\sum_pn_p\ln p$.

1. $D$ is additive: it carries the multiplication of positive rational ratios to the addition of logarithms.
2. $D$ is injective: $D(n)=0$ only for $n=0$.
3. Its image is dense in the line.
4. No single exponent extends continuously: the exponent of two is not a continuous function of the ratio, and likewise for every prime $p$, since the ratios $(p^n+1)/p^n$ tend to one while their exponent of $p$ is $-n$.

*(Formal: `coordinate_map_additive`, `coordinate_map_injective`, `log_group_dense`, `valuation_not_continuous`, `log_rationals_dense`; that the image is the set of the logarithms of the positive rationals, `coordinate_map_value`, `coordinate_map_onto_log_rationals`; every prime, and the discontinuity at one, `valuation_not_continuous_prime`, `valuation_discontinuous_at_one`.)*

On the branch of positive rational ratios the map $D$ has a domain (finitely supported integer families), an invariant (the group law), and an inverse on its image (factorization). The relation $D\,T_d=T_c\,D$ holds with $T_d$ the addition of exponents and $T_c$ the addition of logarithms. The topology of the exponents is lost: ratios arbitrarily close to one another have exponents that differ by whole numbers. The map extends to all positive ratios by completion in the distance $\lvert D(n)-D(m)\rvert$ of the logarithms, and on the completion the exponents are no longer defined.

### What is taken from arithmetic tensor geometry

**I.21.K01 (Known results; cited from a preprint, not verified).** OpenAI (2026), Theorem 1.3 and Corollary 2.2. For a non-zero tensor with algebraic-integer entries whose indices are placed at points of the plane, in the sense defined there, and its *loss* $L(\lambda)$ at a positive scale $\lambda$ (the difference between a geometric value of the tensor and its local value at a prime at that scale): the loss is non-negative, and the sum over the primes of its expected values is at most $\lambda$ times a constant of the tensor, called there its archimedean height (Theorem 1.3); the loss does not decrease with the scale, and $L(\lambda)/\lambda$ does not increase (Corollary 2.2). These statements are the hypotheses (H1) to (H3) below; only these statements are used.

**I.21.C02 (Conditional theorem, on the hypotheses of I.21.K01; formal).** Let a loss $L(\lambda)$, a family of measurable functions on a measure space indexed by the positive scales, satisfy: (H1) $L\ge0$ and non-decreasing in the scale; (H2) $L(\lambda)/\lambda$ non-increasing; (H3) $\int L(\lambda)\le\lambda h$ with a constant $h\ge0$, the integral of a non-negative function being taken with values in $[0,\infty]$, so that (H3) contains the integrability of $L(\lambda)$. Then for $0<a<b$,

$$0\le L(b)-L(a)\le\frac{b-a}{a}\,L(a)\ \text{ at every point},\qquad \int\lvert L(b)-L(a)\rvert\le(b-a)\,h .$$

The response is thus a Lipschitz map from the positive scales into the space of integrable functions, with constant $h$. Its restriction to a dense set of sample scales determines it, with an explicit error bound, and the restriction intertwines those dilations of the scale that keep the set of sample scales.

*Proof.* (H2) gives $L(b)\le(b/a)L(a)$, and (H1) the lower bound; integrate and use (H3). ∎

*(The hypotheses (H1) to (H3) are those of the cited theorem.)*

This is a correspondence between a response sampled on a dense set of scales and the response on all scales. The sample set is dense, not discrete. The result is therefore not a correspondence between a discrete and a continuous description of a system. *(Formal: the two bounds, `pointwise_scale_change`, `mean_scale_change`; that (H3) gives the integrability, `loss_integrable_of_mean_bound`; that the response is a map into the space of integrable functions, with the integral of the second bound as distance, and is Lipschitz with constant $h$, `loss_response_lipschitz_into_L1`; for maps of the scales into a metric space, `lipschitz_of_mean_bound`, `agree_on_dense_scales`, `extension_exists`, `extension_keeps_bound`; the restriction and the dilations, `sample_restriction_intertwines_dilation`; the positive rational scales as an example of a set of samples, `positive_rational_scales_dense`.)*

### The equations of chapter 21, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $P_c=T\,P_d$ with $T$ a bijection | exactly when the two readouts have the same fibres |
| $T\,U_d=U_c\,T$ | both evolutions induced from one evolution of common data; $P_c=T\,P_d$ |
| $R(\omega)=\sum_jb_j2^{-j}$; $0\le R-r_n\le2^{-n}$ | binary records; a bijection on the quotient by boundary pairs |
| $F(r)=\sum_kr^kP_k$ with $P_iP_j=\delta_{ij}P_i$ | condition A |
| $D(n)=\sum_pn_p\ln p$ | finitely supported integer families on the primes; injective, with dense image |
| $\int\lvert L(b)-L(a)\rvert\le(b-a)h$ | (H1) to (H3), from a cited theorem |

### Conditions and open points of chapter 21

**Conditional results.** Integral weights with their projections and the response of a scale action determine each other under condition A (I.21.C01). The response on dense sample scales determines the response on all scales under the hypotheses of a cited theorem (I.21.C02).

**Representability alone.** That a continuous description can be *written* over a discrete one, or the reverse, in one model does not make the two equivalent in general. Finite checks do not establish full equivalence (I.21.X01).

**Missing steps.**
- The external theorems of arithmetic tensor geometry are cited from a preprint and are not verified here.
- No correspondence between a discrete and a continuous description *of a system with its evolution* is shown. *(Open question I.21.Q01.)* The correspondences of Appendix A.21 (A scale action: integral weights against the continuous response) and Appendix A.21 (A ratio: exponents against the logarithm) concern the parameters of one action and the applied ratio.

## A.22 The forms, the choices and the inputs

**Choices introduced in this chapter.** This chapter introduces no choice.

**Notation.** Identifiers are those of the table of statements: `I.nn.Xnn`.

This chapter contains no new proposition. It contains three registers, which together are the statement I.22.D01.

### The original forms

These are the basic forms of the theory. None is derived in this paper.

| Original form | Local formula | Where stated |
|---|---|---|
| A0, the Abstract Equivalence Equation | $AG\doteq BG$, $A\ne B$ | I.02.F01; chapter 1 |
| A1, the Abstract Generative Equation | $\mathcal L(X)+\mathcal R(X^2)=K$ | I.02.F02 |
| the action as a typed partial operation | $c:S\times M\rightharpoonup N$, $AG=c(A,G)$ | I.01.D01 |
| declared equivalence weaker than equality | $o(AG)=o(BG)$ | I.01.D03 |
| realization and equivalence of realizations | preserved operations and observables | I.01.D06 |
| the equality action and its reading | $Z=\mathcal E_\lambda(AG,BG)$, $F=P_\lambda(Z)$ | I.20.D01 |
| admissible variation | change of $G$, of $A$, $B$, of the correspondence | I.20.D02 |
| abstract constitutive relation | $C(G,J)=0$; $q_a=O_a(G,J)$ | I.08.D01 |
| vocabulary: interaction, collective structure, evaluation, state | — | Appendix A.7 and Appendix A.13; I.07.D01, I.13.D01 |
| quantum characteristic: label, parameter, representation label, invariant | — | Appendix A.14; I.14.D02 |
| events and their weights | effects; additivity on orthogonal alternatives | Appendix A.15; I.15.D01, I.15.I01 |
| the two paths | Abstract Analysis Path; Abstract Statistics Path | I.17.D01 |
| the three judgments of comparison | equivalence; agreement; empirical support | I.19.D01; Appendix A.19 (Three judgments) |
| the null source law; conservation of the source | $R_{ab}-\kappa T_{ab}=f\,g_{ab}$; $\nabla^aT_{ab}=0$ | I.12.I01, I.12.I02 |

### The register by group of chapters

Each row gives the local formulas, the premises and the identifiers of the propositions, and then refers to the specialist treatments.

**(A) Chapters 1 to 5 and 20: actions, compatibility, variation.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $AG=c(A,G)$; instance $AG=BG$, $A\ne B$ | binary single-valued actions in the propositions; equality read as "both defined and equal" | I.01.T01 (composition), I.01.T02 (replacement by one structure), I.01.T03 (what a map preserves) | II.1; III.1; IV.2 |
| $\nabla G=BG\Rightarrow\nabla^2G=(DB+B^2)G$ | the product realization, $\mathcal L=D$, $\mathcal R=\mathrm{id}$ | I.02.T02 (bridge), I.02.T03, I.02.T04 (the two reverse steps), I.02.X03, I.02.X04 | II.5, II.4; III.2 |
| $T_2\circ T_1$; $\mathcal A(G_i)$; $D^2G=(DB+\sigma(B)B)G$ | aggregation with a declared domain; wholes as weights on a set | I.03.T03, I.03.P01, I.03.T05, I.03.T06 | II.8; III.5; IV.4, IV.7 |
| $0=D_ZP_\lambda[\delta Z]+(\partial_\lambda P_\lambda)[\delta\lambda]$ | differentiability; an interval of parameters | I.20.T01, I.20.T02, I.20.T03 | II.4; III.2 |
| $S=\bigcap_iR_i$; $d\alpha=0$; $\oint\alpha$ | relations as subsets; a one-form of class $C^1$, for the theorem on periods on a finite-dimensional domain | I.04.T01, I.04.T04, I.04.T05, I.04.T06, I.04.X02 | II.4, II.6; IV.2 |
| $dS=\alpha$; $\delta S_0[X;Y]=g(F(X),Y)$ | a separating pairing; the symmetry conditions of I.05.C01 | I.05.T03 (multiplier), I.05.C01, I.05.T06, I.05.T07 | II.4; III.2, III.7 |

**(B) Chapters 6 to 8: constitutive relations, dynamics, fields.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $C(G,J)=0$; $q_a=O_a(G,J)$; $m=a/\omega''(0)$ | a branch with a spectral relation; the force rule as input | I.08.T01, I.08.T02, I.08.C01, I.08.X02 | II.1, II.7; III.1; IV.1 |
| $G_b=U_{b,a}G_a$; $U_{b,a}=V_bV_a^{-1}$; $X_b=(\partial_bU_{b,a})U_{b,a}^{-1}$ | ordered or two-way family; linearity and differentiability for the generator | I.06.T01, I.06.T04, I.06.T05 | II.5; III.2, III.9; IV.3 |
| $x\mapsto G_x$; $(\tau,g)(\tau',g')=(\tau\tau',g(\tau\cdot g'))$; $\tilde H=H+B$ | a closed form with a bounded term (bosonic fields); antisymmetric field strength | I.07.T01, I.07.C01, I.07.T03 | II.6, II.7; III.6, III.7, III.10; IV.6 |

**(C) Chapters 13 and 15: statistics, measurement, thermodynamics.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $p_i=w_i/\sum_kw_k$; $\langle Q\rangle=\sum_ip_iQ_i$; $\Gamma(X,Y)=\varphi(X_c^*Y_c)$ | a positive normalized functional; integrable weights | I.13.T01, I.13.T02, I.13.T03, I.13.T04 | II.8; III.3, III.8; IV.4 |
| Gibbs weights; $U=-(\ln Z)'$ | largest entropy at fixed mean, or detailed balance | I.13.T05, I.13.T06, I.13.C01 | II.8, II.9, II.10; III.8, III.9; IV.5 |
| $\omega(Q)=\mathrm{Tr}(\rho Q)$; $p_j=\omega(E_j)$; $\rho_a=P_a\rho P_a/\mathrm{Tr}(P_a\rho)$ | finite dimension; the weight read as a probability (input) | I.15.T01, I.15.T03, I.15.C01, I.15.T05, I.15.T08 | III.3, III.4; IV.4, IV.3 |

**(D) Chapters 14 and 15: quantum structures, spectra, composition.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $\langle[x],[y]\rangle=\varphi(x^*y)$; joint labels $(a_i,b_j)$ | the algebra and the state as a selected realization; finite dimension for joint labels | I.14.T01, I.14.T02, I.14.T03, I.14.T04, I.14.T06 | II: classical readings only; III.1 to III.9; IV.3, IV.1 |
| $\mathrm{Tr}((A\otimes1)\rho)=\mathrm{Tr}(A\,\mathrm{tr}_2\rho)$; exchange sectors | the sector of exchange as a choice between two | I.15.T05, I.15.T06, I.15.T07 | III.4, III.5 |

**(E) Chapters 9 to 12 and 16: spacetime, scale and deformation.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $\dim E=1$; $d=3$, $B=\gamma\,u\times v$; $Z=cI$ | complete comparability; an equivariant alternating operation; one irreducible block | I.09.C01, I.09.C02, I.09.C03 | II.2; III.2, III.6; IV.1 |
| $R=\sum_ja_ja_j^\dagger$, $r=\sqrt{\mathrm{Tr}\,R^2}$, $s=\ln(r/r_*)$ | the positive matrix realization | I.09.T02 | IV.2 |
| $g_{\mathrm{eff}}=g+h\,\nabla f\nabla f^{\mathsf T}$, $N_{\mathrm{eff}}=N\vert_f$ | the block class of metrics | I.11.T02, I.11.T03, I.11.T04, I.10.T01, I.10.T02, I.10.T03 | II.3; III.6; IV.1, IV.2, IV.9 |
| $u^{\mathsf T}F(r)^{\mathsf T}g_0F(r)v=r^{\,i+j}u^{\mathsf T}g_0v$ | a scale action with complementary projections; a reference pairing | I.10.T04 | II.2, II.3 |
| members $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$; $\omega^2-c_*^2k^2$; $R_{ab}-\tfrac12Rg_{ab}+\Lambda g_{ab}=\kappa T_{ab}$ | reciprocity, closure; the null source law, conservation | I.12.C01 to I.12.C05, I.12.T02, I.12.T04 | II.2, II.3; IV.5, IV.6 |
| $V_t(PG)=P\,U_tG$ | the class of admissible states and parameters | I.16.T01, I.16.T03 | II.9; III.4; IV.2, IV.7 |

**(F) Chapters 17 to 19, 21 and 22: discrete and continuous forms, maps, unity.**

| Local formula | Premises and choices | Foundational results | Developed in |
|---|---|---|---|
| $D\,T_d=T_c\,D$; $F(r)=\sum_kr^kP_k$; $D(n)=\sum_pn_p\ln p$ | the binary model; condition A; the rational branch | I.21.T01, I.21.T02, I.21.C01, I.21.T04 | III.1; IV.8 |
| acting first against aggregating first | specified models | I.17.T02, I.17.T03, I.17.C01, I.17.C02 | III.10, III.8, III.9; IV.4 |
| $F\,U_t=V_t\,F$, $O_1=O_2F\Rightarrow O_1U_t=O_2V_tF$ | none | I.18.T01, I.18.X01 | IV.2 to IV.8 |
| $\sup_{z\in D}d\big(O_1(z),$ $O_2(Fz)\big)\le\varepsilon$ | a uniform tolerance; one metric space | I.19.T01, I.19.T02 | IV.2, IV.9 |

### The register of choices and inputs

The table lists the principal choices and all inputs of the paper; a choice that concerns one chapter only is named at the head of the section of that chapter, under *Choices introduced in this chapter*. A choice is a selection among alternatives that remain possible, and a *chosen* or *selected realization* is a choice in this sense; an input is assumed and not derived; a condition is a hypothesis of the statements named; data are fixed by the case considered; cited marks a hypothesis taken from the literature. The last column names the results that rest on each.

| Choice or input | Kind | Chapter | Results that rest on it |
|---|---|---|---|
| binary, single-valued actions | choice | 1 | the propositions of chapters 1 and 3 |
| the product realization, $\mathcal L=D$, $\mathcal R=\mathrm{id}$ | choice | 2 | the bridge and both reverse steps |
| wholes as weights on a set of elements | choice | 3, 17 | I.03.T03, I.03.X01, I.17.T01 |
| the symmetry conditions for an action in the original variables | condition | 5 | I.05.C01 |
| one-forms on a region of finite dimension, for the cited theorem on periods | choice | 4 | I.04.K01; histories are treated directly in I.05.T06, I.05.T07 |
| a pairing of the residual with variations | choice | 5 | the multiplier form, I.05.T02, I.05.T03 |
| the force rule (a force changes $a\mathbf k$ at its own rate) | input | 8 | the reading of mass, I.08.C01 |
| the square-root relation without an additive constant | input | 8 | the relation of rest energy and mass |
| a spectral relation that depends on $\lvert\mathbf k\rvert$ only and is twice differentiable at rest with $\omega''(0)\neq0$ | choice | 8 | the readings of I.08.D03 |
| a closed form with a bounded non-negative term | choice | 7 | I.07.C01 |
| an antisymmetric field strength | choice | 7 | I.07.T03 |
| the entropy functional and its reference measure | choice | 13 | I.13.T05, I.13.X01 |
| the largest entropy at fixed mean | input | 13 | Gibbs weights by I.13.T05 |
| the largest entropy with given weights in the sectors | input | 17 | I.17.C02 |
| detailed balance with a reservoir | condition | 13 | I.13.C01 |
| the algebra and the state | choice | 13 | I.13.T01 to I.13.T03; all of chapters 14 and 15 |
| finite dimension | choice | 14, 15 | joint labels; measurement; restriction |
| the weight of an outcome read as a probability | input | 15 | the reading of weights as observed relative frequencies of outcomes |
| the sector of exchange | choice | 14 | occupancy rules (Paper III) |
| operations of the form $\sum_aK_a\rho K_a^\dagger$ and the two conditions on an outcome | condition | 15 | the update, I.15.C01 |
| the binary model of records; the hypotheses (H1) to (H3) of a cited theorem | choice; cited | 21 | I.21.T02, I.21.T03; I.21.C02 |
| condition A for a scale action | condition | 10, 16, 21 | integral weights; the pairing of weight spaces; reduction under aggregation |
| complete comparability of histories | choice | 9 | one direction of time |
| an equivariant alternating operation with values among the directions | choice | 9 | three directions |
| one irreducible block; an independently measurable central weight | choice | 9 | one direction of scale |
| the traceless directions of the block read as positions | choice | 9 | the readings $(x,s)$ of I.09.T02 |
| the squared length $\mathrm{Tr}\big((dR)^2\big)$ of an increment of the positive matrix | choice | 10, 11 | I.10.T02, I.10.X01 |
| the block class of metrics | choice | 10, 11 | the effective metric; the lift |
| reciprocity and closure of the transformations | choice | 12 | the collinear family and its constant |
| a metric with its torsion-free connection as the effective geometry, formed on a configuration from the clock rate and the spatial metric | choice | 12 | I.12.T04, I.12.C04, I.12.C05 |
| the hyperbolic sign of the generator | data | 12 | I.12.C02 and all that follows it in Appendix A.12 (Readings of clock and frequency) |
| the null source law | input | 12 | the field equation |
| conservation of the source | input | 12 | the constant; geodesic motion |
| a uniform tolerance; readings in one metric space | choice | 19 | the propositions on agreement |

### What is supplied here and what is left to a branch

A definition that Papers II to IV share is in this paper: the action, the reading, the state, the evolution, the family, the map between representations, the tolerance. The following are not in this paper, and each is a choice of the branch that uses it:

- the particular spectral relations of matter and of light (Paper II, chapters 2 and 6; Paper III, chapters 2 and 6);
- the conditions, stated there, under which the collinear maps are read as a change of frame and a static exterior family is compared with clocks and orbits (Paper II, chapters 2, 3 and 5);
- the constitutive choices of each field theory (Paper II, chapter 6; Paper III, chapters 6, 7 and 10);
- the particular models of exchange and transport (Paper II, chapters 8 and 10; Paper III, chapter 9).

### The equations of chapter 22, with their domains and conditions

The equations of the paper, each with its domain, are those of the table *The equations of chapter n* in each section of Appendix A. The register of Appendix A.22 (The register by group of chapters) lists the principal ones.

### Conditions and open points of chapter 22

**Conditions.** Appendix A.22 (The register of choices and inputs) lists the choices and inputs on which the results rest; the further hypotheses of a statement are given in the statement itself.

**Representability alone.** The register records where a result is developed. It does not show that the development in a specialist paper is complete: that is checked chapter by chapter in each paper.
