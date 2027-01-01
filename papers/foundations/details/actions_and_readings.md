# Actions, objects and readings

**Original forms used.** The first principle of the theory is the Abstract Equivalence Equation, called A0:

$$AG \doteq BG, \qquad A \neq B .$$

Two distinct actions on one object have equivalent outcomes. It is a principle of the theory; it is not derived here and is not a statement to be proved. The second principle, A1, is the subject of chapter 2.

**Proven results taken from other chapters.** This chapter uses no result of another chapter.

**Choices introduced in this chapter.** (i) In the propositions below, actions are binary and single-valued; other arities and multivalued operations are admitted by the theory but are not treated here. (ii) Where the action is partial, an equality $AG=BG$ is read as: both sides are defined and equal. (iii) The precise notion of a map between two structures of actions (statement I.01.D07) is a form proposed here for our notion of a realization.

**Notation.** $S$ is the type of actions, $M$ of objects, $N$ of outcomes. $c:S\times M\rightharpoonup N$ is a partial map. $AG$ stands for $c(A,G)$ where this is defined. We also write $AG=\Phi(A,G)$. $\doteq$ is the abstract equality action (chapter 20): the comparison of the two outcomes gives zero. In this chapter the outcomes themselves are compared, or a declared observation of them (I.01.D03).

## The action

**I.01.D01 (Definition).** Let $S$, $M$, $N$ be types and let $c:S\times M\rightharpoonup N$ be a possibly partial operation on a specified domain of admissibility. The notation $AG$ means $c(A,G)$; $BG$ means $c(B,G)$. A single carrier with a partial binary operation is an equally valid model, in which $A$, $B$ and $G$ may all be transformations.

An action thus has two *inputs*, an element $A$ of $S$ and an object $G$ of $M$ in the domain of admissibility, and one *output*, the element $AG$ of $N$. The single carrier is the case $S=M=N$.

**What is not presupposed.** Adjacent symbols denote the specified combination or action, not necessarily ordinary multiplication. A0 requires no primitive time, space, derivative, linearity, associativity, commutativity, unit, inverse, or scalar field. The actions $A$ and $B$ are abstract actions or compositions, which may themselves take the place of objects. No split between action and state is therefore built into the definition: one element may stand in the place of an action in one instance and in the place of an object in another.

**I.01.D02 (Definition).** An *instance* of the first principle is a triple $(A,B,G)$ with $A,B\in S$, $G\in M$, such that $AG$ and $BG$ are both defined, $AG=BG$ in $N$, and $A\neq B$. Two undefined outcomes do not form an instance: both combinations must exist. 

## Composition

The allowed composition separates two things that the notation $AG$ can hide: the *combination* $c$, which need not be associative, and the *composition of the maps of objects* that actions induce, which always is.

**I.01.T01 (Theorem; formal in part).** Let $A$ take objects of $M$ to $N$ and $B$ take objects of $N$ to a third type, each a partial map.

1. The composite of $B$ after $A$ is defined at $G$ exactly when $A$ is defined at $G$ and $B$ is defined at $AG$.
2. Composition of partial maps is associative wherever it is defined.
3. A composite is a partial map of objects. It need not be an element of $S$.

*Proof.* A composite of partial maps is defined at a point exactly when each step is, and associativity is that of composition of relations. As for (3), no closure of $S$ under composition has been assumed. ∎ *(Formal: `pcomp_isSome_iff`, `pcomp_assoc` for one type; `tcomp_isSome_iff`, `tcomp_assoc` for different types of objects and outputs.)*

**I.01.X01 (Example; formal).** The combination itself need not be associative, and coexisting actions need not commute. On the integers with $c(a,g)=a-g$: $(a-b)-g\neq a-(b-g)$ in general, while the maps $g\mapsto a-g$ compose associatively, as every family of maps does. The maps $g\mapsto a-g$ and $g\mapsto b-g$ do not commute for $a\ne b$: the composites are $g\mapsto a-b+g$ and $g\mapsto b-a+g$. *(Formal: `operation_need_not_be_associative`, `subtraction_maps_not_commute`; also `actions_need_not_commute`, for the pair $x\mapsto2x$, $x\mapsto x+1$.)*

Ordinary composition of functions is associative; a combination that is not associative must therefore be modelled as a distinct operation.

## Readings and equivalence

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

## Realizations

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

## The equations of chapter 1, with their domains and conditions

| Relation | Domain |
|---|---|
| $AG=c(A,G)$ | the pairs $(A,G)$ in the domain of admissibility of $c$ |
| instance of the first principle: $AG=BG$, $A\ne B$ | $AG$ and $BG$ both defined; equality in $N$, or of the declared observation $o$ |
| equivalence on a class: $AG=BG$ for all $G\in K$ | a class $K\subseteq M$ that is specified independently of the equality |
| composite of $B$ after $A$ at $G$ | $A$ defined at $G$ and $B$ defined at $AG$ |

This chapter contains no evolution, and hence no question of data or uniqueness arises.

## Conditions and open points of chapter 1

**Conditional results.** I.01.T02 is stated for a total action, and for a partial action on the actions defined on the whole class. I.01.T03 (4) needs injectivity of $f_N$ and reflection of definedness.

**Representability alone.** That a given physical structure *is* a structure of actions in the sense of I.01.D01 is a matter of its realization (I.01.D06), which is specified where the structure is treated. Nothing in this chapter says that a particular class $K$ is admissible as the scope of the principle.

**Missing steps.**
- Which classes $K$ are admissible as scopes, and what gives an assertion of equivalence on a class its content, are open questions. A class obtained from the equality itself gives no content; the scope must be specified independently. *(Open question I.01.Q01.)*
- Actions of higher arity and multivalued operations, which we admit, are not treated in the propositions.
- The theory allows $A$ and $B$ to lie in different types with a declared common embedding, and a typed family of operations; the statements here take one type $S$ and one map $c$, which is the special case.
- The physical interpretation that is part of a realization is not formalized.
