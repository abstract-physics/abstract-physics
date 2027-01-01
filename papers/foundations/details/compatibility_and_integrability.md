# Closure, joint compatibility and integrability

**Original forms used.** The chapter uses the two principles (chapter 2), each read as a relation on the objects.

**Proven results taken from other chapters.** This chapter uses the theorem on what a map of structures preserves and reflects (I.01.T03).

**Choices introduced in this chapter.** A relation is rendered as a subset of the objects. The statements on integrability are for a one-form of class $C^1$; the cited theorem on periods (I.04.K01) is used on a connected open domain of a finite-dimensional space. Histories are treated directly in I.05.T06 and I.05.T07; forms on spaces of field histories are not treated.

**Notation.** $R_i$ are relations on the set of objects, $S=\bigcap_iR_i$ their common solution set. $\alpha$ is a one-form; $\oint\alpha$ its integral over a closed curve.

**Known results.** The relation between closed forms, their periods and integrability used in this chapter is the theorem of de Rham (1931) in degree one.

## The common solution set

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

## Preservation under a realization

**I.04.T03 (Theorem; formal).** Let $f$ be a map of structures of actions (I.01.D07) and $E(A,B)$ the set where $A$ and $B$ agree. Then $f_M(E(A,B))\subseteq E(f_SA,f_SB)$, and when $f$ is faithful a triple $(A,B,G)$ is an instance exactly when its image is (I.01.T03). For the second principle: let $h$ be a homomorphism of algebras and $\psi$ linear with $\psi\circ\mathcal L=\mathcal L'\circ h$ and $\psi\circ\mathcal R=\mathcal R'\circ h$. Then

$$\mathcal L'(hX)+\mathcal R'\big((hX)^2\big)-\psi K=\psi\big(\mathcal L(X)+\mathcal R(X^2)-K\big),$$

so a solution $X$ for the source $K$ is carried to a solution $hX$ for the source $\psi K$; and if $\psi$ is injective, $X$ is a solution exactly when $hX$ is.

*Proof.* Use $h(X^2)=(hX)^2$ and the two intertwining relations. ∎ *(Formal: `image_equalizer`, `agree_reflect`, `residual_map`, `solution_map`, `solution_reflect`, `Hom.isInstance_iff`.)*

A realization therefore transports the operations, the two maps and the source together, and then transports the equation.

## The solution set of the second principle

**I.04.T04 (Theorem; formal).** For $F(X)=\mathcal L(X)+\mathcal R(X^2)-K$ with $\mathcal L$, $\mathcal R$ linear:

1. $F(X+H)-F(X)=\mathcal L(H)+\mathcal R(XH+HX+H^2)$; the source cancels.
2. If $X$ is a solution for $K$, then $X+H$ is a solution for the same source exactly when $\mathcal L(H)+\mathcal R(XH+HX+H^2)=0$.
3. In the product realization, if $DB_1+B_1^2=K=DB_2+B_2^2$ then $E=B_1-B_2$ satisfies the linear equation $DE+B_1E+EB_2=0$.
4. If $X$ is a solution for $K$ and for $K'$, then $K=K'$.

*Proof.* (1): $(X+H)^2=X^2+XH+HX+H^2$. (3): $B_1^2-B_2^2=B_1(B_1-B_2)+(B_1-B_2)B_2$. (4): $K=\mathcal L(X)+\mathcal R(X^2)=K'$. ∎ *(Formal: `residual_difference`, `solution_iff_difference`, `riccati_difference`, `source_unique`.)*

Part (4) says that a solution determines its source. Where the source is defined afterwards, as $\mathcal L(X)+\mathcal R(X^2)$ of the solution chosen, the second principle is an identity and restricts nothing; it can have content only when the source, or a law for the source, is given independently of the solution.

## An obstruction for two first-order relations

**I.04.T05 (Theorem; formal).** Let $D_1$, $D_2$ be two maps of a commutative ring with the product rule and $B_1$, $B_2$ two coefficients with $D_1B_2\neq D_2B_1$. Then no invertible $G$ satisfies both $D_1G=B_1G$ and $D_2G=B_2G$ with $D_1D_2G=D_2D_1G$.

*Proof.* From the two relations, $D_1D_2G=(D_1B_2+B_2B_1)G$ and $D_2D_1G=(D_2B_1+B_1B_2)G$. Their equality and the invertibility of $G$ give $D_1B_2=D_2B_1$. ∎ *(Formal: `row_system_obstruction`.)*

Each of the two relations may have invertible solutions separately. Their joint compatibility, for an invertible common solution on which the two derivations commute, needs the condition $D_1B_2=D_2B_1$, which is the closedness of the pair $(B_1,B_2)$. This connects the first half of the chapter with the second.

## Integrability of a response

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

## The equations of chapter 4, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $S=\bigcap_iR_i$ | relations on one set of objects |
| $g\in S\Leftrightarrow\sigma g\in S$ | $\sigma$ preserves every $R_i$ in both directions |
| $D_1B_2=D_2B_1$ | necessary for a common invertible solution of two first-order relations with commuting $D_1$, $D_2$ |
| $d\alpha=0$ | necessary for $\alpha=dS$; sufficient on a simply connected domain |
| $\oint\alpha=0$ over generators of the first homology | necessary and sufficient, with $d\alpha=0$, on a connected open domain |

## Conditions and open points of chapter 4

**Conditional results.** I.04.T05 holds for a commutative ring and an invertible $G$. I.04.T06 is local. The global statement is the cited theorem I.04.K01.

**Representability alone.** Rendering a relation as a subset, and a response as a one-form, are representations chosen for these statements.

**Missing steps.**
- Integrability is treated for a one-form only; the theorem on periods is cited and not proved here.
- Periods of responses on spaces of field histories are not claimed.
