# Interacting fields: generators and evolution

**Results used.** The chapter uses the bosonic operators (III.05.T05), the closed form and its operator (III.02.C02, in its abstract steps), and the spectral theorem and the unitary group (III.01.K01; cited).

**Premises of this chapter.** The premises are the selected realizations stated below.

- *(N1) Two modes with addition energies.* The energy needed to add a particle to the mode $j$ depends on the occupations: $r_1(n,m)$, $r_2(n,m)$.
- *(N2) The cross response* $r_1=\epsilon_1+g_{12}m$, $r_2=\epsilon_2+g_{21}n$: a selection.
- *(N3) The phase rule* with the action constant $\hbar>0$: a selection.
- *(N4) The continuum data.* Dimension $d\ge1$; finitely many bosonic species; the one-particle energy $h_0=\epsilon+\kappa(-\Delta)^s$ with $\epsilon\ge0$, $\kappa>0$ and $s$ a positive integer; bounded non-negative contact terms in which up to $p$ particles meet at a point; and in each sector of $n$ particles a bounded non-negative self-adjoint collective term $B_n$.

**The spaces and the forms, written out.** The sector of $n$ particles is the space $\mathcal F_n$ of square-integrable functions of $n$ points of $\mathbb R^d$, with values in the internal indices of the species, symmetric under exchange of the particles; the full space is the sum of the sectors, with the sum of their inner products, and its vectors with finitely many non-zero components are the vectors with finitely many particles. For smooth $\psi\in\mathcal F_n$ (and by continuity on the form domain, III.07.C01) let $T_{r,n}\psi(x,Y)$ be $\psi$ with its first $r$ points set equal to $x$, $Y$ standing for the other $n-r$ points. The forms are

$$\begin{aligned}q_{0,n}[\psi]&=n\epsilon\lVert\psi\rVert^2+\kappa\sum_{j=1}^n\int|k_j|^{2s}|\widehat\psi(k)|^2dk,\\q_{r,n}[\psi]&=\binom nr\int dx\,dY\,\big\langle T_{r,n}\psi(x,Y),\,(W_r(x)\otimes I)\,T_{r,n}\psi(x,Y)\big\rangle,\end{aligned}$$

$$q_n=q_{0,n}+\sum_{r=2}^{\min(p,n)}q_{r,n},$$

with each $W_r$ a measurable, essentially bounded function whose values are positive semidefinite matrices on the internal indices of $r$ particles, and the form of the sector without particles equal to zero. The factor $\binom nr$ is the number of groups of $r$ particles: $r$ annihilations at a point $x$ applied to $\psi$ give $\sqrt{n!/(n-r)!}\,T_{r,n}\psi(x,Y)$. The smeared operators of chapter 10 are $(a(f)\psi)_{n-1}(Y)=\sqrt n\int\bar f(x)\,\psi_n(x,Y)\,dx$ and its adjoint on vectors with finitely many particles.

The results are for bosons. Nothing here is claimed for fermions.

**Known results.** The closed form and its unique self-adjoint generator (III.07.C02) are obtained by the representation theorem for closed non-negative forms (Reed and Simon (1975, 1980), vol. I, Theorem VIII.15); the unitary evolution is then given by the theorem of Stone (1932).

## Two modes

**III.07.T02 (Theorem, the energy from addition energies; formal).**

1. If the energy $E_{nm}$ depends on the occupations only, then $r_1(n,m)+r_2(n+1,m)=r_2(n,m)+r_1(n,m+1)$.
2. Conversely this closure is sufficient on non-negative occupations: the sum of the increments along any monotone path depends on its end point only.
3. Under N2 closure holds exactly when $g_{12}=g_{21}=:g$, and then, with $E_{00}=0$,
$$E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm,\qquad H=\epsilon_1N_1+\epsilon_2N_2+g\,N_1N_2 .$$
4. For $\epsilon_1,\epsilon_2,g\ge0$ the energy is non-negative; for $g<0$ it is unbounded below along $n=m$.

*Proof.* (1) Both sides are $E_{n+1,m+1}-E_{nm}$. (2) Two monotone paths with the same ends differ by a sequence of exchanges of two adjacent steps, each of which the closure leaves unchanged. (3) $\epsilon_1+g_{12}m+\epsilon_2+g_{21}(n+1)=\epsilon_2+g_{21}n+\epsilon_1+g_{12}(m+1)$ exactly when $g_{21}=g_{12}$; sum the increments along the path first in $n$, then in $m$. ∎ *(Formal: `endpoint_energy_gives_closure`, `closure_gives_endpoint_energy`, `closure_gives_reciprocity`, `energy_from_increments`, `energy_unbounded_below`, `path_independent`, `closure_iff_reciprocity`, `energy_unique_from_increments`, `energy_bounded_below`, `energy_formula`.)*

Closure is the condition of Paper I, chapter 4, that a response be the difference of a function, here in a discrete form. It holds also for $g=0$ and does not force a coupling.

**III.07.T01 (Theorem, the two-mode generator and its evolution; formal).** On the domain $\{c:\sum_{n,m}E_{nm}^2|c_{nm}|^2<\infty\}$ the diagonal operator $H$ is self-adjoint. $U(t)|n,m\rangle=e^{-iE_{nm}t/\hbar}|n,m\rangle$ satisfies $U(t+s)=U(t)U(s)$, preserves $\sum|c_{nm}|^2$, is strongly continuous, and on the domain $i\hbar\,\dot c=Hc$ at every time.

*Proof.* A multiplication operator by a real sequence on its maximal domain is self-adjoint: it is symmetric, and if $\sum_{n,m}\bar d_{nm}E_{nm}c_{nm}$ is bounded by a multiple of $\lVert c\rVert$ for all $c$ of finite support then $E\,d$ is square-summable. The rest is read from the phases. ∎ *(Formal: `diagonal_selfadjoint`, `phase_group_law`, `phase_norm`, `phase_strongly_continuous`, `phase_equation_every_time`, on components; as statements on $U(t)$ (`diagonalEvolution`) on square-summable sequences, with the constant $\hbar$: `diagonalEvolution_add`, `diagonalEvolution_zero`, `diagonalEvolution_norm`, `diagonalEvolution_continuous`, the group law, the norm and the continuity at every time; `diagonalEvolution_domain`, `diagonalEvolution_hasDerivAt`, that $U(t)$ keeps the domain, commutes with $H$ there, and gives the equation at every time.)*

**III.07.T03 (Theorem, the two principles in the model; formal).** The first principle is realized by two different actions on histories, $i\hbar\,\partial_t$ and $H$, agreeing on the solutions. With $X=-iH/\hbar$, which does not depend on the time ($X'=0$), on the domain of $H^2$: $X'+X^2=-H^2/\hbar^2$. *(Formal: `distinct_actions`, for the fact that the two actions are different; `quadratic_relation_on_domain`, the relation $X^2=-H^2/\hbar^2$ on the domain of $H^2$, for the constant $X$.)*

The source $-H^2/\hbar^2$ is here defined from the generator; by the test stated in Appendix A.0 this is a remark on form, which by itself predicts nothing.

## The continuum: contact terms

The figure below gives the least order admitted by the criterion. It illustrates the statement that follows.

<!-- figure: contact_criterion -->

**III.07.C01 (Conditional theorem, the criterion $2s>d(p-1)$; under N4 without collective terms; formal in its inequalities).** *Conditions.* $T_{r,n}$ is defined on smooth rapidly decreasing symmetric functions and extended by continuity (Appendix M.3 and M.10); it is not defined on arbitrary square-integrable functions. For $2\le r\le\min(p,n)$ and $2s>d(r-1)$ there is a constant $C_{n,r}$ with

$$\lVert T_{r,n}\psi\rVert^2\le C_{n,r}\big(\lVert\psi\rVert^2+q_{0,n}[\psi]\big),$$

where $q_{0,n}$ is the form of the free energy. Hence for $2s>d(p-1)$ the form $q_n$ with contact terms is closed and non-negative on the form domain of $q_{0,n}$, its norm is equivalent to that of the symmetric Sobolev space of order $s$, and smooth symmetric functions of compact support are dense.

*Proof (the steps).* The set where $r$ points of $\mathbb R^d$ coincide is a subspace of codimension $c=d(r-1)$. The Fourier transform of the restriction to it is the integral of $\widehat\psi$ over the $c$ transverse frequencies $\xi$. By the weighted Cauchy–Schwarz inequality, $|\int f\,d\xi|^2\le\int w^{-1}d\xi\cdot\int w|f|^2d\xi$ with $w=(1+|\xi|^2)^s$, and $\int_{\mathbb R^c}(1+|\xi|^2)^{-s}d\xi<\infty$ exactly when $2s>c$. For integer $s\ge1$ the comparison $(1+\sum_ja_j)^s\le(n+1)^{s-1}(1+\sum_ja_j^s)$ relates the weight to the free form. ∎ *(Formal: `weighted_cauchy_schwarz`, `weight_integrable_iff`, `weight_comparison`, `weight_comparison_lower`. The Fourier transform of the restriction, the extension by continuity, the density of smooth functions and the assembly on the sectors are carried out by hand in Appendix M.3 and M.10, since Mathlib has no space of symmetric functions of several points.)*

*Remark.* The comparison $(1+\sum_ja_j)^s\le(n+1)^{s-1}(1+\sum_ja_j^s)$ is the convexity of $t\mapsto t^s$ and holds for every real $s\ge1$ *(formal: `weight_comparison_real`)*; the other steps do not use that $s$ is an integer, so the estimate holds with N4 read for real $s\ge1$ (by hand).

**III.07.X01 (Example: where the criterion places the cases; formal in part).** For $d=1$, $p=2$, $s=1$ one has $c=1<2$, and the case satisfies the criterion. For $d=3$, $p=2$ the criterion $2s>3$ requires, for integer $s$, that $s\ge2$: a kinetic term of fourth order in the derivatives. For $d=2$, $p=2$, $s=1$ one has $c=2s$, and the integral diverges logarithmically. The contact of two particles in three dimensions with a second-order kinetic term is outside what is proved. *(Formal, for the three cases: `weight_integrable_iff`, `cases_of_the_criterion`, `criterion_cases`, `border_integral_log`.)*

## The generator and the evolution on the full space

**III.07.C02 (Conditional theorem, the contact branch; under N4; the abstract steps formal, the spectral theorem cited).** For $2s>d(p-1)$:

1. the sum over sectors $q=\bigoplus_nq_n$ is a densely defined, closed, non-negative form;
2. there is exactly one self-adjoint non-negative $H$ with this form, and it maps each sector into itself (the form is a sum over sectors, so the conservation of the number of particles is built into the model, not derived);
3. $U(t)=e^{-itH/\hbar}$ is a strongly continuous unitary group; it solves $i\hbar\dot\psi=H\psi$ on the domain and in the weak form on the form domain; solutions are unique among functions with values in the form domain that are continuous in the norm of the space (Appendix M.10; for $v$ in the domain of $H$ the difference quotient of $U(t)v$ converges in norm and $q(U(t)v,\phi)=\langle HU(t)v,\phi\rangle$).

*(Formal: `form_identity`, `ham_mem`, `ham_val`, `operator_unique`, `H_selfadjoint`, `R_positive`, `H_nonneg`, `ham_inner_real`, `ham_nonneg`, for the passage from a closed form to its operator; `strong_unique`, for differentiable solutions with values in the domain. The sum over sectors, the invariance of each sector and the weak form are by hand. The unitary group is given by the cited theorem. Proof: Appendix M.2 and M.10.)*

## Local and collective terms together

**III.07.C03 (Conditional theorem, coexistence; under the hypotheses of III.07.C02, with the collective terms of N4; formal in its abstract steps).** With $\widetilde q_n=q_n+\langle\psi,B_n\psi\rangle$:

1. $\lVert\psi\rVert^2+q_n[\psi]\le\lVert\psi\rVert^2+\widetilde q_n[\psi]\le(1+\lVert B_n\rVert)\big(\lVert\psi\rVert^2+q_n[\psi]\big)$: the form norms are equivalent in each sector;
2. $\widetilde q$ has a unique self-adjoint operator $\widetilde H$, with the same domain as $H$ in each sector and $\widetilde H_n=H_n+B_n$;
3. statements 1 to 3 of III.07.C02 hold for $\widetilde q$, $\widetilde H$, $\widetilde U$.

No commutation relation between $H_n$ and $B_n$ is used. *(Proof: Appendix M.2 and M.10. Formal: `form_norms_comparable`, `form_norms_equivalent`, the equivalence of the form norms; `new_form_space_complete`, `ham_of_sum_nonneg`, the completeness of the new form space and the sum of the operators; `operator_of_sum`, `ham_of_sum`, the sum with that completeness as a hypothesis; `form_identity`, `operator_unique`. The use on the sectors, the sum over sectors and item 3 are by hand.)*

The bounds $\lVert B_n\rVert$ may grow with $n$; nothing uniform in $n$ is used, and the full domain of $\widetilde q$ may be smaller than that of $q$.

**III.07.T04 (Theorem, the two terms need not commute; formal).** For bounded $A$, $B$: if $e^{t(A+B)}=e^{tA}e^{tB}$ for all $t$, then $AB=BA$. *(Formal: `factorization_forces_commuting` for bounded $A$, $B$; `product_group_forces_commuting` for the groups.)* For the unbounded local term the statement is used in its form for unitary groups: if $\widetilde U(t)=U(t)W(t)$ for all $t$ with $U$, $W$ the groups of the two terms, then $U(t)$ and $W(s)$ commute for all $s$, $t$.

Hence, when the evolutions of the local and the collective term do not commute, the evolution of their sum is not at all times the product of their evolutions: applying one evolution after the other does not give the evolution of the sum. Neither term is required in every system; some $B_n$ may vanish.

## The equations of chapter 7, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$ self-adjoint | two modes; the maximal domain |
| $\lVert T_{r,n}\psi\rVert^2\le C(\lVert\psi\rVert^2+q_{0,n}[\psi])$ | $2s>d(r-1)$ |
| unique self-adjoint $H$; unitary $U(t)$ | $2s>d(p-1)$; bounded non-negative contact terms; bosons |
| $\widetilde H_n=H_n+B_n$ | $B_n$ bounded, non-negative, self-adjoint, in each sector |

**Evidence by kind of model.** *Finite dimension:* none of this chapter. *Finite modes:* Appendix A.7 (Two modes), formal. *Continuum:* Appendix A.7 (The continuum: contact terms) to Appendix A.7 (Local and collective terms together), by hand on the sectors, with the inequalities and the abstract steps formal and the spectral theorem cited.

## Conditions and open points of chapter 7

**Conditional.** Three results are conditional: the control of the contact terms for $2s>d(p-1)$ (III.07.C01); the generator and the evolution of the contact branch (III.07.C02); and the coexistence with collective terms (III.07.C03).

**Not shown.**
- The case $2s\le d(p-1)$, which includes two-particle contact in three dimensions with a second-order kinetic term.
- Fermions with interaction.
- Collective terms that are unbounded in a sector or not bounded below.
- A formal statement of the continuum on spaces of symmetric functions.
- Whether the contact and the collective terms of N4 follow from the two principles: they are data.
