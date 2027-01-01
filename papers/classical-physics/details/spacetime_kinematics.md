# Spacetime kinematics

**Results of Paper I restated and used.** The chapter uses the action of a change of scale on directions of opposite weight (I.10.T04), and one temporal and three spatial directions, each under its condition (I.09.C01, I.09.C02). A dual vector, the pair of frequency and wave number, transforms by the inverse transpose of the map of increments (I.12.T02). The statements of I.12 on families of transformations are proved here in full.

**Premises of this chapter.** The leading route is the action of a change of scale on two directions of weights $1$ and $-1$ (I.10.T04), with the sum and the difference of a converted time and a length assigned to them; the assignment is a choice (II.02.C05). Its members form a one-parameter group inverted by the reflection, so that K1 below is satisfied, with the hyperbolic sign (II.02.T06). Without the assignment there are two alternative premises, each a choice; under them the sign that distinguishes the branches is a datum.

- *(K1) A one-parameter group with reflection.* The transformations $J(\eta)$ of the increments $(dt,dx)$ form a group, $J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2)$, differentiable in $\eta$, and the reflection $R=\mathrm{diag}(1,-1)$ of the direction inverts them: $R\,J(\eta)\,R=J(\eta)^{-1}$.
- *(K2) Alternatively: reciprocity and closure* of a family of maps, with no parameter assumed. *Reciprocity:* the map from the second description to the first is the reflected map, $(RJR)\,J=1$. *Closure:* the product of two members is a member. This second route, for members of determinant one, gives the normal forms of the same three branches, with either sign of the diagonal entries; the members through the identity are of the same three forms (Appendix A.2 (The same members from reciprocity and closure)).

**Standing rule.** The basic readings are the entries of the maps, and frequency and wave number. A rate of place appears only as a ratio of two entries. No universal bound on rates is derived or assumed.

**Notation.** $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ acts on $(dt,dx)$. $B$ is the generator, $J(\eta)=e^{\eta B}$. $(\omega,k)$ are frequency and wave number; $\omega_0$ is the frequency of a process in the description in which it stays at one place.

**Known results.** The transformations of the hyperbolic branch have the form of the Lorentz transformations, with $c_*$ in the place of their constant Lorentz (1904), Einstein (1905a); their derivation from reciprocity and a law of composition, without a postulate on light, goes back to von Ignatowsky (1910). II.02.T01 to II.02.C02 follow that known route in the variables of this paper; the statements in terms of frequency and wave number (II.02.T05, II.02.C03) and the counterexample II.02.X01 are worked out here.

## The generator and the three branches

**II.02.T01 (Theorem; formal).** Under K1 the generator $B$ satisfies $RBR=-B$. This holds exactly when its diagonal vanishes,

$$B=\begin{pmatrix}0&p\\q&0\end{pmatrix},\qquad\text{and then}\qquad B^2=pq\cdot I .$$

*Proof.* Differentiate $RJ(\eta)R=J(-\eta)$ at $\eta=0$: $RBR=-B$. For $B=\begin{pmatrix}k_{00}&k_{01}\\k_{10}&k_{11}\end{pmatrix}$, $RBR=\begin{pmatrix}k_{00}&-k_{01}\\-k_{10}&k_{11}\end{pmatrix}$, which equals $-B$ exactly when $k_{00}=k_{11}=0$. The square follows by direct multiplication. ∎ *(Formal: `group_law_generator_odd`, `generator_form`, `generator_square`; from K1 as worded, $J(0)=1$ and $RJ(\eta)R=J(-\eta)$, `reflection_inverse_is_opposite_member`, and the form of $B$ with its square, `one_parameter_group_generator_form`.)*

Because $B^2$ is a multiple of the identity, the exponential is elementary: with $\lambda^2=pq$,

$$\begin{aligned}&J(\eta)=C(\eta)\,I+S(\eta)\,B,\\&C''=pq\,C,\ C(0)=1,\ C'(0)=0;\qquad S''=pq\,S,\ S(0)=0,\ S'(0)=1 .\end{aligned}$$

**II.02.T02 (Theorem, the three branches; formal).** *(Proof: Appendix M.1.)* The sign of $pq$ is a datum and distinguishes three branches.

| $pq$ | Branch | Members | Invariant |
|---|---|---|---|
| positive | hyperbolic | $\begin{pmatrix}\cosh\zeta&\sinh\zeta/c_*\\c_*\sinh\zeta&\cosh\zeta\end{pmatrix}$, $\zeta=\lambda\eta$ | $c_*^2dt^2-dx^2$ |
| zero, $p=0$ | shear | $\begin{pmatrix}1&0\\q\eta&1\end{pmatrix}$ | $dt$ |
| zero, $q=0$ | shear | $\begin{pmatrix}1&p\eta\\0&1\end{pmatrix}$ | $dx$ |
| negative | circular | $\begin{pmatrix}\cos\theta&-\sin\theta/c_*\\c_*\sin\theta&\cos\theta\end{pmatrix}$, $\theta=\sqrt{-pq}\,\eta$ | $c_*^2dt^2+dx^2$ |

The case $pq=0$ is the common limit of the two other branches: with $\lambda^2=pq$ in the hyperbolic branch, $C(\eta)=\cosh\lambda\eta\to1$ and $S(\eta)=\sinh(\lambda\eta)/\lambda\to\eta$ as $pq$ tends to zero with $B$ convergent, uniformly for bounded $\eta$, and the same with the circular functions from the other side, so that $J(\eta)\to I+\eta B$: a shear, determined by the entry of $B$ whose limit is not zero (the identity when both entries tend to zero). In the circular branch the entry $a=\cos\theta$ is negative for some parameters, so that some members of the group reverse the order of two events at one place. In the other branches $a>0$ throughout. The table is written for $p,q>0$ (hyperbolic) and $q>0>p$ (circular). For $p,q<0$ the hyperbolic member is that of $-\zeta$; for $p>0>q$ the circular member is that of $-\theta$ (in the circular branch $c_*=\sqrt{-q/p}$); and $p=q=0$ gives the identity. *(Formal: `time_direction_kept`, `sign_of_K`, `time_factor_branches`; the members, `exp_generator_hyperbolic`, `exp_generator_shear_lower`, `exp_generator_shear_upper`, `exp_generator_circular`, `exp_generator_hyperbolic_neg`, `exp_generator_circular_neg`; what is kept, `event_interval_invariant`, `shear_members_invariants`, `circular_member_invariant`; the coefficients and their limits, `hyp_member_coefficients`, `hyperbolic_coefficients_tend_to_shear`, `circular_coefficients_tend_to_shear`, and for the circular member `circular_member_coefficients`; the limit of the matrices $J(\eta)$, uniform for bounded $\eta$ and with no condition on the sign of $pq$, `members_tend_to_shear`; that a group under K1 is the exponential of its generator, `reflection_group_is_exponential`, and for matrices of any size `one_parameter_group_is_exponential`.)*

**II.02.C01 (Conditional theorem, the hyperbolic branch; formal).** *(Proof: Appendix M.1.)* For $p,q>0$ put $\lambda=\sqrt{pq}$ and $c_*=\sqrt{q/p}$. Then $p/\lambda=1/c_*$ and $q/\lambda=c_*$, the members are those of the table, $J(\zeta_2)J(\zeta_1)=J(\zeta_1+\zeta_2)$, and $J(\zeta)^{-1}=J(-\zeta)=RJ(\zeta)R$. *(Formal: `characteristic_constant`, `hyp_add`, `hyp_inverse`, `hyp_reflection`, `hyp_deriv`, `hyp_zero`, `generated_group_unique`, `exp_generator_hyperbolic`; that $J'(\eta)=J(\eta)B$ follows from the group law, `group_law_gives_linear_equation`, and that the group is the exponential of its generator, `one_parameter_group_is_exponential`, `reflection_group_is_exponential`.)*

$c_*$ is the *characteristic constant of the family*: the ratio in which the generator mixes the temporal and the spatial increment. It is a property of the family. Two families of actions may have different constants, and nothing derived here makes them equal.

## The same members from reciprocity and closure

**II.02.C02 (Conditional theorem, under K2; formal).** *Conditions.* Throughout, the members have determinant one and, where the branch through the identity is meant, also $a>0$.

1. If $(RJR)J=1$ then $(\det J)^2=1$; on the branch through the identity $\det J=1$ and $d=a$.
2. In a family of such maps closed under composition, equality of the diagonal entries of a product gives $b_2c_1=c_2b_1$; if some member has $c\ne0$ there is one constant $K$ with $b=Kc$ for all members.
3. If some member has $c\ne0$, the members are $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$ with $a^2-Kc^2=1$; they compose by $a_3=a_2a_1+Kc_2c_1$, $c_3=c_2a_1+a_2c_1$.
4. The family is contained in the normal form of (3), or in the shear with $c=0$ for every member. Where $K>0$ and all members have $a>0$, it is the full hyperbolic family when the parameters of the members contain an interval about zero.

*Proof.* (1) $RJR=\begin{pmatrix}a&-b\\-c&d\end{pmatrix}$, and $(RJR)J=\begin{pmatrix}a^2-bc&b(a-d)\\c(d-a)&d^2-bc\end{pmatrix}$. Equal to the identity, it gives $a=d$ where $b$ or $c$ is not zero, and $a^2-bc=1=\det J$; for $b=c=0$ it gives $a^2=d^2=1$, and $\det J=1$ gives $a=d$. (2) The diagonal entries of $J_2J_1$ are $a_2a_1+b_2c_1$ and $c_2b_1+a_2a_1$; equal by (1) for the product. (3) Substitution. (4) If no member has $c\ne0$, then $a=d=\pm1$ by (1) and the determinant; the other assertions are shown in the paragraph that follows. ∎ *(Formal: `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `closure_gives_K`, `member_normal_form_relation`, `collinear_group`; the form of the members in (3), `collinear_member_form`; that a member with $a>0$ and $K>0$ is the hyperbolic member of exactly one parameter, with $c_*=1/\sqrt K$, `normal_form_member_is_hyperbolic`; the full family from an interval of parameters, `closed_family_with_interval_is_hyperbolic_family`.)*

The sign of $K$ gives the branches again: $K=1/c_*^2>0$ is the hyperbolic one. For $K>0$ the condition $a^2=1+Kc^2$ admits both signs of $a$, and for the shears $a=\pm1$: the members with $a>0$ are those of II.02.T02, the others are their negatives; for $K<0$ both signs belong to one circle. (The shear with $c=0$ for every member and $b\ne0$ is not of the form $b=Kc$ and stands beside them.) The full hyperbolic family is obtained from an interval of parameters, because a set of real numbers closed under addition that contains an interval about zero is the whole line (formal: `additive_set_with_interval_is_line`; for the members themselves, `closed_family_with_interval_is_hyperbolic_family`). Composition alone leaves this sign open. If moreover $a>0$ is required of every member, and not only near the identity (every member preserves the order of events at one place), then $K\ge0$. Indeed, for $K<0$ a member has the entry $a=\cos\theta$ with $0<|\theta|<\pi/2$, the parameters of its powers are the multiples of $\theta$, and for the least $n$ with $n|\theta|\ge\pi/2$ the power has $a=\cos n\theta\le0$ (formal: `circular_member_reaches_nonpositive`). The circular branch is excluded by that requirement, which is a further condition and not part of K2. There is a further criterion: a one-parameter group over the whole line with $a>0$ throughout and $pq\ne0$ has $K>0$, because the circular branch reaches $a<0$ (II.02.T02). This paper only records the criterion and retains the alternatives.

## Rates within the hyperbolic branch

**II.02.T03 (Theorem; formal).** In the hyperbolic branch let $u=c/a=c_*\tanh\zeta$ be the ratio of the two entries of the first column: the rate of place, in the second description, of a point at rest in the first. Then

1. $|u|<c_*$;
2. for two members in succession, $u_{31}=\dfrac{u_{32}+u_{21}}{1+u_{32}u_{21}/c_*^2}$;
3. the two rates $\pm c_*$ are fixed by composition with every member;
4. $\cosh\zeta=1/\sqrt{1-u^2/c_*^2}$.

*Proof.* (1) $|\tanh|<1$. (2) The addition formula of $\tanh$, or directly $c_3/a_3$ from II.02.C02 (3). (3) Put $u_{21}=\pm c_*$ in (2). (4) $\cosh^2=1/(1-\tanh^2)$. ∎ *(Formal: `speed_bound`, `velocity_composition`, `collinear_group`, `cosh_from_velocity`, `factor_from_velocity`, `hyp_add`; for (3) with the denominator of a member, `fixed_rates_of_member`.)*

**What the bound is and is not.** Statement 1 says that the members of *this* family are labelled by ratios below *its* constant. It is a statement about a parametrization. It does not say that a process described by another family of actions, with another constant, has its rates bounded by $c_*$; and it does not say that all families share one constant.

## Readings of time and of frequency

The figure below shows the relation between frequency and wave number that the family preserves. It illustrates the following statement.

<!-- figure: hyperbolic_family -->

**II.02.T04 (Theorem; formal).** In the hyperbolic branch:

1. $c_*^2dt'^2-dx'^2=c_*^2dt^2-dx^2$;
2. the dual vector $(\omega,-k)$ of the phase $\omega\,dt-k\,dx$ transforms by the inverse transpose of $J$ (equivalently, the pair $(\omega,k)$ transforms by $J^{\mathsf T}$), so that the phase is preserved; and the form $\omega^2-c_*^2k^2$ is preserved.

*Proof.* (1) Expand with the members of II.02.T02. (2) The phase is the pairing of an increment with a dual vector and is preserved by construction. For a member $J$, the matrix $J^{\mathsf T}$ is of the same form with $c_*$ replaced by $1/c_*$ in the off-diagonal entries, and the expansion is the same. ∎ *(Formal: `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `quadratic_form_kept`, `hyperbolic_phase_kept`.)*

**II.02.T05 (Theorem, the map written by frequency and wave number; formal).** Let a process have the frequency $\omega_0\ne0$ in the description in which it stays at one place, and the pair $(\omega,k)$, $k\neq0$, in another, the pair being defined by the phase: $\omega\,dt-k\,dx=\omega_0\,dt_0$ for all increments. Under reciprocity the map between the two descriptions is

$$a=\frac{\omega}{\omega_0},\qquad b=\frac{k}{\omega_0},\qquad c=\frac{\omega^2-\omega_0^2}{\omega_0\,k},\qquad d=a .$$

It is fixed by $(\omega_0;\omega,k)$ alone. Consequently:

1. *Time.* For a process that stays at one place, $dt=(\omega/\omega_0)\,dt_0$.
2. *Length.* The length, along the direction, of a body at rest in the first description, read at one time of the second, is multiplied by $\omega_0/\omega$, where $a=\omega/\omega_0>0$ (as it is throughout the hyperbolic branch through the identity). Lengths across the direction are taken as unchanged; this is a premise, not a consequence.
3. *The constant.* Two such maps along one direction compose to a map with equal diagonal entries exactly when $(\omega^2-\omega_0^2)/k^2$ is the same for both. Under closure this ratio is one constant of the family; where it is not zero it is $1/K$. In the hyperbolic branch, $K>0$, it is written $c_*^2$, and
$$\omega^2=\omega_0^2+c_*^2k^2 .$$

*Proof.* By the definition of the pair, the first row of the inverse map is $(\omega,-k)/\omega_0$; with determinant one (under reciprocity determinant $-1$ forces $b=0$, that is $k=0$, which is excluded) and equal diagonal entries (II.02.C02 (1)) the first row of the map is $(\omega,k)/\omega_0$, and $c=(a^2-1)/b$. (1) and (2) are read off from the entries. (3) is II.02.C02 (2) with $K=b/c$. ∎ *(This derivation, with the pair defined by the phase, is made here. Formal: `reciprocity_gives_unit_product`, `reciprocity_gives_equal_diagonal`, `reciprocity_excludes_negative_determinant`, `first_row_from_phase`, `entry_d`, `phase_all_increments`, `contraction`, `composite_diag`, `common_ratio`, `every_species`, `closure_gives_K`; the condition of (3) for two maps with different $\omega_0$, `common_ratio_two_rest_frequencies`.)*

The characteristic constant is therefore a ratio between a temporal and a spatial spectral scale, defined from frequencies and wave numbers. No velocity enters its definition.

**II.02.C03 (Conditional theorem, the matching condition; formal).** *Conditions.* The ratios are defined where both frequencies and both increments of time are non-zero; otherwise the statement is taken in the cross-multiplied form, $\omega_1\,dt_2=\omega_2\,dt_1$, with $dt_1\ne0$. The member that joins the two descriptions has a parameter $\zeta\ne0$. The ratio of two readings of time of one process and the ratio of its two readings of frequency are equal, $dt_2/\omega_2=dt_1/\omega_1$, for every direction of comparison exactly when $k=\omega u/c_*^2$ with $u$ the rate of place of the process. *Proof.* With $dx=u\,dt$: $dt'=dt\,(\cosh\zeta+(u/c_*)\sinh\zeta)$ and $\omega'=\omega\cosh\zeta+c_*k\sinh\zeta$; the difference $\omega\,dt'-\omega'\,dt=dt\,\sinh\zeta\,(\omega u/c_*-c_*k)$ vanishes for $\zeta\ne0$ exactly when $k=\omega u/c_*^2$. Along a unit vector $\mathbf n$ in space the same holds with $\mathbf n\cdot\mathbf u$ and $\mathbf n\cdot\mathbf k$ in place of $u$ and $k$, and $\mathbf n\cdot(\mathbf k-\omega\mathbf u/c_*^2)=0$ for every $\mathbf n$ exactly when $\mathbf k=\omega\mathbf u/c_*^2$. ∎

On the branch $\omega^2=\omega_0^2+c_*^2k^2$ of II.02.T05 (3), $\partial\omega/\partial k=c_*^2k/\omega$ (formal: `branch_packet_rate`), so the matching condition $k=\omega u/c_*^2$ is $u=\partial\omega/\partial k$: the process advances at the packet rate of its own branch, a condition in spectral readings alone. *(Formal, with both readings computed from the member and its transpose: in the form $dt_2/\omega_2=dt_1/\omega_1$, for every member at which $\omega_2\ne0$, `matching_condition_ratio_form`, and in the cross-multiplied form, `matching_condition_cross_multiplied`, both for the members along one direction; for every unit vector as direction of comparison, with $\mathbf k$ and $\mathbf u$ in space, `matching_from_map_iff` in the cross-multiplied form and `matching_ratios_from_map_iff` for the two ratios; for $\omega_1\ne0$: `time_frequency_difference`, `conservation_iff_matching`, `conservation_under_matching`, `temporal_law_matched_modes`, for the difference $\omega_2/\omega_1-dt_2/dt_1$; the packet rate, for the positive root, `branch_packet_rate`.)*

The relation between time and frequency therefore concerns a *matched* process and clock: a mode at rest, or a free mode that advances at its own rate of place. It does not hold for every pair of readings.

## Three dimensions

**II.02.C04 (Conditional theorem; one constant for all directions is assumed; formal).** *(Proof: Appendix M.8.)* *Conditions.* The statement on non-commutation applies to members with non-zero parameters along two distinct axes among the three. With each member extended by the identity on the two transverse components and the same constant for every direction, the generators $B_i$ of the transformations along the three directions, with respect to the parameter $\zeta$, and the generators $J_{ij}$ of the rotations satisfy

$$[B_i,B_j]=J_{ij},\qquad[J_{ij},B_k]=\delta_{jk}B_i-\delta_{ik}B_j,$$

and the composite of two transformations along different directions preserves $\omega^2-c_*^2|\mathbf k|^2$. Two transformations along different directions do not commute. *(Formal, for one constant $c\ne0$ and every direction: the brackets, `boost_brackets_general_constant`; the members as the exponentials of $\zeta B_i$, `exp_boost_generator`; what a member and a composite preserve, `member_along_keeps_relation`, `composite_members_keep_relation`; the non-commutation, `members_distinct_directions_do_not_commute`, `generated_members_distinct_directions_do_not_commute`. For unit constant, `bracket_boost_boost`, `bracket_turn_boost`, `bracket_turn_turn`, `boosts_do_not_commute`, and for the first and the second axis `exp_boost_first_axis`, `exp_boost_second_axis`, `members_two_axes_do_not_commute`, `generated_members_do_not_commute`; for the entries of two members, `relation_kept`, `composite_two_directions_keeps_relation`.)*

**II.02.X01 (Counterexample: one constant is needed, along a direction and across directions; formal).** (a) *One direction.* Two maps with $\omega_0=1$, $(\omega,k)=(5/4,3/4)$ and $(5/4,3/8)$ have the ratios $(\omega^2-\omega_0^2)/k^2=1$ and $4$. Their product has the diagonal entries $59/32$ and $43/16$: it is not a member (II.02.T05 (3)). (b) *Two perpendicular directions.* Apply the first map along $x$ and the second along $y$ to a process with $\omega_0=1$. In the order $x$, $y$ the result is $(\omega,k_x,k_y)=(25/16,\,3/4,\,15/32)$, which would need $c_*^2=164/89$; in the order $y$, $x$ it is $(25/16,\,15/16,\,3/8)$, which would need $c_*^2=41/29$. No single constant serves both composites: isotropy is lost, while each map still preserves the anisotropic form $\omega^2-k_x^2-4k_y^2$. *(Formal, that each map preserves its form, `relation_kept`; the arithmetic of (a) and of the composites of (b): `two_constants_one_direction`, `two_constants_two_directions`; that the matrices are the maps of II.02.T05, that each map of (b) leaves the other component unchanged and keeps $\omega^2-k_x^2-4k_y^2$, and the entries of the composites of (b), `two_constants_maps_and_composites`.)*

**II.02.C05 (Conditional theorem; under an assignment of two readings that is not derived; formal).** Let the two directions of a reciprocal block of scale, $\mathrm{diag}(e^\sigma,e^{-\sigma})$, be assigned the sum and the difference of a converted time and a length. In that basis the block is the hyperbolic member with parameter $\sigma$. A scalar second-order operator with constant coefficients that is preserved by one such block with $\sigma\neq0$ has no squared term in either direction; its principal part is a multiple of $\partial_T^2-\partial_x^2$. *(Proof: Appendix M.8. Formal: the block in the basis of sum and difference, `reciprocal_block_in_sum_difference`, and the vanishing of the two squared terms of a quadratic symbol, `principal_part_from_invariance`, `principal_part_reciprocal`. For an operator with terms of second order only, that it is preserved exactly when it has no squared term, `operator_preserved_iff_no_squared_term`, from its form under the block, `operator_under_reciprocal_block`; the form of the remaining term, `mixed_term_is_wave_operator`. For an operator that also has terms of lower order (`fullSecondOrderOperator`), its form under the block, `full_operator_under_reciprocal_block`; that it is preserved exactly when the squared terms and the two terms of first order vanish, `full_operator_preserved_iff`; that its second-order part is then preserved by itself, `principal_part_of_preserved_operator`. The operators act on functions of class $C^2$.)*

The assignment is a choice; with it the kinematics of this chapter is one reading of the scale block of I.21. The conversion constant is, in the first place, a conversion of units. That electromagnetic wave fronts follow these characteristic directions is a further identification, which this paper does not make (II.11.P01).

**II.02.T06 (Theorem, the hyperbolic members as the reciprocal action of a change of scale; formal).** In the theory a change of scale acts on a pair of directions of weights $1$ and $-1$ by the reciprocal block $\mathrm{diag}(e^\sigma,e^{-\sigma})$, and the pairing of the two directions is kept (I.10.T04). Let $y=c_*\,\Delta t$ and $\xi$ be a converted increment of time and an increment of length along one direction, read on the two directions as $u=y+\xi$ and $v=y-\xi$ (the correspondence of II.02.C05), and let $u'=e^\sigma u$, $v'=e^{-\sigma}v$. Then

$$y'=\cosh\sigma\,y+\sinh\sigma\,\xi,\qquad\xi'=\sinh\sigma\,y+\cosh\sigma\,\xi,\qquad y'^2-\xi'^2=u'v'=uv=y^2-\xi^2 .$$

The actions compose by addition of $\sigma$, with inverse $-\sigma$. With $p,q>0$, $\lambda=\sqrt{pq}$ and $c_*=\sqrt{q/p}$: $\lambda/c_*=p$ and $\lambda c_*=q$, and the derivative at zero of the member with parameter $\lambda\eta$ is the generator of II.02.T01 with the constants of II.02.C01. For the line $\xi=0$ of the first description the ratio of the transformed increments is $\xi'/\Delta t'=c_*\tanh\sigma$.

*Proof.* $y'=(u'+v')/2=\tfrac12[e^\sigma(y+\xi)+e^{-\sigma}(y-\xi)]$ and $\xi'=(u'-v')/2$; collect $\cosh\sigma=(e^\sigma+e^{-\sigma})/2$ and $\sinh\sigma=(e^\sigma-e^{-\sigma})/2$. $u'v'=e^\sigma e^{-\sigma}uv$. Composition is $e^\sigma e^\tau=e^{\sigma+\tau}$. The constants follow from $\sqrt{pq}=\sqrt p\sqrt q$ and $\sqrt{q/p}=\sqrt q/\sqrt p$. ∎ *(Formal: `reciprocal_scaling_hyperbolic`, `reciprocal_scaling_product`, `hyperbolic_compose`, `hyperbolic_inverse`, `hyperbolic_generator`, `branch_constants`, `derived_rate`.)*

The parameter of the family is the scale parameter $\sigma$. A rate of place does not enter the definition of the family; it is the derived ratio $c_*\tanh\sigma$ of two transformed increments, the rate of place written $u$ in II.02.T03, which is not the reading $u$ above.

## The equations of chapter 2, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, $B^2=pq\,I$ | K1: a one-parameter group inverted by the reflection; one direction |
| $c_*=\sqrt{q/p}$ | $p,q>0$; a constant of the family |
| $u=c_*\tanh\zeta$, $\lvert u\rvert<c_*$; composition of rates | members of one hyperbolic family |
| $a=\omega/\omega_0$, $b=k/\omega_0$ | reciprocity; the pair defined by the phase; $k\neq0$ |
| $\omega^2=\omega_0^2+c_*^2k^2$ | closure along the direction; $K>0$; $\omega_0\ne0$ |
| $dt_2/\omega_2=dt_1/\omega_1$ | matched process and clock |
| the brackets of II.02.C04 | one constant for all directions; transverse lengths unchanged |
| $u'=e^{\sigma}u$, $v'=e^{-\sigma}v$ | every real $\sigma$; the two readings of II.02.T06 |

**Data.** The type of a family is fixed by the sign of $pq$; under K1 the family is fixed in the hyperbolic branch by $c_*$, in the circular branch by the ratio $-q/p$, and at $pq=0$ by the direction of the shear. Under K2 the same data fix the full family (in the hyperbolic branch and for the shears, its members with $a>0$) when the parameters of the members contain an interval about zero; otherwise the family can be a part of it. A member is fixed by one parameter, or, where $k\ne0$, by the pair $(\omega,k)$ of one process with its $\omega_0$.

**Units.** $p$ has the unit of time over length per unit of parameter and $q$ of length over time per unit of parameter; $c_*$ has the unit of length over time; $\zeta$ is dimensionless.

## Conditions and open points of chapter 2

**Conditional.** The hyperbolic branch depends on the sign of $pq$ (II.02.C01); the collinear family on reciprocity and closure (II.02.C02); the relation of time and frequency on matching (II.02.C03); the statement in three dimensions on one constant for all directions (II.02.C04); and the reading of the scale block on an assignment (II.02.C05).

**Alternatives retained.** The two shear branches and the circular branch are retained, as are different constants for different families and different constants for different directions (II.02.X01 shows what is then lost).

**Not shown.**
- Which branch a given family of actions realizes: the sign of $pq$ is data.
- That two families share a constant.
- The same constant for all directions: assumed in II.02.C04.
- A universal bound on rates: not derived, and not claimed.
