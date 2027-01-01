# Kinematics and geometric dynamics at the level of the foundation

**Starting point.** The chapter uses the collinear transformations of the kinematics. The geometric dynamics has two inputs, which are named as such: the *null source law* and *conservation of the source*.

**Proven results taken from other chapters.** This chapter uses the one temporal and three spatial directions under their conditions (I.09.C01, I.09.C02); the effective metric and the clock rate on a configuration (I.10.T01), for the metric of I.12.D01; and composable evolution and its generator (I.06.T01, I.06.T04).

**Choices introduced in this chapter.** (i) *Reciprocity*: the transformation from the second description to the first is the reflection of the transformation from the first to the second, $J^{-1}=RJR$. (ii) *Closure*: the collinear transformations form a family closed under composition. (iii) The geometric dynamics takes a metric with its torsion-free connection as the effective geometry, the null source law, and conservation of the source. Each of these is a choice or an input. Alternatives are listed in Appendix A.12 (Conditions and open points of chapter 12).

**Standing rule.** The transformations are written by their matrix entries and by frequency and wave number. No velocity is taken as basic, and no universal bound of speed is asserted.

**Notation.** $J=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ maps the increments $(dt_1,dx_1)$ of one description to those of another. $K$ is the constant of a closed family. In a product with $J$, $R=\mathrm{diag}(1,-1)$ is the reflection. $(\omega,k)$ are frequency and wave number. $R_{ab}$, $R$ are the Ricci tensor and the scalar curvature of a metric $g_{ab}$; $T_{ab}$ is a source; $\kappa$ a coupling constant.

**Known results.** The derivation of a one-parameter family of kinematic maps from reciprocity and closure follows the route of von Ignatowsky (1910); the hyperbolic members are the transformations of Lorentz (1904) and Einstein (1905a). The route from horizons to a field equation is that of Jacobson (1995). The contracted identity of I.12.T04 is the contracted Bianchi identity, and the motion of a conserved pressureless source on geodesics (I.12.C05) is a standard consequence of conservation.

## Families of transformations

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

## Readings of clock and frequency

**I.12.T02 (Theorem; formal).** *(Proof: Appendix M.9.)* In the hyperbolic branch:

1. *Events.* $c_*^2\,dt'^2-dx'^2=c_*^2\,dt^2-dx^2$.
2. *Frequency and wave number*: the dual vector $(\omega,-k)$ transforms by the inverse transpose, and $\omega'^2-c_*^2k'^2=\omega^2-c_*^2k^2$. The phase is kept: $\omega'\,dt'-k'\,dx'=\omega\,dt-k\,dx$.

*(Formal: `event_interval_invariant`, `dispersion_invariant`, `spectral_invariant`, `hyperbolic_phase_kept`.)*

*Why these invariants.* The phase is kept because it is the pairing of an event increment with a dual vector, and a dual vector transforms by the inverse transpose of an invertible map of increments (core form C4 of the scale-dependent form). The quadratic invariants are then not chosen: they are what the closed family keeps.

**I.12.C03 (Conditional theorem, the matching condition; formal).** *(Proof: Appendix M.9.)* The ratio of two clock readings, $dt_2/dt_1$, and the ratio of two frequency readings, $\omega_2/\omega_1$, of one process, where the readings in the denominators are not zero (otherwise in the form $\omega_1dt_2=\omega_2dt_1$, with $dt_1\ne0$), agree for every direction of comparison and a parameter $\eta\ne0$ exactly when $k=\omega u/c_*^2$, with $u$ the rate of place of the process. *(Formal: `conservation_iff_matching`, `temporal_law_matched_modes`, `time_frequency_difference`; in the form $\omega_1dt_2=\omega_2dt_1$, with $\omega_1=0$ included, `matching_cross_multiplied`; in the same form with $dt_2$ and $\omega_2$ taken from the map and with unit vectors as directions of comparison, `matching_from_map_iff`, from `matching_readings_from_map`, `matching_unit_directions`; for the two ratios themselves, with denominators that are not zero, `matching_ratios_from_map_iff`, by `matching_ratio_form`.)*

So the conservation of the ratio of a time reading to a frequency reading of one process, $dt_2/\omega_2=dt_1/\omega_1$ for frequencies that are not zero, is a statement about *matched* processes; it is the temporal law of the deformation theory. It holds for a mode at rest and on a free branch with $\omega^2-c_*^2k^2$ constant, at its own rate of place; it is not a property of every pair of readings.

## Transport

**I.12.T03 (Theorem; formal).** *(Proof: Appendix M.9.)* For frames $F_a$ at the labels of a discrete family, the transports $F_bF_a^{-1}$ compose, $(F_cF_b^{-1})(F_bF_a^{-1})=F_cF_a^{-1}$, and transports along two paths with the same first and last label agree. *(Formal: `transport_compose`, `transport_compatible`.)*

This is the two-way evolution of I.06.T01 read with the label as a scale or a place. It is exact for discrete labels; no limit is used.

## Effective geometry, sources, coupling, compatibility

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

## The equations of chapter 12, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| members $\begin{pmatrix}a&Kc\\c&a\end{pmatrix}$, $a^2-Kc^2=1$ | reciprocity; closure; one direction; determinant one; some member with $c\ne0$ |
| $B^2=pq\,I$; three branches by the sign of $pq$ | a differentiable one-parameter group with reflection |
| $c_*=\sqrt{q/p}$ | the hyperbolic branch, $p,q>0$; a constant of the family |
| $\omega'^2-c_*^2k'^2=\omega^2-c_*^2k^2$; phase kept | the hyperbolic branch |
| $dt_2/\omega_2=dt_1/\omega_1$ | matched processes only: $k=\omega u/c_*^2$ |
| $R_{ab}-\tfrac12Rg_{ab}+\Lambda g_{ab}=\kappa T_{ab}$ | the null source law and conservation; a connected region |

**Data and uniqueness.** These belong to Paper II, chapter 3: the field equation is a system for the metric given a source, and its data and conditions of uniqueness are those of the realization. They are not treated at the level of the foundation.

## Conditions and open points of chapter 12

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
