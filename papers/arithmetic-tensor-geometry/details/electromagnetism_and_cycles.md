# Electromagnetism, rotation and cycles

**The word rotation.** A rotation is here an operator $J$ with $J^2=-1$ on a plane, and the family it generates. A turning of a body in space is one realization and is not presupposed. *Turning* is used for the change of a direction in space, or of a phase, by an angle.

**Original forms used.** A0 and A1 (I.02.F01, I.02.F02).

**Results used.** II.06.C01, II.06.T03, II.07.C01; ATG.02.T01, ATG.03.T01, ATG.03.X01, ATG.03.T06, ATG.03.T07, ATG.03.C06, ATG.03.T10.

**Premises of this chapter.** They are named where they are used, and no result of chapters 1 to 3 and 11 to 17 depends on them.

- *(R1)* The state of the free field at each wave vector $\mathbf k\ne0$ is a pair of vectors $\mathbf e,\mathbf b$ of the plane transverse to $\mathbf k$; the fields in space are real; the evolution is linear, of first order in the time, and the same at every place and at every time. A field that is uniform in space is not considered.
- *(R2)* The evolution is unchanged under the turnings of space and under the reflection $\mathbf r\mapsto-\mathbf r$, under which $\mathbf e$ changes its sign and $\mathbf b$ does not.
- *(R3)* One form $\frac12(\alpha_e|\mathbf e|^2+\alpha_b|\mathbf b|^2)$ with constants $\alpha_e,\alpha_b>0$ is conserved for every initial state.
- *(R4)* The rate of the evolution is of first degree under a change of scale $\mathbf k\mapsto r\mathbf k$, $r>0$.
- *(Z)* The phase of charged matter is a cycle: one turning of the phase, with the real parameter $s$, acts on all kinds of matter, on a kind of charge $q$ by $e^{2\pi isq/u}$ with one constant $u>0$, and the full turn $s=1$ acts as the identity on every kind. With $u$ every $u/k$, $k=1,2,\dots$, has the same property; the unit is therefore named in each application, and labels and losses are relative to it.
- *(N)*, *(W)* The comparisons between kinds of matter and the work of the sources, stated at ATG.04.C08 and ATG.04.C09.
- *(HC)* The response of a plane system to an enclosed flux, stated at ATG.04.C07.

**Notation.** $\mathbf E$, $\mathbf B$, $\epsilon_s$, $\kappa$, $c_{\rm EM}^2=1/(\epsilon_s\kappa)$ as in II.06. $\mathbf A_s$ the vector potential, $\mathbf B=\nabla\times\mathbf A_s$; $\mathbf C$ the density of the electric current. $J_{\mathbf k}\mathbf v=\mathbf k\times\mathbf v/|\mathbf k|$, the quarter turn of the transverse plane. $\hbar$ the action constant, $h=2\pi\hbar$, $e$ the charge of the proton. $v_p(n)$ the exponent of the prime $p$ in the integer $n$. For a flux $\Phi$ and a charge $q$: $\theta=q\Phi/\hbar$ and $\nu=\theta/2\pi=q\Phi/h$.

**Known results.** The complex field of ATG.04.T01 is that of Riemann and Silberstein, see Białynicki-Birula and Białynicka-Birula (2013). The effect of a flux on a charge outside it is that of Aharonov and Bohm (1959), and the periodicity in the enclosed flux is due to Byers and Yang (1961). That a closed group of phases gives charges that are multiples of a unit is due to Yang (1970). The argument with an inserted flux for the conductance is that of Laughlin (1981). The description of the response by an integer matrix is that of Wen and Zee (1992), and the analysis of such matrices prime by prime is in Cano et al. (2014). Other derivations of the free equations from symmetry are known. What is added here is the derivation from the set of conditions R1 to R4 (ATG.04.C01), the reading of flux periods as arithmetic losses (ATG.04.C06), the criterion for several kinds of matter (ATG.04.T05), and the place of all of them under the criteria of return of chapter 3. No earlier statement of ATG.04.C06 was found; this is a report on a limited search and no claim of priority.

## The free field as one rotation

**ATG.04.T01 (Theorem, two fields in one rotation; formal in part).** With $\mathbf F=\sqrt{\epsilon_s}\,\mathbf E+i\,\mathbf B/\sqrt\kappa$ the two evolution equations of II.06.C01 without sources are the one relation

$$
i\,\partial_t\mathbf F=c_{\rm EM}\,\nabla\times\mathbf F .
$$

The rate and the curl are two distinct actions that agree on $\mathbf F$: an instance of A0. Applied twice, with $\nabla\cdot\mathbf F=0$, the relation gives $\partial_t^2\mathbf F=c_{\rm EM}^2\nabla^2\mathbf F$. *(Formal: `one_rotation_two_fields`, for the values of the fields, of their rates and of their curls at a point; `wave_equation_one_wave_vector`, the last equation for a field of one wave vector; for a general field by hand.)*

**ATG.04.C01 (Conditional theorem, from turning and reflection to the source-free equations; formal in part).** Under R1, R2 and R3 there is a real function $\beta$ of $|\mathbf k|$ with

$$
\dot{\mathbf e}=i\beta J_{\mathbf k}\mathbf b,\qquad\dot{\mathbf b}=-\frac{\alpha_e}{\alpha_b}\,i\beta J_{\mathbf k}\mathbf e .
$$

Under R4 also, $\beta=\beta_1|\mathbf k|$ with one constant $\beta_1$, and in space

$$
\partial_t\mathbf e=\beta_1\nabla\times\mathbf b,\qquad\partial_t\mathbf b=-\frac{\alpha_e}{\alpha_b}\beta_1\nabla\times\mathbf e .
$$

With $\alpha_e=\epsilon_s$, $\alpha_b=1/\kappa$ and $\beta_1=c_{\rm EM}^2$ these are the evolution equations of II.06.C01 without sources; the two divergence equations are the transversality in R1. *(Formal: `source_free_from_rotation`, `rate_of_first_degree`; the passage from the wave vectors to the fields in space by hand.)*

*Proof.* Write $\dot{\mathbf e}=A\mathbf e+B\mathbf b$, $\dot{\mathbf b}=C\mathbf e+D\mathbf b$. An operator of the transverse plane that commutes with one turning about $\mathbf k$ other than the half and the full turn is $x+yJ_{\mathbf k}$ with complex $x,y$; by the other turnings $x$ and $y$ depend on $|\mathbf k|$ only. Now $J_{-\mathbf k}=-J_{\mathbf k}$. By the reflection $A$ and $D$ are even in $\mathbf k$ and $B$ and $C$ odd: $A$, $D$ have no part in $J$, and $B$, $C$ have no other part. The fields in space being real, the operators at $-\mathbf k$ are the complex conjugates of those at $\mathbf k$: $A$ and $D$ are real numbers, and $B=i\beta J_{\mathbf k}$, $C=i\gamma J_{\mathbf k}$ with real $\beta$, $\gamma$. R3 with $\mathbf b=0$, and with $\mathbf e=0$, gives $A=D=0$, and with both different from zero $\alpha_e\beta+\alpha_b\gamma=0$. Under R4, $\beta(r|\mathbf k|)=r\beta(|\mathbf k|)$. Finally $i|\mathbf k|J_{\mathbf k}=i\mathbf k\times$ is the curl. ∎

*Conditions and results.* The curl, the exchange of the two fields and the single constant are results. The transversality, the two kinds of behaviour under reflection, the conserved form and the first degree are put in. For $\beta\ne0$ the generator $G$ of the evolution satisfies $G^2=-\frac{\alpha_e}{\alpha_b}\beta^2$, an instance of A1 with $\mathcal L=0$, $\mathcal R=\mathrm{id}$: divided by $\sqrt{\alpha_e/\alpha_b}\,|\beta|$ it is a rotation in the sense of Appendix A.4, and the conserved form makes it so. If both vectors changed their sign under the reflection, the same argument would leave $\dot{\mathbf e}=\beta\mathbf b$, $\dot{\mathbf b}=-\frac{\alpha_e}{\alpha_b}\beta\mathbf e$, also a rotation, but without $J_{\mathbf k}$ and so without the curl; under R4 its rate $\beta_1|\mathbf k|$ is not that of a local operator in space. The opposite behaviour under reflection is what brings in the curl. The premises admit $\beta=0$, a field that does not change; that $\beta_1\ne0$ is taken from observation. The conditions do not say why nature has such a pair, and the statement concerns the free field.

**ATG.04.C02 (Conditional theorem, the exchange of electric and magnetic energy; formal).** In a plane standing wave of one frequency $\omega$ and linear polarization, with the time counted from a maximum of $\mathbf E$, the total electric and magnetic energies in a volume between two nodal planes of $\mathbf E$ are $U\cos^2\omega t$ and $U\sin^2\omega t$. Their sum is constant, their least period is $\pi/\omega$, and that of the field is $2\pi/\omega$: the relation of the local energies to the state vector in ATG.03.C06. *(Formal: `occupation_half_turn`, `occupation_least_period`, `vector_least_period`; `standing_wave_energies`, the equations and the energies of the wave of the proof between two neighbouring nodal planes; `standing_wave_energies_between_nodal_planes`, the energies between any two of the nodal planes $z=(j-\frac12)\pi/k$, $j$ an integer; `nodal_planes_iff`, that there are no other nodal planes.)*

*Proof.* Take $\mathbf E=E_0\cos kz\cos\omega t\,\hat{\mathbf x}$; by the equations $\mathbf B=(E_0/c_{\rm EM})\sin kz\sin\omega t\,\hat{\mathbf y}$ with $\omega=c_{\rm EM}k$. The means of $\cos^2kz$ and $\sin^2kz$ over half a wavelength are equal, and $\epsilon_s=1/(\kappa c_{\rm EM}^2)$. ∎

*The field of a charge at rest* is a gradient and has no part of rotation: the statements above do not make every electric field a rotation. The rotation belongs to the transverse part, the constraint $\nabla\cdot\mathbf E=\rho/\epsilon_s$ to the other.

## Couplings on open chains and on loops

Charged matter is a wave whose phase turns (II.07.C01). On a chain of sites the coupling to the field is one angle $a_j$ for each link, and a change of the phases $\chi_j$ at the sites replaces $a_j$ by $a_j+\chi_{j+1}-\chi_j$ (II.06.T03 on a chain).

**ATG.04.T02 (Theorem, open chains and loops; formal).** (1) On an open chain any two couplings are carried into one another by a change of the phases at the sites. (2) On a loop, with real numbers $\chi_j$ and $\chi_N=\chi_0$, this is so exactly when their sums round the loop are equal. (3) Since $\chi_j$ is a phase, only $\chi_N-\chi_0\in2\pi\mathbb Z$ is required; then it is so exactly when the sums agree up to a multiple of $2\pi$. *(Formal: `open_chain_equivalent`, `loop_equivalent_iff`, `loop_equivalent_mod_iff`.)*

*Proof.* (1) $\chi_j=\sum_{i<j}(a_i'-a_i)$. (2) The same $\chi$ closes, $\chi_N=\chi_0$, exactly when the sums agree; conversely the sum of $\chi_{j+1}-\chi_j$ round the loop is zero. (3) It is $\chi_N-\chi_0$, any multiple of $2\pi$. ∎

*Relation to A0.* Two couplings whose sums differ by no multiple of $2\pi$ are two distinct actions. On every object supported on an open part of the loop they have the same outcome up to the choice of the phases; on an object that goes round they need not. What is left over on the loop is the angle $\theta=q\Phi/\hbar$, with $\Phi$ the flux through it.

**ATG.04.C03 (Conditional theorem, a region without field round a flux, for the wave of II.07.C01; formal in part).** Let a flux $\Phi$ be confined to a tube, with $\mathbf E=\mathbf B=0$ where the matter is. Let $q\ne0$. (1) Two coherent paths of equal weight that together go once round the tube recombine, in the balanced comparison of ATG.03.T06, with the probability $\frac12(1+\cos(\phi_0+\theta))$, $\phi_0$ the difference of phase without flux. (2) On a ring of radius $R$ round the tube, for inertia $m$ and no other potential, the levels are $\frac{\hbar^2}{2mR^2}(l-\nu)^2$, $l\in\mathbb Z$; the set of levels has the period one in $\nu$, that is $h/|q|$ in the flux. (3) If matter of charge $q$ in one state has a density without zero on a loop and its current vanishes there, then the flux through the loop is an integer multiple of $h/|q|$. *(Formal: `interference_probability`, `ring_wave`, `ring_levels_shift`; the rest by hand.)*

*Proof.* (1) By ATG.04.T02 the relative phase of the two paths is $\theta$; ATG.03.T06 (1). (2) With $A_\varphi=\Phi/(2\pi R)$ the momentum along the ring acts on $e^{il\varphi}$ as $\frac\hbar R(l-\nu)$. The substitution $l\mapsto l-1$ gives the period. (3) The current is a non-zero multiple of $|\psi|^2(\hbar\nabla\varphi-q\mathbf A_s)$. Where it vanishes, $\hbar\nabla\varphi=q\mathbf A_s$; round the loop the left side gives $2\pi\hbar l$ with an integer $l$, because the state is single-valued, and the right side $q\Phi$. ∎

## The angular momentum of a static field

**ATG.04.T03 (Theorem, the angular momentum of a static field with an axis; formal in part).** Let a static charge density $\rho$ and a static magnetic field $\mathbf B=\nabla\times(A\hat{\boldsymbol\varphi})$ be symmetric about the $z$-axis and smooth, with $\epsilon_s\nabla\cdot\mathbf E=\rho$, and let the fields be those of their sources in a bounded region alone, so that far away $\mathbf E$ falls as $1/r^2$ and $\psi$ as $1/r$. With $\psi=\varrho A$, $\varrho$ the distance from the axis, $2\pi\psi$ is the flux through the circle about the axis at the place concerned, and

$$
\Big[\int\mathbf r\times\epsilon_s(\mathbf E\times\mathbf B)\,dV\Big]_z=\int\rho\,\psi\,dV .
$$

*Proof.* $B_\varrho=-\partial_zA$ and $B_z=\frac1\varrho\partial_\varrho(\varrho A)$, so $[\mathbf r\times(\mathbf E\times\mathbf B)]_z=\varrho(E_zB_\varrho-E_\varrho B_z)=-\mathbf E\cdot\nabla\psi$. Integrate by parts with $\epsilon_s\nabla\cdot\mathbf E=\rho$. The term $-\epsilon_s\oint\psi\,\mathbf E\cdot d\mathbf S$ over a large sphere vanishes under the conditions far away. *(Formal: `axial_momentum_density`, for the identity of the densities at a point. An example by program Q04.)* ∎

An outer field that does not fall off, for example a uniform $\mathbf B$, is excluded: the term over the sphere then need not vanish.

**ATG.04.C04 (Conditional theorem, one angle in three readings; formal in part).** A ring of charge $q$ and radius $R$ encloses the flux $\Phi(t)$ of a coaxial source, changing slowly enough that radiation is neglected; the flux produced by the motion of the ring itself is neglected, and no other torque about the axis acts. (1) The angular momentum $L$ of the ring obeys $L+q\Phi/2\pi=$ constant. (2) For a static configuration the second term is the angular momentum of the electric field of the ring with the magnetic field of the source (ATG.04.T03, in the limit of smooth densities of the total charge $q$ that concentrate on the ring); charges in the source would add their own. (3) With $\theta=q\Phi/\hbar$ it is $\hbar\theta/2\pi=\hbar\nu$. So the angle $\theta$ of the loop is read in three ways: as the shift of an interference, as the shift of the levels of a ring, and as the angular momentum given up when the flux is taken away. The first two return with every whole turn of $\theta$; the third reads the flux itself, whole turns included, and two fluxes that differ by $h/q$ differ by $\hbar$ in it. The return of the first two readings is thus not a return of the third (ATG.03.T10). *(Formal: `momentum_and_flux_conserved`, for (1) from the torque.)*

*Proof.* By $\nabla\times\mathbf E=-\partial_t\mathbf B$ the electric field along the ring is $-\dot\Phi/(2\pi R)$ and its torque $-q\dot\Phi/2\pi$. For (2), $\rho$ is concentrated at $\psi=\Phi/2\pi$. In the wave of ATG.04.C03 (2) the reading of $L$ is $\hbar(l-\nu)$, and $L+\hbar\nu=\hbar l$ keeps its value while $\nu$ changes. ∎

The static configuration has an angular momentum although no matter moves; it is read when the flux is removed.

## Charge as the integer of a cycle

**ATG.04.C05 (Conditional theorem, the unit of charge; formal).** (1) Under Z every charge is an integer multiple of $u$; conversely, charges that are integer multiples of one $u$ satisfy Z. (2) Two non-zero charges have a common return of their phases exactly when their ratio is rational. (3) Under Z a body whose total charge is smaller than $u$ in absolute value has the charge zero. *(Formal: `full_turn_iff_integer_label`, `common_period_iff_rational`, `neutral_of_lt_unit`.)*

*Proof.* (1) $e^{2\pi iq/u}=1$ exactly when $q/u$ is an integer. (2) ATG.03.T07 (3), with the charges in the place of the frequencies. (3) The total is $Nu$ with an integer $N$, and $|N|<1$. ∎

So the existence of a unit of charge is the statement that the phase returns for all matter at once: a recurrence in the sense of ATG.03.T01. The integer $n=q/u$ is called the *label* of the kind of matter.

**ATG.04.T04 (Theorem, the two labels without loss; formal).** For a label $n\ne0$ the following are equivalent: (a) no loss at any prime, $v_p(n)=0$ for all $p$; (b) the label distinguishes all phases: $z^n=1$ only for $z=1$; (c) every integer is an integer multiple of $n$; (d) $n=1$ or $n=-1$. For any $n\ne0$ the number of phases that act as the identity is $|n|$, and $\log|n|=\sum_pv_p(n)\log p$, the sum of the losses at scale one (ATG.02.T01). *(Formal: `label_no_loss_iff`, `label_faithful_iff`, `label_generates_iff`, `phases_acting_trivially`, `phases_acting_trivially_int`, `scalar_balance`, the last at the positive integer $|n|$.)*

*Proof.* (a) and (d): an integer without prime factor is a unit of $\mathbb Z$. (b) and (d): the solutions of $z^n=1$ are the $|n|$ roots of unity. (c) and (d): $1=kn$ makes $n$ a unit. ∎

*Two extremes and one cycle.* In ATG.03.X01 two pairs of extreme labels, $\{A,B\}$ and $\{0,\infty\}$, give one cycle $Z=(e_A-e_B)\otimes(e_0-e_\infty)$, and every integral cycle of the graph is $nZ$ with $n\in\mathbb Z$. Exchange of one pair of extremes carries $Z$ into $-Z$; exchange of both restores $Z$ *(formal: `exchange_of_extremes`)*. The two generators $Z$ and $-Z$ are the two senses of the circle obtained by completion. A charge is, in this correspondence, the number of times and the sense in which the phase of the matter goes round while the common phase goes round once; the positive and the negative elementary charge are the two generators. The correspondence is one of structures: it identifies the group of labels with the group of integral cycles, and does not derive premise Z from the two pairs.

*The label zero* belongs to matter on which every phase acts as the identity. It is an action, the trivial one, and no absence of structure: a body made of equally many labels $1$ and $-1$ has it. By (b) and its complement, for $|n|\ge2$ two distinct phases have the same outcome on the matter concerned, an instance of A0.

**ATG.04.T05 (Theorem, several kinds of matter, prime by prime; formal).** For finitely many labels $n_1,\dots,n_r$, not all zero, with greatest common divisor $g$: (1) a phase acts as the identity on all of them exactly when it does so on $g$; (2) together they distinguish all phases exactly when at every prime at least one of the labels different from zero has no loss; (3) the number of phases that act as the identity on all of them is $g$, and $\log g=\sum_p\min_iv_p(n_i)\log p$, the minimum over the labels different from zero. *(Formal: `trivial_on_all_iff`, `jointly_faithful_iff`, `phases_not_told_apart`; `exponent_of_gcd_of_labels`, `log_gcd_of_labels`, for the formula in (3).)*

*Proof.* (1) The integers $k$ with $z^k=1$ are the multiples of one integer; it divides all $n_i$ exactly when it divides $g$. (2) By (1) and ATG.04.T04 the condition is $g=1$, that is, no prime divides all labels. (3) $v_p(g)=\min_iv_p(n_i)$. ∎

No single kind need be free of loss: labels $2$ and $3$ lose at different primes and together lose nothing. This is a passage from every prime to the whole in the sense of chapter 2. If the unit is $u=e/3$, as for quarks, the constituents have the labels $2$ and $-1$ and together lose nothing, while every isolated body observed has an integral charge in units of $e$, and so a label divisible by $3$; this is taken from observation and does not follow from Z. Isolated bodies then have the joint loss $\log3$ at the prime $3$ and, since the electron and the proton have the labels $-3$ and $3$, at no other prime. Measured in the unit $e$ the electron and the proton are the two labels $-1$ and $1$.

**ATG.04.C06 (Conditional theorem, a flux period reads the arithmetic losses; under Z and in the setting of ATG.04.C03; formal in part).** For carriers with the label $n\ne0$ the period of the levels and of the interference in the enclosed flux is $P_n=P_1/|n|$, $P_1=h/u$, and

$$
\log\frac{P_1}{P_n}=\sum_pv_p(n)\log p ,
$$

the sum over the primes of the losses at scale one. For a system with several kinds of carriers, with labels that are not all zero and $g$ their greatest common divisor, the least common period of their separate readings is $P_1/g$. *(Formal: `flux_period_loss`; the periods by hand from ATG.04.C03 and ATG.04.T05.)*

*Proof.* The levels depend on the flux through $\nu=nu\Phi/h$ and have the period one in $\nu$. A flux that is a period for all carriers is one for which $n_i\Phi/P_1$ is an integer for every $i$; these are the multiples of $P_1/g$. ∎

In the unit $u=e$ the flux in a superconducting ring is found in multiples of $h/2e$ (Appendix O). If neighbouring multiples of the period of the carriers occur, so that no numbers of turns are left out, the label of the carriers is two, with the loss $\log2$ at the prime $2$ and none elsewhere; an order of the label four restricted to even numbers of turns would show the same multiples. The sum of the losses that chapter 2 defines for an integer is here the logarithm of the ratio of two measured fluxes. A ring in which carriers of the labels $2$ and $1$ both keep their coherence has the common period $h/e$, and one with carriers of the labels $2$ and $3$ also, though neither kind alone has it; in the second case the oscillation can consist of components of the periods $h/2e$ and $h/3e$. A single measured curve can miss some of the components; its period is then not that of the system. Chapter 5 develops this for superconducting states.

**ATG.04.C08 (Conditional theorem, a unit of charge from comparisons; formal).** *Premise N.* One real control $s$ turns the phase of every kind of matter, a kind of charge $q_i$ by $e^{2\pi isq_i}$. Every kind of charged matter is connected with one kind of charge $q_0\ne0$ by finitely many comparisons; in a comparison $a$ copies of one kind and $b$ copies of another, $a,b$ non-zero integers, are turned alike by every $s$; a negative number of copies means that the phase is counted in the opposite sense, so that $a$ and $-b$ copies together are neutral. Then: (1) in each comparison $aq_i=bq_j$, and round a closed chain of comparisons the product of the ratios is one. (2) Every charge is $r_iq_0$ with $r_i$ rational. (3) The charges have a common unit exactly when the denominators of the $r_i$ have a common multiple; the largest unit is then $|q_0|/D$ with $D$ the least common multiple, and

$$
\log D=\sum_p\sup_i\max\big(0,-v_p(r_i)\big)\log p .
$$

(4) For finitely many kinds this is always so, and Z holds for them; neutral matter satisfies Z in any case. *(Formal: `equal_phases_equal_charges`, `loop_product_one`, `unit_iff_bounded_denominators`, `unit_of_finite_network`, `charge_rational_along_chain`, `largest_unit`; `exponent_of_denominator`, `log_of_common_denominator`, for the formula; `neutral_matter_common_unit`, for the last clause of (4).)*

*Proof.* (1) $e^{2\pi isx}=e^{2\pi isy}$ for all $s$ gives $x=y$. (2) Multiply the ratios along a chain. (3) If $q_i=n_iu$, then $q_0=n_0u$ and $r_i=n_i/n_0$; conversely take $u=|q_0|/D$. A power of $p$ divides $D$ exactly when it divides some denominator. (4) The product of the denominators is a common multiple. ∎

A comparison is an instance of A0. On the collections made of copies of the two kinds, the turning of the first kind alone and the turning of the second kind alone are two distinct actions, since a single copy of a charged kind is changed by the one and not by the other; on the collection of $a$ copies of the first and $b$ copies of the second they have the same outcome for every $s$. So Z is reduced to a statement on matter: that its kinds are connected by such comparisons, with bounded denominators. For finitely many kinds the bound is no condition. For infinitely many it is one: a chain in which each charge is half the one before has an exact comparison at every step and no common unit *(formal: `halving_chain_no_unit`)*. In arithmetic terms the sum of the deficits over all primes has to be finite; a bound at every single prime is not enough, as the charges $q_0/p$ for all primes show. Kinds of matter that no comparison connects, with charges in the ratio $1:\sqrt2$, would have no common return (ATG.04.C05 (2)). A decay relates several charges by one sum and is a comparison of two kinds only when the others are known multiples of one of them. The premise can be tested: in a closed chain the last ratio is predicted by the others.

## The field with sources

**ATG.04.C09 (Conditional theorem, the equations with sources from the work; formal in part).** Let $\mathbf E$, $\mathbf B$ now be arbitrary vectors at each $\mathbf k\ne0$, with R1 except for the transversality, so that the evolution is linear, of first order in the time and the same at every place and at every time, and the fields in space are real, with R2, with R3 for the weights $\epsilon_s$, $1/\kappa$, and with R4 and $\beta_1=c_{\rm EM}^2$, for the evolution without sources. *Premise W.* Given sources $\rho$, $\mathbf C$ without a part that is uniform in space, with $\partial_t\rho+\nabla\cdot\mathbf C=0$, add to the rates of $\mathbf E$ and $\mathbf B$ terms that do not depend on the fields, and the rate of the density of the energy changes by $-\mathbf E\cdot\mathbf C$ whatever the values of the fields. Then

$$
\partial_t\mathbf E=c_{\rm EM}^2\nabla\times\mathbf B-\frac{\mathbf C}{\epsilon_s},\qquad\partial_t\mathbf B=-\nabla\times\mathbf E,
$$

and $\epsilon_s\nabla\cdot\mathbf E-\rho$ and $\nabla\cdot\mathbf B$ do not change in time. If they vanish at one time, all four equations of II.06.C01 hold, with $\mathbf C$ for the total effective source. *(Formal: `drives_from_work`, `residual_rate_zero`; the free part by hand.)*

*Proof.* The evolution being the same at every place, it acts at each $\mathbf k$ by itself. Along $\mathbf k$ the fields have one component each. A half turn about a transverse axis keeps the coefficients between these components while it carries $\mathbf k$ to $-\mathbf k$; the reflection changes the sign of the mixed ones, which therefore vanish, and the other two are real and vanish by R3. A turning about $\mathbf k$ forbids a mixing with the transverse parts, for which ATG.04.C01 holds. So the free rates are the two curls. The added terms $\mathbf F$, $\mathbf G$ satisfy $\epsilon_s\mathbf E\cdot\mathbf F+\mathbf B\cdot\mathbf G/\kappa=-\mathbf E\cdot\mathbf C$ for all $\mathbf E$, $\mathbf B$; hence $\mathbf F=-\mathbf C/\epsilon_s$, $\mathbf G=0$. The divergence of a curl vanishes, and continuity gives the last statement. ∎

The law of the work is an input, and so is the vanishing of the two quantities at one time; continuity and the divergence law alone would admit a further transverse term. Where there is no charge, the transversality that R1 assumes for the free field is here a consequence of the initial state.

## Several cycles

**ATG.04.T06 (Theorem, returns of several coupled cycles; formal).** Let $K$ be an integer matrix of size $r$ with $\det K\ne0$ and $t\in\mathbb Z^r$. For a number $\phi$ of periods let the counts $N$ be the solution of $KN=\phi\,t$. (1) At $\phi=|\det K|$ the counts are integers. (2) The least positive integer $m$ at which they are integers divides $\det K$. (3) They are integers at $\phi=1$ for every $t$ exactly when $\det K=1$ or $\det K=-1$. (4) The denominator of $t^{\mathsf T}K^{-1}t$ in lowest terms divides $m$; hence each of its primes divides $\det K$. *(Formal: `returns_after_det`, `return_multiplicity_dvd`, `returns_at_once_iff`; `returns_after_abs_det`, `counts_integers_at_abs_det`, for (1) at $\lvert\det K\rvert$; `denominator_of_form_dvd`, `prime_of_den`, for (4).)*

*Proof.* (1) $N=\pm\mathrm{adj}(K)\,t$, with $\mathrm{adj}(K)$ the adjugate matrix, whose entries are integers. (2) The $\phi\in\mathbb Z$ with integral counts form a group, which contains $\det K$ and is generated by $m$. (3) $K$ has an inverse with integer entries exactly when $\det K$ is a unit. (4) $m\,t^{\mathsf T}K^{-1}t=t\cdot N$ is an integer. ∎

For $r=1$, (3) is ATG.04.T04: the two labels $\pm1$ become the matrices of determinant $\pm1$. The integer $m$ is the multiplicity of the return in the sense of ATG.03.T01, and at each prime $v_p(m)\le v_p(\det K)$.

**ATG.04.C07 (Conditional theorem, the conductance of a plane system; formal).** *Premise HC.* A plane system in a ring has $r$ inner cycles; when the enclosed flux grows slowly by $\phi\ne0$ periods $h/e$ their counts change by $N$ with $KN=\phi\,t$, $K$ symmetric with integer entries, $\det K\ne0$, $t\in\mathbb Z^r$; the charge carried across is $e\,t\cdot N$; and after a whole number of periods the system has returned exactly when the counts are integers. The voltage is counted positive when the flux grows. Then the ratio of the mean current across to the mean voltage round the ring, both taken over the time in which the flux grows, is

$$
\sigma=\big(t^{\mathsf T}K^{-1}t\big)\frac{e^2}h ,
$$

a rational multiple of $e^2/h$ in which no length and, apart from the integers $K$ and $t$, no property of the material occurs; it is constant in any range in which HC holds with the same $K$ and $t$; it is $n/m$ in these units when $n$ charges have crossed at the first return after $m$ whole periods; and a prime in its denominator is a prime of $\det K$. *(Formal: `plateau_conductance`; `prime_of_den`, for the denominator; `charge_carried_after_periods`, the charge carried after $m$ periods and the reading at the first return; `conductance_of_counts`, the formula for $\sigma$ for every $\phi\ne0$; `plateau_conductance_real`, the ratio for any real charge.)*

*Proof.* In a time $\tau$ in which the flux grows by $m$ periods the mean voltage is $m(h/e)/\tau$ and the mean current $e\,t\cdot N/\tau$ with $N=mK^{-1}t$. ∎

<!-- caption: Four matrices, their returns and conductances -->

| $K$ | $t$ | $\det K$ | First return $m$ | Charges carried | $\sigma h/e^2$ |
|---|---|---|---|---|---|
| $(1)$ | $(1)$ | $1$ | $1$ | $1$ | $1$ |
| $(3)$ | $(1)$ | $3$ | $3$ | $1$ | $1/3$ |
| $\begin{pmatrix}3&2\\2&3\end{pmatrix}$ | $(1,1)$ | $5$ | $5$ | $2$ | $2/5$ |
| $\begin{pmatrix}3&1\\1&3\end{pmatrix}$ | $(1,1)$ | $8$ | $4$ | $2$ | $1/2$ |

In the last line the return needs four periods while the conductance has the denominator two: the multiplicity of the return holds more than the conductance shows. An exact plateau is thus the reading of a return, and its exactness that of an integer.

## Four phenomena

**ATG.04.P01 (Proposition, what is explained and what is not; a list assembled from the statements it cites).**

<!-- caption: Four phenomena, what follows and what remains open -->

| Phenomenon | Difficulty | What follows here | What remains open |
|---|---|---|---|
| a flux acts on charges that never enter its field | an action at a place where there is no field, or a potential that is not fixed by any reading | the two couplings agree on every open part and differ on the loop: the angle is a property of the closed object, and no action at a distant place is needed (ATG.04.T02, ATG.04.C03) | how the angle comes about while the matter spreads round the tube |
| a static arrangement of charge and magnet holds angular momentum | nothing moves | the angle of the loop is a stored rotation, $\hbar\theta/2\pi$, given up when the flux is removed (ATG.04.T03, ATG.04.C04) | nothing in the balance itself |
| the charges of electron and proton are equal in size to one part in $10^{21}$ | in the equations of the field any real charges are allowed | if the phase of all matter returns together, a total smaller than the unit is exactly zero (ATG.04.C05); in the unit $e$ the two are the two labels without loss (ATG.04.T04) | why all kinds of matter are connected by comparisons (ATG.04.C08), the size of the unit, and why the proton has the label $1$ and not another |
| the conductance of a plane system is a rational multiple of $e^2/h$, independent of the sample | the samples are irregular, the value is exact | it counts charges per return; its denominator holds only primes of $\det K$ (ATG.04.T06, ATG.04.C07) | premise HC, which matrices $K$ occur, and the width of a plateau |

For the first, second and fourth, established theory computes the same values; what is added is that they are one structure, the return with something left over, and the arithmetic of the third and fourth. For the third, established theory in its simplest form leaves the charges free; known ways to restrict them are a closed group of phases, which is premise Z, a magnetic pole, a larger group that contains the phases, and the condition that anomalies cancel.

*Conditions of refutation.* These concern the statements together with the identification of the reading. A total charge of an atom that is not zero and smaller than the unit named beforehand ($e$, or $e/3$ with quarks) would refute Z with that unit. A coherent ring in the setting of ATG.04.C03 for whose levels and interference, read completely, the least common period in the flux is not $h/u$ divided by an integer would refute ATG.04.C06. A plateau whose conductance differs from the charge counted per period of the flux would refute ATG.04.C07.

## The equations of chapter 4, with their domains and conditions

| Relation | Domain |
|---|---|
| $i\,\partial_t\mathbf F=c_{\rm EM}\nabla\times\mathbf F$ | no sources, constant $\epsilon_s$, $\kappa$ |
| $\partial_t\mathbf e=\beta_1\nabla\times\mathbf b$, $\partial_t\mathbf b=-\frac{\alpha_e}{\alpha_b}\beta_1\nabla\times\mathbf e$ | R1 to R4 |
| levels $\frac{\hbar^2}{2mR^2}(l-\nu)^2$ | the wave of II.07.C01 on a ring in a region without field |
| $L+q\Phi/2\pi=$ constant | symmetry about an axis, slow change |
| $q\in u\mathbb Z$ | Z, or N with bounded denominators |
| $\partial_t\mathbf E=c_{\rm EM}^2\nabla\times\mathbf B-\mathbf C/\epsilon_s$ | R1 without the transversality, R2 to R4, W |
| $\log(P_1/P_n)=\sum_pv_p(n)\log p$ | Z, coherent carriers of one label |
| $\sigma=(t^{\mathsf T}K^{-1}t)\,e^2/h$ | HC |

## Conditions and open points of chapter 4

**Conditional results.** ATG.04.C01 on R1 to R4; ATG.04.C02 on II.06.C01; ATG.04.C03 and ATG.04.C04 on the wave of II.07.C01 and the equations of II.06.C01; ATG.04.C05 and ATG.04.C06 on Z; ATG.04.C07 on HC; ATG.04.C08 on N; ATG.04.C09 on R1 without the transversality, R2 to R4 and W.

**Representability alone.** The correspondence of the labels with the integral cycles of ATG.03.X01 is an identification of two groups.

**Missing steps.** A reason within the theory for the comparisons of N, for the work law W and for HC; the vanishing of $\epsilon_s\nabla\cdot\mathbf E-\rho$ at one time; the size of the unit of charge.
