# Interacting fields: correlations and observations

**Results used.** The chapter uses the generators and evolutions of chapter 7 (III.07.T01, III.07.C02, III.07.C03) and the mode operators (chapter 5).

**Premises of this chapter.** Each premise is fixed before a correlation is defined.

- *(O1) The preparation:* a vector with finitely many particles, or a mixture $\rho$ with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$, where $\mathcal N$ is the number of particles.
- *(O2) The evolution:* one generator $H$ of chapter 7, the same for both routes.
- *(O3) The insertions and their order:* smeared operators $B_j\in\{a(f_j),a^\dagger(f_j)\}$ at times $t_1\ge\dots\ge t_m$, in that order.

The agreement proved below is agreement *inside one shared model*: both routes use O1 to O3. A comparison with a statistical law that is given independently is the subject of Paper IV, chapter 4.

## Two modes

**III.10.T01 (Theorem, two-mode correlations by both routes; formal).** For $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$, with $\theta=t/\hbar$ and, as preparation, the state without quanta $|0,0\rangle$ (the number readings are zero in it, and so is the reading of $H$ as written, in which the constants $\tfrac12\epsilon_j$ are omitted; the mean square of a mode coordinate is not zero, IV.03.T04 and the remark after IV.03.X02):

1. $[H,a_1]=-(\epsilon_1+gN_2)\,a_1$, so $a_1(t)=e^{-i\theta(\epsilon_1+gN_2)}a_1$; likewise for the other mode.
2. *Direct route:* $C_j(t)=\langle a_j(t)a_j^\dagger\rangle=e^{-i\theta\epsilon_j}$ and $D(t)=\langle(a_1a_2)(t)\,a_2^\dagger a_1^\dagger\rangle=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$, the product $a_1a_2$ evolved as a whole.
3. *Spectral route:* for $B=a_j$ or $a_1a_2$, $\langle B(t)B^\dagger\rangle=\sum_{n,m}|\langle n,m|B^\dagger|0,0\rangle|^2e^{-i\theta(E_{nm}-E_{00})}$, with the same values.
4. The connected four-point function, defined here as $D_c=D-C_1C_2$, is $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}\big(e^{-ig\theta}-1\big)$.

*Proof.* (1) $N_1a_1=a_1(N_1-1)$ and $N_2$ commutes with $a_1$. (2) Apply (1) to the state without quanta, where $N_2=0$ for $C_1$ and where $a_2^\dagger a_1^\dagger|0,0\rangle=|1,1\rangle$ has the energy $\epsilon_1+\epsilon_2+g$. (3) Insert the eigenvectors of $H$. ∎ *(Formal: `comm_energy_lower`, `two_point_value`, `four_point_value`, `two_routes`, `connected_unique`, `lower_evolved`, `phase_ratio`, `connected_value`, `lower₂_evolved`, `two_point_value₂`, `heis_comp`.)*

For this preparation the single-mode functions do not contain $g$; the interaction is seen in the function of the pair, and its connected part $D_c$ vanishes when $g\theta$ is a multiple of $2\pi$. *Numerical check:* the values $\hbar=1$, $\epsilon_1=2$, $\epsilon_2=3$, $g=1$, $t=\pi$ give $C_1=1$, $C_2=-1$, $D=1$, $D_c=2$.

**III.10.X01 (Counterexample: marginals do not fix the joint reading; restates I.17.X01; formal).** The equal mixtures of the occupations $(0,0),(1,1)$ and of $(0,1),(1,0)$ have the same single-mode marginals, and their two-point functions of the first mode, $\langle a_1(t)a_1^\dagger\rangle$, differ by $e^{-i\theta\epsilon_1}(e^{-ig\theta}-1)/2$, which is not zero unless $g\theta$ is a multiple of $2\pi$. *(Formal: `mixtures_marginals_equal`, `mixtures_two_point_differ`, `ph_eq_one_iff`, `ph_ne_zero`, `mixtures_difference_zero_iff`.)*

## Every finite order in the continuum

**III.10.C01 (Conditional theorem, smeared correlations exist; under O1 to O3 and the conditions of III.07.C02 or III.07.C03; formal in part).** For a square-integrable $f$ and a vector $\psi_n$ with $n$ particles, $\lVert a(f)\psi_n\rVert\le\sqrt n\,\lVert f\rVert\lVert\psi_n\rVert$ and $\lVert a^\dagger(f)\psi_n\rVert\le\sqrt{n+1}\,\lVert f\rVert\lVert\psi_n\rVert$. Hence for a vector with at most $N$ particles and $B_j(t_j)=U(-t_j)B_jU(t_j)$:

$$\lVert B_1(t_1)\cdots B_m(t_m)\psi\rVert\le\sqrt{\frac{(N+m)!}{N!}}\ \prod_j\lVert f_j\rVert\ \lVert\psi\rVert,$$

and every correlation of finite order at a fixed order of the insertions exists. *(Proof: Appendix M.10.)*

*Proof.* The evolution conserves the number of particles (III.07.C02 (2)) and is unitary, and each insertion raises the bound on the number by at most one. The insertions act from the right, so $B_j(t_j)$ acts on a vector with at most $N+m-j$ particles and multiplies the norm by at most $\sqrt{N+m-j+1}\,\lVert f_j\rVert$; the product over $j$ is the bound. ∎

Here $a(f)=\int\bar f(x)\,a(x)\,dx$ removes a particle with the function $f$ and $a^\dagger(f)$ is its adjoint on vectors with finitely many particles, the space of all numbers of particles carrying the sum of the inner products of the sectors. The statement is for vector preparations; for a mixture with $\mathrm{Tr}\,\rho(1+\mathcal N)^m<\infty$ it follows by summing. *(Formal: `lower_bound_sector`, `raise_bound_sector`, for the operators of one of two modes on a sector; `insertions_product_bound`, the product bound from the bounds of the single insertions; `insertion_at_time_bound`, that the evolution keeps such a bound; `smeared_lowering_bound`, the inequality behind the bound of $a(f)$ in the continuum, without the factor $\sqrt n$; `mixture_correlation_bound`, for mixtures of finitely many vectors with one common bound. The operators $a(f)$, $a^\dagger(f)$ on symmetric functions, the bound of $a^\dagger(f)$ and general mixtures are by hand.)*

**III.10.C02 (Conditional theorem, the two routes agree at every finite order; the same conditions; formal in part).** Let the *direct route* be $C=\langle\psi,U(-t_1)B_1U(t_1-t_2)B_2\cdots B_mU(t_m)\psi\rangle$. Let the *spectral route* replace each $U(t)$ by $U_\Lambda(t)=\sum_je^{-ite_j/\hbar}P_H(I_j)$, a sum over finitely many disjoint bins $I_j$ that cover $[0,\Lambda]$, with representatives $e_j\in I_j$; the mesh is the greatest width of a bin. Then

$$\lVert(U_\Lambda(t)-U(t))\xi\rVert\le\frac{|t|\cdot\mathrm{mesh}}{\hbar}\lVert\xi\rVert+\lVert P_H((\Lambda,\infty))\xi\rVert,$$

and as the mesh tends to zero and $\Lambda$ to infinity the value of the spectral route converges to that of the direct route. The connected moments of every order, defined from the moments by the usual recursion with the blocks kept in the original order, agree as well. *(Proof: Appendix M.10.)*

*Proof.* On a bin, $|e^{-ite/\hbar}-e^{-ite_j/\hbar}|\le|t|\,\mathrm{mesh}/\hbar$; above $\Lambda$ the spectral route has no contribution. Replace the factors $U$ one at a time; each replacement acts on a vector bounded by III.10.C01, and a product of strongly convergent, uniformly bounded factors converges strongly. The connected moments are polynomials in the moments. ∎ *(Formal: `strong_mul`, `cfc_strong`, `evolution_strong`, `connected_unique`, `binned_phase_error`, for the abstract chain; the sectors are treated by hand.)*

No absolute convergence of a multiple series is used, and the joint weights of the spectral route may be complex. What is proved is agreement of each correlation of fixed finite order under the shared premises. That all joint weights of two descriptions are equivalent is a separate and stronger claim, which is not made here.

**III.10.C03 (Conditional theorem, finite-mode calculations converge; under the conditions of III.10.C01; formal in part).** Let $V_M$ be an increasing sequence of finite-dimensional one-particle spaces with dense union in the form domain, $H_M$ the operator of the form restricted to the corresponding subspace of a sector, and $U_M$ its evolution. Then $(1+H_M)^{-1}P_M\to(1+H)^{-1}$ strongly, $U_M(t)P_M\to U(t)$ strongly for each $t$, and every correlation of fixed finite order computed with $U_M$ and with the test functions projected onto $V_M$ converges to that of the continuum, for a preparation that lies in $V_M$ for large $M$ or is replaced by its projections. *(Formal: `resolvent_is_form_projection`, `powers_converge_strongly`, `isometries_converge_from_dense`, `cfc_strong`, `evolution_strong`; the sectors are treated by hand. Proof: Appendix M.10.)*

No lattice is used. A calculation with finitely many modes is thus an approximation of the continuum at each fixed order; it is a separate statement from the arguments in infinite dimension, and neither is extrapolated to the other.

## From the continuum to two modes, and what could be observed

**III.10.T02 (Theorem, compression to two modes; the limit of the two-mode phase; formal in part).** *Conditions.* $u$ and $v$ are unit vectors in the form domain of $h_0$, and the contact term between the two species is the only contact term; for the last statement, that no mode is multiplied by a number under the free evolution at all times, the space is the whole of $\mathbb R^d$, $d\ge1$, and $h_0=\epsilon+\kappa(-\Delta)^s$ with $\kappa\ne0$, $s>0$. On the span of the normalized vectors $(a_1^\dagger(u))^n(a_2^\dagger(v))^m\Omega/\sqrt{n!\,m!}$, with $\Omega$ the vector without particles, the form of III.07.C02 with a contact weight $w$ between the two species is diagonal with the values $\epsilon_un+\epsilon_vm+g_{\rm eff}nm$, where

$$\epsilon_u=q_{0,1}[u]\ \ (\text{the free form; }\langle u,h_0u\rangle\text{ when }u\text{ is in the domain of }h_0),\qquad g_{\rm eff}=\int w\,|u|^2|v|^2\,dx .$$

(On the normalized vector $\chi_{nm}$ of the span, $a_1(x)a_2(x)\chi_{nm}=\sqrt{nm}\,u(x)v(x)\,\chi_{n-1,m-1}$, so the contact form $\int w\,\lVert a_1(x)a_2(x)\psi\rVert^2dx$ gives $nm\int w|u|^2|v|^2$; the free form gives $n\epsilon_u+m\epsilon_v$; between different $(n,m)$ both forms vanish, because they keep the number of each species.) But no non-zero square-integrable mode is kept up to a factor by the free evolution at all times; so this span is not invariant under the evolution, and the full evolution read on the span does not have the phase of III.10.T01 at all times; that phase is the one of the evolution generated by the compressed form. (If $\langle\chi,U(t)\chi\rangle=e^{-it\epsilon_u/\hbar}$ held for the unit vector $\chi=a_1^\dagger(u)\Omega$ at all times, the modulus would be one, and by the case of equality in the Cauchy–Schwarz inequality $U(t)\chi$ would be a multiple of $\chi$ at all times; in the sector of one particle $U(t)$ is the free evolution, which keeps no mode in this way.) *(Formal: `compression_iff_commutes`, `invariant_mode_on_level_set`, `no_invariant_single_mode`; the passage from the level sets of $\epsilon+\kappa|k|^{2s}$ to spheres, `dispersion_level_sets_spheres`; that these level sets are null, `dispersion_level_set_null`; and, in the variable of the Fourier transform, that no non-zero amplitude is kept, `no_mode_kept_by_free_evolution`. The restricted form, the Fourier transform, and the conclusion on the full evolution read on the span are by hand.)*

**III.10.T03 (Theorem, the initial slope of the connected signal; formal in its numbers).** *Conditions.* $2s>d$; the contact term is that of a bounded weight $w\ge0$ between the two species; the only collective term is $\gamma N_1N_2$ with $\gamma\ge0$; $u$ and $v$ are unit vectors in the form domain of $h_0$. For $\Phi=a_1^\dagger(u)a_2^\dagger(v)\Omega$ and the full dynamics, $D_c(t)=\langle\Phi,U(t)\Phi\rangle-\langle u,e^{-ith_0/\hbar}u\rangle\langle v,e^{-ith_0/\hbar}v\rangle$ is differentiable at $t=0$ with

$$i\hbar\,D_c'(0)=\gamma+\int w\,|u|^2|v|^2\,dx,$$

where $\gamma$ is the strength of the collective term $\gamma N_1N_2$. For $d=1$ and Gaussian packets $u(x)=(\pi\sigma^2)^{-1/4}e^{-x^2/2\sigma^2}$ and $v=u(\cdot-\ell)$, whose densities have variance $\sigma^2/2$, and a constant weight $w_0$: $S(\ell):=i\hbar D_c'(0)=\gamma+L\,e^{-\ell^2/2\sigma^2}$ with $L=w_0/(\sqrt{2\pi}\sigma)$.

*Proof.* $\langle\Phi,U(t)\Phi\rangle=\int e^{-ite/\hbar}d\mu_\Phi(e)$ with $\int e\,d\mu_\Phi=\widetilde q[\Phi]<\infty$, so $i\hbar$ times the derivative at zero is $\widetilde q[\Phi]$; the same holds for the two factors without contact, and the difference of the forms is the stated sum. ∎ *(Formal: `gaussian_overlap`, `slope_every_distance`, `slope_at_nought`. That the slope is the stated sum is proved by hand; the spectral measure is a hypothesis in the formal part.)*

Only the first order in $t$ is established. Finite second moments of the energy in the states concerned are sufficient for a remainder of second order; cancellations in the difference can give it under weaker conditions.

**III.10.T04 (Theorem, separating the two contributions; formal).** With $r_j=e^{-\ell_j^2/2\sigma^2}$ at two distances, $r_1\ne r_2$:

$$L=\frac{S(\ell_1)-S(\ell_2)}{r_1-r_2},\qquad\gamma=\frac{r_1S(\ell_2)-r_2S(\ell_1)}{r_1-r_2}.$$

One reading $S=\gamma+Lr>0$ is given by different pairs $(\gamma,L)$; two distances determine both, and a third tests the model. With $L=\gamma>0$ at $\ell=2\sigma$ the ratio $S(\ell)/S(0)$ is $(1+e^{-2})/2\approx0.568$; a contact term alone gives $e^{-2}\approx0.135$; a collective term alone gives $1$. *(Formal: `two_distances`, `one_distance_undetermined`, `three_ratios`; `ratio_decimal_values`, that $e^{-2}$ lies between $0.135$ and $0.136$ and $(1+e^{-2})/2$ between $0.567$ and $0.568$. `one_reading_many_pairs`, that every reading $S>0$ is given by different pairs of non-negative numbers; `ratio_rounded_values`, the two values to three decimals. `three_ratios` is for terms of strength one; `three_ratios_any_strength`, the three ratios for every positive strength; `overlap_ratio_at_two_sigma`, that $r=e^{-2}$ at $\ell=2\sigma$; `three_ratios_at_two_sigma`, the three values there.)*

These are predictions of the model, not observations. They assume a collective term exactly independent of the distance, a constant contact weight, and packets of known shape; a further term $K(\ell)$ changes the value read for $\gamma$ by $(r_1K(\ell_2)-r_2K(\ell_1))/(r_1-r_2)$ *(formal: `further_term_bias`)*, so that a local term of finite range can be read in part as collective. How $D_c$ could be read in an experiment that does not read phases between sectors of different particle number is not treated here.

## The equations of chapter 10, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $D_c=e^{-i\theta(\epsilon_1+\epsilon_2)}(e^{-ig\theta}-1)$ | two modes; prepared in the state without quanta; the stated order |
| the bound $\sqrt{(N+m)!/N!}\prod\lVert f_j\rVert$ | at most $N$ particles; smeared insertions |
| spectral route $\to$ direct route as the mesh $\to0$ and $\Lambda\to\infty$ | each fixed finite order; shared O1 to O3 under the conditions of III.07.C02 or III.07.C03, for which $H\ge0$ |
| $i\hbar D_c'(0)=\gamma+\int w\lvert u\rvert^2\lvert v\rvert^2$ | the conditions of III.10.T03: $2s>d$, unit modes in the form domain of $h_0$, no interaction but the contact weight $w\ge0$ between the species and $\gamma N_1N_2$, $\gamma\ge0$; first order in $t$ at $t=0$ |

**Evidence by kind of model.** *Finite modes:* Appendix A.10 (Two modes), formal; Appendix A.10 (From the continuum to two modes, and what could be observed), formal in part, with the full dynamics of III.10.T03 in the continuum. *Continuum:* Appendix A.10 (Every finite order in the continuum), by hand on the sectors with the abstract chain formal. *Parameters of the worked case:* $d=1$, $s=1$, constant $w_0$, Gaussian packets; with $w_0=\sigma=\hbar=\kappa=1$ and $\epsilon=0$ the overlaps at $\ell=0,1,2$ are $0.3989$, $0.2420$, $0.0540$.

## Conditions and open points of chapter 10

**Conditional.** The existence of smeared correlations of every finite order (III.10.C01), the agreement of the two routes (III.10.C02) and the convergence of finite-mode calculations (III.10.C03) are all proved under the conditions of chapter 7 and the shared premises O1 to O3.

**Not shown.**
- Agreement with a statistical law given independently: Paper IV, chapter 4.
- Equivalence of all joint weights.
- Correlations of infinite order, generating functions, or bounds uniform in the order.
- Statements on signalling: none of locality of support, commutation at equal times and collective coupling decides it alone, and no claim is made.
- The remainder of the initial slope.
