# Quantum statistical mechanics

**Results used.** The chapter uses density matrices and the trace (chapters 3, 4), the two sectors and their occupations (III.05.T02, III.05.T07), and the generators of chapter 7.

**Premises of this chapter.**

- *(E1) The equilibrium state* of an energy $H$ at $\beta$ is $\rho_\beta=e^{-\beta H}/Z$, $Z=\mathrm{Tr}\,e^{-\beta H}$, where the trace is finite. That equilibrium is described by this state is an input: in finite dimension and for $T>0$ it is the state of least free energy (III.08.T01), and hence of largest entropy among the states with its mean energy.
- *(E2) The sector* of identical systems (input X3 of chapter 5).
- *(E3) Exchange of quanta* with a reservoir at a chemical potential $\mu$, for the statements that contain $\mu$: the equilibrium weights are then $e^{-\beta(H-\mu N)}$, an input of the same standing as E1.

**Known results.** The equilibrium state and its least free energy are standard (von Neumann (1932), Ruelle (1969)); the inequality behind them is that of Klein (1931), and the bounds of III.08.T06 are those of Peierls (1938) and of Bogoliubov, for which see Ruelle (1969). The relation of III.08.T02 is the condition of Kubo (1957) and Martin and Schwinger (1959), in the form studied by Haag, Hugenholtz and Winnink (1967); see Bratteli and Robinson (1987, 1997). The occupation distributions of III.08.C01 are those of Bose (1924), Einstein (1924), Fermi (1926) and Dirac (1926).

## The equilibrium state in finite dimension

**III.08.T01 (Theorem, the equilibrium state: normalization and the free energy; formal).** In finite dimension, for a self-adjoint $H$ and real $\beta$ with $T=1/\beta>0$:

1. $\rho_\beta$ is positive semidefinite with trace one;
2. for every state $\rho$, $\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ge-T\ln Z$, with equality exactly for $\rho=\rho_\beta$; here $\mathrm{Tr}(\rho\ln\rho)=\sum_ap_a\ln p_a$ over the eigenvalues of $\rho$, with $0\ln0=0$.

*Proof.* (1) $e^{-\beta H}$ is positive definite. (2) Let $p_a$, $|a\rangle$ be the eigenvalues and eigenvectors of $\rho$ and $E_b$, $|b\rangle$ those of $H$, and $w_{ab}=|\langle a|b\rangle|^2$: non-negative, with unit row and column sums. Then $\mathrm{Tr}(\rho H)=\sum_{ab}p_aw_{ab}E_b$. With $q_b=e^{-\beta E_b}/Z$, the inequality of Klein in spectral form, $\sum_ap_a\ln p_a-\sum_{ab}p_aw_{ab}\ln q_b\ge\sum_ap_a-\sum_bq_b=0$, gives the claim after inserting $\ln q_b=-\beta E_b-\ln Z$. Equality in the inequality of Klein forces $p_a=q_b$ wherever $w_{ab}\ne0$, which is $\rho=\rho_\beta$. ∎ *(Formal: `gibbs_state`, item 1; `free_energy_minimum_matrix`, the inequality for matrices, and `gibbs_free_energy_value`, the equality for $\rho_\beta$; their steps `klein_spectral`, `gibbs_minimizes_general`, `trace_spectral`, `unitary_row_sum`, `unitary_col_sum`, `gibbs_spectral`, `diag_weights`, `entropy_diagonal`, `klein_matrix`, `eigenvalues_sum_of_trace_one`, `partition_trace_spectral`; `free_energy_minimum_iff`, item 2 as stated, with `klein_term` and `free_energy_equality_only_gibbs`, that equality holds only for $\rho_\beta$.)*

The state $\rho$ need not commute with $H$. Where it does not, the squared overlaps $w_{ab}$ of the two eigenbases enter; that is the content of the quantum statement beyond the classical one (II.08.C01), in which $w$ is the identity.

**III.08.T02 (Theorem, a relation that characterizes the equilibrium state; formal).** For an additive $\tau$ with $\tau(XY)=\tau(YX)$ and an invertible $E$: $\tau\big(E\,A\,(EBE^{-1})\big)=\tau(E\,B\,A)$. With $E=e^{-\beta H}$ and $\alpha_t(B)=e^{itH}Be^{-itH}$ (time in units with the action constant one) this is $\varphi_\beta\big(A\,\alpha_{t+i\beta}(B)\big)=\varphi_\beta\big(\alpha_t(B)\,A\big)$. Conversely, in finite dimension, a state $\rho$ with $\mathrm{Tr}(\rho\,A\,EBE^{-1})=\mathrm{Tr}(\rho\,BA)$ for all $A$, $B$ satisfies $EBE^{-1}\rho=\rho B$ for all $B$, so $E^{-1}\rho$ commutes with every matrix and $\rho\propto E$. *(Formal: `kms_relation`; `kms_converse`, the converse; `shifted_evolution`, that $\alpha_{t+i\beta}(B)=E\,\alpha_t(B)E^{-1}$ for $E=e^{-\beta H}$; `kms_gibbs_instance`, `kms_gibbs_matrix`, the relation for this $E$, the second in the state $\varphi_\beta$ of matrices. This is the condition of Kubo, Martin and Schwinger.)*

**III.08.T03 (Theorem, two covariances of one state; formal).** For a density matrix with positive eigenvalues $p_a$ and a self-adjoint $A$ with centred part $A_c$, $0\le\int_0^1\mathrm{Tr}(\rho^{1-u}A_c\rho^uA_c)\,du\le\mathrm{Tr}(\rho A_c^2)$. *Proof.* In the eigenbasis of $\rho$ the left side is $\sum_{ab}|(A_c)_{ab}|^2\,(p_a-p_b)/(\ln p_a-\ln p_b)$ (the quotient read as $p_a$ where $p_a=p_b$) and the right side is $\sum_{ab}|(A_c)_{ab}|^2\,(p_a+p_b)/2$; the logarithmic mean of two positive numbers is at most their arithmetic mean. ∎ *(Formal: `logMean_le_arith`, `integral_interpolation`, for $p_a\ne p_b$; `interpolation_equal_levels`, for $p_a=p_b$; `bkm_le`. For a state that is diagonal in the chosen basis: `covariance_expansion`, the expansion of both traces; `interpolation_integral_bounds`, the bounds of each term; `two_covariances_inequality`, both inequalities. `two_covariances_inequality_general`, both inequalities as stated, for a self-adjoint $\rho$ with positive eigenvalues in any basis and every self-adjoint $A$, with $\rho^u$ formed from the eigenvalues in an orthonormal basis of eigenvectors (`statePower`).)*

For $\rho=e^{-\beta H}/Z$ with $\beta>0$, the left side times $\beta$ is known to be the response of the mean of $A$, its derivative at $\lambda=0$ in the equilibrium state of the energy $H-\lambda A$ (not proved here); the right side is the fluctuation of $A$. The two sides agree when $A$ commutes with $\rho$. With this reading, therefore, the response divided by $\beta$ is at most the fluctuation, with equality when $A$ commutes with $\rho$.

## The trace and its conditions

**III.08.T04 (Theorem, free modes; formal).** *(Proof: Appendix M.7.)* For $\beta>0$ and one bosonic mode with spacing $\epsilon>0$: $Z=(1-e^{-\beta\epsilon})^{-1}$; with spacing zero or negative the sum over occupations diverges. For finitely many modes $Z$ is the product of the one-mode functions. For infinitely many modes with $\epsilon_j>0$ the product $\prod_j(1-e^{-\beta\epsilon_j})^{-1}$ is finite when the one-particle sum $\sum_je^{-\beta\epsilon_j}$ is finite. *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `occupation_sum_product`, the product for finitely many modes; `infinite_modes_multipliable`, the convergence for infinitely many modes when the $e^{-\beta\epsilon_j}$ are bounded by one number below one; `modes_product_finite_only_if`, the converse, that the product is finite only when the one-particle sum is. `summable_weights_bounded_below_one`, that a finite one-particle sum gives such a bound; `free_modes_product_of_one_particle_sum`, the convergence as stated.)*

**III.08.T05 (Theorem, two modes with coupling: convergence and differentiability; formal in part).** *(Proof: Appendix M.6 and M.7.)* For $E_{nm}=\epsilon_1n+\epsilon_2m+g\,nm$ with $\epsilon_1,\epsilon_2>0$, $g\ge0$ and $\beta>0$: $Z(\beta)=\sum_{n,m}e^{-\beta E_{nm}}$ converges, $Z\le\big((1-e^{-\beta\epsilon_1})(1-e^{-\beta\epsilon_2})\big)^{-1}$ with equality for $g=0$, and $Z$ is differentiable, with $U=-\partial_\beta\ln Z$ for the mean energy $U=\sum_{n,m}E_{nm}e^{-\beta E_{nm}}/Z$. All moments converge locally uniformly in $\beta>0$, so $-\partial_\beta U$ is the variance of the energy. *(Formal: `two_mode_partition_summable`, `two_mode_partition_le_closed`, `two_mode_partition_hasDerivAt`, `two_mode_free_closed`; `two_mode_energy_from_log`, $U=-\partial_\beta\ln Z$. The moments, the higher derivatives and the variance are treated by hand.)*

**III.08.P01 (Proposition, no trace for a free particle on the whole of space; a density instead; formal in part).** *Conditions.* $\beta>0$, $d\ge1$, $\kappa>0$ and $s>0$. The formulas are for one internal component and chemical potential zero; for $\nu$ components multiply by $\nu$, and with a chemical potential $\mu<\epsilon$ replace $\epsilon$ by $\epsilon-\mu$ in the grand partition function. For $h_0=\epsilon+\kappa(-\Delta)^s$ on the whole of $\mathbb R^d$, $e^{-\beta h_0}$ has no trace. On a periodic box of side $L$ the one-particle trace $Z_1(L)$ is finite and $Z_1(L)/L^d\to(2\pi)^{-d}\int e^{-\beta(\epsilon+\kappa|k|^{2s})}dk$. For free bosons with $\epsilon>0$ the quantity that has a density is the logarithm of the grand partition function: $\ln\Xi/L^d\to-(2\pi)^{-d}\int\ln\big(1-e^{-\beta(\epsilon+\kappa|k|^{2s})}\big)dk$. *(Formal: `multiplication_no_eigenfunction_of_null_levels`, that a multiplication with null level sets has no eigenfunction; `dispersion_level_set_null`, that the level sets of $\epsilon+\kappa|k|^{2s}$ are null. `boltzmann_dispersion_level_set_null`, `boltzmann_dispersion_no_eigenfunction`, the same for $e^{-\beta(\epsilon+\kappa|k|^{2s})}$, that its level sets are null and that multiplication by it has no eigenfunction. The Fourier transform and the densities are by hand; the facts on compact operators are cited.)* *(Proof: Appendix M.10.)*

Hence, for the free particle on the whole of space, the trace does not exist; a periodic box and the limit of densities are used here. The limit of a large box for the interacting model is not treated.

## The two occupation distributions

The figure below shows the two distributions with the dilute form. It illustrates the statement that follows.

<!-- figure: occupation_laws -->

**III.08.C01 (Conditional theorem, the distributions of Bose and of Fermi; under E1 to E3; formal).** *Conditions.* The energy of $n$ quanta in the mode is $n\epsilon$, and the mode does not interact with other modes. Let a mode of energy $\epsilon$ exchange energy and quanta with a reservoir at $\beta>0$ and chemical potential $\mu$, and put $x=\beta(\epsilon-\mu)$.

1. *Bosons* (occupations $0,1,2,\dots$): the sum over occupations converges exactly when $\mu<\epsilon$; then it is $(1-e^{-x})^{-1}$, the mean occupation is $1/(e^x-1)$ and its variance $\langle N\rangle(1+\langle N\rangle)$. For finitely many modes all sums converge exactly when $\mu$ lies below the lowest level.
2. *Fermions* (occupations $0,1$): the sum is $1+e^{-x}$ and the mean occupation $1/(e^x+1)$, with variance $\langle N\rangle(1-\langle N\rangle)$, for every $\mu$.
3. For a finite system with states of energy $E_i$ and number $N_i$ and $\Xi(\mu)=\sum_ie^{-\beta(E_i-\mu N_i)}$: $\partial_\mu\ln\Xi=\beta\langle N\rangle$ and $\partial_\mu^2\ln\Xi=\beta^2\mathrm{Var}(N)$.

*Proof.* Items (1) and (2) follow from geometric sums and their derivatives in $x$. (3) Differentiate the finite sum. ∎ *(Formal: `mean_occupation`, `occupation_exp`, `grand_mode_summable_iff`, `grand_bose_all_modes`, `grand_log_deriv`, `grand_bose_mode`, `grand_bose_occupation`, `grand_fermi_occupation`; `fermi_occupation_variance`; `bose_second_moment`, `bose_occupation_variance`, for the weights $(1-r)r^n$; `bose_occupation_variance_exp`, the bosonic mean and variance for the weights $(1-e^{-x})e^{-xn}$; `fermi_occupation_sum`, the sum for fermions; `grand_log_second_deriv`.)*

The two laws differ only in the range of the occupation, which is the theorem III.05.T02 for fermions and the absence of a restriction for bosons. Hence, for modes without interaction and given E1 and E3, the distributions follow from the exchange symmetry of the sector; the sector itself is the input E2.

**III.08.C02 (Conditional theorem, detailed balance for the exchange of quanta with a reservoir; formal).** Let system and reservoir take a joint step with a symmetric kernel that keeps the total energy and the total number, where the reservoir has the weights $e^{-\beta(\varepsilon-\mu n)}$ and is uncorrelated with the system before the step. Then the kernel of the system is in detailed balance for the weights $e^{-\beta(E-\mu N)}$. If the step keeps the energy but not the number, the balance can fail for $\mu\ne0$ (one mode with states of energy $0$ and $\epsilon$ and numbers $0$ and $1$; a reservoir with two states of energies $0$ and $\epsilon$ and number $0$, with weights $1$ and $e^{-\beta\epsilon}$; the symmetric exchange of $(1,r_0)$ with $(0,r_1)$: for a non-zero rate of this exchange the reduced rates are in the ratio $e^{-\beta\epsilon}$, and for $\beta\ne0$ balance for $e^{-\beta(E-\mu N)}$ would need $\mu=0$). *Proof.* On the allowed steps, which keep $E-\mu N$ of the whole, the product of the weights of the system and of the reservoir before equals that after; use the symmetry of the kernel and sum over the states of the reservoir. ∎ *(Formal: `reduced_kernel_grand_balance`; for the example, `balance_fails_without_number_conservation`, that its kernel is symmetric and keeps the energy and that the balance holds exactly when $\mu=0$, and `balance_without_number_iff`, the same for the two reduced rates.)*

Two finite systems at one $\beta>0$ joined by such a step keep the product of their weights when $\mu_A=\mu_B$; otherwise the mean number moves toward the system of lower potential, strictly when a step that changes the numbers has positive weight; single steps occur in both directions. (Pair a step $x\to y$ with its reverse: with $d$ the change of the number of $A$, $p_y/p_x=e^{\beta(\mu_A-\mu_B)d}$ and the pair contributes $K_{yx}(p_x-p_y)d$ to the mean change, which has the sign of $-(\mu_A-\mu_B)$.) *(Proved by hand and checked by a program in exact arithmetic, Appendix R.)*

## With an interaction

**III.08.T06 (Theorem, bounds for the partition function with interaction; finite dimension; formal).** Let $H$ and $H_0$ be self-adjoint in finite dimension. For every real $\beta$, $\sum_be^{-\beta\langle b|H|b\rangle}\le\mathrm{Tr}\,e^{-\beta H}$ in any orthonormal basis. If $H\ge H_0$ and $\beta\ge0$ then $Z\le Z_0$. If $H=H_0+V$ then $Z\ge Z_0\,e^{-\beta\langle V\rangle_0}$, where the mean is taken in the equilibrium state of $H_0$. Hence, for $V\ge0$ and $\beta>0$: $F_0\le F\le F_0+\langle V\rangle_0$. *Proof.* For the first inequality, $e^{-\beta x}$ is convex, and $\langle b|e^{-\beta H}|b\rangle$ is its mean in the spectral weights of $b$ (the inequality of Jensen). In the eigenbasis of $H$: $Z=\sum_be^{-\beta\langle b|H|b\rangle}\le\sum_be^{-\beta\langle b|H_0|b\rangle}\le Z_0$. In the eigenbasis of $H_0$: $Z\ge\sum_be^{-\beta E^0_b-\beta V_{bb}}\ge Z_0e^{-\beta\langle V\rangle_0}$, by Jensen again. ∎ *(Formal: `partition_le_of_energy_ge`, `partition_lower`, `diagonal_sum_le`, with eigenvalues and overlap weights; `free_energy_bounds`, the bounds on $F$ from those on $Z$; for matrices, `diagonal_partition_le_trace`, `partition_le_of_matrix_ge`, `partition_lower_matrix`, `free_energy_bounds_matrix`, the four statements in order. These are the inequalities of Peierls and of Bogoliubov.)*

**III.08.C03 (Conditional theorem, the interacting model on a periodic box; under the conditions of III.07.C02 or III.07.C03; formal in part).** On a periodic box the estimate of III.07.C01 holds with the sum $\sum_\xi(1+|\xi|^2)^{-s}$ over the frequencies of the box in place of the integral; the sum is finite under the same condition. For $2s>d(p-1)$, with non-negative contact terms and a bounded non-negative collective term in each sector:

1. in each sector of $n$ particles the eigenvalues of $H_n$ are at least the free ones of the same rank; for $\beta>0$, $e^{-\beta H_n}$ has a trace with $Z_n\le Z_n^0\le(Z_1^0)^n$, and all moments are finite, locally uniformly in $\beta$;
2. $\Xi(\beta,\mu)=\sum_ne^{\beta\mu n}Z_n\le\Xi_0(\beta,\mu)$, finite for every $\mu$ below $\epsilon$, the lowest level of the free one-particle operator (a collective term in the one-particle sector does not raise this threshold; the range is the one guaranteed, and collective terms in the higher sectors can make the sum finite for larger $\mu$); the mean number is $\beta^{-1}\partial_\mu\ln\Xi$.

*(Proof: Appendix M.10. The min–max principle for the eigenvalues of forms is cited. Formal, for the two comparisons of sums of weights: `partition_le_of_levels_ge`, `symmetric_sector_le_power`.)*

**III.08.X01 (Example: the occupation laws do not carry over; formal in part).** The two laws of III.08.C01 are for free modes. For free bosonic modes with mean occupations $n_1$, $n_2$: $\ln(1+1/n_1)-\ln(1+1/n_2)=\beta(\epsilon_1-\epsilon_2)$, whatever $\mu$. In the two-mode model with coupling $g$, with $z_j=e^{-\beta(\epsilon_j-\mu)}$ and $q=e^{-\beta g}$, to first order in the $z_j$
$$\ln\Big(1+\frac1{n_1}\Big)-\ln\Big(1+\frac1{n_2}\Big)=\beta(\epsilon_1-\epsilon_2)+(1-q)(z_2-z_1),$$
where the added term vanishes for $g=0$ or $\epsilon_1=\epsilon_2$. For $\beta,g>0$, $\epsilon_1\ne\epsilon_2$ and every $\mu$ below the levels, where the sums converge, the left side is not $\beta(\epsilon_1-\epsilon_2)$, and it depends on $\mu$. *Proof.* Put $R_j=n_j/(z_j(1+n_j))$; the left side is exactly $\beta(\epsilon_1-\epsilon_2)+\ln(R_2/R_1)$. Summing first over the occupation of the first mode gives $R_1=\sum_mq^mw_m/\sum_mw_m$ with $w_m=z_2^m(1-z_1q^m)^{-2}$, and $R_2$ is the same mean of $q^m$ with the weights $w'_m=z_1^m(1-z_2q^m)^{-2}$. For $z_1>z_2$ the quotient $w_m/w'_m$ is strictly decreasing in $m$, as $q^m$ is, so $R_1>R_2$; for $z_1<z_2$ the inequality is reversed. Hence $\ln(R_2/R_1)\ne0$. It tends to zero as $\mu\to-\infty$, since then $R_1,R_2\to1$, so it is not constant in $\mu$. ∎

For $\beta=1$, $\epsilon_1=1$, $\epsilon_2=1.5$, $g=0.5$: direct summation gives the rounded values $-0.5029$, $-0.5082$, $-0.5251$ at $\mu=-3,-2,-1$, against $-0.5$ for free modes. *(The expansion is derived by hand, and the values are obtained by direct summation. Formal, for the relation of a free mode: `free_occupation_log`.)*

No closed formula for the occupations with interaction is given.

## Occupations in a window of energy

**III.08.T07 (Theorem, counting for independent modes; formal).** For modes with positive costs $\epsilon_j$, integer occupations $n_j\ge0$ and total cost $\sum_j\epsilon_jn_j$: with $J_E=\{j:\epsilon_j\le E\}$ finite, the number of occupation patterns of cost at most $E$ is at most $\prod_{j\in J_E}\big(1+\lfloor E/\epsilon_j\rfloor\big)$. Conversely an infinite $J_E$ gives infinitely many single excitations in the window. *(Formal: `occupation_count_bound`, `occupation_count_finite`, for finitely many modes; `occupation_count_bound_finite_window`, `occupation_finite_of_finite_window`, the bound and the finiteness for any set of modes with $J_E$ finite; `single_excitations_infinite`.)*

Hence, for independent modes, a partition function can exist only if every window holds finitely many modes. The condition is necessary and not sufficient: levels $\epsilon_j=\ln j$, $j\ge2$, have finitely many in every window, and $\sum_je^{-\beta\epsilon_j}$ diverges for $\beta\le1$ *(formal: `log_levels_partition_diverges`)*. No occupation law follows from the count.

## The equations of chapter 8, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| $\rho_\beta=e^{-\beta H}/Z$; least free energy | finite dimension; $T>0$ |
| $Z=\prod_j(1-e^{-\beta\epsilon_j})^{-1}$ | free bosonic modes; $\epsilon_j>0$; $\sum_je^{-\beta\epsilon_j}<\infty$ |
| $U=-\partial_\beta\ln Z$, $\mathrm{Var}(E)=-\partial_\beta U$ | where all moments converge locally uniformly: finite dimension; the two-mode model; a sector on a box |
| $\langle N\rangle=1/(e^x\mp1)$ | free modes; exchange of quanta; $\mu<\epsilon$ for bosons |
| $Z_n\le Z_n^0$; $\Xi\le\Xi_0$ | repulsive terms; a periodic box; $2s>d(p-1)$; $\mu<\epsilon$ |

**Evidence by kind of model.** *Finite dimension:* III.08.T01, T02, T03, T06, C02, formal. *Independent or coupled modes:* III.08.T04, C01, T07, formal; T05, X01, formal in part. *Continuum:* III.08.P01, III.08.C03, by hand with parts formal.

## Conditions and open points of chapter 8

**Conditional.** The following are conditional: the two occupation distributions, on the equilibrium weights and the exchange of quanta (III.08.C01); detailed balance from a joint step (III.08.C02); and the results for the interacting model on a box (III.08.C03).

**Not shown.**
- The limit of a large box with interaction.
- An attractive interaction.
- A formula for the occupations with interaction.
- Why equilibrium is the state of least free energy: E1 is an input.
- Condensation, and phases.
