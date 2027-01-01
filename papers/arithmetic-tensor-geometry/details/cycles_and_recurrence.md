# Cycles and recurrence

**Original forms used.** A0 and A1 (I.02.F01, I.02.F02).

**Results used.** I.20.X01, I.08.C01, I.08.X02, I.13.C01, I.21.C02, I.11.T01; II.10.C06; ATG.01.T02, ATG.12.T03, ATG.13.D01, ATG.13.K01, ATG.13.T01, ATG.13.T02, ATG.14.K03, ATG.17.X01. The statements ATG.03.T03, ATG.03.T11, ATG.03.C02, ATG.03.C03, ATG.03.C08 and ATG.03.P01 use definitions and results of chapters 12 to 14 and 17, which use no statement of this chapter; they can be read after those chapters.

**Choices introduced in this chapter.** (i) One operation $\Phi$ and a selected reading $O$. (ii) For ATG.03.T03 the additional equality of two block sums. (iii) For ATG.03.C04, ATG.03.C01 and ATG.03.C05 the accounting of energy and entropy of standard thermodynamics, used as accounting. (iv) For ATG.03.C06 two channels with two levels each, the coupling $\hbar\omega\sigma_x$ on the space of one excitation ($\hbar$ the value of the action constant $a$ in this model), and two readings named there. The constant $c$ of ATG.03.C01 is the constant of a branch. The statements of class C of this chapter hold in the model each of them names.

**Notation.** $y\sim_Oz$ when $O(\Phi^jy)=O(\Phi^jz)$ for all $j\ge0$. $L(\lambda)=H-P_\lambda$ the loss of a fixed tensor at a fixed sample. $\theta=\omega t$, $p=\cos^2\theta$.

**Known results.** The balance of energy and of entropy of a cycle, with the entropy produced non-negative, is classical thermodynamics, see Callen (1985). The relative entropy of a path against its reverse as a measure of irreversibility is that of Schnakenberg (1976). The sign of a two-component vector after one turn and the oscillation of an excitation between two coupled levels are standard, see Sakurai and Napolitano (2021). The approximation of a real number by fractions used in ATG.03.T07 is the theorem of Dirichlet, see Hardy and Wright (2008).

## Return of a state, of a reading, of a distribution

**ATG.03.T01 (Theorem, the criteria of recurrence; formal in part).** (1) The whole later sequence of the reading repeats after $N$ steps exactly when $\Phi^Nx\sim_Ox$. (2) If the reading descends, $O\Phi=\bar\Phi O$, one return $O(\Phi^Nx)=O(x)$ gives $O(\Phi^{N+j}x)=O(\Phi^jx)$ for all $j$. (3) If $O$ is injective on the points concerned, a return of the reading is a return of the state. (4) A distribution $\mu$ returns after $N$ steps when $(\Phi^N)_*\mu=\mu$, that is $\mu\big((\Phi^N)^{-1}A\big)=\mu(A)$ for every measurable $A$; the whole later sequence of distributions then repeats, since $(\Phi^{N+j})_*\mu=(\Phi^j)_*(\Phi^N)_*\mu$, and no single state need return (a cyclic permutation keeps the uniform law). *(Formal: `reading_iterate_of_descent`, `return_repeats_of_descent`, `state_return_of_injective`; `distribution_returns`, `cyclic_permutation_keeps_uniform`, for (4); part (1) is the definition of the equivalence and has no formal statement of its own.)*

For a semigroup in continuous time all $t\ge0$ replace $j$. With external driving, the phase of the controller, memory and the variables of the environment that are needed belong to the state, so that the rule of the next step is fixed. No inverse is needed. Without descent one return of the reading need not repeat: on a cycle of three states with the readings $0,0,1$ the first two readings agree and the next two differ.

*Relation to A0.* When $O\circ\Phi^N$ and $O$ are distinct maps, their equality at $x$ is an instance of A0; identical maps do not meet the requirement of distinctness. *Relation to A1.* The two-step relation of ATG.01.T02 allows growth, decay and oscillation: for a complex multiplier $z$, $G_n=z^n$ returns exactly when $z^N=1$ for some positive $N$; modulus one keeps the size, and an angle that is an irrational fraction of a turn gives no exact return. When the terms have different tensor degrees they lie in different spaces, and a common reading has to be defined first.

**ATG.03.T02 (Theorem, the obstruction from monotonicity; formal).** If $V(\Phi x)\ge V(x)$ at every step, then $V$ is constant on a closed orbit. If $V(\Phi x)>V(x)$ at every step, there is no closed orbit. *(Formal: `monotone_cycle_constant`, `no_cycle_of_strict_increase`.)*

This applies to a cumulative production of entropy, a loss in one direction and a record that is not erased. If a reading returns while $V$ rises, the reading omits part of the state.

**ATG.03.T10 (Theorem, a reading that returns while another has increased; formal).** Let $F(\Phi^Nx)=F(x)$ and $G(\Phi^Nx)>G(x)$ for two readings $F$, $G$. Then $\Phi^Nx\ne x$, and $G$ is not a function of $F$ on any set that contains $x$ and $\Phi^Nx$. If moreover $G(\Phi y)\ge G(y)$ for every $y$, then $\Phi^mx\ne x$ for every $m\ge1$. *(Formal: `returning_reading_not_state`, `no_return_after_increase`.)*

*Proof.* Equal states, or a factorization of $G$ through $F$, would give equal values of $G$. If $\Phi^mx=x$ with $m\ge1$, then $\Phi^{mN}x=x$ and, $G$ being non-decreasing along the orbit, $G(x)=G(\Phi^{mN}x)\ge G(\Phi^Nx)>G(x)$. ∎

If $F$ descends, then by ATG.03.T01 (2) the whole sequence of $F$ has the period $N$, while the state has not returned at $N$ and, if $G$ never decreases, does not return at all: a state space that includes a cumulative record has no return once the record has increased, and the statement concerns the state space specified.

## A combinatorial cycle

**ATG.03.X01 (Example, from two discrete pairs to a circle; formal in part).** Take $U=\{A,B\}$ and $D=\{0,\infty\}$ as two pairs labelled by their role, and all four formal pairs as the edges of the bipartite graph on them, oriented from $U$ to $D$. This construction gives no meaning to $0G$ or to $\infty G$.

(1) *The combinatorial cycle.* With $e_{ud}=e_u\otimes e_d$ for the edge from $u$ to $d$ and $\partial e_{ud}=e_d-e_u$, the chain $Z=(e_A-e_B)\otimes(e_0-e_\infty)$ has $\partial Z=0$, and four edges minus four vertices plus one gives one independent cycle.

(2) *Cancellation in a common reading.* A0 gives $(\widetilde F_G\otimes1)Z=0$ for the linear extension of $F_G(u)=uG$: a formal cycle that is not zero can have image zero.

(3) *The continuous completion.* Keep only the combinations across the two pairs, allow on each edge the points that divide it in the ratio $m:n$ of positive integers, compatible under refinement, and complete in the metric of shortest paths. Four closed intervals joined end to end give the join of two pairs of points, which is a circle; with edges of length one, the translation $[r]\mapsto[r+t]$ on $\mathbb R/4\mathbb Z$ is a continuous rotation.

(4) *Another completion.* Allowing arbitrary mixtures of all four labels gives the filled simplex of dimension three, in which the loop contracts.

*(Formal: `bipartite_cycle_boundary`, `bipartite_cycle_cancels`, for the boundary in (1) and for (2); the count of independent cycles by program Q03.)*

Two extreme labels therefore do not determine one continuous geometry: the combinations admitted, the subdivision of the edges and the completion determine whether a circle arises. Neither construction makes matter move along the edges.

## A closed curve from an equality of block sums

In the plane of C2 let two end points $A,B$ be at distance $D>0$ and let a third point $P$ have distances $a$, $b$ to them, with $W=(a+b+D)/2$. Require in addition that the block sum of the two wires of two values $AP$ and $PB$ have the value of the block sum of a unit and the wire $AB$, all padded to the three points; when $P$ is one of the end points the wire on the coincident sites is a label on a single site, whose weight is zero (ATG.13.D01). With the evaluations of ATG.13.K01, the law of block sums of chapter 12 (after ATG.12.T03) and the weight of ATG.13.T01, in binary logarithms,

$$
2^{a/W}+2^{b/W}=1+2^{D/W}.
$$

That this equation expresses the equality of the two block sums rests on ATG.13.K01; ATG.03.T03 and ATG.03.T11 concern the curve that it defines and do not use the cited theorem.

**ATG.03.T03 (Theorem, the level curve; formal in part).** With $u=a+b\ge D$, $v=a-b\in[-D,D]$ and $f(u,v)=2^{(u+v)/(u+D)}+2^{(u-v)/(u+D)}-1-2^{2D/(u+D)}$: (1) $f(D,v)\le0$, with equality only at $v=\pm D$; (2) $f$ increases strictly in $u$ on $u\ge D$ and tends to $2$; (3) hence for each $v$ there is exactly one root $u(v)$, continuous, equal to $D$ at the two ends and larger in between; (4) the solutions form two arcs $y=\pm\sqrt{(u(v)^2-D^2)(D^2-v^2)}/(2D)$, $x=(D^2+u(v)v)/(2D)$, that meet only at the end points: a closed curve homeomorphic to a circle. For $D=1$, $v=0$: $u\approx1.15791748$ and $|y|\approx0.29187878<1/2$, so the curve is not a circle. *(Formal: `two_pow_sum_le_three`, `level_at_D_nonpos`, `level_at_D_neg`, `level_strictMono`, `level_pos_far`, `level_root_existsUnique`, `level_at_D_eq_zero_iff`; the equation of the curve from the evaluations, the limit in (2), the continuity of the root, the two arcs and the homeomorphism by hand. Program Q03.)*

*Proof.* (1) At $u=D$ the exponents are $x$, $1-x$ and $1$ with $x\in[0,1]$, and $2^x+2^{1-x}\le3$ because $(2^x-1)(2^x-2)\le0$. (2) The first two exponents have the derivatives $(D\mp v)/(u+D)^2\ge0$ in $u$, and the last decreases strictly. (3) The intermediate value theorem and (2). (4) Each point of the curve determines $v$; a continuous bijection of a compact space onto a Hausdorff space is a homeomorphism. ∎

The closure comes from the additional equality and from keeping all its solutions. It gives no direction of motion, no rate and no source of energy, and it does not use $0G=\infty G$.

**ATG.03.T11 (Theorem, the quotient of the level curve by the distance readings; formal in part).** On the curve of ATG.03.T03 the pair of distances $(a,b)$ has the same value at the two points of equal $v$, and the quotient of the curve by this identification is homeomorphic to the interval $[-D,D]$. With an orientation of the plane fixed and $A=(0,0)$, $B=(D,0)$, the distances together with the signed area of the parallelogram, $\det(B-A,P-A)=Dy$, determine the point: $x=(D^2+a^2-b^2)/(2D)$ and $y$ from the area. *(Formal: `position_from_distances`, `signed_area`; the homeomorphism by hand.)*

*Proof.* $v=a-b$ is constant on each class, and $u(v)$ gives back $a=(u+v)/2$, $b=(u-v)/2$; the induced map is a continuous bijection of a compact quotient onto a Hausdorff interval. ∎

The locus is homeomorphic to a circle and its image under the two distance readings is an interval: the topology of the configurations is not that of the readings.

**ATG.03.X03 (Example, four loci of one form of equality; formal).** With the reading the identity, $A(x,y)=0$ and $B(x,y)$ equal in turn to $1$, $x^2+y^2$, $y$ and $x^2+y^2-1$, the set on which the two outcomes agree is empty, a point, a line and a circle. The form of the equality does not select the locus; the actions do. *(Formal: `locus_examples`.)*

## Energy: return, circulation and work

**ATG.03.C04 (Conditional theorem, the balance of stores, for stores that exchange energy by directed flows; formal).** For finitely many stores $E_i$ with directed flows $J_{ij}$ and external powers $P_i$, $\dot E_i=\sum_j(J_{ji}-J_{ij})+P_i$ gives $\dot E_{\rm tot}=\sum_iP_i$. *(Formal: `internal_flows_cancel`; `rate_of_total_energy`, the rate of the total energy; `steady_circulation`, the example of the circulation below; `periodic_exchange_no_net_transfer`, the periodic exchange, by the example of two stores with the flow $J_0\sin\omega t$; `closed_substance_cycle`; `no_net_power_when_stores_return`, the last sentence below. Program Q03.)*

A constant flow $J>0$ along $1\to2\to3\to1$ with no other flow and no external power leaves every store stationary while each edge carries $J\tau$ in a time $\tau$: continuity allows it, and the laws of transport and dissipation decide whether it lasts. Conversely two channels can exchange energy periodically with no net transfer in a period. Stored amounts and directed currents together tell the cases apart. For a closed working substance with no other channel, $\Delta U=Q-W$, with $U$ the internal energy, $Q$ the heat received and $W$ here the work done; a cycle with $\Delta U=0$ gives $W=Q$. If device, environment and all stores return, the external powers being continuous in time, and there is no net input, there is no positive net output.

## Mass and energy on a branch

**ATG.03.C01 (Conditional theorem, a cycle of mass and energy on the square-root branch; restates I.08.C01; formal in part).** With one calibration $a$, one reference $C$ and the branch $\omega(k)=\sqrt{\Omega^2+c^2k^2}$, $\Omega>0$, $c>0$ as in I.08.C01, along one direction of the wave number: $m=a/\omega''(0)=a\Omega/c^2$ and $E_{\rm rest}=C+a\Omega=C+mc^2$. For fixed $c$ and $C$ a subsystem that passes from a higher to a lower rest configuration has $\Delta m=\Delta E_{\rm rest}/c^2$. In general, between two branches,

$$
E'_{\rm rest}-E_{\rm rest}=(C'-C)+c^2(m'-m)+m'(c'-c)(c'+c).
$$

*(Formal: the inertia and the rest energy, `inertia_at_rest`, `sqrt_branch_mass`, `rest_energy_with_reference`; the relation of the two differences for fixed $c$ and $C$, `mass_difference_from_readings`; the change between two branches, `rest_energy_change`. By hand: the accounting of the cycle in the next paragraph.)*

At fixed $c$ and $C$, for the first mass reading to return in the second half of a cycle, an energy equal to the decrease must be supplied and a coupling must restore $\Omega$; where the receiver is the only source, the released energy must stay available there. With all other stores and the interaction in $E_{\rm other}$ and no external input, $\Delta E_{\rm rest}+\Delta E_{\rm other}=0$. Once the rest energy is counted, adding $mc^2$ again counts it twice. Here $c$ is the constant of the branch.

**ATG.03.X02 (Counterexample, a periodic rest energy with constant inertia; restates I.08.X02; formal).** In the branch $a\omega=bk^2+V$ with $a\ne0$, $b\ne0$ the inertia is $a^2/(2b)$ whatever $V$: varying $V$ periodically at fixed $a$, $b$ gives a periodic rest energy with unchanged inertia. A cycle of the frequency alone does not separate the three contributions above; the intercept and the curvature of the dispersion both have to be measured. *(Formal: `rest_level_carries_no_mass`; `periodic_level_constant_inertia`, for a level that varies periodically.)*

## Entropy

**ATG.03.C05 (Conditional theorem, cycles of entropy, in the accounting of thermodynamics and in the model of I.13.C01; restates I.13.C01 in its second part; formal).** (1) With heat counted positive inwards, reservoirs at temperatures $T_j>0$ and $\Sigma\ge0$ the entropy produced, $\Delta S_{\rm sys}=\sum_j\int\delta Q_j/T_j+\Sigma$; for a working substance that returns, the entropy exported equals $\Sigma$. Example: $600$ J absorbed at $600$ K and $400$ J given off at $300$ K give $200$ J of work and $1/3$ J/K to the reservoirs. (2) In the model of I.13.C01 (fixed levels, one reservoir, every rate positive and constant in time, detailed balance) a distribution that is exactly periodic is the equilibrium throughout. *(Formal: `two_reservoir_example`, `entropy_production_nonneg`, `entropy_production_eq_zero_iff`, `gibbs_ratio`, `zero_production_iff_gibbs`, `production_is_entropy_rate_minus_heat`; `rate_zero_of_periodic`, `periodic_distribution_is_gibbs`, for (2) with positive weights; `detailed_balance_log_form`, the logarithmic form of the balance, in which these declarations take it; `exported_entropy_of_cycle`, the accounting in (1); `periodic_distribution_positive`, `periodic_distribution_is_equilibrium`, for (2) with weights only supposed not negative. Program Q03.)*

*Proof of (2).* The weights are positive at every time: a weight that vanished at some time would have its least value there, hence the rate zero, while its rate would be the sum of the other weights, each times a positive rate, which is positive because the weights add to one. Over a period $\Delta S=0$ and, the levels being fixed, $\oint\delta Q=\sum_iE_i\Delta p_i=0$. The rate $\dot S-\beta\dot Q\ge0$ integrates to zero, so it vanishes at every time, which holds only at the Gibbs weights. ∎

Driven levels, several reservoirs and isolated components change the premises; for several reservoirs the production of entropy is that of II.10.C06.

## Scale

The scale state $s$ of the theory need not be the logarithm of a ratio of lengths; its independence is tested by I.11.T01. Four phenomena are to be kept apart:

<!-- caption: Four phenomena of scale -->

| Phenomenon | Criterion | What follows |
|---|---|---|
| the scale returns in time | $s(t+\tau)=s(t)$ | going back along a line of scales suffices |
| a reading repeats across scales | $F(s+\sigma)=F(s)$ | one reading repeats under a translation of the scale |
| a closed scale coordinate | the states identify $s\sim s+\sigma$ | every admitted reading and operation respects the identification |
| a transformation left over on a loop of scales | the controls return and the transported state does not | dependence on the path, in a phase, a direction or a memory |

Three changes are to be kept apart: a probe can vary its scale at a fixed tensor and sample; a tensor can evolve in time; a change of the encoding can change the lattice. The monotonicity cited in ATG.14.K03 concerns only the first of these.

**ATG.03.T09 (Theorem, a monotone function with a multiplicative period is constant; formal).** Let $L$ be non-decreasing on the positive reals and $L(q\lambda)=L(\lambda)$ for all $\lambda>0$ and one $q>1$. Then $L$ is constant. If moreover $0\le L(\lambda)\le\lambda h$ for all $\lambda>0$, then $L=0$. *(Formal: `scale_period_constant`, `scale_period_zero`.)*

*Proof.* For $0<a<b$ choose $n$ with $q^na\ge b$: $L(a)\le L(b)\le L(q^na)=L(a)$. A constant bounded by $\lambda h$ for all $\lambda$ is zero. ∎

**ATG.03.C02 (Conditional theorem, no period of the loss under dilation, on ATG.14.K03; formal in part).** For a fixed integral placed tensor and a fixed sample, a loss that repeats under a dilation by $q>1$ at every positive scale is constant; the sum over the primes of the expected losses, if it repeats, is zero. If the choice $\lambda=e^s$ is made, a shift of $s$ by $\sigma$ is the dilation by $q=e^\sigma$. *(Formal: `scale_period_constant`, `scale_period_zero`, through ATG.03.T09.)*

*Proof.* By ATG.14.K03 the loss is non-decreasing, and the sum of the expected losses lies between $0$ and $\lambda h_\infty(T)$; apply ATG.03.T09. ∎

For one sample the conclusion is constancy; that the constant is zero needs, in addition, that the loss of that sample tends to zero with the scale, for which a finite initial slope $\lim_{\lambda\downarrow0}L(\lambda)/\lambda$ is sufficient, since the bound on the expectation excludes a positive constant only almost surely. A non-constant loss of one tensor cannot repeat exactly under a dilation. What remains possible: the scale going back in time, a reading of direction or phase, or a tensor that itself changes with the scale; the last two need further dynamics. On a scale coordinate that is itself closed, every single-valued reading has to respect the closure.

**ATG.03.C03 (Conditional theorem, a bound between two scales, on ATG.14.K03; restates I.21.C02; formal).** Let the loss be integrable at each scale, non-negative and non-decreasing in the scale, with $L(\lambda)/\lambda$ non-increasing and the sum over the primes of its expectations at most $\lambda h_\infty(T)$, as ATG.14.K03 gives. For $0<a<b$ and the same samples: $0\le L(b)-L(a)\le\frac{b-a}aL(a)$ and $\sum_p\mathbb E|L(b)-L(a)|\le(b-a)h_\infty(T)$, the primes and the samples being taken together as one measure space. *(Formal: `pointwise_scale_change`, `mean_scale_change`.)*

If the nearest measured scale is within $\delta$ of the target, the total mean absolute error of using it is at most $\delta h_\infty(T)$ plus the error of measurement there (by hand, from ATG.03.C03). Measurements at a dense set of scales determine the curve in the mean; finitely many give a band. This is no identification of discrete and continuous systems.

## Phase, a two-component vector, transport

**ATG.03.T06 (Theorem, three returns that differ; formal).** (1) If $\psi(\tau)=e^{i\phi}\psi(0)$ the density matrix has returned; if one of two coherent paths alone acquires the phase, the probability of recombination with equal weights is $(1+\cos\phi)/2$. (2) In the representation $U(\theta)=\mathrm{diag}(e^{-i\theta/2},e^{i\theta/2})$, $U(2\pi)=-1$ and $U(4\pi)=1$: the return of the vector differs from the return of the ray. (3) For transports $A$, $B$ with inverse return paths round a rectangle, the total $B^{-1}A^{-1}BA$ is the identity exactly when $AB=BA$. *(Formal: `density_matrix_phase`, `interference_probability`, `two_component_turn`, `commutator_trivial_iff`.)*

The representation in (2) is a specified one; neither form nor C2 selects it, and the distances of ATG.13.T02 do not count one turn against two. A geometric value that is unchanged by scalars does not recover a common phase of the tensor; whether it reads a relative phase depends on the encoding, and for the diagonal encoding of ATG.03.C06 it does not. In the deformation readings of the theory the reading $F^{\mathsf T}F$ of a deformation gradient $F$ is unchanged by an orthogonal factor on the left: a marker of the material can have turned while the reading of the shape has returned. Without a law of transport no phase and no moment follows from (3).

## Currents, information, hysteresis, several periods

**ATG.03.T07 (Theorem, returns that hide a direction; formal).** (1) On a ring of three states with probabilities $p$ forwards and $q$ backwards, $p,q>0$, $p+q<1$, the uniform law is stationary with the current $(p-q)/3$ on each edge, and the relative entropy of a step against its reverse is $(p-q)\log(p/q)\ge0$, zero only for $p=q$. (2) For $x=X\cos t$, $y=Y\cos(t-\phi)$: $\oint y\,dx=-\pi XY\sin\phi$. (3) Two non-zero frequencies have a common positive period exactly when their ratio is rational; for an irrational ratio there are returns as close as wished and no exact period. *(Formal: `ring_stationary`, `ring_current`, `ring_relative_entropy`, `path_asymmetry_nonneg`, `hysteresis_area`, `common_period_iff_rational`, `near_returns`, `near_common_returns`. Program Q03.)*

In (1) the entropy of the distribution is constant while the paths have a direction; its reading as dissipation needs local detailed balance and a model of the reservoir. Two fair bits can be independent or equal with the same local laws, with mutual information zero or one bit: a local return does not certify a joint return, and a device can run periodically while it writes into fresh memory at every run. In (2) the area is a signed work only for conjugate quantities calibrated as such. In (3) repeated peaks at finite precision do not certify a common period.

## A model with three periods

**ATG.03.C06 (Conditional theorem, the two-channel model; formal).** On the space spanned by $|10\rangle$, $|01\rangle$ let $\mathcal H=E_*+\hbar\omega\sigma_x$ with $\omega>0$, $E_*\ne0$ and $\sigma_x$ the exchange of $|10\rangle$ and $|01\rangle$, and remove the common phase. With $X=-i\omega\sigma_x$ and the start $|10\rangle$:

$$
\dot\psi=X\psi,\qquad X^2=-\omega^2,\qquad\ddot\psi=-\omega^2\psi,\qquad\psi(t)=\cos(\omega t)|10\rangle-i\sin(\omega t)|01\rangle .
$$

(1) Differentiation and multiplication by $X$ are different maps that agree on this solution: an instance of A0; A1 is here $X^2=K$ with $K=-\omega^2$, the second-order equation. (2) $E_A=E_*p$, $E_B=E_*(1-p)$, $J_{A\to B}=-\dot E_A=E_*\omega\sin2\theta$; $S_A=S_B=-p\log p-(1-p)\log(1-p)$, $S_{AB}=0$. (3) The least positive period of the local entropy is $\pi/(2\omega)$; that of the local energy and of the ray is $\pi/\omega$; that of the vector is $2\pi/\omega$. (4) For the encoding $\mathrm{diag}(1,2)$ of the state at $\tan\theta=2$ the loss at the prime two is $\log\frac{2}{1+2^{-\lambda}}$: it increases strictly with the scale and lies between $0$ and $\log2$. *(Formal: `two_channel_components`, `two_channel_first_order`, `energy_current`, `occupation_quarter_turn`, `occupation_half_turn`, `binary_entropy_symm`, `entropy_quarter_period`, `occupation_least_period`, `entropy_least_period`, `vector_least_period`, `vector_full_turn`, `loss_two_strictMono`, `loss_two_bounds`; `ray_least_period`, that the ray returns after $\pi/\omega$ and that no smaller step multiplies the whole solution by one factor; `ray_no_earlier_return`, the same for a factor that depends on the time; `two_channel_reduced_states`, the reduced states and their entropy; `two_channel_joint_state_pure`, $S_{AB}=0$; `loss_of_diag_one_two`, the loss of the encoding; `differentiation_ne_multiplication`, that the two maps of (1) agree on the solution and differ on a constant vector. Program Q03.)*

The negative square comes from the chosen coupling; a positive square would give exponential growth: this is the input that selects oscillation. The time $t$ of the model is not the count $n$ of chapter 1.

<!-- caption: Occupation, energies and local entropy at five angles -->

| $\theta$ | $E_A/E_*$ | $E_B/E_*$ | $S_A$ |
|---|---|---|---|
| $0$ | $1$ | $0$ | $0$ |
| $\pi/4$ | $1/2$ | $1/2$ | $\log2$ |
| $\pi/2$ | $0$ | $1$ | $0$ |
| $3\pi/4$ | $1/2$ | $1/2$ | $\log2$ |
| $\pi$ | $1$ | $0$ | $0$ |

The entries are expectations in the state of the model at the angle named, read in the channel named; $S_{AB}=0$ in (2) is the entropy of the two channels taken together in that state. A zero in the table is a zero of such a reading in the sense of I.20.X01: at $\theta=\pi/2$, $E_A/E_*=\cos^2\theta$ vanishes together with its first derivative, and its second derivative with respect to $\theta$ equals $2$. The tabulated values are values of the solution at the angles named; a measured reading is a mean over an interval of time and a region of space and differs from the tabulated value by at most the variation of the solution over them. At $\pi/4$ and $3\pi/4$ the tabulated readings agree and the currents are opposite; adding $J$ tells the two passages apart. *Two further readings, as assumptions.* If the two levels of channel $A$ are the rest configurations of two square-root branches with one $a$, one $C$ and one $c$, separated by $E_*$, its expected excess of mass is $E_A/c^2$ (ATG.03.C01). A detector of scale that depends on the occupation, $s=s_0+\alpha(2p-1)$, is a function of $p$ and gives no independent dimension of scale. The model has no law of scattering for the creation or annihilation of particles.

*With C1 to C3.* C1 gives a matrix of coefficients at two sites, $\mathrm{diag}(\cos\theta,\sin\theta)$ after a fixed permutation and convention of phase. At unit separation the geometric value is the logarithm of the rank: $\log2$ when both entries are non-zero and $0$ otherwise. The local entropy varies continuously, with a continuous first derivative, while this reading jumps: a continuous evolution of the state need not make every reading of the tensor continuous. At $\theta=\pi/4$ take the integral representative $I_2$, and at $\tan\theta=2$ take $\mathrm{diag}(1,2)$; C3 is applied to these two encodings only. They have the same rank and the losses at two

$$
L_2^{(1)}(\lambda)=0,\qquad L_2^{(2)}(\lambda)=\log\frac{2}{1+2^{-\lambda}},\qquad\frac{dL_2^{(2)}}{d\lambda}=\frac{\log2}{1+2^\lambda}>0 .
$$

The derivative is by hand; the two losses, and that the second increases, are formal (`loss_of_diag_one_two`, `loss_two_strictMono`). Equal geometric readings thus allow different arithmetic responses. With the second encoding and the scale driven as $\lambda(t)=\exp(\alpha\cos2\omega t)$ the loss repeats in time; along a sweep of $\lambda$ that only increases it increases strictly towards $\log2$. The two protocols separate a return driven in time from a period of the scale. Amplitudes at a general time are not algebraic integers, and clearing denominators anew at each time does not define an evolution.

**ATG.03.C07 (Conditional theorem, the phase from imbalance and current, and a third channel; part (1) in the model of ATG.03.C06; formal).** (1) The readings $z=(E_A-E_B)/E_*$ and $j=J_{A\to B}/(E_*\omega)$ of that model are $z=\cos2\theta$, $j=\sin2\theta$, with $z^2+j^2=1$; together they determine $2\theta$ modulo $2\pi$, while $z$ alone leaves two passages at each interior value. (2) If three readings calibrated beforehand satisfy $z=\cos\phi$, $j=\sin\phi$ and $r=\cos(\phi+\delta)$ with a fixed offset $\delta$, then $r=z\cos\delta-j\sin\delta$; and if measured values $\hat z$, $\hat j$, $\hat r$ are within $\varepsilon_z$, $\varepsilon_j$, $\varepsilon_r$ of these and $\hat\delta$ within $\varepsilon_\delta$ of $\delta$, then
$$
|\hat r-\hat z\cos\hat\delta+\hat j\sin\hat\delta|\le\varepsilon_r+\varepsilon_z|\cos\hat\delta|+\varepsilon_j|\sin\hat\delta|+\varepsilon_\delta .
$$
*(Formal: `imbalance_and_current`, `shared_phase_identity`, `shared_phase_residual`, for the identities and the bound; `energy_current`, for the current of the model; `phase_from_imbalance_and_current`, that the pair determines the phase and $z$ alone leaves $\phi$ and $-\phi$.)*

*Proof.* (1) $E_A-E_B=E_*(2p-1)$ and ATG.03.C06 (2). (2) The addition formula; for the bound, $\hat z\cos\hat\delta-\hat j\sin\hat\delta$ differs from $\cos(\phi+\hat\delta)$ by at most $\varepsilon_z|\cos\hat\delta|+\varepsilon_j|\sin\hat\delta|$, and $|\cos(\phi+\delta)-\cos(\phi+\hat\delta)|\le|\delta-\hat\delta|$. ∎

The local entropy depends on $|z|$ only, which is why its period is half that of $z$. A third reading computed from $z$ and $j$ tests only the consistency of the computation; a channel read by a separate instrument and withheld from the calibration tests the relation, and a residual above the bound contradicts the common phase, the calibration or the bounds of error. Whether the readings of a family of systems share one phase in this sense is not derived here.

## Tests of a physical recurrence

**ATG.03.P01 (Proposition, five tests; a list assembled from the statements it cites).**

1. *Say what returns.* Record controls, local and joint readings, coherent references and external storage separately, and fix the equivalence of observations before the outcome is examined (ATG.03.T01).
2. *Test the operation.* If only a total is kept, test whether preparations with equal totals stay equal after the same intervention; if not, add phase, direction of current or memory (ATG.17.X01, ATG.03.T07).
3. *Test C1 to C3.* Test the local labels and restrictions, the array of distances (ATG.13.T02), the lattice of coefficients and the units. Geometric conclusions can survive a failure of C3. A numerical rank does not certify an exact rank.
4. *Separate the controls.* Compare sweeps of the scale forwards and backwards with an evolution in time at fixed scale; with placement, encoding and law of the samples fixed, a departure of the loss from monotonicity that exceeds the uncertainty speaks against the correspondence or the model (ATG.14.K03, ATG.03.C02). To compare a recurrence in the scale with one in time, hold encoding and samples fixed and first increase the scale monotonically, then vary the scale of the probe periodically; if a period appears in the second protocol only, the contribution of the drive itself has to be tested.
5. *Account for a whole cycle.* List heat, work, matter, records, exported entropy and geometric transport, each on its own (ATG.03.C04, ATG.03.C05, ATG.03.T06). Finitely many observations support a return within the stated tolerance and class of tests only.

## A part of the cycle that is not observed

**ATG.03.C08 (Conditional theorem, what a hidden part must take up, on ATG.13.K01 and ATG.14.K03; formal in part).** Let $n$ runs of a two-step process have the records $A$ and $B$ in two ways of carrying it out, with an unobserved part that begins as $U$ and ends as $V$, all non-zero integral tensors placed on the same sites, and let

$$
U\otimes A^{\otimes n}\simeq V\otimes B^{\otimes n}
$$

by permutations of the bases at the sites and regroupings, which preserve every evaluation. Let $h_\infty(U)\le a$ and $h_\infty(V)\le b$. With $L_{p,\lambda}(T)=\mathbb E_{\lambda,p}[H(T)-P_\lambda(T)]$ and $d_{p,\lambda}=L_{p,\lambda}(A)-L_{p,\lambda}(B)$, for every finite set of primes $p$ and a scale $\lambda_p>0$ chosen for each,

$$
n\sum_p\frac{\max(d_{p,\lambda_p},0)}{\lambda_p}\le b,\qquad n\sum_p\frac{\max(-d_{p,\lambda_p},0)}{\lambda_p}\le a .
$$

If, for one functional $H$ of ATG.13.K01, the planar values of $U$ and $V$ lie in $[0,c]$, then $n\,|H(A)-H(B)|\le c$ for this $H$, which need not be that of the losses. *(Formal: `separate_scales`, `hidden_part_bound`, with the properties of the losses as hypotheses; `hidden_part_planar_bound`, the planar inequality; `balance_of_additive_value`, `hidden_part_bound_of_additive`, the balance on the two sides and the two inequalities, from the additivity on products.)*

*Proof.* Losses and planar values add on products and are the same on both sides, so $L(U)+nL(A)=L(V)+nL(B)$ at each prime and scale. The losses are not negative; hence $n\max(d,0)\le L(V)$ and $n\max(-d,0)\le L(U)$. By ATG.14.K03 the sum over the primes of $L_{p,\lambda}(V)$ is at most $\lambda h_\infty(V)$ at one common scale, and $L_{p,\lambda}/\lambda$ does not increase with $\lambda$; so the sum of $L_{p,\lambda_p}(V)/\lambda_p$ is at most the sum at the smallest of the scales, that is at most $b$. The planar bound is the same equality for $H$. ∎

So a process whose observed labels all return can be excluded from going on for ever with a bounded hidden part: a difference $d\ne0$ at one prime and one scale bounds $n$. This is the use of the full comparison, at all primes with separate scales, for a cycle.

*An example in which the limits of small and of large scale do not decide and every scale between them does.* On three sites that are not on a line, with half-perimeter $w$, let $D(c)=\sum_ic_i\,e_i\otimes e_i\otimes e_i$. For integers $c_i$, with the law of block sums, of the same width $w$ for $H$ and for every local functional, the normalization of shared labels and the rule of scalars (chapters 12 and 14), $H=w\log k$ for $k$ non-zero terms, and for every sample, hence also in the mean,

$$
L_{p,\lambda}(D(c))=w\log\frac{k}{\sum_ip^{-\lambda v_p(c_i)/w}} .
$$

For $A=D(1,2,32)$ and $B=D(1,8,8)$ the planar values, the slopes $2\log2$ at small scale, and the limits of $L/\lambda$ at large scale (zero) agree at the prime two. At $\lambda=w$ the sums are $49/32$ and $40/32$, so $d=-w\log\frac{49}{40}$ (at any scale, with $x=2^{-\lambda/w}$, the sums differ by $x(1-x^2)^2>0$), and $n\log\frac{49}{40}\le a$: with $h_\infty(U)\le a$ there are at most $a/\log\frac{49}{40}$ runs. *(Formal: `two_diagonal_tensors_example`, the sums at every scale and the difference at $\lambda=w$; `loss_of_diagonal_tensor`, `loss_of_three_terms`, the formula of the loss, from the law of block sums and the values on the single terms; `diagonal_example_small_and_large_scale`, the slopes and the limits, from this formula. By hand: the sign of $d$ at every scale, from that of the difference of the sums, and the bound on the number of runs, the case of one prime of the inequality. The numbers also by program Q06.)*

*Standing.* That a physical process has such integral records and such an equivalence is a strong assumption, made here and not derived; currents or resistances do not show it. The laws of ATG.14.K03 are given by an existence theorem, so that for general tensors bounds valid for every admissible law are needed. The statement does not apply to the superconducting states of chapter 5 without such records.

## The equations of chapter 3, with their domains and conditions

| Relation | Domain |
|---|---|
| $O(\Phi^{N+j}x)=O(\Phi^jx)$ from one return | a reading that descends |
| $V$ constant on a closed orbit | $V$ non-decreasing in a step |
| $2^{a/W}+2^{b/W}=1+2^{D/W}$ | C2 with the additional equality |
| $L(q\lambda)=L(\lambda)\Rightarrow L$ constant | $L$ non-decreasing (ATG.03.T09); cited for the loss |
| periods $\pi/(2\omega)$, $\pi/\omega$, $2\pi/\omega$ | the two-channel model |

## Conditions and open points of chapter 3

**Conditional results.** ATG.03.C01 on the branch; ATG.03.C02 and ATG.03.C03 on the cited properties of the loss; ATG.03.C04, ATG.03.C05, ATG.03.C06 and ATG.03.C07 in the models and under the calibrations they name; ATG.03.C08 on the cited comparison and the equivalence it names.

**Representability alone.** The model of ATG.03.C06 represents one excitation shared by two channels; its two further readings are assumptions.

**Missing steps.** A return has several levels, each with its own test; the correspondence with arithmetic tensor geometry supplies no general law of cycles. A physical prediction needs a mechanism of change and readings that can tell that mechanism from others.
