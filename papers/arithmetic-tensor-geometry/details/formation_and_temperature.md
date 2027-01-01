# Formation and temperature of a coherent state

**Original forms used.** A0 (I.02.F01), through chapter 5.

**Results used.** III.01.T06, III.08.T01, III.08.C01; ATG.02.T01 (for the sum of the losses), ATG.05.C01, ATG.05.C03, ATG.05.T03.

**Premises of this chapter.** Those of chapter 5 where its statements are used, and

- *(E)* The state at the temperature $T$ is the one of least free energy, mean energy minus $T$ times entropy (III.08.T01). In this premise and in ATG.06.T04 with its proof $T$ is the temperature in units of energy, $k_BT$, as in III.08.T01; elsewhere the Boltzmann constant is written.
- *(K)* Carriers of the label $1$ with the inertia $m$ and the density $n$, per area or per volume, move with the kinetic energy $|\mathbf p-u\mathbf A_s|^2/2m$ each. The interaction, of any kind and strength, does not contain the field; this excludes forces that depend on the momentum and a coupling of the spin to the motion.
- *(TC)* All carriers are bound in composites of the label $g$, so tightly that only the inertia $gm$ and the density $n/g$ of the composites and $\hbar$ enter their temperature of coherence, in $d$ dimensions.
- *(CM)* The collective model: levels at the distances $\xi_k\ge0$ from the chemical potential, which is held fixed when the temperature changes, with weights $c_k\ge0$, each of a pair of opposite states that can be empty, singly or doubly occupied; every pair acts on every other with the same attraction $V>0$; the free energy is taken for many levels, where it depends on the order only through its amplitude (stated at ATG.06.T02).
- *(DF)* A place where carriers meet can be deformed, with the stiffness $k$; $n$ carriers couple to the deformation $x$ with the energy $l\,n\,x$, repel one another with the energy $U$ for each pair, and at most $C$ of them fit in. Motion between places and forces between places are left out, which is justified only where the energy of motion is small against the binding.
- *(LM)* The lattice model with motion: $N_s$ places, each with one orbital state and $z$ neighbours, on which two electrons of opposite spin gain the energy $w>0$ of ATG.06.T03; a carrier passes to a neighbouring place with the amplitude $t>0$; the number of carriers is fixed and even. The field enters through the phase of $t$.

**Notation.** $E_F=\pi\hbar^2n/m$ in a layer: the highest occupied energy of the same number of free carriers with two values of spin; $T_F=E_F/k_B$, and in three dimensions $k_BT_F=\hbar^2(3\pi^2n)^{2/3}/2m$. $\beta=1/k_BT$. Where a temperature is compared with an energy in words or in a table, $k_BT$ is meant. $J$ the stiffness of ATG.05.C03. $v_p(g)$ and the losses as in chapter 5.

**Known results.** That a layer with the label two has $k_BT_c\le E_F/8$ is due to Hazra et al. (2019); Hazra et al. also give the form of a minimum of a temperature of pairing and one of coherence. Hofmann et al. (2022) discuss such bounds and give models in which $T_c$ exceeds a suitably defined Fermi energy, and others in which it exceeds the stiffness at zero temperature. That order exists exactly when a linear condition holds, and that this fixes one temperature, was proved for general pair interactions by Hainzl et al. (2008); ATG.06.T02 is the case of one constant attraction, with an elementary proof that is verified formally. The collective model and its temperature at weak attraction are those of Bardeen et al. (1957). The condensation of composites is that of a Bose gas. What was not found in the literature searched, which was limited: the bounds and temperatures as functions of the losses at the primes, and an explicit bound of the form ATG.06.C04 with a proof for all temperatures. That $t^2/w$ governs strong attraction is known.

## Upper bounds on the transition temperature

**ATG.06.T01 (Theorem, the stiffness is bounded by the number of carriers; under E and K; formal in part).** Let $F(\mathbf A_s)$ be the least free energy, per area or per volume, in a uniform $\mathbf A_s$, and let $J$ be its response, $F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)=J\,u^2A_s^2/\hbar^2$ to second order in $\mathbf A_s$; for a film this is the stiffness of S3. Whatever the interaction, $J\le\hbar^2n/m$ at every temperature at which this response exists. *(Formal: `stiffness_bound`.)*

*Proof.* Let the system be closed on itself in the direction of the field, so that a change of the phase that is single-valued cannot cancel a uniform $\mathbf A_s$; the size is held fixed while $\mathbf A_s$ tends to zero. Let $\rho_0$ be the state of least free energy without field. In a uniform field $\mathbf A_s$ take the same state as a trial: its entropy and its interaction are unchanged, and its kinetic energy changes, per unit of area or volume, by a term linear in $\mathbf A_s$ and by $u^2A_s^2n/2m$. The least free energy in the field is not larger than that of the trial. Adding the results for $\mathbf A_s$ and $-\mathbf A_s$ removes the linear term: $F(\mathbf A_s)+F(-\mathbf A_s)-2F(0)\le u^2A_s^2n/m$. For $\mathbf A_s$ so small that no change of the number of turns lowers the energy, the left side is $J\,u^2A_s^2/\hbar^2$ to second order. For a film S3 gives this expression, its phase $\vartheta$ being uniform. ∎

**ATG.06.C01 (Conditional theorem, an upper bound for a layer of every label; under E, K and the premises of ATG.05.C03; formal in part).** In a layer with the label $g\ge1$ of ATG.05.C03, for $T_c>0$ in the second relation,

$$
k_BT_c\le\frac{E_F}{2g^2},\qquad
\log\frac{E_F}{2k_BT_c}\ge2\sum_pv_p(g)\log p .
$$

*(Formal: `film_temperature_bound`, `layer_ceiling_log_form`, with the relation of ATG.05.C03 and the bound of ATG.06.T01 as hypotheses.)*

*Proof.* ATG.05.C03 and ATG.06.T01. ∎

For the labels $2$, $4$, $6$ the upper bound is $E_F/8$, $E_F/32$, $E_F/72$. Every loss at a prime lowers it, on the logarithmic scale by twice the amount by which it shortens the flux period. In a crystal the statement holds with the inertia of the free electron and all electrons, the potential of the lattice being part of what does not contain the field; this bound is far too high to be useful. The inertia of a band may be put for $m$ only where the band is parabolic over the occupied states and the interaction, restricted to the band, does not contain the field. In narrow bands the second condition can fail although no other band is mixed in: Hofmann et al. (2022) give a flat band, of infinite inertia, that has a stiffness and a temperature above zero.

**ATG.06.C02 (Conditional theorem, composites; under TC; formal in part).** The temperature of coherence of composites of the label $g$, at a given density of carriers, is

$$
T_g=T_1\,g^{-(1+2/d)},\qquad\log\frac{T_1}{T_g}=\Big(1+\frac2d\Big)\sum_pv_p(g)\log p,\qquad\frac{T_g}{T_1}=\Big(\frac{P_g}{P_1}\Big)^{1+2/d},
$$

with $T_1$ the value of the same formula at $g=1$. In three dimensions, for even $g$, one internal state of a composite and no interaction between composites, $k_BT_g=\frac{2\pi\hbar^2}{gm}\big(\frac{n}{g\,\zeta(3/2)}\big)^{2/3}$, which is $0.218$, $0.069$ and $0.035$ of $T_F$ for the labels $2$, $4$, $6$. *(Formal: `composite_temperature`, `composite_temperature_log_form`, `composite_temperature_period_form`; the constant by hand, checked by program Q07.)*

*Proof.* With $\hbar$, an inertia $M$ and a density $\nu$ the only energy is $\hbar^2\nu^{2/d}/M$. Put $M=gm$, $\nu=n/g$. For even $g$ the exchange of two composites exchanges each of the $g$ carriers of one with each of the other, $g^2$ changes of sign and so none in all; the composites have the Bose distribution (III.08.C01), whose number above the lowest level is at most $\zeta(3/2)(gmk_BT/2\pi\hbar^2)^{3/2}$ per volume for one internal state, a bound that is reached in a large system when the chemical potential reaches the lowest level; $T_g$ is the temperature at which it equals $n/g$. ∎

For $d=2$ the exponent is that of the bound ATG.06.C01. In a layer composites without any interaction do not condense at a temperature above zero; the law then refers to composites whose stiffness at $T_c$ is the largest that ATG.06.T01 allows, for which ATG.05.C03 gives $T_g=E_F/2g^2k_B$. One arithmetic quantity, the sum of the losses, is thus read by the flux period with the factor $1$ and by the temperature with the factor $1+2/d$: $5/3$ in space and $2$ in a layer.

*Consequences.* The label of a layer in ATG.06.C01 is the one of ATG.05.C03, formed from correlations, and the bound does not use that it is even. That it is even for electrons, as the common label of ATG.05.C01 is, follows for lattice films with interactions of finite range and bounded size at $T>0$ (the remark after ATG.05.C03, from a cited theorem), and is a premise elsewhere. With it, of all positive labels allowed for electrons the least, $g=2$, has the highest upper bound, and a gas of tight composites of the label $2$ has a higher temperature of coherence than one of the label $4$ or $6$ with the same carriers. This compares states of which only one can be present, since TC binds all carriers in composites of one label; which composites are present is decided by their binding (ATG.06.T03) and not by this order. It is therefore not a reason that the label two occurs; it says that larger labels, where they occur, are limited to lower temperatures. For the sequence of Ge et al. (2024) nothing follows from ATG.06.C02 alone: composites of the label $4$ can condense, and the label $2$ can be gained on further cooling (ATG.05.T03).

## The condition for the onset of order

**ATG.06.T02 (Theorem, the condition for formation in the collective model; formal).** For finitely many levels, $\beta>0$ and the square $x\ge0$ of the amplitude of the order let

$$
f(x)=\frac xV-\sum_kc_k\,\frac2\beta\log\cosh\frac{\beta\sqrt{\xi_k^2+x}}2,\qquad
\chi(\beta)=\sum_kc_k\,\frac{\tanh(\beta\xi_k/2)}{2\xi_k},
$$

the free energy up to a part without $x$, and the response, with $\beta/4$ for the quotient at $\xi_k=0$. Let some $c_k$ be positive. (1) There is an $x>0$ with $f(x)<f(0)$ exactly when

$$
V\chi(\beta)>1 .
$$

(2) $\chi$ increases strictly with $\beta$; so there is at most one temperature $T_c$ with $V\chi=1$, with order below it and none at or above it. (3) $k_BT_c\le\frac V4\sum_kc_k$, with equality when all levels lie at zero. (4) If a level of positive weight lies at zero, order forms at some temperature for every $V>0$; if none does, there is no order at any temperature unless $V\sum_kc_k/2\xi_k>1$, the sum over the levels of positive weight. *(Formal: `formation_iff`, `response_strictMono`, `temperature_unique`, `temperature_bound`, `forms_with_zero_level`, `no_formation_below`; `temperature_eq_of_levels_at_zero`, for the equality in (3).)*

*Proof.* $\frac{d}{dy}\log\cosh y=y\,r(y)$ with $r(y)=\tanh y/y$, which decreases for $y>0$. So $\log\cosh$, as a function of $y^2$, lies below its tangents: $f(x)-f(0)\ge x(1/V-\chi)$, which is not negative if $V\chi\le1$. In the other direction $f(x)-f(0)\le x\,(1/V-\chi_x)$, where in $\chi_x$ the levels are $\sqrt{\xi_k^2+x}$; $r$ is continuous, so $\chi_x>1/V$ for small $x$ if $\chi>1/V$. (2) $\tanh$ increases strictly. (3) $\tanh y\le y$. (4) At a level at zero $c_k\beta/4$ grows without bound; otherwise $\tanh<1$. ∎

At a fixed number of carriers the $\xi_k$ change with the temperature; part (1), the bound in (3) and the second half of (4) then hold at each temperature with the $\xi_k$ of that temperature, but (2) can fail, and so can the first half of (4) unless a level of positive weight stays at zero as the temperature falls to zero.

*The meaning.* The order forms when the response of the carriers to an order, times the action of the order on the carriers, exceeds one: the order then sustains itself. It is a collective effect: it is a property of the sum over all levels, of no level alone, and it exists sharply only for many levels. That $f$ is the free energy of the model for many levels is known; program Q07 checks it for levels at zero by an exact count of all states of up to $120$ levels.

*What sets the temperature.* For levels whose energies, measured from the chemical potential, are spread with the constant density $\nu$ from $-W$ to $W$, so that the $\xi_k$ have the density $2\nu$, $k_BT_c$ is $\frac{2e^\gamma}\pi W\,e^{-1/V\nu}$ up to a factor that tends to one as $V\nu\to0$, $\gamma\approx0.577$ the Euler constant (by hand): a small number, because the levels are spread. For levels close to zero it is nearly $\frac V4\sum_kc_k$, proportional to the attraction. A high temperature of formation needs a strong attraction or many levels in a narrow range.

**ATG.06.C03 (Conditional theorem, two upper bounds; under the premises of ATG.06.C01 and premise P; formal in part).** *Premise P.* The pairs of the layer form at a temperature $T_p$ for which the collective model with $\sum_kc_k=1$ is an approximation, good enough that its bound $k_BT_p\le V/4$ (ATG.06.T02) holds, and there is no coherence above it, $T_c\le T_p$. Then, for the label two,

$$
k_BT_c\le\min\Big(\frac V4,\ \frac{E_F}8\Big).
$$

*(Formal: `temperature_bound`, `film_temperature_bound`.)*

*Proof.* ATG.06.C01 with $g=2$, and P. ∎

The collective model itself has no free vortices; the two bounds refer to a layer with an attraction of finite range, for which the model gives $T_p$ approximately. The two bounds depend on the width of the levels in opposite ways. Narrow levels bring $T_p$ nearer to the first at given $V$; where the conditions stated after ATG.06.C01 hold, they mean a large inertia and so a small $E_F$. In numbers, a coherent layer at $300$\ K needs, under these premises, an attraction of at least $0.10$ eV and at least $8.6\times10^{13}$ carriers per cm$^2$ times the ratio of their inertia to that of the free electron. These are necessary conditions and not sufficient ones. Between the two temperatures, where pairs exist and their coherence does not, the state has composites without a common label.

## Attraction by deformation and the label two

**ATG.06.T03 (Theorem, attraction by deformation and the capacity of a place; under DF; formal).** (1) The least energy of the deformation with $n$ carriers is $-l^2n^2/2k$. (2) With the single energy $\varepsilon$ the energy of $n$ carriers at one place is

$$
E_n=n\Big(\varepsilon-\frac{l^2}{2k}\Big)-w\,\frac{n(n-1)}2,\qquad w=\frac{l^2}k-U .
$$

(3) If $w>0$, no distribution of a given number of carriers has an energy below the number times the energy for each carrier in a full place, with $C$ carriers; it is attained when the occupied places are full. If $w<0$ single carriers lie lowest. *(Formal: `deformation_minimum`, `binding`, `full_place_lowest`, `full_place_attained`, `single_carriers_lowest`.)*

*Proof.* (1) $\frac k2x^2+l\,n\,x=\frac k2\big(x+\frac{l\,n}k\big)^2-\frac{l^2n^2}{2k}$. (2) Insert. (3) The energy for each carrier is $\varepsilon-\frac{l^2}{2k}-\frac w2(n-1)$, which decreases with $n\le C$ for $w>0$ and increases for $w<0$. ∎

Equal charges attract one another here through the deformation that they share: each finds the place already deformed by the others. The reading of the theory is that attraction is an expression of a deformation and not a further force between the charges.

*The label.* A place with one orbital state holds at most two electrons, one for each of the two labels of spin (III.01.T06), because of the sign under exchange (premise X). With $w>0$ and little motion between places it is full with two: the composite has the label $2$. For binding at one place two statements thus lead to the label two: exchange allows even labels only (ATG.05.C01), and one orbital state has room for two. A place with $M$ orbital states that share one deformation holds $2M$, and composites of the label $2M$ then lie lowest where $w$ is large against the energy of motion and places do not attract one another; labels $4$ and $6$ are to be looked for where two or three orbital states share one deformation. Pairs that extend over many places, at weak attraction, are not described by this argument.

## Strong attraction

In ATG.06.C03 two models are joined by a premise. The lattice model LM contains both the binding and the motion, so that the effect of the attraction on the coherence can be derived in one model, without P.

**ATG.06.T04 (Theorem, binding hinders motion; for LM under E; formal in part).** Let $\kappa N_s$ be the mean of minus the energy of motion in the state at the temperature $T$, and $pN_s$ the mean number of places with a single carrier. Then

$$
\kappa\le2zt\sqrt p+zt\,p,\qquad\frac{wp}4\le\kappa+T\log\big(1+2e^{-w/4T}\big),\qquad\kappa\le\frac{54\,z^2t^2}w+T\,e^{-w/4T}.
$$

*(Formal: `motion_bound`, for the third inequality from the first two, `choose_pair_le`; the first two by hand. Checked by program Q07 on a small lattice.)*

*Proof.* *First inequality.* A step of one carrier either moves a single carrier past an empty or a full place, which leaves the number $S$ of single places as it is, or changes $S$ by two. A configuration has at most $zS$ steps of the first kind, so their mean is at most $zt\langle S\rangle$ in size. A step that raises $S$ starts from a full place beside an empty one; a configuration has at most $zN_s$ of them, and a configuration with $S$ single places is reached from at most $zS$ others. For a pure state with the amplitudes $\psi_a$ the Cauchy–Schwarz inequality bounds the sum of $|\psi_a||\psi_b|$ over the steps $a\to b$ by the root of the product of $\sum|\psi_a|^2\le zN_s$ and $\sum|\psi_b|^2\le z\langle S\rangle$. The mean of these steps is thus at most $zt\sqrt{N_s\langle S\rangle}$ in size, and with their reverses twice that; signs from the exchange do not matter. For a mixture the bound follows because the root is concave.

*Second inequality.* The energy is $-\kappa N_s-\frac w2(N-\langle S\rangle)$ for $N$ carriers. Compare the free energy with that of the equal mixture of all distributions of $N/2$ pairs: energy $-wN/2$, no energy of motion, entropy $\log\binom{N_s}{N/2}$. So $\frac w2\langle S\rangle\le\kappa N_s+T\big(S_\rho-\log\binom{N_s}{N/2}\big)$, with $S_\rho$ the entropy of the state. By III.08.T01 for the energy $\frac w4S$, $TS_\rho-\frac w4\langle S\rangle\le T\log\sum_S\binom{N_s}S2^S\binom{N_s-S}{(N-S)/2}e^{-wS/4T}$, and $\binom{N_s-S}{(N-S)/2}\le\binom{N_s}{N/2}$. The sum is then at most $\binom{N_s}{N/2}(1+2e^{-w/4T})^{N_s}$.

*Third inequality.* Since $p\le1$, $\kappa^2\le9z^2t^2p\le\frac{36z^2t^2}w(\kappa+2Te^{-w/4T})$, and $ab\le\frac{a^2}2+\frac{b^2}2$. ∎

**ATG.06.C04 (Conditional theorem, the upper bound of the temperature falls at strong attraction; for LM on the square lattice, under E and the premises of ATG.05.C03; formal in part).** For the label two

$$
k_BT_c\le\frac{14\,z^2t^2}w=\frac{224\,t^2}w,\qquad k_BT_c\le\frac{\pi}{8}\cdot\frac{8t}{\pi^2}\approx0.32\,t .
$$

*(Formal: `strong_attraction_bound`, for the first bound; `strong_attraction_second_bound`, for the second from $J\le\kappa/2$ and $\kappa\le16t/\pi^2$; these two by hand.)*

*Proof.* The argument of ATG.06.T01 on the lattice, where the phase $\alpha$ of a step changes the energy of motion along one direction by the factor $\cos\alpha$, gives $J\le\kappa/2$ for the two equivalent directions. With ATG.05.C03 and $g=2$, $k_BT_c=\frac\pi8J\le\frac{\pi\kappa}{16}$. Insert ATG.06.T04, whose $T$ is here $k_BT_c$, and $e^{-w/4T}\le1$; $\frac{54\pi}{16-\pi}<14$. For the second bound, in the limit of a large lattice, to which $J_c$ and $T_c$ refer, $\kappa$ is at most $16t/\pi^2$, the value for free carriers in a half-filled band: with all levels of negative energy filled by both spins it is $4t$ times the mean $4/\pi^2$ of the positive part of $\cos x+\cos y$. ∎

So in one model, at every density, a stronger attraction alone does not raise the temperature without limit: beyond some strength the upper bound falls as $t^2/w$, because the composites hardly move, and the temperature tends to zero with it. The temperature is bounded by the motion, and the binding is needed besides; that the best case lies where the two are comparable is expected and is not proved here. The numbers $14$ and $224$ are those of a simple proof and are far from sharp: the first bound is the smaller one only for $w>700\,t$. What is proved is the power of $w$ in the upper bound, and that the bound for the motion holds at all temperatures.

## What is explained and what is not

**ATG.06.P01 (Proposition, what is explained and what is not; a list assembled from the statements it cites).**

<!-- caption: Formation and temperature: what is explained and what is not -->

| Question | Answer here | What remains open |
|---|---|---|
| How high the temperature can be | at most $E_F/2g^2$ in a layer, for any interaction that does not contain the field (ATG.06.C01); in the lattice model at most a number times $t$, and times $t^2/w$ (ATG.06.C04) | a bound of this kind in three dimensions |
| When order forms | exactly when attraction times response exceeds one, in the collective model (ATG.06.T02) | interactions of short range, where the model is an approximation |
| At which temperature | at fixed chemical potential the solution of $V\chi=1$, of which there is at most one, and at most $\frac V4\sum_kc_k$ (ATG.06.T02); for a layer with the label two, under the premises of ATG.06.C03, at most the smaller of $V/4$ and $E_F/8$ | the values of $V$ and of the levels in a given material |
| Why the label is two | exchange (ATG.05.C01); for binding at one place, the capacity of one orbital state (ATG.06.T03) | materials in which several orbital states share a deformation |
| What the attraction is | one source: a shared deformation (ATG.06.T03) | whether it is this one, or an order of spins or charges, in the materials with high transition temperature |

*Conditions of refutation.* A layer in which K holds and coherence is lost by free vortices as in ATG.05.C03, with $k_BT_c>E_F/2g^2$ for its measured label. Two gases of tight composites of the same carriers at the same density, without interaction between composites and with one internal state of a composite in each, whose temperatures do not stand in the ratio of ATG.06.C02.

## The equations of chapter 6, with their domains and conditions

| Relation | Domain |
|---|---|
| $J\le\hbar^2n/m$ | E, K |
| $k_BT_c\le E_F/2g^2$ | a layer; E, K and the premises of ATG.05.C03 |
| $T_g=T_1g^{-(1+2/d)}$ | TC |
| order $\Leftrightarrow V\chi(\beta)>1$ | CM |
| $E_n=n(\varepsilon-l^2/2k)-wn(n-1)/2$ | DF |
| $k_BT_c\le14z^2t^2/w$ | LM on the square lattice, E and the premises of ATG.05.C03 |

## Conditions and open points of chapter 6

**Conditional results.** The theorems concern states and models with named properties: ATG.06.T01 on E and K, ATG.06.T02 for CM, ATG.06.T03 for DF, ATG.06.T04 for LM under E. ATG.06.C01 on E, K and the premises of ATG.05.C03; ATG.06.C02 on TC; ATG.06.C03 on the premises of ATG.06.C01 and P; ATG.06.C04 on LM, E and the premises of ATG.05.C03.

**Representability alone.** The collective model represents a material by one number $V$ and a set of levels; the deformation of one place by one variable.

**Missing steps.** The interaction and the levels of a given material from its constituents; the passage from an attraction at one place to the attraction $V$ between pairs; a proof that order forms, and not only bounds, with interactions of short range; bounds of the kind of ATG.06.C04 with sharp numbers and for several orbital states; the mechanism in the materials with high transition temperature; that the label of a film, formed from correlations, is even for electrons in a continuous space or with interactions of long range; a statement of the bounds of this chapter in which the temperature of thermodynamics does not enter.
