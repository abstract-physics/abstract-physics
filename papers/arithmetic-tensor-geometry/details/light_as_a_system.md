# Light as a system

**Original forms used.** A0 (I.02.F01), through chapters 4 and 7.

**Results used.** ATG.04.T01, ATG.04.T04, ATG.04.T05, ATG.05.C01, ATG.07.D01, ATG.07.T01 to ATG.07.T03, ATG.07.C01.

**Premises of this chapter.**

- *(PL)* A body of free light is a complex field $\mathbf F$ with $i\,\partial_t\mathbf F=\nabla\times\mathbf F$ and $\nabla\cdot\mathbf F=0$ (ATG.04.T01, in units of time and length in which its rate is one), for which $\mathcal E$ and $\mathcal K$ are finite.
- *(PS)* The scale takes part in the law of light as a further direction equal to those of place. ATG.08.T01 holds in the directions of time, place and scale, and the field makes stationary a cost quadratic in $F$, with one weight for all faces without the time and one of the opposite sign for all faces with the time. Rates are those of the continuous limit, in units in which the two weights are equal in size. The places do not change along this scale; it is not the scale of ATG.07.C01 under SC.

PL and PS define two systems, light on the places and light on places and scales. They are used in different statements and never together.

**Notation.** On the places alone $T_{ts}$, $T_{xs}$, $T_x$ are the fields of ATG.07.C01 with $z=0$. They keep the equation of PL and are defined without SC. $(n,a,b)$: the labels of the parts of a body of light for them; a turn acts on a body by carrying it along, so that the displacement by $\tau$ gives $\mathbf F(t-\tau)$ and a part that changes as $e^{-in\tau}$ has the label $n$. $R$: the size to which $T_{ts}$ refers. $\mathcal E$: the energy, $\mathcal K=\int r^2u\,d^3x$ at the central time, with $u=\frac12|\mathbf F|^2$ the density of energy. The *reading* of a turn or motion of a body of one sense is $\frac12\int\mathbf F^*\cdot(\nabla\times)^{-1}G\mathbf F\,d^3x$, where $G\mathbf F$ is $i$ times the rate of change of $\mathbf F$ along it, the parameter of a turn being counted in radians; for the displacement in time $G=\nabla\times$, and the reading is $\mathcal E$. $N>0$: the amount, the size of the reading of the turn $\mathbf F\mapsto e^{i\chi}\mathbf F$ of such a body, for which $G=-1$. The action constant is one.

**Known results.** That the source-free equations keep their form under the transformations of the group with fifteen parameters is due to Cunningham (1910) and Bateman (1910). The eigenvalues $\pm n$, $n\ge2$, of the curl on the round sphere of three dimensions, each with the multiplicity $n^2-1$, are known; see Capoferri and Vassiliev (2023), Remark D.2, with references. The parts of free light as one irreducible system of the group with fifteen parameters are treated by Mack and Todorov (1969), and the construction of fields from the closed space by Lechtenfeld and Zhilin (2018) and by Lechtenfeld and Kumar (2020), who order them by the harmonics of the sphere. Fields with linked and knotted lines for every pair $(p,q)$, with their conserved ratios and the number of their core lines, were given by Kedia et al. (2013). What we did not find in the sources read: the labels as a lattice with its loss at the prime two, the linked pieces obtained from the turns that keep the body, and the part of label zero with the scale.

## A law of differences of integers

**ATG.08.T01 (Theorem, the boundary of a boundary; formal).** Let the sites be the vectors of $\mathbb Z^d$, and let $A_j(x)$ be an integer on the link from $x$ in the direction $j$. Put $\Delta_if(x)=f(x+e_i)-f(x)$ and $F_{ij}=\Delta_iA_j-\Delta_jA_i$, the count round an elementary face. (1) $F_{ij}=-F_{ji}$, and for all $i,j,k$

$$
\Delta_iF_{jk}+\Delta_jF_{ki}+\Delta_kF_{ij}=0 .
$$

(2) $F$ is unchanged when $A_j$ is replaced by $A_j+\Delta_jl$ for any integers $l(x)$ on the sites. (3) For every antisymmetric $G_{ij}$, with real values, the source $J_j=\sum_i\Delta_iG_{ij}$ satisfies $\sum_j\Delta_jJ_j=0$. *(Formal: `face_antisymm`, `boundary_of_boundary`, `unchanged_by_labels`, `source_kept`, `count_of_faces`.)*

*Proof.* The differences commute, and each term occurs twice with opposite signs. ∎

These are identities of integers; they hold on the network $\mathbb Z^d$ of any number $d$ of directions, without a limit and without a unit. For the four directions of time and place the faces are $6=3+3$, the two triples that become the two fields, and (1) becomes the pair of equations without source. Let now $A$ have real values, and let the cost be $\frac12\sum_{i<j}w_{ij}F_{ij}^2-\sum_jA_jJ_j$ summed over the sites, the weights of the faces with the time having the opposite sign to the others. It is stationary on variation of $A$ when $G_{ij}=w_{ij}F_{ij}$ has the source $J$, up to a sign fixed by the order of the indices, with the differences taken backward, $f(x)-f(x-e_i)$, for which (3) holds with the same proof. This is the other pair (the variation by hand), and (3) is the conservation of charge; without the term in $J$ the source is zero. So of the two pairs one is an identity of counting and the other states what a source is. With the scale as a fifth direction there are $10=3+3+3+1$ faces.

## The labels of a body of free light

**ATG.08.C01 (Conditional theorem, the labels of free light; under PL; formal in part).** (1) A body of free light is a sum, in general infinite, of parts with labels $(n,a,b)$; it converges in the reading $\frac12(\mathcal E+\mathcal K)$. One sense is the part of $\mathbf F$ on which $\nabla\times$ on the closed space is positive, the other that on which it is negative; the labels of the second are read on the complex conjugate of $\mathbf F$, and on $\mathbf F$ itself they have the opposite signs. For one sense the labels that occur are exactly those with

$$
n\ge2,\qquad n+a+b\ \text{even},\qquad |a+b|\le n,\qquad |a-b|\le n-2,
$$

and for the other sense those with $b$ replaced by $-b$. For both together: $n\ge2$, $n+a+b$ even, $|a|+|b|\le n$, and $|a|+|b|\le n-2$ if $ab=0$. (2) Each sense has $n^2-1$ independent parts of the label $n$. (3) On the closed space on which $T_{ts}$ is the displacement in time, the operation $\nabla\times$ falls into three parts, at the place number $j$ with the rates $2j+2$, $0$ and $-2j$; the part of rate zero consists of the gradients. It is stationary, and it is absent from a body without source. *(Formal: `three_rates`, `triples_plus`, `triples_iff`, `no_label_below_two`, `parity_of_triples`, `count_of_label`, for the arithmetic of the rates, of the triples and of the count; the passage to the closed space, the form of $\nabla\times$ on it and the decomposition of the vector fields by hand; checked by program Q08.)*

*Proof.* By the invariance of the equation, due to Cunningham (1910) and Bateman (1910), the flow of $T_{ts}$ is the displacement in time $\tau$ on the product of the line of times with the sphere of radius one, with the equation $i\partial_\tau\mathbf F=\nabla\times\mathbf F$ there; the integral of $|\mathbf F|^2$ over the sphere is $\mathcal E+\mathcal K$, so a body of PL is carried to a square-integrable field without divergence, and conversely. The sphere is the group of unit quaternions, with commuting actions from the left and from the right. In a frame invariant under one of them a vector field is a function with values in $\mathbb C^3$. The functions are the sum over $j=0,\frac12,1,\dots$ of the products of the representation $j$ of the one action with $j$ of the other, and in this frame $\nabla\times=2+2\,\mathbf L\cdot\mathbf S$, with $\mathbf L$ in the representation $j$ and $\mathbf S$ in the representation $1$. On the total $c\in\{j+1,j,j-1\}$ one has $2\,\mathbf L\cdot\mathbf S=c(c+1)-j(j+1)-2$, hence the values $2j+2$, $0$ (for $j\ge\frac12$) and $-2j$ (for $j\ge1$), for one orientation of the frame. The parts with the value $n=k+2$ are $(\frac k2+1,\frac k2)$, of dimension $(k+3)(k+1)=n^2-1$; those with the value $-n$ are $(\frac k2,\frac k2+1)$ and give, after complex conjugation, the other sense. $T_{xs}$ and $T_x$ are the sum and the difference of the turns of the two actions, so $a$ and $b$ are the sum and the difference of the two projections, $|a+b|/2\le\frac k2+1$ and $|a-b|/2\le\frac k2$. The parts with $c=j$ have the dimension of the gradients of the functions with the same $j$, and the curl of a gradient vanishes. ∎

The least label is two. The integers of a body of light belong to its turns; none of them is an amount of energy, and none is introduced by a separate rule.

**ATG.08.T02 (Theorem, the lattice of light; formal).** The triples of ATG.08.C01 generate exactly the triples of integers with $n+a+b$ even, a sublattice of index two in $\mathbb Z^3$. *(Formal: `lattice_index_two`, `parity_of_triples`, `triples_iff`, `occurring_triples_index_two`; the remark on one sense at the end of the proof by hand.)*

*Proof.* $(2,0,0)$, $(3,1,0)$, $(2,1,1)$ and $(2,1,-1)$ occur and generate every triple of even sum; every triple that occurs has an even sum. One sense alone is enough, since with $(3,0,1)$ in the place of $(2,1,-1)$ the group is the same. ∎

The *joint loss* of a lattice of finite index in $\mathbb Z^r$ at a prime is the logarithm of the part of the index that is a power of this prime; for $r=1$ it is that of ATG.04.T05.

By ATG.07.T02 the half circle of all three turns together leaves every body of free light unchanged. Free light has a joint loss $\log2$ at the prime two and none at any other prime: the counterpart, for three turns, of the even common label of a superconductor (ATG.05.C01). A particular body can have a smaller lattice and further losses.

**ATG.08.C02 (Conditional theorem, readings and least size; under PL; formal in part).** (1) A body of one sense with the amount $N$ and the labels $(n,a,b)$ for turns that refer to the size $R$ has the energy, the momentum along the direction of $T_{xs}$ and the angular momentum about that direction of the sizes

$$
\mathcal E=\frac{nN}R,\qquad |P|=\frac{|a|N}R,\qquad |L|=|b|N,\qquad \mathcal K=R^2\mathcal E .
$$

(2) Every body of one sense with the amount $N$ satisfies $\mathcal E\,\mathcal K\ge4N^2$, with equality exactly when, at the size $R=\sqrt{\mathcal K/\mathcal E}$, all its parts have $n=2$. *(Formal: `least_size`, from the bound for every $R$; `least_size_of_parts`, `least_size_of_parts_tsum`, the bound and the case of equality for finitely many and for any number of parts, from the reading as the sum of the labels times the amounts; the readings of the turns, and that the reading of a body is this sum, by hand; checked by program Q08.)*

*Proof.* *The form.* Let $\mathbf A=(\nabla\times)^{-1}\mathbf F$, so that $\partial_t\mathbf A=-i\mathbf F$, and let $A$ be the one-form with the spatial part $\mathbf A$ and no part along the time. The spatial part of $dA$ is $\mathbf F$ and its part along the time $-i\mathbf F$. The form $\frac12\int\mathbf F^*\cdot(\nabla\times)^{-1}\mathbf F\,d^3x=\frac12\int\mathbf A^*\cdot(\nabla\times\mathbf A)\,d^3x$ is half the integral of $\bar A\wedge dA$ over a slice of time. It contains no measure of distance, and $d(\bar A\wedge dA)=d\bar A\wedge dA=0$, because its two terms are $-i\mathbf F^*\cdot\mathbf F$ and $i\mathbf F^*\cdot\mathbf F$ up to a common factor. So it is the same on every slice, also on one that a motion has carried along, and the motions that keep the equation keep it. Hence parts with different labels have no common term in it, and readings and amounts add over the parts; for infinitely many parts by continuity, since $(\nabla\times)^{-1}$ on the closed space has at most the size $\frac12$. (1) On a body with one triple of labels $G$ is, for each of the three turns, the label up to a sign, so the reading is the label times the amount in size. A motion that is $f\,\partial_t$ at the central time has the reading $\int fu\,d^3x$. For $T_{ts}$ at the size $R$, $f=\frac12(R+r^2/R)$, and the reading is $\frac12(R\mathcal E+\mathcal K/R)$. For $M=R\,\partial_t-T_{ts}$, $f=\frac12(R-r^2/R)$, and the reading is $\frac12(R\mathcal E-\mathcal K/R)$. Here $[T_{ts},[T_{ts},M]]=-M$, so $M$ carries a part of the label $n$ into parts of the labels $n+1$ and $n-1$, and its reading vanishes in a body with a single $n$. So $R\mathcal E=\mathcal K/R=nN$. The motion $R\,\partial_{x_1}-T_{xs}$ satisfies the same relation with $T_{ts}$, so $|P|R=|a|N$; and $|L|=|b|N$ is the reading of $T_x$. (2) A general body is a sum of parts with $n\ge2$, so $\frac12(R\mathcal E+\mathcal K/R)\ge2N$ for every $R$; take $R^2=\mathcal K/\mathcal E$. ∎

For a body with one triple of labels energy is label over size: at one size the energies for one amount are the multiples $2,3,4,\dots$ of $N/R$. This integer is the label $n$. Whether the amount $N$ is itself counted in integers is a separate question, which this chapter does not answer.

**ATG.08.C03 (Conditional theorem, product bodies and linked pieces; under PL; formal in part).** (1) The labels of one sense with $n=a+b$ are those with $a\ge1$ and $b\ge1$. (2) They are the labels of the fields $\nabla\alpha^p\times\nabla\beta^q$ of Kedia et al. (2013), with $a=p$, $b=q$ up to orientation; for these the momentum, the angular momentum and the amount divided by the energy are $p/(p+q)$, $q/(p+q)$ and $1/(p+q)$ in size at $R=1$. (3) The turns of $T_{xs}$ and $T_x$ that keep such a body up to its sign form $2g$ closed curves, $g=\gcd(p,q)$, each winding $q/g$ and $p/g$ times; the core lines of one of its two fields are $2g$ orbits of this kind, and two of them are linked $pq/g^2$ times. *(Formal: `product_bodies`, `up_to_sign`, `pieces_two`; the identification of the fields and the linking number by hand; checked by program Q08.)*

*Proof.* (1) is arithmetic. (2) $\alpha$ and $\beta$ are the two coordinates on which the turns act by single phases, with the labels $(1,1,0)$ and $(1,0,1)$ up to orientation. By the condition of Bateman, which they satisfy, the two-form $d(\alpha^p)\wedge d(\beta^q)$, whose spatial part is the field named, belongs to a body of one sense. The turns act on forms in time and place together, and the differential commutes with them; a product adds labels (ATG.07.T02), so the labels are $(p+q,p,q)$. The ratios are ATG.08.C02. (3) The first part is ATG.07.T01. At the central time, where $|\alpha^p\beta^q|$ is largest, that is $|\alpha|^2:|\beta|^2=p:q$, put $\alpha=\cos\eta\,e^{i\xi}$, $\beta=\sin\eta\,e^{i\zeta}$ up to constant phases and orientation, so that $\tan^2\eta=q/p$ there. The two-form is $pq\,\alpha^p\beta^q\big[-i\,d\eta\wedge(\cot\eta\,d\xi+\tan\eta\,d\zeta)-d\xi\wedge d\zeta\big]$. Where $\alpha^p\beta^q$ is real, its imaginary part annihilates the direction $q\,\partial_\xi-p\,\partial_\zeta$, which is then that of the line of the imaginary part of the field; along it the phase $p\xi+q\zeta$ is constant, so the line is an orbit of these turns. Where $\alpha^p\beta^q$ is imaginary the same holds for the real part. In each case there are two values of the phase and $g$ curves for each. Two parallel closed curves on a torus, winding $q/g$ and $p/g$ times, are linked by the product of the two numbers. ∎

For $p=0$ or $q=0$ the field vanishes, in agreement with (1). The ratios and the number of core lines are those given by Kedia et al. (2013); here they follow from the labels. For $p=1$ or $q=1$ that paper states twice the linking number found here; the integral of Gauss gives $pq/g^2$ (program Q08). The equations of Maxwell admit every pair; the labels say what the pair counts.

## The displacement in time

**ATG.08.T03 (Theorem, the displacement as a limit of turns; formal).** Let $T_R$ be the turn $T_{ts}$ at the size $R$, on the places. (1) $R\,T_R-R'\,T_{R'}=\frac12(R^2-R'^2)\,\partial_t$. (2) $\frac2R\,T_R$ differs from $\partial_t$ by a field whose component in time is $(t^2+r^2)/R^2$ and whose component along the place $\mathbf x$ is $2t\mathbf x/R^2$. *(Formal: `displacement_from_two_sizes`, for (1); `near_the_centre_components`, for the components in (2) with their signs, `near_the_centre`, for their absolute values; `displacement_limit`, for the limit $R\to\infty$ below.)*

*Proof.* $T_R=\frac12(R+(t^2+r^2)/R)\partial_t+\frac tR\,\mathbf x\cdot\nabla$. ∎

In a region small against $R$, and for times small against $R$, a body with the label $n$ is seen to change at the rate $2n/R$, twice its mean rate $n/R$. For $R\to\infty$ the field $\frac2RT_R$ goes over into the displacement in time, with a difference of the order $(t^2+r^2)/R^2$, and the possible values $2n/R$ become dense: a continuous frequency takes the place of the label. This concerns the transformations; how fast the readings of a given sequence of bodies converge depends on the sequence. The bodies themselves satisfy the equations of Maxwell exactly; what appears only in the limit is the description by a frequency. That description shows neither the labels, nor their parity, nor the pieces.

## The two senses, the label zero and the scale

**ATG.08.T04 (Theorem, light and the odd kind; formal).** (1) The labels of a product of two parts of the odd kind, each with the label $1$ or $-1$ in half circles, are $2$, $0$ and $-2$, of which $0$ occurs twice and the others once. (2) The product is of the even kind. *(Formal: `square_labels`, `zero_label_twice`, `square_even`, `odd_kind_full_turn`, `square_full_turn`.)*

*Proof.* Enumeration, and $e^{i\pi m}=(-1)^m$. ∎

At one place the field $\mathbf F$ of light is the symmetric part of such a product and has the labels $2,0,-2$, each once; the remaining part of label zero is unchanged by all turnings of space and does not occur in $\mathbf F$. The two factors are equal where the two fields are perpendicular and of equal size; see Kedia et al. (2013). In the unit of $\mathbf F$ its two senses are the labels without loss of ATG.04.T04; in the unit of the odd kind they are $\pm2$ and lose $\log2$. ATG.05.C01 excludes odd coherent labels where a quantity of odd label changes the sign of a product on exchange. This premise is not made for light, so for the turn $\mathbf F\mapsto e^{i\chi}\mathbf F$ a body of light can have the common label one. That the sign on exchange goes with the odd kind of ATG.07.D01 is not used and not shown here.

**ATG.08.C04 (Conditional theorem, the part of label zero; (1) under the evolution of ATG.04.T01, (2) and (3) under PS; formal in part).** (1) For a body that advances with the wave vector $q\hat k$ in the places alone, the part of label zero for the turn about $\hat k$ has the rate zero, and with $\nabla\cdot\mathbf F=\rho$ it is $\rho\hat k/iq$, which changes only with $\rho$. (2) On places and scale, for an advance $q$ along $\hat k$ and $\kappa$ along the scale, three directions are across the advance; the third,

$$
\frac{\kappa\hat k-q\hat\sigma}{\sqrt{q^2+\kappa^2}} ,
$$

has the label zero for the turn about $\hat k$ and the share $\kappa^2/(q^2+\kappa^2)$ along the place. All three parts have the same rate $\sqrt{q^2+\kappa^2}$, and the part along the advance has the rate zero. (3) If the scale direction is closed with the length $L$, the third part has a component along the place only at rates of at least $2\pi/L$. *(Formal: `along_label_zero`, `third_direction`, `share_along_place`, `across_rate`, `along_rate`, `three_parts_same_rate`; `closed_scale_third_part`, for (3); the rates in the continuous limit by hand.)*

*Proof.* (1) $\nabla\times$ acts as $iqJ$ with $J=\hat k\times$, hence as $-qn$ on a part of the label $n$, and the divergence reads $iq\,\hat k\cdot\mathbf F=\rho$. (2) Choose the labels of the sites so that the component of $A$ along the time vanishes. Then the second rate of $A$ is minus $(P\cdot P)A-(P\cdot A)P$, $P=(q\hat k,\kappa)$, so that the squared rate is $P\cdot P$ across the advance; without source $P\cdot\dot A=0$, and the part along the advance is stationary. (3) A field that returns after the length $L$ has $\kappa\in2\pi\mathbb Z/L$, and for $\kappa=0$ the share is zero. ∎

In the places alone two of the three parts have a rate other than zero; these are the two senses. The third is there bound to a source, the boundary of an order. With the scale it advances as well. For $\kappa=0$ it advances with the rate $q$, lies along the scale and has no component along the place; such a component occurs only at rates of at least $2\pi/L$. No part of light of this kind has been reported. If the sources used excite it at every rate at which it exists, and a search that would have shown it at all rates up to $\omega_{\max}$ has not found it, then under PS $L\le2\pi/\omega_{\max}$, in units in which the rate of light is one.

## The equations of chapter 8, with their domains and conditions

| Relation | Domain |
|---|---|
| $\Delta_iF_{jk}+\Delta_jF_{ki}+\Delta_kF_{ij}=0$ | integers on the links of $\mathbb Z^d$ |
| $n+a+b$ even, $n\ge2$ | free light on the places, PL |
| $\mathcal E=nN/R$; $\mathcal E\mathcal K\ge4N^2$ | one sense, PL; action constant one |
| $2g$ core lines, linked $pq/g^2$ times | the fields of Kedia et al. (2013) |
| rate $\sqrt{q^2+\kappa^2}$ for three parts | light on places and scales, PS |

## Conditions and open points of chapter 8

**Conditional results.** ATG.08.C01 to ATG.08.C03 on PL; ATG.08.C04 on ATG.04.T01 in (1) and on PS in (2) and (3).

**Representability alone.** The triples represent a body by its labels for three turns; bodies with the same lattice can differ.

**Missing steps.** The relation of the two systems of PL and PS. A coupling between scales that would make some labels stable and others not: PL leaves all of them equal. The action between light and matter other than charge: chapter 10 gives what a material keeps of the labels of light; the response is not derived.
