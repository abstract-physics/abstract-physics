# Transfer to physical systems

**Results used.** I.01.D05, I.11.T01, IV.02.T01, IV.02.T08, ATG.12.T01, ATG.12.T06, ATG.13.T02, ATG.02.T03, ATG.02.T05, ATG.14.K03, ATG.15.K01, ATG.15.C02.

**Choices introduced in this chapter.** A state space $\mathcal X$, operations $\Phi$, readings $O$, an encoding $E$ into placed tensors, a representation $U$ of the operation and a decoding $D$ of the reading. These are fixed for each system and are not given by the theory.

**Notation.** $L_{v,T}(\lambda)=H(T)-P_{v,\lambda}(T)$ the loss; $\Gamma_v(T)=H(T)+\lambda\log F_v(T)-P_{v,\lambda}(T)$ the local gap.

**Known results.** The Schmidt decomposition of a state of two systems is standard, see Nielsen and Chuang (2010).

## The condition of transfer

**ATG.17.T01 (Theorem, transfer; restates IV.02.T01; formal).** If $O=D\circ E$ and $E\circ\Phi=U\circ E$ on the domain tested, a set of states that $\Phi$ maps into itself, then $O(\Phi^nx)=D(U^nE(x))$ for all $n$. *(Formal: `transfer_iterate`; in Paper IV `readings_agree_of_compatible`, `readings_agree_iterate`.)*

This is the criterion for maps of Paper IV with the encoding as the map. Its converse holds when the readings separate the states of the description into which $E$ maps (IV.02.T08). One encoding has to serve on the whole domain tested; this is the second of the two directions of "Statements, verification and the role of AI", and it is not supplied by the construction of chapter 1, which is made for each tensor separately.

If $E$ is not injective this recovers only the part that is read. Agreement in one test, equivalence on a class of preparations and equivalence after every later operation are of increasing strength (I.01.D05); the last needs the operations to keep what cannot be told apart, which is ATG.12.T01 in state space.

**ATG.17.X01 (Example, one agreement is not a conservation; formal).** For a detector that reads only the total $O(E_1,E_2)=E_1+E_2$, the exchange of the two channels and the identity are two distinct actions whose outcomes agree in this reading: an instance of A0. A detector of $E_1$ alone tells them apart on unequal contents. If the next operation attenuates the first channel only, even the later totals differ. *(Formal: `detector_of_total`.)* A conservation needs a specified evolution and boundary and a proof along the whole trajectory.

## Three meanings

**ATG.17.D01 (Definition, possible physical interpretations of the mathematical objects).**

<!-- caption: Possible physical interpretations of the mathematical objects -->

| Mathematical object | Possible physical interpretation | What must be checked |
|---|---|---|
| a linear restriction at a site | an operation on a detector or a subsystem | that it can be carried out; selection of outcomes; communication |
| a finite place above $p$ | a sensitivity of the encoded coefficients to divisibility | whether the apparatus fixes a basis, units and a lattice |
| the aggregation $\sum_vn_v$ | a regrouping of the data of one multiplication by multiplicity | the weights are not frequencies in time |
| a geometric dilation $r$ | a proportional change of the separations of detectors | whether the distances of ATG.13.T02 scale together |
| the arithmetic scale $\lambda$ | the weight of the size of coefficients against the placement | a calibration from the experimental control to $\lambda$ |
| the scale coordinate $s$ of the theory | the scale state of a structure | the independence of its response (I.11.T01) |

The two counts of ATG.02.T03 are two readings of one operation; the logarithms at the finite and the infinite places cancel because the multiplication of the lattice and the embedded multiplication are the same map. This zero is an identity of arithmetic. A balance of energy needs in addition a reading of energy with a unit, a convention of sign and observable terms of transfer; the vanishing of the sum fixes neither a vacuum energy nor a direction of flow.

**Shared information, entropy and error.** On the unit equilateral triangle a bit shared at two points has the value one and, shared at all three, $3/2$, in binary logarithms. For $n$ independent bits, each shared at all three points, ATG.15.C02 gives, on ATG.15.K01, a cost of at least $3n/2-o(n)$ in its class of approximation; these values are by hand. A reading as a physical cost needs actual channels charged by length times bits; the value has no conversion to an energy, a time of transit or a number of particles. The entropy of ATG.12.T06 counts arrangements of equal multiplicities, and that of chapter 15 the placements of a main term and two kinds of error; both are defined without a reservoir, a temperature or a direction of time, and the common formula does not turn a cost of labelling into heat.

## What is a reading of a ray

**ATG.17.T02 (Theorem, the loss is not a reading of a ray, the gap is unchanged by scalars; with the rule of scalars of ATG.14.K03; formal in part).** If $T$ represents a ray, then $T$ and $mT$, for a non-zero integer $m$, represent the same state, and $L_{v,mT}(\lambda)-L_{v,T}(\lambda)=-\lambda\log|m|_v$. The gap satisfies $\Gamma_v(cT)=\Gamma_v(T)$ for every non-zero scalar $c$ of the field. For the local functionals of one number field (OpenAI (2026b), Theorem A.1, cited in ATG.14.K03), $\Gamma_v\ge0$. *(Formal: `loss_of_multiple`, `gap_scalar_invariant`.)*

*Proof.* $P_{v,\lambda}(cT)=P_{v,\lambda}(T)+\lambda\log|c|_v$, $H(cT)=H(T)$ and $F_v(cT)=|c|_vF_v(T)$; the bound is the local inequality $P_{v,\lambda}(T)\le H(T)+\lambda\log F_v(T)$ of that theorem, which it states at every scale; at scale one it is the first part of (A) of chapter 14. ∎

**ATG.17.X02 (Example, the gap depends on the basis; formal).** Let

$$
Q=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix},
$$

a rational orthogonal matrix. The states of $I_2$ and of $5Q$ have the same Schmidt coefficients. The invariant factors of $5Q$ are $1$ and $25$ (the local values are those of ATG.02.T05), and the largest absolute value at five of its entries is one. At unit separation

$$
\Gamma_5(I_2)=0,\qquad\Gamma_5(5Q)=\log\frac{2}{1+5^{-2\lambda}}>0 .
$$

*(Formal: `example_same_schmidt`, that $Q^{\mathsf T}Q=I_2$, so that the two states have the same reduced state; `invariant_factors_two_rows`, `invariant_factors_of_example`, the greatest common divisor of the entries and the invariant factors in every Smith normal form; `gap_from_exponents`, the value of the gap; `gap_example_pos`, the sign; `loss_of_diag_one_two`, the value zero for $I_2$. Program Q02.)* If such changes of basis keep the physical meaning, the gap is not an intrinsic measure of entanglement. If an instrument fixes an integral counting basis by calibration, the gap describes an arithmetic distinction relative to the apparatus. The two readings have different tests.

**ATG.17.X03 (Example, the gap along a sequence of rational rotations that tends to the identity; formal).** For $n=5k+2$, $k\ge1$, let
$$
M_n=\begin{pmatrix}n^2-1&-2n\\2n&n^2-1\end{pmatrix},\qquad Q_n=\frac{M_n}{n^2+1},\qquad Q_n^{\mathsf T}Q_n=I_2 .
$$
The entries of $Q_n-I_2$ are at most $2/n$ in absolute value, so that $Q_n\to I_2$. Five divides $n^2+1$ and does not divide $2n$, and $\det M_n=(n^2+1)^2$: the invariant factors of $M_n$ have the exponents $0$ and $2r_n$ at five, with $r_n=\mathrm{ord}_5(n^2+1)\ge1$. At unit separation, by ATG.17.T02 and ATG.02.T05,
$$
\Gamma_5(Q_n)=\Gamma_5(M_n)=\log\frac{2}{1+5^{-2r_n\lambda}}\ \ge\ \log\frac{2}{1+5^{-2\lambda}}>0=\Gamma_5(I_2).
$$
*(Formal: `rotation_family_identity`, `rotation_family_five`, `rotation_family_five_not`, `rotation_family_near`, `gap_family_lower`, `gap_example_pos`; `rotation_family_exponents`, the determinant and the exponents, for the greatest common divisor of the entries and the quotient of the determinant by it; `invariant_factors_two_rows`, `rotation_family_invariant_factors`, that these are the invariant factors in every Smith normal form; `gap_from_exponents`, the value of the gap; `gap_scalar_invariant`, for $Q_n$ against $M_n$; `loss_of_diag_one_two`, the value zero for $I_2$. Program Q02.)*

The gap at the prime five is therefore not a continuous function of the real amplitudes at the identity: it is a function of the lattice of the coefficients, which the distance of the amplitudes does not determine. If the amplitudes are known only within a tolerance, every neighbourhood of $I_2$ contains representatives whose gap differs from that of $I_2$ by at least the bound above, and an estimate of the gap from such data has an error of at least half that bound at one of them. A record of the integral preparation, or a finite set of admitted representatives, is a further datum, to be specified with the apparatus (ATG.17.D01).

## The equations of chapter 17, with their domains and conditions

| Relation | Domain |
|---|---|
| $O(\Phi^nx)=D(U^nE(x))$ | the tested domain, with $O=DE$, $E\Phi=UE$ |
| $\Gamma_v(cT)=\Gamma_v(T)$ | non-zero scalars of the field |

## Conditions and open points of chapter 17

**Conditional results.** The bound $\Gamma_v\ge0$ is the first part of (A), cited.

**Representability alone.** An encoding that satisfies the two conditions of ATG.17.T01 represents the readings and operations tested. Nothing follows for readings that it does not decode.

**Missing steps.** No encoding of a physical system is constructed in this paper; the model of chapter 3 specifies its encodings one by one.
