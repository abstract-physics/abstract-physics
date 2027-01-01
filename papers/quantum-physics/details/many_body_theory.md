# Many-body theory

**Results used.** The chapter uses composition by the tensor product (chapter 4, T2) and joint labels (III.01.T02).

**Premises of this chapter.**

- *(X1) A state of $n$ identical systems* with one-particle labels in a set of $k$ modes is a function of $n$ labels (a vector of the $n$-fold tensor product).
- *(X2) Exchange keeps the ray.* Exchanging two systems of one kind multiplies the state by a number. This is a condition proposed here.
- *(X3) The sector of a kind of system* (input): which of the two sectors of III.05.T01 a kind of system occupies. It is not derived.

The systems with symmetric states are called bosons and those with antisymmetric states fermions; the two are treated separately throughout.

**Known results.** The two sectors and their occupation statistics are those of Bose (1924), Einstein (1924), Fermi (1926) and Dirac (1926); the operators on the sum of the sectors are those of Fock (1932). That two fermions do not occupy one mode is the rule of Pauli (1925).

## The two sectors

**III.05.T01 (Theorem, only two sectors under X2; formal).** In any representation of the permutations of $n$ objects, a non-zero vector that every exchange of two objects multiplies by a number is multiplied by $+1$ by all exchanges or by $-1$ by all.

*Proof.* An exchange squares to the identity, so its number is $\pm1$. Any two exchanges are conjugate by a permutation, and conjugation does not change the number by which a common eigenvector of all exchanges is multiplied: if $\tau'=\pi\tau\pi^{-1}$ and $\pi$ is a product of exchanges, $\pi v=\pm v$, so, by $\tau'v=\pi\tau\pi^{-1}v$, the vector is multiplied by the number of $\tau$. For a kind of system whose states form a linear space, both signs cannot occur: the sum of a symmetric and an antisymmetric vector is not multiplied by a number. ∎ *(Formal: `exchange_sector`.)*

Representations in which exchange does not keep the ray are excluded by X2. They are not shown to be impossible.

**III.05.T02 (Theorem, the occupancy rule of the antisymmetric sector; formal).** A function of $n$ labels that changes sign under the exchange of two of its arguments vanishes whenever those two labels are equal. In the antisymmetric sector no mode is occupied twice; in the symmetric sector there is no such restriction.

*Proof.* $f(\dots,i,\dots,i,\dots)=-f(\dots,i,\dots,i,\dots)$. ∎ *(Formal: `antisymmetric_vanishes_on_repeated`; for the symmetric sector, `symmetric_function_on_repeated`.)*

This is the exclusion principle of Pauli, here a theorem once the sector is chosen. The choice of sector for a kind of system is X3; the connection of that choice with the label of III.01.C03 is not derived.

**III.05.T03 (Theorem, the sizes of the two sectors; formal in part).** For $n$ systems in $k$ modes the symmetric sector has dimension $\binom{n+k-1}{n}$ and the antisymmetric sector $\binom kn$: the numbers of occupation patterns $(n_1,\dots,n_k)$ with total $n$, with occupations unrestricted or restricted to $0$ and $1$. *(Formal: `symmetric_sector_count`, `antisymmetric_sector_count`, the numbers of multisets and of sets; that these are the dimensions of the sectors is proved by hand.)*

Thus the *occupation numbers* $(n_1,\dots,n_k)$ together, where $n_j$ is the number of systems in the mode $j$, are a complete label of a basis of each sector: the symmetrized, or antisymmetrized, product vectors, one for each admitted pattern, are non-zero, have disjoint supports and span the sector. Identical systems are described by the number in each mode, not by an assignment of individual systems to modes.

## A variable number of particles: fermions

**III.05.T04 (Theorem, the operators of the antisymmetric sector; formal in part).** The antisymmetric sectors for all $n$ together are the exterior algebra of the space of modes. Let $b_i^\dagger$ be multiplication by the $i$-th basis vector and $b_i$ contraction with the $i$-th coordinate. Then, for any number of modes,

$$\{b_i,b_j^\dagger\}=\delta_{ij},\qquad\{b_i,b_j\}=0,\qquad\{b_i^\dagger,b_j^\dagger\}=0,\qquad(b_i^\dagger)^2=0 .$$

The number operators $N_j=b_j^\dagger b_j$ are commuting projections with the occupation $n_j\in\{0,1\}$ as their value.

*Proof.* Multiplication by a vector squares to zero in the exterior algebra, which gives the third and fourth relations; contraction is an antiderivation, $b_i(e_j\wedge x)=\delta_{ij}x-e_j\wedge b_ix$, which is the first; contractions anticommute. $N_j^2=b_j^\dagger(1-b_j^\dagger b_j)b_j=N_j$. ∎ *(Formal: `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`, `fock_create_twice`, `number_elements`; for two modes also `car_two_modes`; `number_values`, that a projection has no value other than $0$ and $1$; `number_selfadjoint`, that $b^\dagger b$ is self-adjoint where $b^\dagger$ is the adjoint of $b$; `number_value_is_occupation`, `fock_number_value`, that the value of $N_j$ on a product of basis vectors is the occupation. That multiplication is the adjoint of contraction, and the identification of the exterior algebra with antisymmetric functions are by hand.)*

## A variable number of particles: bosons

**III.05.T05 (Theorem, the operators of one symmetric mode and of several; formal).** On the space with basis $|n\rangle$, $n=0,1,2,\dots$, let $a|n\rangle=\sqrt n\,|n-1\rangle$ and $a^\dagger|n\rangle=\sqrt{n+1}\,|n+1\rangle$. Then $[a,a^\dagger]=1$ and $a^\dagger a|n\rangle=n|n\rangle$. For any finite number of modes there is a family $a_i$ with $[a_i,a_j^\dagger]=\delta_{ij}$ and $[a_i,a_j]=0$. *(Formal: `ccr_same`, `number_apply`, for the modes; `canonical_pair`, `exists_canonical_family`, `ccr_distinct`, `lower_commute`, for pairs with $[X_i,Y_j]=2i\,\delta_{ij}$; `lowerMode`, `raiseMode`, the operators for any number of modes, as maps on all functions of the occupations, those with finitely many non-zero components included, with `mode_number_apply`, `mode_commutator_same`, `mode_commutator_distinct`, and `exists_bosonic_family`, all the relations together.)*

These operators are unbounded: they are defined on vectors with finitely many non-zero components, and the relation $[a,a^\dagger]=1$ holds there. No such relation holds for bounded operators on any space (III.02.T07, the remark).

**III.05.T06 (Theorem, both sectors by one construction; formal in part).** On functions of $n$ labels put $(a_if)(x')=f(i,x')$ and $(a_j^\dagger g)(x)=\sum_m\varepsilon^m\,\delta(j,x_m)\,g(x\text{ without }x_m)$, positions counted from zero ($a_i$ is zero on functions of no labels), with $\varepsilon=+1$ in the symmetric and $-1$ in the antisymmetric sector. Then $a_j^\dagger$ maps the sector of $n-1$ labels into that of $n$, and

$$a_ia_j=\varepsilon\,a_ja_i,\qquad a_i^\dagger a_j^\dagger=\varepsilon\,a_j^\dagger a_i^\dagger,\qquad a_ia_j^\dagger-\varepsilon\,a_j^\dagger a_i=\delta_{ij}.$$

Here $a_j^\dagger$ is a notation: for the plain inner product of functions it is $n$ times the adjoint of $a_j$ on the sector of $n$ labels. *(Formal, the third relation on functions of at least one label and the first on a sector: `lower_raise`, `lower_lower`; for $\varepsilon=-1$ on the exterior algebra: `fock_car`, `fock_annihilate_anticomm`, `fock_create_anticomm`.)*

*Proof.* That $a_j^\dagger g$ lies in the sector: exchanging the positions $p$, $p+1$ exchanges the terms $m=p$ and $m=p+1$, with a factor $\varepsilon$, and the other terms acquire the factor $\varepsilon$ from $g$. The first relation is the symmetry of $f$ in its first two arguments; the second follows in the same way: removing two entries in the opposite order shifts one position by one, which gives the factor $\varepsilon$. For the third, $(a_ia_j^\dagger g)(x')=\sum_m\varepsilon^m\delta(j,x_m)g(\dots)$ over the positions of $(i,x')$: the term $m=0$ is $\delta_{ij}\,g(x')$, and the terms $m\ge1$ are $\varepsilon$ times those of $(a_j^\dagger a_ig)(x')$, the positions in $x'$ being shifted by one. ∎ *(Verified for both signs up to three modes and three particles by a program in exact arithmetic (Appendix R).)*

Thus the commutators of the bosonic operators and the anticommutators of the fermionic operators follow in the same way from the exchange symmetry and the given maps; the symmetry alone does not fix the normalization of the maps. With $a_i$ on functions of $n$ labels multiplied by $\sqrt n$, and $a_j^\dagger$ into functions of $n$ labels divided by $\sqrt n$, the two are adjoint to each other, the relations are kept, and for $\varepsilon=1$ they are the operators of III.05.T05.

## Occupation statistics

**III.05.T07 (Theorem, sums over occupations; formal).** For finitely many modes $a$ with ratios $0\le r_a<1$:

$$\sum_{(n_a)}\prod_ar_a^{n_a}=\prod_a\frac1{1-r_a};\qquad\text{with occupations restricted to }0,1:\ \prod_a(1+r_a),$$

the second with no condition on the $r_a$. For one mode with unrestricted occupation and weights $(1-r)r^n$: $\langle N\rangle=r/(1-r)$ and $\mathrm{Var}\,N=\langle N\rangle(1+\langle N\rangle)$. With occupation $0$ or $1$ and weights in the ratio $1:r$, $r\ge0$: $\langle N\rangle=r/(1+r)$ and $\mathrm{Var}\,N=\langle N\rangle(1-\langle N\rangle)$. With $r=e^{-x}$ the two means are $1/(e^x-1)$ and $1/(e^x+1)$. *(Formal: `free_mode_partition`, `partition_diverges_of_nonpos`, `mean_occupation`, `grand_fermi_occupation`, `occupation_exp`; `two_mode_free_closed`, the first sum for two modes; `restricted_occupation_sum`, the second sum; `bose_second_moment`, `bose_occupation_variance`, `fermi_occupation_variance`, the variances; `occupation_sum_product`, the first sum for any finite number of modes; `fermi_occupation_ratio`, the formulas for occupation $0$ or $1$ written in $r$.)*

The weights $r^n$ are those of chapter 8; here they are a given family. The two cases differ only in the range of the occupation.

## The equations of chapter 5, with their domains and conditions

| Relation | Domain and condition |
|---|---|
| occupations $0$ or $1$ | the antisymmetric sector |
| $\{b_i,b_j^\dagger\}=\delta_{ij}$ | the exterior algebra; any number of modes; bounded operators |
| $[a_i,a_j^\dagger]=\delta_{ij}$ | vectors with finitely many components; finitely many modes |
| $\sum\prod r_a^{n_a}=\prod(1-r_a)^{-1}$ | $0\le r_a<1$; finitely many modes |

**Infinitely many modes.** The sums and products then need convergence: the product is finite when $\sum_ar_a$ is. The operators are then those of the realizations of chapters 6, 7 and 10.

## Conditions and open points of chapter 5

**Input.** The input is the sector that a kind of system occupies (X3).

**Not shown.**
- The sector from another property of the system (a connection of the label of III.01.C03 with statistics).
- Sectors in which exchange does not keep the ray.
- The second relation of III.05.T06 for general $\varepsilon$, and that $a_j^\dagger$ keeps the sector, as formal statements; a formal proof of the identification of the exterior algebra with antisymmetric functions ($e_{i_1}\wedge\dots\wedge e_{i_n}\mapsto(n!)^{-1/2}\sum_\pi\mathrm{sgn}(\pi)\,e_{i_{\pi(1)}}\otimes\dots\otimes e_{i_{\pi(n)}}$).
- Interacting fermions: the interacting results of chapters 7 and 10 are for bosons only.
