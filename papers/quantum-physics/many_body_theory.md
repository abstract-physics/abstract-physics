# Exchange symmetry and exclusion

*Paper III, chapter 5.*

## 1. The sign of exchange

$$\tau v=\varepsilon\,v,\qquad \varepsilon=\pm1\ \ \text{the same for every exchange }\tau . \qquad\text{(III.05.T01)}$$

Here $v$ is a non-zero vector in any representation of the permutations of $n$ objects, and $\tau$ is an exchange of two of them. The condition is that exchanging two systems of one kind multiplies the state by a number, so that exchange leaves the ray invariant; it is a premise proposed here, and representations in which exchange does not leave the ray invariant are excluded by it. Two steps give the sign. With $\tau v=c_\tau v$ for every exchange,

$$v=\tau^2v=c_\tau^2\,v\ \Rightarrow\ c_\tau=\pm1;\qquad \tau'=\pi\tau\pi^{-1}\ \Rightarrow\ \tau'v=\pi\tau\pi^{-1}v=c_\tau\,v ,$$

since a permutation $\pi$ is a product of exchanges and $\pi v=\pm v$. Any two exchanges are conjugate, so all have one sign. For a kind of system whose states form a linear space, both signs cannot occur. Systems with symmetric states are called bosons and those with antisymmetric states fermions; such systems are also called particles, and the units of occupation of a mode quanta. Which sector a kind of system occupies is an input.

## 2. The exclusion rule

A function of $n$ labels that changes sign under the exchange of two of its arguments vanishes whenever those two labels are equal (III.05.T02):

$$f(\dots,i,\dots,i,\dots)=-f(\dots,i,\dots,i,\dots)=0 .$$

In the antisymmetric sector no mode is occupied twice; in the symmetric sector there is no such restriction. The exclusion principle is thus a theorem once the sector is chosen. The numbers of systems in the modes label a basis of each sector (III.05.T03).

## 3. Adding and removing a particle

In the sector of sign $\varepsilon$ let $a_i$ fix the first label of a function $f$ of $n$ labels, $(a_if)(x')=\sqrt n\,f(i,x')$. The adjoint $a_j^\dagger$ of $a_j$ then inserts a label into a function $g$ of $n-1$ labels, $(a_j^\dagger g)(x)=\frac1{\sqrt n}\sum_m\varepsilon^m\,\delta(j,x_m)\,g(x\text{ without }x_m)$, with positions counted from zero, and (III.05.T06)

$$a_ia_j=\varepsilon\,a_ja_i,\qquad a_i^\dagger a_j^\dagger=\varepsilon\,a_j^\dagger a_i^\dagger,\qquad a_ia_j^\dagger-\varepsilon\,a_j^\dagger a_i=\delta_{ij} .$$

The commutators of the bosonic operators and the anticommutators of the fermionic operators follow in the same way from the exchange symmetry and the given maps; the symmetry alone does not fix the normalization of the maps. In III.05.T06 the maps are written without the factors $\sqrt n$ and $1/\sqrt n$, which cancel in the three relations.

Appendix A.5 gives the conditions and proofs, the operators of fermionic and bosonic modes (III.05.T04, III.05.T05), and the sums over occupations with their means and variances (III.05.T07).
