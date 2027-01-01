# Bosons with contact interactions

*Paper III, chapter 7.*

## 1. The energy of bosons in contact

$$2s>d(p-1)\ \Longrightarrow\ q=\bigoplus_nq_n\ \text{is the form of exactly one self-adjoint }H\ge0 . \qquad\text{(III.07.C02)}$$

The evolution is $U(t)=e^{-itH/\hbar}$. Here $d\ge1$ is the dimension of space, $p$ the greatest number of particles joined by one contact term, and $2s$ the order of the one-particle energy $h_0=\epsilon+\kappa(-\Delta)^s$, with $\epsilon\ge0$, $\kappa>0$ and $s$ a positive integer. In the sector of $n$ bosons the form of the energy is

$$q_n=q_{0,n}+\sum_{r=2}^{\min(p,n)}q_{r,n},$$

the free form $q_{0,n}$, the sum of the forms of $h_0$ for the $n$ particles, and the contact forms $q_{r,n}[\psi]=\binom nr\int\langle T_{r,n}\psi,\,W_r\,T_{r,n}\psi\rangle$ of groups of $r$ particles at one point, where $T_{r,n}\psi$ is $\psi$ with its first $r$ points set equal and $W_r\ge0$ is a bounded weight. These data are selected. Under the inequality the sum over sectors is densely defined, closed and non-negative; a closed non-negative form has exactly one self-adjoint operator (Reed and Simon (1975, 1980)), and by the theorem of Stone (1932) $U(t)$ is a strongly continuous unitary group, which solves $i\hbar\,\dot\psi=H\psi$ for initial vectors in the domain of $H$. Since the form is a sum over sectors, $H$ maps each sector into itself.

In the model of two modes, $H=\epsilon_1N_1+\epsilon_2N_2+g\,N_1N_2$ (III.07.T02), the first of the two principles of the theory, $AG\doteq BG$, is realized explicitly: $i\hbar\,\partial_t$ and $H$ are two different actions on histories that agree on the solutions (III.07.T03).

## 2. The order of the kinetic term

Under the inequality the free form bounds the contact forms: for $2\le r\le\min(p,n)$ and $2s>d(r-1)$ (III.07.C01)

$$\lVert T_{r,n}\psi\rVert^2\le C_{n,r}\big(\lVert\psi\rVert^2+q_{0,n}[\psi]\big).$$

The set where $r$ points of $\mathbb R^d$ coincide has codimension $c=d(r-1)$; the restriction to it integrates the Fourier transform over the $c$ transverse frequencies $\xi$, and by the weighted Cauchy–Schwarz inequality the bound holds because

$$\int_{\mathbb R^c}(1+|\xi|^2)^{-s}\,d\xi<\infty\quad\text{exactly when}\quad 2s>c .$$

For $d=1$, $p=2$, $s=1$ the criterion is satisfied; for $d=3$, $p=2$ it requires $s\ge2$, a kinetic term of fourth order in the derivatives (III.07.X01).

## 3. Local and collective terms together

With a bounded non-negative self-adjoint collective term $B_n$ added in each sector, the norm of the form is replaced by an equivalent one, and the conclusions of section 7.1 hold for the sum (III.07.C03):

$$\widetilde q_n[\psi]=q_n[\psi]+\langle\psi,B_n\psi\rangle,\qquad\widetilde H_n=H_n+B_n ,$$

with the same domain as $H$ in each sector. The norms $\lVert B_n\rVert$ may grow with $n$, and the form domain on the whole space may then be smaller than that of $q$. No commutation relation between $H_n$ and $B_n$ is used.

Appendix A.7 gives the spaces and forms, the proofs, the evolution of the two modes (III.07.T01), and the condition for a product of two evolutions (III.07.T04).
