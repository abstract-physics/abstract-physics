# Recurrence of states and of observations

*Topical paper, chapter 3.*

## 1. Return of a reading and return of a state

$$O\Phi=\bar\Phi O,\quad O(\Phi^Nx)=O(x)\ \Longrightarrow\ O(\Phi^{N+j}x)=O(\Phi^jx)\ \text{ for all }j\ge0 .\qquad\text{(ATG.03.T01)}$$

$N\ge1$, $\Phi$ is one operation on the states, $O$ a selected reading, and $\bar\Phi$ the operation on the values of the reading, which exists when the reading descends; the operation and the reading are chosen for each system. The result follows from

$$O(\Phi^{N+j}x)=\bar\Phi^j\,O(\Phi^Nx)=\bar\Phi^j\,O(x)=O(\Phi^jx),$$

and no inverse of $\Phi$ is needed. Without descent one return of the reading need not repeat: on a cycle of three states with the readings $0,0,1$ the first two readings agree and the next two differ. A return of the reading is a return of the state when $O$ is injective on the points concerned. A distribution $\mu$ returns when $(\Phi^N)_*\mu=\mu$, and no single state need then return. With external driving, the phase of the controller, the memory and the variables of the environment that enter the next step belong to the state. When $O\circ\Phi^N$ and $O$ are distinct maps, their equality at $x$ is an instance of the first principle.

## 2. A quantity that never decreases

A quantity that does not decrease in a step is constant on a closed orbit (ATG.03.T02):

$$V(\Phi x)\ge V(x)\ \text{ at every step},\quad\Phi^Nx=x\ \Longrightarrow\ V(\Phi^jx)=V(x)\ \text{ for all }j ;$$

if it increases strictly at every step there is no closed orbit. This applies to a cumulative production of entropy, a loss in one direction and a record that is not erased. If a reading returns while $V$ rises, the reading omits part of the state.

## 3. One oscillation with three periods

Two channels of two levels each share one excitation, with $\mathcal H=E_*+\hbar\omega\sigma_x$ on the space spanned by $|10\rangle$ and $|01\rangle$, $\omega>0$, $E_*\ne0$ and $\sigma_x$ the exchange of the two; the coupling is the choice of the model, and the common phase is removed. With $X=-i\omega\sigma_x$ and the start $|10\rangle$ (ATG.03.C06),

$$\dot\psi=X\psi,\qquad X^2=-\omega^2,\qquad\psi(t)=\cos(\omega t)|10\rangle-i\sin(\omega t)|01\rangle .$$

The mean energy of the first channel is $E_*\cos^2\omega t$, with the least period $\pi/\omega$, which is also that of the ray; the local entropy does not change when the two occupations are exchanged and has the least period $\pi/(2\omega)$; the vector first returns after $2\pi/\omega$. Three readings of one solution have three different least periods. Differentiation and multiplication by $X$ are different maps that agree on this solution, an instance of the first principle; the second principle is $X^2=K$ with $K=-\omega^2$, and on the solution it reads $\ddot\psi=-\omega^2\psi$. The negative square comes from the chosen coupling and selects oscillation; a positive square would give exponential growth.

Appendix A.3 holds the proofs, the balances of energy, mass and entropy over a cycle, and the tests of a physical recurrence (ATG.03.P01).
