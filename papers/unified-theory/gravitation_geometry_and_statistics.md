# Gravitational force from clock rates and statistical weights

*Paper IV, chapter 5.*

## 1. The mean force by two accounts

$$\frac1\beta\nabla\ln z=-\langle\varepsilon\rangle\,\nabla N,\qquad z=\sum_{\mathbf p}e^{-\beta N\varepsilon(\mathbf p)} .\qquad\text{(IV.05.T01)}$$

Bodies have the energy $N(\mathbf x)\,\varepsilon(\mathbf p)$ of Paper II, in flat space with $N$ the clock rate and $\varepsilon$ the local energy reading; only the clock rate depends on the place, unlike the static configuration of chapter 1, in which the radial length changes too; $z$ is the partition function over the momentum states at a place and $\langle\varepsilon\rangle$ the mean with the canonical weights $e^{-\beta N\varepsilon}/z$. The left side is the statistical account of the force; the right side is the geometric account, the mean of the force $-\varepsilon\,\nabla N$ on a body. The identity holds at every place and for every $N$, for $\beta\ne0$ the same at every place and the same set of momentum states with the same measure at every place, the sum being convergent and differentiable term by term. It follows by one differentiation of the sum,

$$\partial_N\ln z=-\beta\langle\varepsilon\rangle .$$

The energy $N\varepsilon$, whose gradient gives the force, is put into the weights, so the identity expresses one quantity in two ways and is a reformulation: nothing is calibrated and nothing is tested. In the terms of the first principle the two accounts are two distinct actions on a state with equal outcomes on canonical states, an equality of selected readings under shared inputs (IV.05.P02).

## 2. The entropic part of the force

At fixed $\beta$, with $\sum_{\mathbf p}(1+\varepsilon^2)e^{-b\varepsilon}$ convergent for $b$ in an interval about $\beta N$, the mean force splits as $f=-\nabla\mathcal E+T\nabla S$, with $\mathcal E$ the mean energy, and from $\partial_N\mathcal E=\langle\varepsilon\rangle-\beta N\,\mathrm{Var}(\varepsilon)$ the entropic part is (IV.05.T02)

$$T\,\nabla S=-\beta N\,\mathrm{Var}(\varepsilon)\,\nabla N .$$

For slow bodies in three dimensions, $\beta E_0N\gg1$, with energy $E_0N+Nc_*^2p^2/2E_0$, $E_0>0$ the energy reading at rest, and states counted per volume, $\langle\varepsilon\rangle=E_0+3/(2\beta N)$: the entropic part is the part of the force due to the mean kinetic energy, which is $3/(2\beta E_0N)$ times the part due to the rest reading. Whatever the form of $\varepsilon$, the entropic part is the whole mean force, where $\nabla N\ne0$, exactly when $\langle\varepsilon\rangle=\beta N\,\mathrm{Var}(\varepsilon)$, as for $\varepsilon=c_*|\mathbf p|$ in three dimensions.

## 3. A beam and the canonical preparation

Consider a beam in which all bodies have the same momentum, chosen, where such a momentum is available, with $\varepsilon=\langle\varepsilon\rangle_A$, so that the force on the beam equals the canonical mean force in a background $N_A$ with $\nabla N_A\ne0$. Let the sums converge as in section 5.2, for $b$ in an interval about $\beta N_A$. In a background $N_B$ at the same $\beta$ the force on the beam differs from the canonical mean force, to first order in $N_B-N_A$, by (IV.05.T03)

$$\big(\langle\varepsilon\rangle_B-\langle\varepsilon\rangle_A\big)\nabla N_B\approx-\beta\,\mathrm{Var}_A(\varepsilon)\,(N_B-N_A)\,\nabla N_B .$$

Where $\mathrm{Var}(\varepsilon)>0$ and $\nabla N\ne0$ the variances of the force differ already in one and the same background: zero for the beam, $\mathrm{Var}(\varepsilon)|\nabla N|^2$ for the canonical preparation. Off the canonical states the two actions have in general different outcomes.

Appendix A.5 holds the proofs, the conditions of convergence, the inputs of the horizon and screen routes (IV.05.P01), and the calibration of a rule of superposition (IV.05.C01).
