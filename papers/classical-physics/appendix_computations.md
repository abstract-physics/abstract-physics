# Appendix R: computations

The computations of this paper are, apart from the comparison with observations (O01, Appendix O), checks of mathematical statements, performed exactly where the statement is exact and in floating point with a stated tolerance otherwise, and one numerical result (II.08.N01). The programs use the Python standard library only. The programs of the electromagnetic, quantum-mechanical and spectral branches are the files `em…`, `qm…` and `wp21…` of the folder `computations/`. The program with a given code is the file of that folder whose name begins with that code in lower-case letters (P08: `p08_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

## R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| S11 (the collinear family) | 2 | reciprocity, closure and composition on rational members, for both signs of the constant; the fixed rates; the matching condition |
| `wp21_spectral_entries_checks.py` (the map in spectral entries) | 2 | the entries from $(\omega_0;\omega,k)$; composition; two directions, 300 random cases; the control with two constants |
| U35 (the reciprocal block) | 2 | the block in the basis of sum and difference; the brackets of the six generators |
| P08 (the contracted identity) | 3 | the differential identity and the contracted identity, computed directly from the definitions, in four dimensions; the product rule for a pressureless source |
| U36 (the static exterior family) | 3, 5 | the curvature of the family from the metric at three radii; the two profiles; the first-order advance of II.05.C01 by integration of the orbit equation (the program also checks a light ray; in this paper light is treated only in the comparison of Appendix O.2) |
| U17 (turning) | 5 | the generator of a turning, its square and bracket, over the rationals |
| the programs of the electromagnetic branch (`em0…` to `em10…`) | 6 | checks of the modes and of the solutions with sources |
| the charged wave (in the files `em7…`, `qm1…`, `qm2…`) | 7 | the three balances at a point for a wave, potentials and potential without symmetry; controls with a sign reversed |
| P07 (the joint balance) | 7 | the balances in a background; the energy of a Gaussian charge; the closed solution with a background that responds |
| P04 (processes from exchange rules) | 8, 10 | relaxation; entropy production; the contact; the joint step, in exact arithmetic |
| P16 (transport along a chain) | 8 | the stationary profile; the current; spreading; the mobility; the chain of two-level sites for $N=2,3$ exactly |
| P18 (an equation with collisions) | 8 | the conserved totals; the functional; the equilibrium in a model of nine momenta; the coefficient of II.08.N01 |
| P17 (work and low temperature) | 10 | the least work; the bounds on the weight above the lowest level; changes at constant entropy |
| R01 (one geometry on time, space and scale) | 2, 3 | two prescribed geometries on two slices of one geometry (300 pairs); the reciprocal action of scale as the hyperbolic member, its invariant, composition, generator and derived rate; the static family as a configuration of scale with its clock (120 points); the product of the reciprocal readings; the first check concerns I.11.T04 of Paper I; further checks of the same program belong to Paper III |
| O01 (observations) | App. O | muons, lithium ions, free fall, clock rates, the advance of Mercury to first order and by the exact orbit, light near the Sun in two laws, the work of an erasure |

## R.2 The numerical result II.08.N01

The model has nine momenta in the plane, the collision rates of II.08.C06, hops along one axis, and a row of sites between two reservoirs whose occupations have opposite mean momentum along the layers. The mean equations are integrated to the stationary state. The quantity reported is the ratio of the flow of momentum to the difference of mean momentum between neighbouring inner sites, for two lengths and for collision rates over a factor of sixteen. The result is a constant part plus a part inversely proportional to the collision rate: with the hopping rate one and the collision rates multiplied by $\lambda=0.5$, $1$, $2$, $8$, the coefficient on four inner sites is $2.0478$, $1.7027$, $1.5300$, $1.4003$ (on eight sites at $\lambda=2$: $1.5300$); the two parts fixed at the two extreme rates are $1.3571+0.3453/\lambda$, and they reproduce the two intermediate values within $0.02\,\%$. No error analysis beyond the comparison of the two lengths was made; the result is stated as numerical and no formula is claimed.

## R.3 Parameters, units and errors

No physical unit and no measured value is used, except in O01, where the constants and the measured values are data with their sources. Random cases come from a seeded generator. Tolerances are stated in each check.

## R.4 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.

