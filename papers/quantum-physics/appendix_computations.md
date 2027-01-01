# Appendix R: computations

The appendix contains no simulation of a physical system. Apart from the comparison with observations (O02, Appendix O), the computations are checks of mathematical statements: they are exact where the statement is exact, and are carried out in floating-point arithmetic with a stated tolerance otherwise. The programs use the Python standard library only and store their expected output. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (P22: `p22_…`) or with a range of codes that contains it (K15: `k13_k17_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

## R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| P22 (joint labels) | 1 | joint projections of commuting matrices; selection rules; blocks of a completely reducible action |
| P20 (frequencies, labels, exchange) | 1, 3, 5 | a label with continuous values; frequencies in repeated preparation; the sectors for three objects |
| U16, U17 (directions; the ladder) | 1 | the bracket on two and on three components; the ladder coefficients; the recovery of sectors from finitely many angles |
| U28, U29, U30 (energy spectra) | 1 | weights on levels; the count below a threshold and its control; the factorized pair, its kernels and the density of the free channel |
| P06 (the scalar Hamiltonian) | 2 | the identity of position and momentum and the bound on functions without smoothness |
| the programs of the quantum-mechanics branch (`qm1…`, `qm2…`) | 2 | a packet in three dimensions; local conservation; the amplitude and phase equations; solutions with non-zero field strengths |
| P01 (states, evolution, composition, update) | 3, 4, 9 | partial traces; operations; updates; the criterion of entanglement |
| U21 (aggregation and sector weights) | 4 | projections on total labels; weights under a common rotation |
| P02 (occupancy from exchange symmetry) | 5 | the dimensions of the sectors; the anticommutation relations; both sectors by one construction, up to three modes and three particles, exactly, with a control |
| K03, K04, K06 (two modes) | 5, 6, 7, 10 | the mode algebra; addition energies; the correlations by both routes with worked numbers |
| K08, K13, K14, K15 (the continuum) | 7, 10 | the criterion of the contact estimate; bounds on products; overlaps of Gaussian packets; the slopes of the compressed evolution; two strengths recovered from two distances and compared at a third |
| P03, P13, P19 (the trace; the chemical potential; interaction) | 8 | convergence of the two-mode sum; densities per volume on a box; the two occupation laws; the failure of the laws in an interacting model; the balance of a joint step that keeps energy and number, and two systems at different potentials |
| P15, P17 (open evolution; work) | 9 | the doubly stochastic matrix of an operation; the reservoir inequality on random cases and its failure to be monotone |
| R01 (one geometry on time, space and scale) | 2, 6 | the bound of the spreads of place and of the group rate for twelve Gaussian packets, and the case of unbounded momenta; the scalar operator of the static form against its divergence form (60 points); the Clifford symbol in the frame of the static form (200 covectors); the connection terms of the first-order equation (100 points); the phase factor of a scale mode |
| O02 (observations) | App. O | diffraction of electrons, levels of hydrogen in two equations, scattering of X-rays from the balance of phase covectors, the constant of radiation, pairs of photons |

## R.2 Parameters and model data

The parameters and the model data are listed in Appendix M.9.

## R.3 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.
