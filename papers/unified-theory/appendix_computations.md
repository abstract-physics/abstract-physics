# Appendix R: computations

No measurement is used, except in the comparison with observations (O03, Appendix O). The computations check mathematical statements and the numbers listed in Appendix M.4. The programs use the Python standard library only. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (P11: `p11_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

## R.1 The programs

| Program (code) | Chapters | What it checks |
|---|---|---|
| P11 (relations between branches) | 2, 4, 5, 6 | counted weights against Gibbs weights for several sizes of reservoir; the counted force and its entropic part; the energies of two sources in the two static sectors; the two angles of a ray and a slow body |
| P28 (three further maps) | 2, 8 | a state of two components and its vector; points and weights; a wave on a chain with its bounds and aliases |
| P30 (a statistical state and its thermal readings) | 2 | the two states with equal readings; the step with no induced evolution |
| P25 (the time average and the statistical state) | 4 | the limit and its rate; the class of readings that agree; the law that does not compose; the cycles of a finite map |
| P09, P14 (quantum and classical descriptions; modes of the field) | 3 | the error of the mean force and the bound on trajectories for a cubic force; the energy split of states of a mode; the three occupation laws and entropies; the sums that grow with the cut-off |
| P24 (a calibration exercise) | 5 | the reading of two probes; the calibration on one source and the comparison on a ball and on two bodies; the rule beyond first order |
| P10 (a mass reading) | 1 | the three readings in the square-root branch and in the branch of the wave functional; the rate of place and its gap below the constant; the level spacing |
| R01 (one geometry on time, space and scale) | 1 | the statements of Papers II and III on which IV.01.T06 rests; its checks are listed in Appendix R of those papers |
| P29 (effective parameters) | 7 | composition for the Gaussian parameter and for matrices; decimation of a chain against powers of the matrix of weights; the two controls; the averaged coupling |
| C06, Y17 (changes of scale) | 7 | two successive aggregations against one; the truncated flow |
| P23, U18, U24, U25, U27 (discrete and continuous) | 8 | the bounds between two scales on sample families; the invariant factors and the inequality for $T_n$; weights and projections; exponents and the logarithm; the joint identification |
| O03 (observations) | App. O | the inertia of an excited ion, the energy of neutron capture, the phase of two paths in the clock rate of the Earth for three inertias |

## R.2 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.

## R.3 What is not here

Apart from the measured values quoted in Appendix O the paper contains no data; and the rules of chapter 2 for the separate reporting of discrepancies of models, uncertainties of measurement and residuals of data apply only to Appendix O, where the error of each measured value is given, and separately that of the computed value that rests on measured data; the two computed values zero are those of the relations themselves, without an estimate of the terms neglected.
