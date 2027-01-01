# Appendix R: computations

This paper contains no measurement and no simulation of a physical system. Its computations are checks of mathematical statements: they use exact arithmetic where the statement is exact, and floating-point arithmetic with a stated tolerance otherwise. They support the entries of the table of statements that are marked as tested; they are not proofs, and no claim rests on one alone unless its class is "Example" or "Numerical result".

## R.1 What the programs are

Each group of statements has one program. A program states each check in one line and runs it; its output is stored, and each run is compared with the stored output. The programs use the Python standard library only. The program with a given code is the file of the folder `computations/` whose name begins with that code in lower-case letters (P21: `p21_…`). Assertions that only confirm a definition, an algebraic identity or a constructed case are, where they were identified, counted apart and printed as such at the end of the output; the number of checks that a program prints is not a count of independent tests.

| Program (code) | Chapters | What it checks |
|---|---|---|
| P21 (general statements of the foundation) | 1, 3, 4, 6, 7, 19, 20 | associativity of composites of random partial maps; the weighted aggregation in several bracketings; zero sets under intertwined changes; common solution sets and preserving maps; two-way and ordered evolutions; transformations of families; tolerances |
| P22 (joint labels and readings with units) | 8, 14 | joint projections of commuting matrices; selection rules; blocks of a completely reducible action; changes of units |
| P01 (states, evolution, composition and update) | 15 | partial traces; operations; updates; the criterion of entanglement |
| P05 (an action with a global period) | 4, 5 | closedness and period of the angle form; the period of the response on a circle |
| P10 (a mass reading calibrated independently) | 8 | the three readings in the square-root and the quadratic branch |
| P20 (frequencies, labels and exchange) | 14, 15 | frequencies in repeated preparation; a label with continuous values |
| P23 (the response from dense scales) | 21 | the bound between two scales; restriction and extension |
| P25, P26, P27 (statistical state; assembled statements) | 5, 15, 17 | multipliers; effects; the time average against the state of largest entropy |
| P31 (domains of integrals) | 13 | integrability of weights; the entropy of a uniform density |
| U01 to U08 (selection of dimensions; the matrix model) | 9, 10, 11 | the selection results in small dimensions; the matrix model and its inverse; lifts; the pullback |
| U24 to U27, U31 (scale actions) | 3, 10, 16, 21 | integral weights and projections; exponents and logarithms; pairings; the ratio of a reading |
| J03, J07 (records and equivalence) | 21 | ranks, readings and boundary pairs of binary records; criteria of equivalence |
| S09, S11 (the scale theory) | 10, 12 | averages against slices; the collinear family |

## R.2 Parameters, units and errors

No program uses a physical unit or a measured value. Random cases are drawn from a seeded generator, so that a run is repeatable. Where floating-point arithmetic is used, the tolerance is stated in the check.

## R.3 Reproduction

The programs, each named by the code in the first column of the table, are in the folder `computations/` of the repository of this work (see Data and code availability), with their stored outputs; one command runs every program and compares its output with the stored one.

## R.4 What is not here

The computations produce no figures and use no empirical data. No comparison with observation is made; the paper makes no empirical claim.
