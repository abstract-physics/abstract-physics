# Appendix O: comparison with observations

This appendix compares equations of the paper with classical measurements on electrons, atoms, radiation and pairs of photons. The comparisons are secondary to the theory: no statement of the chapters rests on them, and no equation was changed to fit a value. The computed value follows from the statement named and from constants that are measured; which constants are calibrated is said in section O.1. The error is one standard error as the source gives it, except in the row on scattering, where it is a probable error. Where the equation used has the form of one of established physics, that theory gives the same number, and the agreement does not decide between the two.

## O.1 Constants that are calibrated

The action constant is $a=\hbar$, with $b=\hbar^2/2m$ (III.02.C01), and $c_*$ is the measured rate of light. The mass of the electron, the Rydberg constant, the constant of fine structure and the ratio of the masses of proton and electron are the recommended values of NIST (2022). No constant is adjusted to the measurements of the table, except that the Rydberg constant is itself determined from spectra of hydrogen: the two rows on hydrogen are therefore a comparison of the form of the levels, not of their common scale.

## O.2 The comparisons

<!-- caption: Equations of the paper and classical observations -->
| Observation | Statement | Computed | Measured | Result |
|---|---|---|---|---|
| electrons of $54$ eV reflected by a crystal of nickel, maximum at $50^\circ$ | III.02.T02: $\mathbf p=a\mathbf k$ | wavelength $1.669\cdot10^{-10}$ m | $1.647\cdot10^{-10}$ m, that is $2.15\cdot10^{-10}$ m times $\sin50^\circ$ (Davisson and Germer (1927)) | agrees to $1.3\,\%$ |
| frequency 1S–2S of hydrogen, wave equation | III.02.C01 with the potential of a point charge | $2.466038\cdot10^{15}$ Hz | $2.466061413187018(11)\cdot10^{15}$ Hz (Matveev et al. (2013)) | agrees to $9\cdot10^{-6}$ |
| the same, first-order equation | III.06.C02 with the covariant derivative of F4 for that potential (the equation of Dirac (1928); not derived in the paper) | $2.4660685\cdot10^{15}$ Hz | the same | agrees to $3\cdot10^{-6}$; the rest is discussed below |
| X-rays scattered by electrons at $45^\circ$, $90^\circ$, $135^\circ$ | balance of $(\omega,\mathbf k)$ on the square-root branch, III.06.C01, for an electron at rest before | shift of the wavelength $0.0071$, $0.0243$, $0.0414$ in $10^{-10}$ m | the law $(h/mc)(1-\cos\vartheta)$ confirmed at the three angles, with a probable error of about $0.001$ (Compton (1923)) | agrees |
| total radiation of a black body, constant of the fourth power of the temperature | III.08.C01 for free modes with two polarizations and $\omega=c_*\lvert\mathbf k\rvert$ | $5.67037\cdot10^{-8}$ W m$^{-2}$ K$^{-4}$ | $(5.66967\pm0.00076)\cdot10^{-8}$ W m$^{-2}$ K$^{-4}$ (Quinn and Martin (1985)) | agrees |
| correlations of the polarizations of two photons | III.04.T05 | $2\sqrt2$ for perfect analysers; $2.70\pm0.05$ for those used, as computed in the source | $2.697\pm0.015$ (Aspect et al. (1982)) | agrees; see below |

*The potential of a point charge* is unbounded and lies outside condition W3. For the wave equation the self-adjointness that the levels need is that of the known extension named in chapter 2 after III.02.C02; for the first-order equation with this potential it is a separate known result, which is not used elsewhere in the paper. The levels of both equations are the known ones and are not derived again here. The finite mass of the nucleus is taken into account by the reduced mass.

*Further inputs.* In the row on scattering, III.06.C01 gives the relation of $\omega$ and $\mathbf k$ on the branch, in units with $c_*=1$; with $c_*$ written it is $\omega^2=c_*^2(\mu^2+\lvert\mathbf k\rvert^2)$, where $\mu=mc_*/a$ is the frequency at rest divided by $c_*$ (I.08.C01); that the sums of $\omega$ and of $\mathbf k$ of the mode of light and of the mode of the electron are the same before and after, that the mode of light has $\mu=0$, and that the electron is free, with $\mathbf k=0$ before the scattering and the same $\mu$ after it, are premises of the comparison. They give the shift $(2\pi a/mc_*)(1-\cos\vartheta)$, with $2\pi a=h$. In the row on radiation the density of the modes and the factor $c_*/4$ of the flux are computed in program O02 and are not part of III.08.C01.

*Correlations of two photons.* The measured value agrees with the computed one; the bound $2$ of a commuting description is exceeded by $46$ standard errors, for the detected pairs and on the assumption of the source that they represent all pairs.

*Two polarizations.* That the free modes of light have two polarizations is the property of the plane waves of II.06.C02 in Paper II; that they are bosonic modes without interaction and with chemical potential zero is an input.

## O.3 A difference, and its reason

The first-order equation gives for 1S–2S a value that is too high by $7.1\cdot10^9$ Hz, and it gives one level where the states 2S and 2P with total label one half are measured to lie apart by $1.0578\cdot10^9$ Hz (Lundeen and Pipkin (1981)). Both differences are far larger than the errors. The reason lies in what the equation contains: the charge of the nucleus enters as a given potential, and the electromagnetic field has no modes of its own that interact with the electron. In the literature the differences are accounted for by the interaction of the electron with the modes of that field, together with small terms of the motion and the size of the nucleus. The quantum states of the modes of the free electromagnetic field, with a prescribed source, are treated in Paper IV, chapter 3; the interaction of these modes with a charged wave that responds is not constructed in the series. The differences thus belong to a part that is not constructed; they do not contradict a statement of the paper.

## O.4 What is not compared

The magnetic moment of the electron beyond its first-order value and the shift of the levels just named need the interaction with a quantized electromagnetic field. The program is O02 (Appendix R).
