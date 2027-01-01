# The deformation theory and its scale-dependent form

*The two theories whose core forms chapters 10 to 12 use.*

## The spacetime deformation theory (SDGT)

**What it describes.** Spacetime Deformation Geometry Theory (SDGT) describes classical quantities of time and space as *deformations* relative to a baseline: a ratio of two readings of time, and a map of spatial increments. It does not start from a metric of spacetime, from a velocity, from a curvature, or from the invariance of a speed. Velocity, curvature, and invariance of the speed of light are not used as common fundamental premises.

**Its core forms**, in the standard set retained for all its branches:

$$\mathfrak Z=(\mathcal T,\mathcal K,\ldots),\qquad\mathfrak Z_{\rm particle}=(\omega,\mathbf k,\mathbf S,q,\ldots).$$

$$\frac{dt}{\omega}=\frac{dt_0}{\omega_0},\qquad J_t=\frac{dt}{dt_0},\qquad\mathbf F=\mathbf I+\mathbf D.$$

$$\mathbf Q=\mathcal Q(\mathfrak Z;\mathbf D,J_t,\ldots),\qquad\delta\mathcal S=0.$$

**Reading of the symbols.**

- $\mathfrak Z$ is the list of *state descriptors*: temporal and spatial spectral structures, and for a particle its frequency $\omega$, wave number $\mathbf k$, and labels such as $\mathbf S$ and $q$. Frequency and wave number are the basic parameters.
- $dt/\omega=dt_0/\omega_0$ is the *temporal law*: for a process and its matched baseline, the increment of time divided by the characteristic frequency is the same. We call it a candidate conservation law of temporal deformation, for matched processes with an independently identified positive frequency; it is not a claim about every measured frequency. Here $\omega$ is the frequency of the pair $(\omega,\mathbf k)$ of the process in each description, a state descriptor of the process; it is not the rate at which one oscillation is counted by two clocks. In the kinematic family the law holds exactly under the matching condition of chapter 12 (I.12.C03; II.02.C03 in Paper II). Its integrated form holds on every matched subinterval.
- $J_t=dt/dt_0$ is the *temporal deformation*; by the law, $J_t=\omega/\omega_0$.
- $\mathbf F=\mathbf I+\mathbf D$ is the *spatial deformation*: the map of spatial increments from the baseline, with $\mathbf D$ the distortion. To first order in $\mathbf D$ its symmetric part gives the change of volume and the shear, and its antisymmetric part gives a turning (for a finite deformation these are read from $\mathbf F^{\mathsf T}\mathbf F$ and the polar decomposition); where $\mathbf D$ is not a gradient the deformation is incompatible; bending and curvature are derived from $\mathbf D$.
- $\mathbf Q=\mathcal Q(\mathfrak Z;\mathbf D,J_t,\ldots)$ is the *coupling*: a response determined by the state descriptors and the deformations. This is the constitutive relation of the theory.
- $\delta\mathcal S=0$ is the *common variational tool*: the equations of a branch are the conditions of stationarity of a functional chosen for that branch.

**Branches.** Each branch — the kinematics of relative motion, gravitation, electromagnetism, quantum mechanics — keeps these forms and adds one mathematical model of its own, with its conditions. Papers II and III give the models: the collinear family for the kinematics, the energy reading with a clock rate and the null source law for gravitation, the generator functional for electromagnetism, the wave functional for quantum mechanics.

## The scale-dependent form (SSGT)

**What it adds.** The scale-dependent form, Spacetime and Scale Geometry Theory (SSGT), adds one further basic geometric dimension, *scale*, which is independent of time and of ordinary space and whose direction is orthogonal to the ordinary spatial slices of fixed scale. Its coordinate $s$ labels the scale state of a structure; size, frequency, energy, velocity and mass do not define it. A ratio of lengths is a possible reading, and a continuous additive reading of ratios is a multiple of the logarithm; but $s_2-s_1$ need not equal $\ln(\ell_2/\ell_1)$. The reading $s=\ln(r/r_*)$ of chapter 9 is one realization of the coordinate, chosen in the matrix model.

**Its six core forms:**

*C1, dimensions and structure.*
$$\mathcal M=\mathcal T\times\mathcal X\times\mathcal S,\quad Z=(t,\mathbf x,s),\quad G=G(t,\mathbf x,s).$$

*C2, measures and orthogonality.*
$$d\tau=N(t,\mathbf x,s)\,dt,\qquad d\Sigma^2=g_{ij}(t,\mathbf x,s)\,dx^idx^j+h(t,\mathbf x,s)\,ds^2,\qquad N>0,\ h>0,\ g=g^{\mathsf T}>0 .$$

*C3, transformations and correspondence across scales.*
$$Z'=\Phi(Z)=(T,\mathbf X,S),\qquad dZ'=J_5\,dZ.$$

*C4, geometry and dual spectra.*
$$(t,\mathbf x,s)\longleftrightarrow(\omega,\mathbf k,\kappa),\quad d\theta=\omega\,dt-\mathbf k\cdot d\mathbf x-\kappa\,ds=P^{\mathsf T}dZ,\qquad P'=J_5^{-\mathsf T}P.$$

*C5, scale configurations and lower-dimensional readings.*
$$s=f(t,\mathbf x),\quad\iota_f(t,\mathbf x)=(t,\mathbf x,f(t,\mathbf x)),\quad G_{\rm eff}=\iota_f^*G,\qquad G_{\rm eff}=\mathcal P_s[G].$$

*C6, action, variation and constitutive response.*
$$\mathcal G=(N,g,h),\quad\mathcal A=\mathcal A[G,\mathfrak Z,\mathcal G,\Phi,\ldots],\quad\delta\mathcal A=0,\qquad\mathbb Q=\mathcal Q(\mathfrak Z;\mathcal G,\Phi,\ldots).$$

**Reading of the symbols.**

- *C1.* There are one temporal, three spatial and one scale direction. Time and ordinary space are starting structures; a slice of fixed scale is a geometric object.
- *C2.* $d\tau$ is the reading of a designated local clock, with rate $N$. Ordinary space and the scale direction have the measures $g_{ij}dx^idx^j$ and $h\,ds^2$, with no mixed term in an adapted frame. No single metric of spacetime is required at the outset.
- *C3.* A transformation acts on the five increments by its Jacobian $J_5$; correspondences between slices compose.
- *C4.* The dual of $(t,\mathbf x,s)$ is $(\omega,\mathbf k,\kappa)$, with $\kappa$ a scale frequency; a phase-preserving correspondence acts on $P=(\omega,-\mathbf k,-\kappa)$, the vector of $d\theta=P^{\mathsf T}dZ$, by the inverse transpose, where $J_5$ is invertible.
- *C5.* A *configuration* $s=f(t,\mathbf x)$ selects a graph; the effective quantities of the lower-dimensional description are the pullback to it. A general reading $\mathcal P_s$ may be a restriction, a projection, or an aggregation over the scale; these retain different information.
- *C6.* The measures $\mathcal G$ enter an action $\mathcal A$ with its stationarity; the constitutive response is given as a relation, and as a derivative of the action where one is defined.

## How the two are related

The scale-dependent form contains the metric data and the clock rate of the deformation theory as the data read on one configuration at fixed time: restricting to a slice or pulling back to a graph gives a clock rate, an effective metric, and an effective frequency and wave number (chapters 10 and 11); from these $J_t$ and $\mathbf F^{\mathsf T}\mathbf F$ are read, and $\mathbf F$ itself up to an orthogonal factor on the left, which is a rotation when the deformations compared have positive determinant. Conversely, data of the deformation theory can be lifted to data with a scale, and the lift is not unique (I.11.T03).

For the metric data, therefore, the relation shown in this paper is a reduction with a right inverse that is not unique. That the two theories are equivalent as theories — with their dynamics — is not shown and is not claimed.

## What this paper takes from them

This paper takes only what the chapters cite: the block form of the measures (C2) as a selected class; the dual spectra and their transformation (C4); configurations and readings (C5); the temporal law in its matched form. Reciprocity and closure for relative motion are choices of chapter 12 and not core forms of either theory. The dynamics of either theory — a particular action $\mathcal S$ or $\mathcal A$ — is not used in Paper I; the particular functionals are those of Papers II and III.
