# The equations of both sides

The chapters of this paper cite statements of Papers I to III by their identifiers. So that the argument of this paper can be followed on its own, the equations most often used are collected here, each in the form given in the paper named and with its conditions. Nothing in this section is new, and nothing is proved here.

## E.1 Motion in a background of clock rates (chapters 1, 3, 5, 6)

For a body with local energy reading $\varepsilon$ at a place where the clock rate is $N$, under the premises G1 and G2 of the gravitational chapter of Paper II (the space is flat and only the clock rate depends on the place; the energy of the body is $N\varepsilon$ with $N>0$, and $\varepsilon^2=E_0^2+c_2|\mathbf p|^2$ on the positive branch; the canonical equations), the equations of motion are $\dot x_i=Nc_2p_i/\varepsilon$ and $\dot p_i=-\varepsilon\,\partial_iN$, with $c_2=c_*^2$. The acceleration at rest, the limit of small rates of place (II.03.T02 (2)), is $-c_2N\,\partial_iN$; for a body in motion, with $N$ independent of time,

$$\dot v_i=-c_2N\,\partial_iN+\frac{2\,v_i\,(\mathbf v\cdot\nabla N)}{N};$$

two bodies with the same constant $c_*$ and different rest readings, at the same place with the same $\mathbf v$, have the same acceleration (II.03.T02).

## E.2 The law of time and frequency (chapter 3)

For one process in two descriptions related by the kinematic family with parameter $\zeta$, the relation $dt_2/\omega_2=dt_1/\omega_1$ holds for every direction of comparison and $\zeta\ne0$ exactly when $k=\omega u/c_*^2$, with $u$ the rate of place of the process; the ratios are meant where both frequencies and both increments of time are not zero (II.02.C03). This law is a statement about a matched process and clock; IV.03.T07 distinguishes it from the comparison of the local frequencies at two places.

## E.3 The electromagnetic generator and its four field equations (chapters 3, 6)

The generator of deformation is a pair $(\mathbf a,\psi)$, a vector and a scalar function of place and time, with constants $\rho_s$ (inertia), $H$ (stiffness) and $\gamma$ (conversion). Put $\mathbf X=\partial_t\mathbf a+\nabla\psi$, $\mathbf Y=\nabla\times\mathbf a$, $\mathbf E=-\gamma\mathbf X$, $\mathbf B=\gamma\mathbf Y$, $\epsilon_s=\rho_s/\gamma^2$, $\kappa=\gamma^2/H$. With the source data of Paper II, chapter 6, the given functions $\rho$, $\mathbf C$, $\mathbf M$ that enter the action through $\gamma(-\rho\psi+\mathbf C\cdot\mathbf a+\mathbf M\cdot(\nabla\times\mathbf a))$, and $\mathbf J_{\rm eff}=\mathbf C+\nabla\times\mathbf M$, the first variation of the action is

$$\delta\mathcal S_{\rm EM}=\int\Big(\big[-\rho_s\nabla\cdot\mathbf X-\gamma\rho\big]\delta\psi+\big[-\rho_s\partial_t\mathbf X-H\nabla\times\mathbf Y+\gamma\,\mathbf J_{\rm eff}\big]\cdot\delta\mathbf a\Big)dV\,dt$$

(II.06.T04). The variations are those whose boundary terms vanish. For a stationary pair

$$\nabla\cdot\mathbf E=\rho/\epsilon_s,\qquad\nabla\cdot\mathbf B=0,\qquad\nabla\times\mathbf E=-\partial_t\mathbf B,\qquad\nabla\times\mathbf B=\kappa\,\mathbf J_{\rm eff}+\epsilon_s\kappa\,\partial_t\mathbf E$$

(II.06.C01). The second and third are identities of the representation; the first and fourth are conditions of stationarity. The equations relate a field to source data. The wave rate is $c_{\rm EM}=\sqrt{H/\rho_s}$.

## E.4 The coupled model of field, scalar and matter (chapter 6)

Let $\rho_s$ and $H$ depend on place and time only through a scalar $\sigma$ of deformation, of class $C^2$, which is held fixed when the functional is varied in $\mathbf a$ and $\psi$, and put $R_\sigma=\tfrac12(\partial_\sigma\rho_s)|\mathbf X|^2-\tfrac12(\partial_\sigma H)|\mathbf Y|^2$. The equation for the scalar is $-K_s\nabla^2\sigma=g_m\rho_m+R_\sigma$, with $K_s>0$ a constant stiffness, $\rho_m$ a given density of matter and $g_m$ its coupling. With $u$, $\mathbf P$ the density and flux of field energy, $\mathbf g$, $T_{ij}$ the density of field momentum and the stress, $u_\sigma=\tfrac{K_s}2|\nabla\sigma|^2$, $\mathbf P_\sigma=-K_s\partial_t\sigma\nabla\sigma$, $S_{ij}=K_s(\partial_i\sigma\partial_j\sigma-\tfrac12\delta_{ij}|\nabla\sigma|^2)$ and $\mathbf M=0$:

$$\begin{aligned}\partial_t(u+u_\sigma)+\nabla\cdot(\mathbf P+\mathbf P_\sigma)&=-\mathbf C\cdot\mathbf E+g_m\rho_m\partial_t\sigma,\\ \partial_tg_i-\partial_j(T_{ij}-S_{ij})&=-(\rho\mathbf E+\mathbf C\times\mathbf B)_i-g_m\rho_m\partial_i\sigma.\end{aligned}$$

(II.07.C02). These are the balances that IV.06.T04 states in words. The treatment of moving matter is a further step.

## E.5 The horizon route (chapter 5)

Let $\mathrm{Ric}$ and $T$ stand for the values of $\mathrm{Ric}(k,k)$ and $T(k,k)$, constant on a segment $-\ell\le\lambda\le0$ of a pencil of null generators, and put $\delta Q=-a\int_{-\ell}^0\lambda\,T\,d\lambda$, $\delta S=-\eta\int_{-\ell}^0\lambda\,\mathrm{Ric}\,d\lambda$. If $\delta Q=\frac a{2\pi}\delta S$ with $a,\ell,\eta\ne0$, then $\mathrm{Ric}=\frac{2\pi}\eta T$: the null source law (II.03.C03). There are five inputs: a geometry with local horizons; entropy proportional to area with coefficient $\eta$; local equilibrium; the identification of the heat flux; a temperature $a/2\pi$ on local horizons. The law is proved to leading order in the length of the segment; no control of the remainder is proved.

## E.6 Modes and the two-mode model (chapters 3, 4, 7, 9)

On the space with basis $|n\rangle$, $n=0,1,2,\dots$: $a|n\rangle=\sqrt n\,|n-1\rangle$, $a^\dagger|n\rangle=\sqrt{n+1}\,|n+1\rangle$, so $[a,a^\dagger]=1$ and $a^\dagger a|n\rangle=n|n\rangle$, on vectors with finitely many non-zero components; for finitely many modes $[a_i,a_j^\dagger]=\delta_{ij}$, $[a_i,a_j]=0$ (III.05.T05).

The two-mode model is $H=\epsilon_1N_1+\epsilon_2N_2+gN_1N_2$, with $N_j=a_j^\dagger a_j$, $\theta=t/\hbar$ and the state without quanta as preparation. Then $a_1(t)=e^{-i\theta(\epsilon_1+gN_2)}a_1$; by the direct route $\langle a_j(t)a_j^\dagger\rangle=e^{-i\theta\epsilon_j}$ and $\langle(a_1a_2)(t)\,a_2^\dagger a_1^\dagger\rangle=e^{-i\theta(\epsilon_1+\epsilon_2+g)}$; the sums over the spectrum give the same values (III.10.T01).

## E.7 Operations that keep the identity (chapter 4)

For $\Phi(\rho)=\sum_iK_i\rho K_i^\dagger$ with $\sum_iK_i^\dagger K_i=1$: if also $\sum_iK_iK_i^\dagger=1$, then $S(\Phi(\rho))\ge S(\rho)$ for every state; conversely, in finite dimension and for an operation of a space to itself, an operation that preserves the trace and lowers the entropy of no state preserves the identity (III.09.T02). (A remark that is not part of III.09.T02: in infinite dimension the converse fails, as the one-sided shift shows.)

## E.8 The Gaussian aggregation (chapter 7)

The weight is $e^{-kx^2/2}$ and $y=1/k$. Under the aggregation $T_s$, which composes, $T_uT_s=T_{s+u}$, the parameter obeys $y'=2cy+2D$ with $D\ge0$, solved by $y\mapsto e^{2cs}y+\tfrac Dc(e^{2cs}-1)$ for $c\ne0$ and $y+2Ds$ for $c=0$. The aggregation acts on a function $f$ of one real variable by $f\mapsto\mathbb E\,f(e^{-cs}x+\sqrt v\,Z)$, $\mathbb E$ the mean over $Z$, with $v=\tfrac Dc(1-e^{-2cs})$ ($v=2Ds$ for $c=0$) and $Z$ a standard Gaussian variable.

## E.9 The loss of a placed tensor (chapter 8)

From a preprint cited and not verified (I.21.K01): for a non-zero tensor with algebraic-integer entries whose indices are placed at points of the plane, and with the geometric and the local value in the sense defined there, the *loss* $L(\lambda)$ at a positive scale $\lambda$ is the difference between a geometric value of the tensor and its local value at a prime at that scale, a function on the samples of the support. The hypotheses used are: (H1) $L\ge0$ and non-decreasing in the scale; (H2) $L(\lambda)/\lambda$ non-increasing; (H3) $\int L(\lambda)\le\lambda h$, with $h$ a constant of the tensor and the integral over the samples. Then for $0<a<b$

$$0\le L(b)-L(a)\le\frac{b-a}a\,L(a)\ \text{ at every sample},\qquad\int|L(b)-L(a)|\le(b-a)\,h$$

(I.21.C02). The bounds are derived in Paper I and are not in the preprint.

## E.10 The two geometric premises, the bound for commuting readings, the screen route (chapters 3, 5)

*The premises of the gravitational chapter of Paper II.* (G3) the null source law: $\mathrm{Ric}(k,k)=\kappa\,T(k,k)$ for every null direction $k$ at every point, with $T$ symmetric and $\kappa$ a non-zero constant; (G4) conservation of the source: $\nabla\!\cdot T=0$. Under them $\mathrm{Ric}-\kappa T=f\,g$ and the field equation with one constant on each connected component follows (II.03.C01).

*The bound for commuting readings.* Let $A_i$, $B_j$ be self-adjoint with $A_i^2=B_j^2=1$ and $A_iB_j=B_jA_i$, and $C=A_1(B_1+B_2)+A_2(B_1-B_2)$. Then $C^2=4-[A_1,A_2][B_1,B_2]$; if the $A_i$ commute every state has $|\varphi(C)|\le2$; and for two systems of two components there are such $A_i$, $B_j$ and a state with $\varphi(C)=14/5$ (III.04.T05).

*The screen route.* Its three inputs are a number of degrees of freedom $4\pi r^2c^3/G\hbar$ on a sphere of radius $r$, equipartition of the energy $Mc^2$ over them, which gives a temperature with $k_BT=G\hbar M/2\pi r^2c$, and a gradient of entropy $2\pi k_Bmc/\hbar$ for a body of mass $m$; the product $T\,dS/dx$ of this temperature and this gradient is $GMm/r^2$ (IV.05.X01).

## E.11 The one geometry and its two configurations (chapter 1)

The geometry on time, space and scale has the measures $d\tau=N\,dt$ and $d\Sigma^2=g_{ij}dx^idx^j+h\,ds^2$, here with the flat spatial base $g=dr^2+r^2d\Omega^2$, $h=1$ and, for a fixed $m>0$ and $r>2m$, the clock

$$N_m(r,s)=\Big(1+\frac{s^2}{4(r-2m)^2}\Big)^{-1/2}.$$

On a configuration $s=f$ the clock rate is $N_f=N_m|_{s=f}$ and the spatial form is $q_f=g+h\,\nabla f\,\nabla f^{\mathsf T}$ (I.11.T02). The two configurations are $f=0$, with $N_f=1$ and $q_f=g$, and $f_m(r)=2\sqrt{2m(r-2m)}$, for which $f_m'^2=2m/(r-2m)$ and therefore, with $A=1-2m/r$,

$$N_f^2=A,\qquad q_f=A^{-1}dr^2+r^2d\Omega^2,\qquad N_f\sqrt{q_{rr}}=1$$

(II.03.T06). The clock $N_m$ is part of the data of the geometry; the law that selects the configuration is not derived.

## Equations cited and not written here

The following are cited but not written out: the first-order static scalar equation in the normalization of Paper II, the first-order equation with its connection terms on the static family (III.06.C05), and the field Hamiltonian and effective coupling of map 4 of IV.02.T06. For these the reader needs Papers II and III.
