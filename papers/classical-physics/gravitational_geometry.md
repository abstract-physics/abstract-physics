# Gravitation: the static geometry, free fall and the field equation

*Paper II, chapter 3.*

## 1. The static geometry as a configuration of scale

$$N=e^{-\sigma(r)},\qquad\sqrt{q_{rr}}=e^{\sigma(r)},\qquad\sigma(r)=-\tfrac12\ln A(r),\qquad A(r)=1-\frac{2m}{r} . \qquad\text{(II.03.T06)}$$

$N$ is the clock rate and $q_{rr}$ the radial entry of the spatial metric on the configuration $s=f_m(r)=2\sqrt{2m(r-2m)}$ of the model on time, space and scale, for a constant length $m>0$ and $r>2m$, over the flat spatial base $dr^2+r^2d\Omega^2$, with the coefficient $h=1$ of the scale direction and the clock $N_m(r,s)=\big(1+s^2/[4(r-2m)^2]\big)^{-1/2}$, which depends on $m$ and is part of the data. The profile $A$ is given here; section 3.3 obtains it from the field equation. The geometries for all $m>0$ form the *static family*. The reduction to a configuration (I.11.T02) gives the spatial metric $g_{ij}+h\,\partial_if\,\partial_jf$ and the clock rate $N|_f$:

$$q_{rr}=1+f_m'(r)^2=\frac{r}{r-2m}=A^{-1},\qquad N_m(r,f_m(r))^2=\frac{1}{1+f_m'(r)^2}=A .$$

On the configuration $s=0$ of the same data the clock rate is $1$ and the spatial metric is flat, $\sigma=0$. The flat reference of the kinematic branch and the static gravitational family are thus two configurations of one geometry (II.03.T08): the second has the clock rate and the radial length factor of the first multiplied by $e^{-\sigma(r)}$ and $e^{\sigma(r)}$, a reciprocal block of the form of II.02.T06 with a parameter that depends on the place, acting on this pair and not on the two readings. It keeps the product $N\sqrt{q_{rr}}=1$ and changes the interval from $c_*^2dt^2-dr^2$ to $c_*^2A\,dt^2-A^{-1}dr^2$. On each configuration the reciprocal action on the two local readings $c_*N\,dt\pm\sqrt{q_{rr}}\,dr$ preserves the interval (II.03.T07). The curvature is that of the resulting metric and is not a further datum.

## 2. Free fall in a clock rate that varies with place

In this section space is flat and only the clock rate varies with the place. Let the energy reading of a body be $H=N(\mathbf x)\,\varepsilon(\mathbf p)$ with the local reading $\varepsilon$, $\varepsilon^2=c_*^2|\mathbf p|^2+\varepsilon_0^2$, one clock rate $N>0$ multiplying the whole local reading of every body, and let the canonical equations $\dot x_i=\partial H/\partial p_i$, $\dot p_i=-\partial H/\partial x_i$ (chapter 4) hold; both are premises. With $c_2=c_*^2$ and $v_i=\dot x_i$, for $N$ independent of time and $\varepsilon\ne0$ (II.03.T02),

$$\dot v_i=-c_2N\,\partial_iN+\frac{2\,v_i\,(\mathbf v\cdot\nabla N)}{N} .$$

The canonical equations are $\dot x_i=Nc_2p_i/\varepsilon$ and $\dot p_i=-\varepsilon\,\partial_iN$. Since $N\varepsilon$ is constant along the motion, $\dot\varepsilon/\varepsilon=-\dot N/N$ with $\dot N=\mathbf v\cdot\nabla N$; the rates of $N$ and of $1/\varepsilon$ in $v_i$ therefore each give $v_i\dot N/N$, whence the factor two. The rate of place satisfies $|\mathbf v|\le c_*N$, a bound that varies with the place. The rest reading $\varepsilon_0$ does not occur: bodies of one kinematic family, with one constant $c_*$, at the same place with the same $\mathbf v$ have the same acceleration. No force is added; the acceleration is a consequence of the dependence of the energy reading on place. With $N=1+\Phi/c_2$ the acceleration at rest is $-\partial_i\Phi$ to first order in the amplitude of $\Phi$ and its derivatives (II.03.T03).

The motions are the geodesics of $c_*^2N^2dt^2-|d\mathbf x|^2$, not those of the static geometry of section 3.1, in which the radial length changes too. For $N^2=A$ the two laws of motion agree in the acceleration at rest to first order in $m/r$ (Appendix M.8). For orbits the static geometry is used (II.05.C01), and for light also, in the comparison with observations (Appendix O).

## 3. The field equation

Let $g$ be a metric of class $C^3$ with one direction of time, and hence with null directions, and with its torsion-free metric connection. Let the null source law hold, $\mathrm{Ric}(k,k)=\kappa_{\rm g}\,T(k,k)$ for every null direction $k$ at every point, with $T$ symmetric and differentiable and $\kappa_{\rm g}\ne0$ constant, and let the source be conserved, $\nabla\!\cdot T=0$; both are inputs. Then on a connected region (II.03.C01)

$$\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda\,g=\kappa_{\rm g}\,T .$$

The null source law holds exactly when $\mathrm{Ric}-\kappa_{\rm g}T=f\,g$ for a function $f$ (II.03.T01); the divergence, with the contracted Bianchi identity $\nabla_e\mathrm{Scal}=2\,\nabla^aR_{ae}$ (II.03.T05), gives

$$\kappa_{\rm g}\,\nabla\!\cdot T=-\tfrac12\,d\,(2f-\mathrm{Scal}) ,$$

so that $2f-\mathrm{Scal}$ is one constant, written $-2\Lambda$, which the argument does not fix. Where $T$ and $\Lambda$ vanish, the equation gives within the family $ds^2=c_*^2A\,dt^2-A^{-1}dr^2-r^2d\Omega^2$ two conditions, $A''/2+A'/r=0$, which is the flux law that II.03.C04 takes as a premise, hence $A=C_0+C_1/r$, and $1-(Ar)'=0$, hence $C_0=1$; the selection $C_1=-2m<0$ is the profile of section 3.1 (II.03.C04); the curvature does not vanish there, its quadratic (Kretschmann) invariant being $48m^2/r^6$. A body on a geodesic in a plane through the centre, with $y=1/r$ as a function of the angle $\varphi$ and the constant $j=r^2\,d\varphi/d\ell\ne0$ (written $h$ in Appendix A.5), $\ell=c_*\tau$ being its proper time $\tau$ read as a length, obeys $d^2y/d\varphi^2+y=m/j^2+3my^2$, and the pericentre of a bound orbit of eccentricity between zero and one advances in each revolution by $6\pi m/p$, $p=j^2/m$, to first order in $m/p$ (II.05.C01); geodesic motion of a test body is a premise of this result.

Appendix A.3 holds the proofs, the full conditions, the readings of energy at two places (II.03.T04), free fall as an instance of the first principle (II.03.P01), the motion of a pressureless source (II.03.C02) and a route to the null source law from local horizons, to leading order (II.03.C03).
