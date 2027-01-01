# Reciprocal transformations and the field equation

*Paper I, chapter 12.*

## 1. The invariant interval

$$c_*^2\,dt'^2-dx'^2=c_*^2\,dt^2-dx^2 . \qquad\text{(I.12.T02)}$$

$(dt,dx)$ and $(dt',dx')$ are the increments between two events in two descriptions, joined by a collinear map $J$, and $c_*$ is the characteristic constant of the family of these maps, in its hyperbolic branch. The form of the family follows from two choices: reciprocity, by which $J^{-1}$ is $J$ with the signs of $dx$ and $dx'$ reversed, and closure under composition. On the branch through the identity reciprocity gives $\det J=1$ and equal diagonal entries; closure, where some member has $c\neq0$, gives one constant $K$ for all members (I.12.C01):

$$J=\begin{pmatrix}a&Kc\\c&a\end{pmatrix},\qquad a^2-Kc^2=1 .$$

The generator of a differentiable one-parameter group of such maps is $B=\begin{pmatrix}0&p\\q&0\end{pmatrix}$, with $B^2=pq\,I$ (I.12.T01). The sign of $pq$ is a datum; for $p,q>0$ the branch is hyperbolic (I.12.C02), with $K=1/c_*^2$ and $J(\eta)=\exp(\eta B/\sqrt{pq})$:

$$J(\eta)=\begin{pmatrix}\cosh\eta&\sinh\eta/c_*\\c_*\sinh\eta&\cosh\eta\end{pmatrix},\qquad c_*=\sqrt{q/p},\qquad J(\eta_2)J(\eta_1)=J(\eta_1+\eta_2) .$$

These are the Lorentz transformations along one direction, with $c_*$ in the place of the speed of light. They read $c_*dt'\pm dx'=e^{\pm\eta}(c_*dt\pm dx)$, and the same family is obtained from a change of scale that acts on two directions of opposite weight (II.02.T06). The constant belongs to its family: closure selects no value, and it is not asserted that two families of actions share one.

The dual vector $(\omega,-k)$ of frequency and wave number transforms by the inverse transpose, so that the phase $\omega\,dt-k\,dx$ and $\omega^2-c_*^2k^2$ are kept as well. No velocity is taken as basic. The ratio of a time reading to a frequency reading of one process is conserved, $dt_2/\omega_2=dt_1/\omega_1$, for frequencies that are not zero and a parameter $\eta\neq0$, exactly for matched processes, $k=\omega u/c_*^2$ with $u$ the rate of place of the process (I.12.C03); in space the condition is $\mathbf k=\omega\mathbf u/c_*^2$, and the ratio is conserved for every unit vector as the direction of comparison (Appendix M.9).

## 2. The field equation of the effective geometry

$$R_{ab}-\tfrac12R\,g_{ab}+\Lambda\,g_{ab}=\kappa\,T_{ab} . \qquad\text{(I.12.C04)}$$

The effective geometry is chosen as a metric $g_{ab}$ with its torsion-free metric connection (I.12.D01). On a configuration of scale that does not change in time it is formed, again by choice, from the clock rate and the spatial metric of chapter 10, $g_{ab}\,dx^adx^b=(g_{\rm eff})_{ij}\,dx^idx^j-c_*^2N_{\rm eff}^2\,dt^2$, with the sign opposite to that of the interval of section 12.1, so that $g_{ab}u^au^b<0$ along a history. Here $R_{ab}$ is its Ricci tensor and $R$ the scalar curvature, $T_{ab}$ a symmetric differentiable tensor, the source, and $\kappa$ a non-zero constant, written $\kappa_{\rm g}$ in the table of basic equations and in Paper II. The equation rests on two inputs: the null source law, $R_{ab}-\kappa T_{ab}=f\,g_{ab}$ for a function $f$ (I.12.I01), which for a metric with one temporal direction is the same as $R_{ab}k^ak^b=\kappa\,T_{ab}k^ak^b$ for every null direction $k$ (II.03.T01), and conservation of the source, $\nabla^aT_{ab}=0$ (I.12.I02). A route to the first from horizons, under further conditions, is in Paper II (II.03.C03). With the contracted identity $\nabla_eR=2\nabla^aR_{ae}$ (I.12.T04), which holds for a metric of class $C^3$, the divergence of the source law gives

$$\nabla^aT_{ab}=0\iff\nabla_b\,(2f-R)=0 ,$$

and on a connected region $2f-R$ is one constant, written $-2\Lambda$. The equation has the form of Einstein's equation with a cosmological constant. Either conservation or the constancy of $\Lambda$ may be assumed, and the other follows; the theory assumes conservation.

## 3. Motion of a pressureless source

For $T^{ab}=\mu u^au^b$ with differentiable $\mu$, $u$ and $g(u,u)=-1$, conservation holds exactly when (I.12.C05)

$$\nabla_a(\mu u^a)=0,\qquad\mu\,a^b=0 ,$$

with $a$ the acceleration of $u$: where the density is not zero the lines of $u$ are geodesics. This follows from conservation alone. As an interpretation, no gravitational force appears: the motion is that of the source in the effective geometry, and in the theory gravitation is treated as a phenomenon of the deformation of time and space, not as an independent force.

Appendix A.12 gives the proofs with their conditions, the shear and the circular branch of the generator, and the composition of transports between frames (I.12.T03).
