# The force on a charge and the momentum of the field

*Paper II, chapter 7.*

## 1. The force from the coupling term

$$\frac{d}{dt}\frac{\partial L_m}{\partial\dot{\mathbf r}}-\frac{\partial L_m}{\partial\mathbf r}=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big) . \qquad\text{(II.07.T01)}$$

A particle of charge $q$ at the place $\mathbf r(t)$ has a Lagrangian $L_m(\mathbf r,\dot{\mathbf r})$ of its own, which the coupling does not fix; for $L_m=\tfrac12m|\dot{\mathbf r}|^2$ the left side is $m\ddot{\mathbf r}$. The fields are those of II.06.C01, of class $C^1$ at the place of the particle, its own field excluded.

The equation is the Euler–Lagrange equation (II.04.T02) of $L_m+L_{\rm int}$, where the source term of the field functional is realized for a particle, $\rho=q\,\delta(\mathbf x-\mathbf r)$, $\mathbf C=q\,\dot{\mathbf r}\,\delta(\mathbf x-\mathbf r)$, $\mathbf M=0$, with $\Phi=\gamma\psi$ and $\mathbf A_s=\gamma\mathbf a$:

$$L_{\rm int}=q\big(\mathbf A_s(\mathbf r,t)\cdot\dot{\mathbf r}-\Phi(\mathbf r,t)\big),$$

$$\frac{\partial L_{\rm int}}{\partial r_i}-\frac{d}{dt}\frac{\partial L_{\rm int}}{\partial\dot r_i}=q\big[-\partial_i\Phi-\partial_tA_{s,i}+\dot r_j(\partial_iA_{s,j}-\partial_jA_{s,i})\big]=q\big(\mathbf E+\dot{\mathbf r}\times\mathbf B\big)_i .$$

The term of the functional that introduces the source data into the field equations also gives the force on the matter: one coupling term has both consequences. The rate $\dot{\mathbf r}$ enters the coupling only as the reading of the transport of the particle in the source data. The part $q\,\dot{\mathbf r}\times\mathbf B$ does no work (II.07.T02).

## 2. Momentum and stress of the field

On solutions of the four field equations with constant coefficients and $\mathbf M=0$ (II.07.T03),

$$\partial_tg_i-\partial_jT_{ij}=-\big(\rho\,\mathbf E+\mathbf C\times\mathbf B\big)_i ,\qquad\mathbf g=\epsilon_s\,\mathbf E\times\mathbf B,$$

with the stress $T_{ij}=\epsilon_s\big(E_iE_j-\tfrac12\delta_{ij}|\mathbf E|^2\big)+\kappa^{-1}\big(B_iB_j-\tfrac12\delta_{ij}|\mathbf B|^2\big)$. The momentum density and the stress are a choice: adding to both a pair that cancels in the balance changes the split, not the exchange term.

## 3. Charges and field together

The energy and the momentum that the field loses in the exchange terms are gained by the charges. For charges of a fixed extended shape that obey $\dot{\mathbf p}_a=q_a(\mathbf E+\dot{\mathbf r}_a\times\mathbf B)$ in the fields averaged over their shape, with energies $K_a(\mathbf p_a)$ and rates $\dot{\mathbf r}_a=\partial K_a/\partial\mathbf p_a$, let the fields solve the four equations with these charges as sources, constant coefficients and $\mathbf M=0$. Then, in a fixed region $\Omega$ and during a time in which the support of each charge stays wholly inside or wholly outside it, with the kinetic momenta $\mathbf p_a$ and the sums over the charges inside (II.07.T04),

$$\frac{d}{dt}\Big[\int_\Omega u\,dV+\sum_aK_a\Big]=-\int_{\partial\Omega}\mathbf P\cdot\mathbf n\,dS,\qquad\frac{d}{dt}\Big[\int_\Omega g_i\,dV+\sum_ap_{a,i}\Big]=\int_{\partial\Omega}T_{ij}n_j\,dS ,$$

with $u$ and $\mathbf P$ the energy density and flux of II.06.T06. The source data of the charges obey continuity identically, and the balance holds for any $K(\mathbf p)$: it does not depend on the law of inertia of the matter. The restriction to extended charges is needed, because the field energy of a Gaussian charge of standard deviation $w$ at rest, for uniform $\rho_s$, $\gamma^2q^2/(8\pi^{3/2}\rho_sw)$, is unbounded as $w\to0$ (II.07.X01).

Appendix A.7 holds the proofs, the full conditions, the balances for a charged wave (II.07.C01) and in a background of deformation (II.07.C02), and the conditions for a closed system (II.07.P01).
