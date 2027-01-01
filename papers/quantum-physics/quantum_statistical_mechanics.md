# Gibbs states and occupation numbers

*Paper III, chapter 8.*

## 1. The state of least free energy

$$\rho_\beta=\frac{e^{-\beta H}}{Z},\qquad\mathrm{Tr}(\rho H)+T\,\mathrm{Tr}(\rho\ln\rho)\ \ge\ -T\ln Z . \qquad\text{(III.08.T01)}$$

Here $Z=\mathrm{Tr}\,e^{-\beta H}$, $\rho$ is any state, $H$ is a self-adjoint energy in finite dimension and $T=1/\beta>0$; equality holds exactly for $\rho=\rho_\beta$. That equilibrium is described by $\rho_\beta$ is an input; the inequality says that $\rho_\beta$ is the state of least free energy, and hence of largest entropy among the states with its mean energy. With the convention $0\ln0=0$, and with $p_a$, $|a\rangle$ the eigenvalues and eigenvectors of $\rho$, $E_b$, $|b\rangle$ those of $H$, $w_{ab}=|\langle a|b\rangle|^2$ and $q_b=e^{-\beta E_b}/Z$, the mean energy is $\mathrm{Tr}(\rho H)=\sum_{ab}p_aw_{ab}E_b$, and the inequality of Klein,

$$\sum_ap_a\ln p_a-\sum_{ab}p_aw_{ab}\ln q_b\ \ge\ 0 ,$$

gives the claim with $\ln q_b=-\beta E_b-\ln Z$. The state need not commute with $H$: the $w_{ab}$ are the squared overlaps of the two eigenbases, and in the classical statement (II.08.C01) $w$ is the identity.

## 2. The occupation laws of Bose and of Fermi

A mode of energy $\epsilon$ that does not interact with other modes, in which $n$ quanta have the energy $n\epsilon$, exchanges energy and quanta with a reservoir at $\beta>0$ and chemical potential $\mu$; the weights are then $e^{-\beta(H-\mu N)}$, an input of the same standing as the equilibrium state. With $x=\beta(\epsilon-\mu)$ (III.08.C01)

$$\langle N\rangle=\frac1{e^x\mp1},\qquad\mathrm{Var}\,N=\langle N\rangle\big(1\pm\langle N\rangle\big),$$

the upper signs for bosons, with $\mu<\epsilon$, and the lower for fermions, for every $\mu$. Both follow from geometric sums over the occupations; the two laws differ only in the range of the occupation, $0,1,2,\dots$ for bosons and $0,1$ for fermions (III.05.T02).

## 3. Free energy with an interaction

For $H=H_0+V$ in finite dimension, with $V\ge0$, $\beta>0$ and the mean of $V$ taken in the equilibrium state of $H_0$, the free energy $F=-T\ln Z$ lies between two bounds, with $F_0$ the free energy of $H_0$ (III.08.T06):

$$F_0\ \le\ F\ \le\ F_0+\langle V\rangle_0 .$$

Both follow from section 8.1. Since $V\ge0$, adding it lowers $\mathrm{Tr}(\rho H_0)+T\,\mathrm{Tr}(\rho\ln\rho)$ for no state $\rho$, which gives the lower bound; the equilibrium state of $H_0$, inserted in the inequality for $H$, gives the upper one. The occupation laws of section 8.2 do not carry over: in the model of two modes with a coupling $g>0$ (III.07.T02) and $\epsilon_1\ne\epsilon_2$, the quantity $\ln(1+1/n_1)-\ln(1+1/n_2)$ of the mean occupations $n_1$, $n_2$, which is $\beta(\epsilon_1-\epsilon_2)$ for free bosonic modes, differs from that value for every $\mu$ below the levels and depends on $\mu$ (III.08.X01).

Appendix A.8 gives the conditions and proofs, the relation that characterizes equilibrium (III.08.T02), free particles on the whole of space (III.08.P01) and interacting bosons on a periodic box (III.08.C03).
