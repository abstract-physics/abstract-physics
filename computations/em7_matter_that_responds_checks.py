#!/usr/bin/env python3
"""matter that responds.  The charged wave (QM (44)-(55),
its joint variation with the electromagnetic field) as the matter; its balances of number, energy
and momentum, and their sum with those of the field.  Pure Python, complex arithmetic.

Wave equation of the charged wave (QM (48)-(49)):  i a D_t psi = -b D^2 psi + V0 psi,
    D_t = d_t + (i q / a) Phi,   D = grad - (i q / a) A,   E = -grad Phi - d_t A,  B = curl A.
For an ARBITRARY psi (not a solution) put  W = i a D_t psi + b D^2 psi - V0 psi  (W = 0 on solutions).
With n = |psi|^2, j = (2b/a) Im(psi* D psi), rho = q n, C = q j:

P1  number:    d_t n + div j = (2/a) Im(psi* W)
P2  energy:    u_m = b |D psi|^2 + V0 n,  S_m = -2b Re((D_t psi)* D psi):
               d_t u_m + div S_m = C.E + n d_t V0 - 2 Re((D_t psi)* W)
P3  momentum:  g_m = a Im(psi* D psi),  T_ij = 2b Re((D_i psi)* D_j psi) - delta_ij (b/2) Laplace n:
               d_t g_m,i + d_j T_ij = (rho E + C x B)_i - n d_i V0 + 2 Re(W* D_i psi) - d_i Re(psi* W)
P4  moment of momentum about the origin: d_t (x x g_m) + div (x x T_m) = x x (right side of P3);
    the stress T_m is symmetric, so no torque density is left over.
So on solutions: the number is conserved; the wave gains energy at the rate C.E and momentum at the
rate rho E + C x B (and -n grad V0 from the given potential) - exactly what the field loses
(EM (69)).  Field and wave together conserve energy and momentum when V0 does not
depend on time or place.
Each identity is tested for a wave, potentials and V0 without symmetry, at one point; the wrong
variant reverses the sign of the term with the field.
"""
import cmath, math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
R3 = range(3)
def eps(i, j, k): return ((i - j) * (j - k) * (k - i)) / 2
a_, b_, q_ = 1.3, 0.8, 0.7
class Field:                      # real field: constant plus sines, exact derivatives.  X = (t, x, y, z)
    def __init__(self, c0, terms): self.c0 = c0; self.terms = terms
    def d(self, X, idx=()):
        s = self.c0 if not idx else 0.0
        for amp, k, ph in self.terms:
            c = amp
            for m in idx: c *= k[m]
            s += c * math.sin(sum(k[m] * X[m] for m in range(4)) + ph + 0.5 * math.pi * len(idx))
        return s
Phi = Field(0.2, [(0.4, [0.6, 0.9, -0.3, 0.5], 0.3)])
A = [Field(0.0, [(0.3, [-0.5, 0.2, 0.8, 0.4], 1.0)]), Field(0.1, [(0.25, [0.7, -0.6, 0.1, 0.9], 0.2)]), Field(0.0, [(0.35, [0.3, 0.5, 0.7, -0.2], 1.7)])]
V0 = Field(0.5, [(0.2, [0.4, 0.3, 0.6, -0.5], 0.8)])
waves = [(0.9 + 0.2j, [-1.1, 0.7, 0.3, -0.4]), (0.4 - 0.5j, [0.6, -0.5, 0.8, 0.2]), (0.3 + 0.3j, [-0.3, 0.2, -0.6, 0.9])]   # psi = sum c exp(i k.X)
def psi(X, idx=()):
    s = 0j
    for c, k in waves:
        f = c
        for m in idx: f *= 1j * k[m]
        s += f * cmath.exp(1j * sum(k[m] * X[m] for m in range(4)))
    return s
def Dt(X): return psi(X, (0,)) + 1j * q_ / a_ * Phi.d(X) * psi(X)
def D(X, i): return psi(X, (i + 1,)) - 1j * q_ / a_ * A[i].d(X) * psi(X)
def D2(X):                       # sum_i D_i D_i psi
    s = 0j
    for i in R3:
        Ai = A[i].d(X); dAi = A[i].d(X, (i + 1,))
        s += psi(X, (i + 1, i + 1)) - 1j * q_ / a_ * (dAi * psi(X) + Ai * psi(X, (i + 1,))) - 1j * q_ / a_ * Ai * D(X, i)
    return s
def W(X): return 1j * a_ * Dt(X) + b_ * D2(X) - V0.d(X) * psi(X)
def Ef(X): return [-Phi.d(X, (i + 1,)) - A[i].d(X, (0,)) for i in R3]
def Bf(X): return [sum(eps(l, m, n) * A[n].d(X, (m + 1,)) for m in R3 for n in R3) for l in R3]
def n(X): return abs(psi(X)) ** 2
def j(X): return [2 * b_ / a_ * (psi(X).conjugate() * D(X, i)).imag for i in R3]
ho = 4e-3
def sh(X, m, d): Z = list(X); Z[m] += d; return Z
def d1(f, X, m): return (-f(sh(X, m, 2 * ho)) + 8 * f(sh(X, m, ho)) - 8 * f(sh(X, m, -ho)) + f(sh(X, m, -2 * ho))) / (12 * ho)
def d2(f, X, m): return (-f(sh(X, m, 2 * ho)) + 16 * f(sh(X, m, ho)) - 30 * f(X) + 16 * f(sh(X, m, -ho)) - f(sh(X, m, -2 * ho))) / (12 * ho * ho)
X0 = [0.3, 0.4, -0.3, 0.6]
# P1
lhs = d1(n, X0, 0) + sum(d1(lambda Z, i=i: j(Z)[i], X0, i + 1) for i in R3)
rhs = 2 / a_ * (psi(X0).conjugate() * W(X0)).imag
report('P1 number: d_t n + div j = (2/a) Im(psi* W)', abs(lhs - rhs) / abs(rhs), 1e-7, abs(lhs + rhs) / abs(rhs))
# P2
def u(X): return b_ * sum(abs(D(X, i)) ** 2 for i in R3) + V0.d(X) * n(X)
def S(X, i): return -2 * b_ * (Dt(X).conjugate() * D(X, i)).real
lhs = d1(u, X0, 0) + sum(d1(lambda Z, i=i: S(Z, i), X0, i + 1) for i in R3)
CE = q_ * sum(j(X0)[i] * Ef(X0)[i] for i in R3)
rest = n(X0) * V0.d(X0, (0,)) - 2 * (Dt(X0).conjugate() * W(X0)).real
sc = abs(CE) + abs(rest)
report('P2 energy: d_t u_m + div S_m = C.E + n d_t V0 - 2 Re((D_t psi)* W)', abs(lhs - CE - rest) / sc, 1e-7, abs(lhs + CE - rest) / sc)
# P3
def g(X, i): return a_ * (psi(X).conjugate() * D(X, i)).imag
def lap_n(X): return sum(d2(n, X, m + 1) for m in R3)
def T(X, i, k): return 2 * b_ * (D(X, i).conjugate() * D(X, k)).real - (0.5 * b_ * lap_n(X) if i == k else 0.0)
Ev, Bv, jv = Ef(X0), Bf(X0), j(X0)
num = den = bad = 0.0
for i in R3:
    lhs = d1(lambda Z: g(Z, i), X0, 0) + sum(d1(lambda Z, k=k: T(Z, i, k), X0, k + 1) for k in R3)
    force = q_ * n(X0) * Ev[i] + q_ * sum(eps(i, m, l) * jv[m] * Bv[l] for m in R3 for l in R3)
    rest = -n(X0) * V0.d(X0, (i + 1,)) + 2 * (W(X0).conjugate() * D(X0, i)).real - d1(lambda Z: (psi(Z).conjugate() * W(Z)).real, X0, i + 1)
    num += (lhs - force - rest) ** 2; bad += (lhs + force - rest) ** 2; den += force ** 2 + rest ** 2
report('P3 momentum: d_t g_m + div T_m = rho E + C x B - n grad V0 + (terms with W)', math.sqrt(num / den), 1e-6, math.sqrt(bad / den))
# P4: moment of momentum about the origin (the stress T_m is symmetric, so nothing is left over)
xs = X0[1:]
def Lm(X, i): return sum(eps(i, m, l) * X[m + 1] * g(X, l) for m in R3 for l in R3)
def MT(X, i, k): return sum(eps(i, m, l) * X[m + 1] * T(X, l, k) for m in R3 for l in R3)
num = den = bad = 0.0
for i in R3:
    lhs = d1(lambda Z: Lm(Z, i), X0, 0) + sum(d1(lambda Z, k=k: MT(Z, i, k), X0, k + 1) for k in R3)
    F = []
    for l in R3:
        force = q_ * n(X0) * Ev[l] + q_ * sum(eps(l, m, r) * jv[m] * Bv[r] for m in R3 for r in R3)
        rest = -n(X0) * V0.d(X0, (l + 1,)) + 2 * (W(X0).conjugate() * D(X0, l)).real - d1(lambda Z: (psi(Z).conjugate() * W(Z)).real, X0, l + 1)
        F.append(force + rest)
    rhs = sum(eps(i, m, l) * xs[m] * F[l] for m in R3 for l in R3)
    num += (lhs - rhs) ** 2; bad += (lhs - rhs - (2 * b_ * (D(X0, (i + 1) % 3).conjugate() * D(X0, (i + 2) % 3)).real)) ** 2; den += rhs ** 2
report('P4 moment of momentum: d_t (x x g_m) + div (x x T_m) = x x (force); control: an added term of the size of a stress component', math.sqrt(num / den), 1e-5, math.sqrt(bad / den))
print('# SDGT-EM: matter that responds (the charged wave), numerical checks (generated)\n')
print('| check | deviation | tolerance | wrong variant deviates by | result |'); print('|---|---|---|---|---|')
for nme, dev, tol, ctl, ok in results: print('| %s | %.1e | %.0e | %.1e | %s |' % (nme, dev, tol, ctl, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
