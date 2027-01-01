#!/usr/bin/env python3
"""SDGT-QM: numerical checks in space and time of statements that the Lean library
proves only for values at a point or leaves by hand.  Pure Python; finite differences on exact
closed-form fields.  Each check has a wrong variant that must be rejected.

W1  A free Gaussian packet in three dimensions solves  i a psi_t = -b lap psi  (QM (12)).
W2  Local conservation QM (24): n_t + div j = 0 with j = (2b/a) Im(psi* grad psi).
W3  The charged wave equation QM (49) is kept by the transformation QM (43)-(44):
    a solution with (A, Phi) gives a solution with (A + grad chi, Phi - chi_t) after
    psi -> exp(i q chi / a) psi.
W4  QM (53): the derivative of -b |D psi|^2 with respect to A is (2 b q / a) Im(psi* D psi).
W5  QM (30): for a Gaussian, Delta x * Delta p = a/2 (quadrature in one coordinate).
W6  QM (35), first equation, V = 0: holds for the packet (R = |psi|, S = a arg psi).
W7  QM (50), (54): continuity with a potential, for the transformed solution of W3.

Scope: every check is at one point (x0, t0) of an exact solution; W4 is an algebraic derivative
at that point; W5 is a separate one-dimensional Gaussian at t = 0 (the case of equality).
The potentials of W3 and W7 are those obtained from zero by the transformation QM (43)
(with lap chi != 0); no solution with non-zero field strengths is tested.
"""
import cmath, math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
a, b = 1.3, 0.7            # action scale and spatial coefficient; m = a^2/(2b)
m = a * a / (2 * b)
sig = [0.6, 0.8, 0.5]; k0 = [0.9, -0.4, 0.3]
def g1(x, t, s, k):
    # one-dimensional free packet: exact solution of i a g_t = -b g_xx
    z = 1 + 1j * b * t / (a * s * s)
    return z ** -0.5 * cmath.exp(-(x - 2 * b * k * t / a) ** 2 / (4 * s * s * z) + 1j * (k * x - b * k * k * t / a))
def psi(x, t): return g1(x[0], t, sig[0], k0[0]) * g1(x[1], t, sig[1], k0[1]) * g1(x[2], t, sig[2], k0[2])
h = 1e-3
def dt(f, x, t): return (f(x, t + h) - f(x, t - h)) / (2 * h)
def grad(f, x, t):
    out = []
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        out.append((f([x[j] + e[j] for j in range(3)], t) - f([x[j] - e[j] for j in range(3)], t)) / (2 * h))
    return out
def lap(f, x, t):
    tot = 0
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        tot += (f([x[j] + e[j] for j in range(3)], t) - 2 * f(x, t) + f([x[j] - e[j] for j in range(3)], t)) / (h * h)
    return tot
x0, t0 = [0.3, -0.2, 0.4], 0.7
p = psi(x0, t0)
res = 1j * a * dt(psi, x0, t0) + b * lap(psi, x0, t0)
report('W1 QM (12): free packet solves i a psi_t = -b lap psi', abs(res) / abs(a * dt(psi, x0, t0)), 1e-5,
       abs(1j * a * dt(psi, x0, t0) - b * lap(psi, x0, t0)) / abs(a * dt(psi, x0, t0)))
n = lambda x, t: abs(psi(x, t)) ** 2
def flux(x, t):
    g = grad(psi, x, t); pc = psi(x, t).conjugate()
    return [2 * b / a * (pc * gi).imag for gi in g]
def div(F, x, t):
    tot = 0
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        tot += (F([x[j] + e[j] for j in range(3)], t)[i] - F([x[j] - e[j] for j in range(3)], t)[i]) / (2 * h)
    return tot
nt = dt(n, x0, t0); dj = div(flux, x0, t0)
report('W2 QM (24): n_t + div j = 0', abs(nt + dj) / abs(nt), 1e-4, abs(nt - dj) / abs(nt))
# W3: gauge transformation.  Start from the free solution (A = 0, Phi = 0); chi(x, t) arbitrary.
q = 0.8
chi = lambda x, t: 0.3 * x[0] * x[1] + 0.25 * x[0] * x[0] + 0.2 * t * x[2] + 0.1 * t * t   # lap chi != 0
psi2 = lambda x, t: cmath.exp(1j * q * chi(x, t) / a) * psi(x, t)
A2 = lambda x, t: grad(chi, x, t)
Phi2 = lambda x, t: -dt(chi, x, t)
def Dvec(f, A, x, t):
    g = grad(f, x, t); Av = A(x, t); fv = f(x, t)
    return [g[i] - 1j * q / a * Av[i] * fv for i in range(3)]
def D2(f, A, x, t):
    tot = 0
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        xp = [x[j] + e[j] for j in range(3)]; xm = [x[j] - e[j] for j in range(3)]
        tot += (Dvec(f, A, xp, t)[i] - Dvec(f, A, xm, t)[i]) / (2 * h) - 1j * q / a * A(x, t)[i] * Dvec(f, A, x, t)[i]
    return tot
lhs = 1j * a * dt(psi2, x0, t0)
rhs = -b * D2(psi2, A2, x0, t0) + q * Phi2(x0, t0) * psi2(x0, t0)
rhs_wrong = -b * D2(psi2, A2, x0, t0) - q * Phi2(x0, t0) * psi2(x0, t0)
# wrong variant 2: the term -(iq/a)(div A) psi dropped from D^2
def D2_nodiv(f, A, x, t):
    Av = A(x, t); g = grad(f, x, t)
    return lap(f, x, t) - 2j * q / a * sum(Av[i] * g[i] for i in range(3)) - (q / a) ** 2 * sum(v * v for v in Av) * f(x, t)
rhs_nodiv = -b * D2_nodiv(psi2, A2, x0, t0) + q * Phi2(x0, t0) * psi2(x0, t0)
report('W3 QM (43)-(49): the transformed wave solves the charged equation', abs(lhs - rhs) / abs(lhs), 1e-4, min(abs(lhs - rhs_wrong), abs(lhs - rhs_nodiv)) / abs(lhs))
# W7: continuity with a potential, QM (50), (54): n_t + div j = 0 with j = (2b/a) Im(psi* D psi)
n2 = lambda x, t: abs(psi2(x, t)) ** 2
def flux2(x, t):
    Dv = Dvec(psi2, A2, x, t); pc = psi2(x, t).conjugate()
    return [2 * b / a * (pc * d).imag for d in Dv]
def flux2_noA(x, t):
    g = grad(psi2, x, t); pc = psi2(x, t).conjugate()
    return [2 * b / a * (pc * d).imag for d in g]
nt2 = dt(n2, x0, t0)
report('W7 QM (50), (54): n_t + div j = 0 with the compatible flux', abs(nt2 + div(flux2, x0, t0)) / abs(nt2), 1e-4, abs(nt2 + div(flux2_noA, x0, t0)) / abs(nt2))
# W4: derivative of -b |D psi|^2 with respect to A
Av = [0.4, -0.3, 0.2]; gv = grad(psi, x0, t0)
def dens(Avec): return -b * sum(abs(gv[i] - 1j * q / a * Avec[i] * p) ** 2 for i in range(3))
worst = 0; worstc = 1e9
for i in range(3):
    e = [0, 0, 0]; e[i] = 1e-6
    num = (dens([Av[j] + e[j] for j in range(3)]) - dens([Av[j] - e[j] for j in range(3)])) / 2e-6
    Di = gv[i] - 1j * q / a * Av[i] * p
    pred = 2 * b * q / a * (p.conjugate() * Di).imag
    worst = max(worst, abs(num - pred) / (abs(pred) + 1e-12)); worstc = min(worstc, abs(num + pred) / (abs(pred) + 1e-12))
report('W4 QM (53): d(-b|D psi|^2)/dA = (2bq/a) Im(psi* D psi)', worst, 1e-6, worstc)
# W5: Delta x Delta p = a/2 for a Gaussian at t = 0 (one coordinate)
s1 = 0.6; N = 4000; L = 8.0; dx = 2 * L / N
f = lambda x: cmath.exp(-x * x / (4 * s1 * s1) + 1j * 0.9 * x)
xs = [-L + (i + 0.5) * dx for i in range(N)]
nrm = sum(abs(f(x)) ** 2 for x in xs) * dx
ex = sum(x * abs(f(x)) ** 2 for x in xs) * dx / nrm
ex2 = sum(x * x * abs(f(x)) ** 2 for x in xs) * dx / nrm
df = lambda x: (f(x + 1e-4) - f(x - 1e-4)) / 2e-4
ep = sum((f(x).conjugate() * (-1j * a) * df(x)).real for x in xs) * dx / nrm
ep2 = sum(abs(-1j * a * df(x)) ** 2 for x in xs) * dx / nrm
prod = math.sqrt(ex2 - ex * ex) * math.sqrt(ep2 - ep * ep)
report('W5 QM (30): Delta x Delta p = a/2 for a Gaussian', abs(prod - a / 2) / (a / 2), 1e-5, abs(prod - a) / (a / 2))
# W6: amplitude-phase equations at the point
Rf = lambda x, t: abs(psi(x, t))
Sf = lambda x, t: a * cmath.phase(psi(x, t))
St = dt(Sf, x0, t0); gS = grad(Sf, x0, t0); lR = lap(Rf, x0, t0); R0 = Rf(x0, t0)
hj = St + sum(v * v for v in gS) / (2 * m) - a * a / (2 * m) * lR / R0
hj_wrong = St + sum(v * v for v in gS) / (2 * m) + a * a / (2 * m) * lR / R0
report('W6 QM (35): Hamilton-Jacobi form with the amplitude term (V = 0)', abs(hj) / abs(St), 1e-4, abs(hj_wrong) / abs(St))
print('# SDGT-QM: numerical checks in space and time (generated)\n')
print('| Check | Deviation | Tolerance | Wrong variant deviates by | Outcome |'); print('|---|---|---|---|---|')
for name, dev, tol, control, ok in results:
    print('| %s | %.1e | %.0e | %.1e | %s |' % (name, dev, tol, control, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
