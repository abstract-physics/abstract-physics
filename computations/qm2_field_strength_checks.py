#!/usr/bin/env python3
"""SDGT-QM: numerical tests of the quantum branch
on solutions with non-zero field strengths (the checks of qm1 use potentials obtained from zero
by the transformation QM (43), which have none).

The charged wave equation QM (49):  i a psi_t = -b D^2 psi + q Phi psi,  D = grad - i (q/a) A;
m = a^2/(2b). Exact solutions in closed form; derivatives by central differences; each check has
a wrong variant that must be rejected.

F1  Uniform magnetic field B along z (A = (B/2)(-y, x, 0)): the state
    exp(-beta (x^2 + y^2)) exp(i k z) exp(-i E0 t/a), beta = |qB|/(4a), E0 = b (|qB|/a + k^2),
    solves the equation. Wrong variant: beta doubled.
F2  The two states (x +- i y) times that state: one has again E0 (the lowest level is
    degenerate), the other has E1 = E0 + 2 b |qB|/a. The spacing is a * |qB|/m: the rate of
    revolution |qB|/m of a body of inertia m (the law of revolution in a uniform field).
F3  Uniform electric field Ev (Phi = -Ev.x): psi = exp(i kappa(t).x - i theta(t)) with
    a kappa' = q Ev, a theta' = b |kappa|^2 solves the equation: the wave number of the state
    changes at the rate q Ev / a. Wrong variant: the rate with the other sign.
F4  The same field written with A = -Ev t, Phi = 0: the transformed wave of F3 (QM (43)) solves
    the equation there; its wave number is constant and the compatible derivative gives the
    same a kappa(t).
F5  Local conservation with a magnetic field, QM (50), (54): for a superposition of the two
    levels of F2 (the density changes in time) n_t + div j = 0 with j = (2b/a) Im(psi* D psi).
    Wrong variant: the flux without A.
F6  The mean place of that superposition turns about the field at the rate |qB|/m, in the
    sense of a positive charge for qB > 0 (quadrature on a grid at two times). Wrong variant:
    the other sense.
Pure Python.
"""
import cmath, math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
a, b, q = 1.3, 0.7, 0.8
m = a * a / (2 * b)
B = 1.9
kz = 0.4
h = 1e-3
def dt(f, x, t): return (f(x, t + h) - f(x, t - h)) / (2 * h)
def grad(f, x, t):
    out = []
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        out.append((f([x[j] + e[j] for j in range(3)], t) - f([x[j] - e[j] for j in range(3)], t)) / (2 * h))
    return out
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
def residual(f, A, Phi, x, t):
    lhs = 1j * a * dt(f, x, t)
    return abs(lhs - (-b * D2(f, A, x, t) + q * Phi(x, t) * f(x, t))) / abs(lhs)
zeroPhi = lambda x, t: 0.0
x0, t0 = [0.3, -0.2, 0.4], 0.7
# ---- magnetic field
Amag = lambda x, t: [-B * x[1] / 2, B * x[0] / 2, 0.0]
beta = abs(q * B) / (4 * a)
E0 = b * (abs(q * B) / a + kz * kz)
E1 = E0 + 2 * b * abs(q * B) / a
def lll(bt, E):
    return lambda x, t: cmath.exp(-bt * (x[0] ** 2 + x[1] ** 2) + 1j * kz * x[2] - 1j * E * t / a)
psi0 = lll(beta, E0)
report('F1 uniform magnetic field: the lowest state solves QM (49)', residual(psi0, Amag, zeroPhi, x0, t0), 1e-4,
       residual(lll(2 * beta, E0), Amag, zeroPhi, x0, t0))
def excited(sign, E):
    return lambda x, t: (x[0] + sign * 1j * x[1]) * lll(beta, E)(x, t)
res = {(s, lab): residual(excited(s, E), Amag, zeroPhi, x0, t0) for s in (1, -1) for lab, E in (('E0', E0), ('E1', E1))}
s_low = 1 if res[(1, 'E0')] < res[(-1, 'E0')] else -1          # the combination that stays in the lowest level
dev = max(res[(s_low, 'E0')], res[(-s_low, 'E1')])
control = min(res[(s_low, 'E1')], res[(-s_low, 'E0')])
report('F2 the two states (x +- i y) psi0: levels E0 and E0 + 2 b |qB|/a', dev, 1e-4, control)
spacing_dev = abs((E1 - E0) / a - abs(q * B) / m) / (abs(q * B) / m)
report('F2 the spacing over a is the rate of revolution |qB|/m (an identity, with m = a^2/(2b))', spacing_dev, 1e-12, abs((E1 - E0) / a - 2 * abs(q * B) / m) / (abs(q * B) / m))
# ---- electric field
Ev = [0.5, -0.3, 0.7]
k00 = [0.9, -0.4, 0.3]
PhiE = lambda x, t: -sum(Ev[i] * x[i] for i in range(3))
zeroA = lambda x, t: [0.0, 0.0, 0.0]
def wave_E(sign):
    def f(x, t):
        kap = [k00[i] + sign * q * Ev[i] * t / a for i in range(3)]
        # theta(t) = (b/a) int_0^t |kappa|^2: closed form
        c0 = sum(v * v for v in k00); c1 = 2 * sign * q / a * sum(k00[i] * Ev[i] for i in range(3)); c2 = (q / a) ** 2 * sum(v * v for v in Ev)
        theta = b / a * (c0 * t + c1 * t * t / 2 + c2 * t ** 3 / 3)
        return cmath.exp(1j * sum(kap[i] * x[i] for i in range(3)) - 1j * theta)
    return f
report('F3 uniform electric field: a kappa\' = q E', residual(wave_E(+1), zeroA, PhiE, x0, t0), 1e-4,
       residual(wave_E(-1), zeroA, PhiE, x0, t0))
chi = lambda x, t: -t * sum(Ev[i] * x[i] for i in range(3))
psi_g = lambda x, t: cmath.exp(1j * q * chi(x, t) / a) * wave_E(+1)(x, t)
A_g = lambda x, t: [-Ev[i] * t for i in range(3)]
r4 = residual(psi_g, A_g, zeroPhi, x0, t0)
Dg = Dvec(psi_g, A_g, x0, t0); pg = psi_g(x0, t0)
kin = [(-1j * a * Dg[i] / pg).real for i in range(3)]              # a kappa(t) from the compatible derivative
kin_dev = max(abs(kin[i] - a * (k00[i] + q * Ev[i] * t0 / a)) for i in range(3))
gk = grad(psi_g, x0, t0)
plain = max(abs((-1j * a * gk[i] / pg).real - a * (k00[i] + q * Ev[i] * t0 / a)) for i in range(3))
report('F4 the same field with A = -E t: the equation, and a kappa(t) from the compatible derivative', max(r4, kin_dev), 1e-4, plain)
# ---- conservation and revolution in the magnetic field
cmix = 0.6
psi_mix = lambda x, t: excited(s_low, E0)(x, t) * 0 + psi0(x, t) + cmix * excited(-s_low, E1)(x, t)
n = lambda x, t: abs(psi_mix(x, t)) ** 2
def flux(x, t):
    Dv = Dvec(psi_mix, Amag, x, t); pc = psi_mix(x, t).conjugate()
    return [2 * b / a * (pc * d).imag for d in Dv]
def flux_noA(x, t):
    g = grad(psi_mix, x, t); pc = psi_mix(x, t).conjugate()
    return [2 * b / a * (pc * d).imag for d in g]
def div(Fv, x, t):
    tot = 0
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        tot += (Fv([x[j] + e[j] for j in range(3)], t)[i] - Fv([x[j] - e[j] for j in range(3)], t)[i]) / (2 * h)
    return tot
nt = dt(n, x0, t0)
report('F5 QM (50), (54) with a magnetic field: n_t + div j = 0', abs(nt + div(flux, x0, t0)) / abs(nt), 1e-4,
       abs(nt + div(flux_noA, x0, t0)) / abs(nt))
def mean_place(t):
    L, npt = 7.0, 90
    hx = 2 * L / npt
    sx = sy = sn = 0.0
    for i in range(npt):
        x = -L + (i + 0.5) * hx
        for j in range(npt):
            y = -L + (j + 0.5) * hx
            w = abs(psi_mix([x, y, 0.0], t)) ** 2
            sx += w * x; sy += w * y; sn += w
    return complex(sx / sn, sy / sn)
t1, t2 = 0.2, 0.9
z1, z2 = mean_place(t1), mean_place(t2)
turn = cmath.phase(z2 / z1)
wc = q * B / m                                                    # a positive charge for qB > 0 turns clockwise seen along +z: angle -wc t
dev6 = abs(cmath.exp(1j * turn) - cmath.exp(-1j * wc * (t2 - t1)))
con6 = abs(cmath.exp(1j * turn) - cmath.exp(+1j * wc * (t2 - t1)))
rad = abs(abs(z2) - abs(z1)) / abs(z1)
report('F6 the mean place turns about the field at |qB|/m, in the sense of the charge', max(dev6, rad), 1e-6, con6)
print('| check | deviation | tolerance | control | passes |')
print('|---|---|---|---|---|')
allok = True
for name, dev, tol, control, okk in results:
    allok &= okk
    print('| %s | %.2e | %.0e | %.2e | %s |' % (name, dev, tol, control, 'yes' if okk else 'NO'))
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
