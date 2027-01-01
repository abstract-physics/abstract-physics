#!/usr/bin/env python3
"""SDGT-EM: numerical checks.  Pure Python.
Each check has a wrong variant that must be rejected.

J1  Interface, in space and time: the field a = exp(i(k1 z - w t)) + r exp(i(-k1 z - w t)) for
    z < 0 and t exp(i(k2 z - w t)) for z > 0, with r, t from the impedances, solves the wave
    equation on each side, and a_t and H a_z are continuous at z = 0; with r of the opposite
    sign H a_z is not continuous.
J2  Energy: the period-averaged flux -H Re(a_t) Re(a_z) is the same on the two sides.
J3  Force on a moment m2 in the field of a moment m1: the gradient of m2.B1 (finite
    differences) equals (m2.grad)B1 (the curl of B1 vanishes off the origin).
J5  Momentum of the field: with g = -rho_s X x Y and the stress T, d_t g_i - d_j T_ij equals
    minus the force density on the sources, rho E + C x B, for an arbitrary generator whose
    sources are those the field equations assign to it.
J6  Moment of momentum of the field about the origin: its rate of change less the divergence of
    the moment of the stress equals minus the moment of the force on the sources (the stress is
    symmetric, so nothing is left over).
J7  With a moment density M: the momentum lost by the field, with the stress
    T' = T + (M.B) 1 - M B, is the force on charge and transport plus the force M_j grad B_j on
    the moments.  The dictionary constant gamma is used here (E = -gamma X, B = gamma Y).
J8  With a moment density the stress T' is not symmetric, and the moment of momentum lost by the
    field is the moment of those forces plus the torque M x B on the moments.  Without the
    torque the balance fails.
J4  Action and reaction: the force on m2 at x due to m1 at the origin is minus the force on
    m1 due to m2; and the torques satisfy tau1 + tau2 + x x F2 = 0.
"""
import cmath, math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
rho1, H1, rho2, H2, w = 1.3, 2.1, 3.4, 3.0, 1.7
k1, k2 = w * math.sqrt(rho1 / H1), w * math.sqrt(rho2 / H2)
Z1, Z2 = math.sqrt(rho1 * H1), math.sqrt(rho2 * H2)
def amps(sign=1.0):
    r = sign * (Z1 - Z2) / (Z1 + Z2); return r, 1 + r
def field(z, t, r, tt):
    if z < 0: return cmath.exp(1j * (k1 * z - w * t)) + r * cmath.exp(1j * (-k1 * z - w * t))
    return tt * cmath.exp(1j * (k2 * z - w * t))
h = 1e-4
def d_t(z, t, r, tt): return (field(z, t + h, r, tt) - field(z, t - h, r, tt)) / (2 * h)
def d_z_side(z, t, r, tt, side):
    # one-sided derivative that stays on one side of the interface
    return side * (field(z + side * 2 * h, t, r, tt) * (-1) + 4 * field(z + side * h, t, r, tt) - 3 * field(z, t, r, tt)) / (2 * h) if abs(z) < h else (field(z + h, t, r, tt) - field(z - h, t, r, tt)) / (2 * h)
def wave_res(z, t, r, tt, rho, H):
    att = (field(z, t + h, r, tt) - 2 * field(z, t, r, tt) + field(z, t - h, r, tt)) / h**2
    azz = (field(z + h, t, r, tt) - 2 * field(z, t, r, tt) + field(z - h, t, r, tt)) / h**2
    return abs(rho * att - H * azz) / abs(rho * att)
def jumps(sign):
    r, tt = amps(sign); t0 = 0.37; e = 1e-9
    jt = abs(d_t(-e, t0, r, tt) - d_t(e, t0, r, tt))
    left = (3 * field(-e, t0, r, tt) - 4 * field(-e - h, t0, r, tt) + field(-e - 2 * h, t0, r, tt)) / (2 * h)
    right = (-3 * field(e, t0, r, tt) + 4 * field(e + h, t0, r, tt) - field(e + 2 * h, t0, r, tt)) / (2 * h)
    return jt / w, abs(H1 * left - H2 * right) / (H1 * k1)
r, tt = amps()
jt, jy = jumps(1.0); jtw, jyw = jumps(-1.0)
report('J1 interface: wave equation on each side; a_t and H a_z continuous', max(wave_res(-0.8, 0.3, r, tt, rho1, H1), wave_res(0.6, 0.3, r, tt, rho2, H2), jt, jy), 1e-5, jyw)
def flux(z):
    N = 400; T = 2 * math.pi / w; tot = 0.0
    H = H1 if z < 0 else H2
    for i in range(N):
        t = T * (i + 0.5) / N
        az = (field(z + h, t, r, tt) - field(z - h, t, r, tt)) / (2 * h)
        tot += -H * d_t(z, t, r, tt).real * az.real
    return tot / N
f1, f2 = flux(-0.7), flux(0.5)
report('J2 the period-averaged flux is the same on the two sides', abs(f1 - f2) / abs(f2), 1e-6, abs(flux(-0.7) - Z1 * w * w / 2) / abs(f2))
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def norm(v): return math.sqrt(dot(v, v))
def B(m, x):
    rr = norm(x); n = [v / rr for v in x]; nm = dot(n, m)
    return [(3 * n[i] * nm - m[i]) / rr**3 for i in range(3)]
m1, m2 = [0.4, -0.3, 0.9], [-0.7, 0.5, 0.2]; x0 = [0.9, -0.6, 0.7]; hh = 1e-4
def sh(x, i, d): y = list(x); y[i] += d; return y
F2 = [(dot(m2, B(m1, sh(x0, j, hh))) - dot(m2, B(m1, sh(x0, j, -hh)))) / (2 * hh) for j in range(3)]
mgrad = [sum(m2[i] * (B(m1, sh(x0, i, hh))[j] - B(m1, sh(x0, i, -hh))[j]) / (2 * hh) for i in range(3)) for j in range(3)]
wrong = [sum(m2[i] * (B(m1, sh(x0, i, hh))[j] - B(m1, sh(x0, i, -hh))[j]) / (2 * hh) for i in range(3)) * (-1) for j in range(3)]
report('J3 force on a moment: grad(m2.B1) = (m2.grad)B1 off the origin', norm([F2[i] - mgrad[i] for i in range(3)]) / norm(F2), 1e-6, norm([F2[i] - wrong[i] for i in range(3)]) / norm(F2))
xm = [-v for v in x0]
F1 = [(dot(m1, B(m2, sh(xm, j, hh))) - dot(m1, B(m2, sh(xm, j, -hh)))) / (2 * hh) for j in range(3)]
tau1 = cross(m1, B(m2, xm)); tau2 = cross(m2, B(m1, x0)); orb = cross(x0, F2)
bal = [tau1[i] + tau2[i] + orb[i] for i in range(3)]
report('J4 action and reaction: F1 = -F2; tau1 + tau2 + x x F2 = 0', max(norm([F1[i] + F2[i] for i in range(3)]) / norm(F2), norm(bal) / (norm(tau1) + norm(tau2))), 1e-6, norm([tau1[i] + tau2[i] for i in range(3)]) / (norm(tau1) + norm(tau2)))
# ---- J5: momentum balance in space and time, for an arbitrary generator (psi = 0); the sources
# are those the field equations assign to it: gamma*rho = -rho_s div X, gamma*C = rho_s X_t + H curl Y
rs, Hh, gm = 1.4, 2.2, 0.7
af = lambda x, t: [math.sin(x[1] + 0.5 * t) * math.cos(0.7 * x[2]), math.cos(x[0] - 0.3 * t) + 0.2 * x[2] * t, math.sin(0.8 * x[0] + x[1]) * math.cos(0.6 * t)]
hq = 1e-3
def shx(x, i, d): y = list(x); y[i] += d; return y
def vdt(f, x, t): return [(p - m) / (2 * hq) for p, m in zip(f(x, t + hq), f(x, t - hq))]
def vjac(f, x, t): return [[(f(shx(x, i, hq), t)[j] - f(shx(x, i, -hq), t)[j]) / (2 * hq) for i in range(3)] for j in range(3)]
def vcurl(f, x, t): Jm = vjac(f, x, t); return [Jm[2][1] - Jm[1][2], Jm[0][2] - Jm[2][0], Jm[1][0] - Jm[0][1]]
def vdiv(f, x, t): Jm = vjac(f, x, t); return Jm[0][0] + Jm[1][1] + Jm[2][2]
Xf = lambda x, t: vdt(af, x, t)
Yf = lambda x, t: vcurl(af, x, t)
gf = lambda x, t: [-rs * v for v in cross(Xf(x, t), Yf(x, t))]
def Tcol(i):
    def f(x, t):
        Xv, Yv = Xf(x, t), Yf(x, t); x2, y2 = dot(Xv, Xv), dot(Yv, Yv)
        return [rs * (Xv[i] * Xv[j] - (0.5 * x2 if i == j else 0.0)) + Hh * (Yv[i] * Yv[j] - (0.5 * y2 if i == j else 0.0)) for j in range(3)]
    return f
xq, tq = [0.3, -0.2, 0.4], 0.7
Xv, Yv = Xf(xq, tq), Yf(xq, tq)
grho = -rs * vdiv(Xf, xq, tq)                                   # gamma*rho
gC = [rs * vdt(Xf, xq, tq)[i] + Hh * vcurl(Yf, xq, tq)[i] for i in range(3)]   # gamma*C
dg = vdt(gf, xq, tq)
lhs5 = [dg[i] - vdiv(Tcol(i), xq, tq) for i in range(3)]
force = [-grho * Xv[i] + cross(gC, Yv)[i] for i in range(3)]    # rho E + C x B with E = -gamma X, B = gamma Y
dev5 = norm([lhs5[i] + force[i] for i in range(3)]) / norm(force)
bad5 = norm([lhs5[i] - force[i] for i in range(3)]) / norm(force)
report('J5 momentum balance: d_t g - div T = -(rho E + C x B), arbitrary generator', dev5, 1e-3, bad5)
# ---- J6: balance of moment of momentum about the origin, same generator and sources as J5:
# d_t (x cross g)_i - d_l (eps_ijk x_j T_kl) = -(x cross f)_i,  f = rho E + C x B
def momg(x, t): return cross(x, gf(x, t))
def momT(i):                      # the vector (over l) eps_ijk x_j T_kl
    def f(x, t):
        Tk = [Tcol(k)(x, t) for k in range(3)]
        return [cross(x, [Tk[0][l], Tk[1][l], Tk[2][l]])[i] for l in range(3)]
    return f
dmg = vdt(momg, xq, tq)
lhs6 = [dmg[i] - vdiv(momT(i), xq, tq) for i in range(3)]
xf = cross(xq, force)
dev6 = norm([lhs6[i] + xf[i] for i in range(3)]) / norm(xf)
bad6 = norm([lhs6[i] - xf[i] for i in range(3)]) / norm(xf)
report('J6 moment of momentum: d_t (x x g) - div (x x T) = -(x x f), arbitrary generator', dev6, 1e-3, bad6)
# ---- J7, J8: with a moment density M(x, t).  The dictionary is used with its constant: E = -gamma X,
# B = gamma Y; rho and C are those the field equations assign: gamma rho = -rho_s div X,
# gamma (C + curl M) = rho_s X_t + H curl Y.
Mf = lambda x, t: [0.3 * math.sin(x[0] - 0.4 * t) + 0.1 * x[1], 0.2 * math.cos(x[2] + 0.5 * x[0]) * (1 + 0.3 * t), 0.25 * math.sin(x[1] * x[2] + 0.2 * t)]
Bf = lambda x, t: [gm * v for v in Yf(x, t)]
Ef = lambda x, t: [-gm * v for v in Xf(x, t)]
rho7 = -rs * vdiv(Xf, xq, tq) / gm
cM = vcurl(Mf, xq, tq)
C7 = [(rs * vdt(Xf, xq, tq)[i] + Hh * vcurl(Yf, xq, tq)[i]) / gm - cM[i] for i in range(3)]
def Tprime(i):
    def f(x, t):
        Tc = Tcol(i)(x, t); Mv, Bv = Mf(x, t), Bf(x, t); mb = dot(Mv, Bv)
        return [Tc[j] + (mb if i == j else 0.0) - Mv[i] * Bv[j] for j in range(3)]
    return f
JB = vjac(Bf, xq, tq)                                  # JB[j][i] = d_i B_j
Mq, Bq, Eq = Mf(xq, tq), Bf(xq, tq), Ef(xq, tq)
fch = [rho7 * Eq[i] + cross(C7, Bq)[i] for i in range(3)]
fmom = [sum(Mq[j] * JB[j][i] for j in range(3)) for i in range(3)]
lhs7 = [dg[i] - vdiv(Tprime(i), xq, tq) for i in range(3)]
tot = [fch[i] + fmom[i] for i in range(3)]
dev7 = norm([lhs7[i] + tot[i] for i in range(3)]) / norm(tot)
bad7 = norm([lhs7[i] + fch[i] - fmom[i] for i in range(3)]) / norm(tot)
report('J7 with a moment density: d_t g - div T\' = -(rho E + C x B) - M_j grad B_j, T\' = T + (M.B) 1 - M B', dev7, 1e-5, bad7)   # tolerance 1e-5: the force on the moments is 1e-2 of the whole here, so the control (its sign reversed) deviates by 2e-2 only
# J8: moment of momentum about the origin; the stress T' is not symmetric and the torque M x B appears
def momTp(i):
    def f(x, t):
        Tk = [Tprime(k)(x, t) for k in range(3)]
        return [cross(x, [Tk[0][l], Tk[1][l], Tk[2][l]])[i] for l in range(3)]
    return f
lhs8 = [dmg[i] - vdiv(momTp(i), xq, tq) for i in range(3)]
xf8 = cross(xq, tot); tq8 = cross(Mq, Bq)
dev8 = norm([lhs8[i] + xf8[i] + tq8[i] for i in range(3)]) / (norm(xf8) + norm(tq8))
bad8 = norm([lhs8[i] + xf8[i] for i in range(3)]) / (norm(xf8) + norm(tq8))
report('J8 with a moment density: d_t (x x g) - div (x x T\') = -(x x f) - M x B', dev8, 1e-3, bad8)
print('# SDGT-EM: interface and moments, numerical checks (generated)\n')
print('| Check | Deviation | Tolerance | Wrong variant deviates by | Outcome |'); print('|---|---|---|---|---|')
for name, dev, tol, control, ok in results:
    print('| %s | %.1e | %.0e | %.1e | %s |' % (name, dev, tol, control, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
