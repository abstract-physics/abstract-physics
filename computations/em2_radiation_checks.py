#!/usr/bin/env python3
"""SDGT-EM: waves with sources.  Pure Python; finite differences on
closed-form retarded fields.  Each check has a wrong variant that must be rejected.

Equations with sources (from EM (7)-(8)), J = C + curl M:
    div(rho_s X) = -gamma rho,   d_t(rho_s X) + curl(H Y) = gamma J,
    X = a_t + grad psi, Y = curl a;  c^2 = H/rho_s;  G = gamma/(4 pi H).

T1  u = F(t - r/c)/r solves u_tt - c^2 lap u = 0 in three dimensions, at a point off the origin.
T2  Time-dependent moment m(t) at the origin: a = G [m'(t_r) x n/(c r) + m(t_r) x n/r^2], psi = 0:
    div a = 0 and rho_s a_tt - H lap a = 0 off the origin (one point); for a constant moment
    it is the static field G m x x/r^3.
T3  Its power through a sphere, averaged over a period: gamma^2 <m''^2>/(6 pi H c^3),
    at two radii (near and far): the same value (the flux is conserved).
T4  Time-dependent transport moment p(t) (int C dV = p'): a = G p'(t_r)/r,
    psi = -c^2 G d_z(p(t_r)/r): the representation condition rho_s psi_t + H div a = 0 and the
    two field equations off the origin (one point); the power gamma^2 <p''^2>/(6 pi H c).
"""
import math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def norm(v): return math.sqrt(dot(v, v))
def sh(x, i, d): y = list(x); y[i] += d; return y
rho, H, gam = 1.7, 2.9, 0.8
c = math.sqrt(H / rho); G = gam / (4 * math.pi * H)
h = 2e-3
def vdt(f, x, t): return [(p - m) / (2 * h) for p, m in zip(f(x, t + h), f(x, t - h))]
def vdtt(f, x, t): return [(p - 2 * q + m) / h**2 for p, q, m in zip(f(x, t + h), f(x, t), f(x, t - h))]
def jac(f, x, t): return [[(f(sh(x, i, h), t)[j] - f(sh(x, i, -h), t)[j]) / (2 * h) for i in range(3)] for j in range(3)]
def curl(f, x, t): J = jac(f, x, t); return [J[2][1] - J[1][2], J[0][2] - J[2][0], J[1][0] - J[0][1]]
def div(f, x, t): J = jac(f, x, t); return J[0][0] + J[1][1] + J[2][2]
def vlap(f, x, t): return [sum((f(sh(x, i, h), t)[j] - 2 * f(x, t)[j] + f(sh(x, i, -h), t)[j]) / h**2 for i in range(3)) for j in range(3)]
def sgrad(s, x, t): return [(s(sh(x, i, h), t) - s(sh(x, i, -h), t)) / (2 * h) for i in range(3)]
x0, t0 = [0.9, -0.7, 0.5], 0.4
# T1
F = lambda s: math.sin(1.3 * s) + 0.4 * math.cos(2.1 * s)
def u(x, t, cc=c): r = norm(x); return F(t - r / cc) / r
def wave_res(cc):
    utt = (u(x0, t0 + h, cc) - 2 * u(x0, t0, cc) + u(x0, t0 - h, cc)) / h**2
    lp = sum((u(sh(x0, i, h), t0, cc) - 2 * u(x0, t0, cc) + u(sh(x0, i, -h), t0, cc)) / h**2 for i in range(3))
    return abs(utt - c * c * lp) / abs(utt)
report('T1 retarded kernel F(t - r/c)/r solves the wave equation (3-D, one point)', wave_res(c), 1e-4, wave_res(1.2 * c))
# T2
Om, m0 = 1.9, 1.0
def a_m(x, t, om=Om):
    r = norm(x); n = [v / r for v in x]; tr = t - r / c
    m = [0, 0, m0 * math.cos(om * tr)]; md = [0, 0, -m0 * om * math.sin(om * tr)]
    A = cross(md, n); B = cross(m, n)
    return [G * (A[i] / (c * r) + B[i] / r**2) for i in range(3)]
a_bad = lambda x, t: [G * v / norm(x) ** 2 for v in cross([0, 0, m0 * math.cos(Om * (t - norm(x) / c))], [w / norm(x) for w in x])]
def wres(f):
    tt = vdtt(f, x0, t0); lp = vlap(f, x0, t0)
    return norm([rho * tt[i] - H * lp[i] for i in range(3)]) / (rho * norm(tt))
stat = a_m(x0, t0, 0.0); pred = [G * v / norm(x0) ** 3 for v in cross([0, 0, m0], x0)]
e_stat = norm([stat[i] - pred[i] for i in range(3)]) / norm(pred)
e_div = abs(div(a_m, x0, t0)) / (norm(a_m(x0, t0)) / norm(x0))
report('T2 field of a time-dependent moment: wave equation, div a = 0, static limit', max(wres(a_m), e_div, e_stat), 2e-4, wres(a_bad))
# T3: power through spheres
def power(afield, psi, R, NT=24, NTH=48):
    T = 2 * math.pi / Om; tot = 0.0
    for it in range(NT):
        t = T * (it + 0.5) / NT
        for ith in range(NTH):
            th = math.pi * (ith + 0.5) / NTH
            x = [R * math.sin(th), 0.0, R * math.cos(th)]; n = [v / R for v in x]
            Xv = vdt(afield, x, t)
            if psi is not None: Xv = [Xv[i] + sgrad(psi, x, t)[i] for i in range(3)]
            Yv = curl(afield, x, t)
            P = [-H * v for v in cross(Xv, Yv)]
            tot += dot(P, n) * 2 * math.pi * R * R * math.sin(th) * (math.pi / NTH)
    return tot / NT
P_pred = gam**2 * (m0**2 * Om**4 / 2) / (6 * math.pi * H * c**3)
P1 = power(a_m, None, 2.0); P2 = power(a_m, None, 40.0)
report('T3 power of the moment = gamma^2 <m_tt^2>/(6 pi H c^3), at R = 2 and R = 40', max(abs(P1 - P_pred), abs(P2 - P_pred)) / P_pred, 2e-3, abs(P1 - P_pred / 2) / P_pred)
# T4: transport moment
p0 = 1.0
def a_p(x, t):
    r = norm(x); return [0.0, 0.0, G * p0 * Om * math.cos(Om * (t - r / c)) / r]
def psi_p(x, t):
    r = norm(x); arg = Om * (t - r / c)
    fr = p0 * (-(Om / c) * math.cos(arg) / r - math.sin(arg) / r**2)
    return -c * c * G * (x[2] / r) * fr
cond = rho * (psi_p(x0, t0 + h) - psi_p(x0, t0 - h)) / (2 * h) + H * div(a_p, x0, t0)
cond_scale = H * abs(div(a_p, x0, t0))
Xp = lambda x, t: [vdt(a_p, x, t)[i] + sgrad(psi_p, x, t)[i] for i in range(3)]
Yp = lambda x, t: curl(a_p, x, t)
e1 = abs(div(Xp, x0, t0)) / (norm(Xp(x0, t0)) / norm(x0))
Xt = vdt(Xp, x0, t0); cY = curl(Yp, x0, t0)
e2 = norm([rho * Xt[i] + H * cY[i] for i in range(3)]) / (rho * norm(Xt))
e2bad = norm([rho * Xt[i] - H * cY[i] for i in range(3)]) / (rho * norm(Xt))
Pp_pred = gam**2 * (p0**2 * Om**4 / 2) / (6 * math.pi * H * c)
Pp = power(a_p, psi_p, 3.0)
report('T4 transport moment: condition, two field equations off the origin, power gamma^2 <p_tt^2>/(6 pi H c)', max(abs(cond) / cond_scale, e1, e2, abs(Pp - Pp_pred) / Pp_pred), 1e-3, min(e2bad, abs(Pp - Pp_pred / 2) / Pp_pred))
print('# SDGT-EM: waves with sources, numerical checks (generated)\n')
print('| Check | Deviation | Tolerance | Wrong variant deviates by | Outcome |'); print('|---|---|---|---|---|')
for name, dev, tol, control, ok in results:
    print('| %s | %.1e | %.0e | %.1e | %s |' % (name, dev, tol, control, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
