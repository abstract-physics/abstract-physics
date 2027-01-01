#!/usr/bin/env python3
"""P14: the modes of the field in the theory's variables, in three dimensions, with a prescribed source.
Standard library only.  Uniform coefficients rho_s, H; gauge psi = 0: X = d_t a, Y = curl a.  On a periodic box of
side L the generator is a sum over transverse modes, a = sum_m e_m sqrt(2/V) [q_m^c(t) cos(k_m.x) + q_m^s(t) sin(k_m.x)],
e_m orthogonal to k_m; the source C is the same sum with coefficients c(t) = c0 cos(W t).  Each coordinate then
obeys rho_s q'' = -H |k|^2 q + gam c (closed solutions are used).
 1. The field equations hold at random points and times (fourth-order differences):
    rho_s d_t X = -H curl Y + gam C,  d_t Y = curl X,  div Y = 0,  div X = 0.
    Control: with a polarization that is not orthogonal to its wave vector they fail.
 2. The energy, integrated over the box, is the sum over the coordinates of rho_s/2 q'^2 + rho_s w^2/2 q^2,
    w = |k| sqrt(H/rho_s), and equals the sum of a0 w |alpha|^2 with
    alpha = (rho_s w q + i rho_s q')/sqrt(2 rho_s w a0).
 3. Each alpha obeys i alpha' = w alpha - gam c/sqrt(2 rho_s w a0)  (the classical equation of a mode amplitude).
 4. The rate of the total energy is gam times the integral of C.X (minus the work of the field on the source).
 5. The energy of a state of the modes: classical energy of the mean field + sum a0 w (remainder) + sum a0 w/2,
    for remainders 0 (eigenvectors of the lowering operators) and n (n quanta above them).
 6. The half quanta: the sum of a0 w/2 over the modes with |n| <= n_max grows as n_max^4, and the mean square of
    the field at a point in the empty state, sum a0/(rho_s w V), grows as n_max^2: neither has a limit.
"""
import math, cmath, random
random.seed(414)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
rho, Hc, gam, a0, L = 1.3, 2.1, 0.7, 0.4, 3.0; V = L ** 3; nrm = math.sqrt(2 / V)
dot = lambda u, v: sum(x * y for x, y in zip(u, v)); cross = lambda u, v: [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
def make(transverse=True):
    modes = []
    for nv in ((1, 0, 0), (0, 1, 1), (1, -1, 2), (2, 1, 0)):
        k = [2 * math.pi * n / L for n in nv]; kk = math.sqrt(dot(k, k)); w = kk * math.sqrt(Hc / rho)
        r = [random.gauss(0, 1) for _ in range(3)]
        e1 = cross(k, r) if transverse else r; en = math.sqrt(dot(e1, e1)); e1 = [x / en for x in e1]
        e2 = cross(k, e1); en = math.sqrt(dot(e2, e2)); e2 = [x / en for x in e2]          # the second polarization
        for e, kind in ((e1, 0), (e1, 1), (e2, 0), (e2, 1)):
            c0, W = random.uniform(-1, 1), random.uniform(0.3, 1.2) * w + 0.37
            A, B = random.uniform(-1, 1), random.uniform(-1, 1); part = gam * c0 / (rho * (w * w - W * W))
            modes.append(dict(k=k, e=e, w=w, kind=kind, c0=c0, W=W, A=A, B=B, part=part))
    return modes
def q(m, t): return m['part'] * math.cos(m['W'] * t) + m['A'] * math.cos(m['w'] * t) + m['B'] * math.sin(m['w'] * t)
def qd(m, t): return -m['part'] * m['W'] * math.sin(m['W'] * t) - m['A'] * m['w'] * math.sin(m['w'] * t) + m['B'] * m['w'] * math.cos(m['w'] * t)
def shape(m, x): ph = dot(m['k'], x); return nrm * (math.cos(ph) if m['kind'] == 0 else math.sin(ph))
def fields(modes):
    a = lambda p: [sum(m['e'][i] * shape(m, p[:3]) * q(m, p[3]) for m in modes) for i in range(3)]
    X = lambda p: [sum(m['e'][i] * shape(m, p[:3]) * qd(m, p[3]) for m in modes) for i in range(3)]
    C = lambda p: [sum(m['e'][i] * shape(m, p[:3]) * m['c0'] * math.cos(m['W'] * p[3]) for m in modes) for i in range(3)]
    return a, X, C
hD = 0.01
def D(f, i):
    def df(p):
        out = None
        for s, wgt in ((-2, 1 / 12.0), (-1, -8 / 12.0), (1, 8 / 12.0), (2, -1 / 12.0)):
            y = list(p); y[i] += s * hD; v = f(y); out = [wgt * a for a in v] if out is None else [o + wgt * a for o, a in zip(out, v)]
        return [o / hD for o in out]
    return df
def curl(f): return lambda p: (lambda d0, d1, d2: [d1[2] - d2[1], d2[0] - d0[2], d0[1] - d1[0]])(D(f, 0)(p), D(f, 1)(p), D(f, 2)(p))
def div(f): return lambda p: D(f, 0)(p)[0] + D(f, 1)(p)[1] + D(f, 2)(p)[2]
worst_bad = 0.0
for transverse in (True, False):
    modes = make(transverse); a, X, C = fields(modes); Y = curl(a)
    for _ in range(5):
        p = [random.uniform(0, L) for _ in range(3)] + [random.uniform(0, 2)]
        lhs = [rho * v for v in D(X, 3)(p)]; cY = curl(Y)(p); Cp = C(p)
        res = max(abs(lhs[i] + Hc * cY[i] - gam * Cp[i]) for i in range(3))
        if transverse:
            ok(res < 2e-5, "1 the equation of the field with its source")
            ok(max(abs(u - v) for u, v in zip(D(Y, 3)(p), curl(X)(p))) < 2e-5 and abs(div(Y)(p)) < 2e-5 and abs(div(X)(p)) < 2e-6, "1 the other three equations")
        else: worst_bad = max(worst_bad, res)
ok(worst_bad > 1e-2, "1 control: a polarization that is not transverse does not solve the equations")
modes = make(True); a, X, C = fields(modes); Y = curl(a)
def box(f, t, n=10):
    h = L / n; return sum(f([(i + 0.5) * h, (j + 0.5) * h, (k + 0.5) * h, t]) for i in range(n) for j in range(n) for k in range(n)) * h ** 3
def alpha(m, t): return (rho * m['w'] * q(m, t) + 1j * rho * qd(m, t)) / math.sqrt(2 * rho * m['w'] * a0)
for t in (0.0, 0.8):
    U = box(lambda p: rho / 2 * dot(X(p), X(p)) + Hc / 2 * dot(Y(p), Y(p)), t)
    Um = sum(rho / 2 * qd(m, t) ** 2 + rho / 2 * m['w'] ** 2 * q(m, t) ** 2 for m in modes)
    ok(abs(U - Um) < 1e-6 * Um, "2 the energy in the box is the sum over the coordinates")
    ok(abs(Um - sum(a0 * m['w'] * abs(alpha(m, t)) ** 2 for m in modes)) < 1e-12 * Um, "2 and the sum of a0 w |alpha|^2")
for m in modes:
    t = 0.6; h = 1e-5; lhs = 1j * (alpha(m, t + h) - alpha(m, t - h)) / (2 * h)
    rhs = m['w'] * alpha(m, t) - gam * m['c0'] * math.cos(m['W'] * t) / math.sqrt(2 * rho * m['w'] * a0)
    ok(abs(lhs - rhs) < 1e-6 * (1 + abs(rhs)), "3 the equation of the mode amplitude")
t = 0.5; h = 1e-4; Ut = lambda t: sum(rho / 2 * qd(m, t) ** 2 + rho / 2 * m['w'] ** 2 * q(m, t) ** 2 for m in modes)
work = gam * box(lambda p: dot(C(p), X(p)), t)
ok(abs((Ut(t + h) - Ut(t - h)) / (2 * h) - work) < 1e-5 * (1 + abs(work)) and abs(work) > 1e-3, "4 the rate of the energy is gam times the integral of C.X")
# 5 the energy of a state of the modes
t = 0.3; al = [alpha(m, t) for m in modes]; nq = [0, 3, 0, 1, 0, 0, 2, 0] * 2
num = [abs(x) ** 2 + r for x, r in zip(al, nq)]
E_state = sum(a0 * m['w'] * (n_ + 0.5) for m, n_ in zip(modes, num))
ok(abs(E_state - (Ut(t) + sum(a0 * m['w'] * r for m, r in zip(modes, nq)) + sum(a0 * m['w'] / 2 for m in modes))) < 1e-12 * E_state, "5 energy of the state = classical energy of the mean field + remainders + half quanta")
ok(E_state - Ut(t) > 0.5, "5 the part the mean field does not carry is not nought")
# 6 no limit of the half quanta
def sums(nmax):
    zp = 0.0; fl = 0.0; fx = 0.0
    for i in range(-nmax, nmax + 1):
        for j in range(-nmax, nmax + 1):
            for k in range(-nmax, nmax + 1):
                n2 = i * i + j * j + k * k
                if 0 < n2 <= nmax * nmax:
                    w = 2 * math.pi / L * math.sqrt(n2) * math.sqrt(Hc / rho); zp += 2 * a0 * w / 2; fl += 2 * a0 / (2 * rho * w * V); fx += 2 * a0 * w / (2 * rho * V)     # per wave vector: two polarizations
    return zp, fl, fx
z1, f1, x1 = sums(6); z2, f2, x2 = sums(12)
ok(abs(x2 / x1 / 16 - 1) < 0.15, "6 the mean square of the field X at a point grows as the fourth power of the cutoff")
w1 = 2 * math.pi / L * math.sqrt(Hc / rho); ok(abs(sums(1)[0] - 6 * a0 * w1) < 1e-12 and abs(sums(1)[1] - 6 * a0 / (rho * w1 * V)) < 1e-12, "6 the prefactors at the smallest cutoff: six wave vectors, two polarizations each")
ok(abs(z2 / z1 / 16 - 1) < 0.15 and abs(f2 / f1 / 4 - 1) < 0.15, "6 the half quanta grow as the fourth power of the cutoff, the mean square of the generator as its square")
print("checks:", cnt[0])
print("OK")
