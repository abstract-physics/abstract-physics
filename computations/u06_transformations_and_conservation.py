#!/usr/bin/env python3
"""U06 — transformations, dual spectra and the conservation law of the unified theory,
sections 10 and 11.

Standard library only. Exact arithmetic (fractions) except the quadrature of P5 and the symmetric differences of P4.

  P1  equations (19), (20): for random invertible 5x5 transformations J_5 of (t, x, s), the
      dual vector P' = J^-T P keeps the phase differential for every displacement and is
      the only vector that does; on a graph the effective pair (omega - kappa f_t,
      k + kappa grad f).
  P2  equation (21): for constant B with equal row sums b, B^n (1, 1) = b^n (1, 1), so the
      solution through (1, 1) is e^{b xi} (1, 1); with unequal row sums the two readings
      separate at first order; the tangency condition for a flow that is not linear: an
      example where the diagonal is invariant, and an example without uniqueness where the
      condition holds and a solution leaves the diagonal.
  P3  equation (22) from the matrix action E' = L E L^dagger, L = cosh(eta/2) + sinh(eta/2) n.sigma,
      for rational unit directions n and rational e^{eta/2}: the event components, the
      determinant, and the frequency from the inverse transpose.
  P4  equation (23) and the matching condition both ways; the rest mode; the invariant
      omega^2 - c^2 |k|^2; packets on a branch of fixed rest frequency (rational points);
      the branch of zero rest frequency.
  P5  equation (24): the relabelling counterexample; the integral form for a matched pair
      by quadrature; two frequencies with the same total integral and different
      integrals on a subinterval.
  P6  the general test (25) with a changing scale: the difference omega'/omega - dt'/dt
      computed from J_5 by the inverse transpose, for three transformations that mix scale
      with the clock, against closed forms; with the identity on the scale the difference
      does not depend on kappa and the rate of scale.
"""
from fractions import Fraction as F
import math
import random

random.seed(20261221)
checks = 0


def ok(cond, what):
    global checks
    if not cond:
        raise SystemExit("FAILED: " + what)
    checks += 1


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * (1 + abs(a) + abs(b))


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


def apply(m, v):
    return [sum(m[i][k] * v[k] for k in range(len(v))) for i in range(len(m))]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def inverse(a):
    n = len(a)
    m = [list(map(F, a[i])) + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c] != 0), None)
        if p is None:
            return None
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [t / pv for t in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                f = m[i][c]
                m[i] = [s - f * t for s, t in zip(m[i], m[c])]
    return [r[n:] for r in m]


# ---------------------------------------------------------------- P1
print("P1  equations (19), (20)")
cases = 0
while cases < 40:
    J = [[F(random.randint(-3, 3)) for _ in range(5)] for _ in range(5)]
    Ji = inverse(J)
    if Ji is None:
        continue
    P = [F(random.randint(-4, 4)) for _ in range(5)]
    Pp = apply(transpose(Ji), P)
    for _ in range(4):
        dZ = [F(random.randint(-4, 4)) for _ in range(5)]
        ok(dot(Pp, apply(J, dZ)) == dot(P, dZ), "the phase differential is kept")
    # uniqueness: a vector that keeps it on the five basis displacements is P'
    cols = transpose(J)                                   # cols[i] = J e_i
    sol = apply(inverse(cols), P)                         # solves sol . (J e_i) = P_i
    ok(sol == Pp, "the dual vector is unique")
    cases += 1
for _ in range(40):
    om, ka, ft, dt = [F(random.randint(-5, 5), random.randint(1, 3)) for _ in range(4)]
    k = [F(random.randint(-4, 4)) for _ in range(3)]
    p = [F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(3)]
    dx = [F(random.randint(-4, 4)) for _ in range(3)]
    ds = ft * dt + dot(p, dx)
    ok(om * dt - dot(k, dx) - ka * ds == (om - ka * ft) * dt - dot([a + ka * b for a, b in zip(k, p)], dx), "on a graph")
print("    40 invertible transformations of (t, x, s): P' = J^-T P keeps P.dZ and is the only such vector;")
print("    40 graphs: the effective pair (omega - kappa f_t, k + kappa grad f)")

# ---------------------------------------------------------------- P2
print("P2  equation (21) and the tangency condition")
for _ in range(30):
    b = F(random.randint(-4, 4), random.randint(1, 3))
    b12, b21 = F(random.randint(-4, 4)), F(random.randint(-4, 4))
    B = [[b - b12, b12], [b21, b - b21]]
    v = [F(1), F(1)]
    for n in range(1, 7):
        v = apply(B, v)
        ok(v == [b ** n, b ** n], "B^n (1,1) = b^n (1,1)")
    u = apply([[b - b12, b12], [b21, b - b21 + 1]], [F(1), F(1)])            # row sums b and b + 1
    ok(u[0] != u[1], "with unequal row sums the two readings separate")
# a flow that is not linear with V_1 = V_2 on the diagonal: y1' = y1^2, y2' = y1 y2; solution y1 = y2 = 1/(1 - xi)
N = 10
ser = [F(1)] * N                                          # 1/(1 - xi) = sum xi^n
d = lambda s_: [s_[k + 1] * (k + 1) for k in range(len(s_) - 1)]
mul = lambda a_, b_: [sum(a_[i] * b_[k - i] for i in range(k + 1)) for k in range(min(len(a_), len(b_)))]
ok(d(ser) == mul(ser, ser)[:N - 1], "the diagonal solution of the flow")
# without uniqueness: (y1 - y2)' = 3 (y1 - y2)^(2/3) vanishes on the diagonal; d = 0 and d = xi^3 both solve it
dpoly = [F(0), F(0), F(0), F(1)]                         # d(xi) = xi^3 as coefficients
dder = d(dpoly)                                            # its derivative, 3 xi^2
ev = lambda poly, x: sum(c_ * x ** n_ for n_, c_ in enumerate(poly))
for xi in (F(1, 2), F(2), F(3, 7)):
    ok(ev(dder, xi) ** 3 == 27 * ev(dpoly, xi) ** 2 and ev(dder, xi) >= 0, "d = xi^3 solves d' = 3 d^(2/3) (in cubes)")
# the flow V = (3 |y1 - y2|^(2/3), 0): both (1, 1) and (1 + xi^3, 1) are solutions through (1, 1)
print("    30 matrices with equal row sums b: B^n (1,1) = b^n (1,1) for n up to 6; with unequal sums the readings separate;")
print("    y1' = y1^2, y2' = y1 y2: the diagonal solution 1/(1 - xi), by series; (y1 - y2)' = 3 (y1 - y2)^(2/3):")
print("    the condition holds on the diagonal and y1 - y2 = xi^3 leaves it (the flow is not unique there)")

# ---------------------------------------------------------------- P3
print("P3  equation (22) from the matrix action")
PAULI = [[[(0, 0), (1, 0)], [(1, 0), (0, 0)]], [[(0, 0), (0, -1)], [(0, 1), (0, 0)]], [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]]
cm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
ca = lambda a, b: (a[0] + b[0], a[1] + b[1])


def herm(t0, x):                                          # t0 1 + x.sigma
    return [[ca((F(t0) if i == j else F(0), F(0)), (sum(x[k] * PAULI[k][i][j][0] for k in range(3)), sum(x[k] * PAULI[k][i][j][1] for k in range(3))))
             for j in range(2)] for i in range(2)]


def cmm(a, b):
    return [[ca(cm(a[i][0], b[0][j]), cm(a[i][1], b[1][j])) for j in range(2)] for i in range(2)]


def read(M):                                              # components (t0, x) of a self-adjoint matrix
    t0 = (M[0][0][0] + M[1][1][0]) / 2
    return t0, [M[0][1][0], M[1][0][1], (M[0][0][0] - M[1][1][0]) / 2]


def det(M):
    return ca(cm(M[0][0], M[1][1]), tuple(-t for t in cm(M[0][1], M[1][0])))


DIRS = [[F(0), F(0), F(1)], [F(2, 3), F(1, 3), F(2, 3)], [F(3, 5), F(0), F(4, 5)], [F(2, 7), F(3, 7), F(6, 7)]]
for n in DIRS:
    assert dot(n, n) == 1
    for a in (F(2), F(3, 2), F(1, 3)):                    # a = e^{eta/2}
        ch2, sh2 = (a + 1 / a) / 2, (a - 1 / a) / 2       # cosh, sinh of eta/2
        ch, sh = (a * a + 1 / (a * a)) / 2, (a * a - 1 / (a * a)) / 2
        L = herm(ch2, [sh2 * t for t in n])               # self-adjoint, so L^dagger = L
        ok(det(L) == (1, 0), "det L = 1")
        c = F(3, 2)
        rows = []
        for _ in range(4):
            dt = F(random.randint(-4, 4), random.randint(1, 3))
            dx = [F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(3)]
            E = herm(c * dt, dx)
            Ep = cmm(cmm(L, E), L)
            ok(det(Ep) == det(E) and det(E) == (c * c * dt * dt - dot(dx, dx), 0), "the determinant is kept")
            ctp, dxp = read(Ep)
            par = dot(n, dx)
            ok(ctp / c == ch * dt + sh * par / c, "dt' of (22)")
            ok(dot(n, dxp) == c * sh * dt + ch * par, "dx'_parallel of (22)")
            ok([dxp[i] - dot(n, dxp) * n[i] for i in range(3)] == [dx[i] - par * n[i] for i in range(3)], "dx'_perp of (22)")
        # the 4x4 map on (t, x) and the frequency by the inverse transpose
        basis = [[F(int(i == j)) for j in range(4)] for i in range(4)]
        Lam = []
        for e in basis:
            ctp, dxp = read(cmm(cmm(L, herm(c * e[0], e[1:])), L))
            Lam.append([ctp / c] + dxp)
        Lam = transpose(Lam)
        om = F(5, 2)
        k = [F(1, 2), F(-1, 3), F(2)]
        Pp = apply(transpose(inverse(Lam)), [om] + [-t for t in k])
        ok(Pp[0] == ch * om + c * sh * dot(n, k), "omega' of (22) from the inverse transpose")
# the same L applied to a state matrix R changes its scale reading r = sqrt(Tr R^2), although det L = 1
for a in (F(2), F(3, 2), F(1, 3)):
    L = herm((a + 1 / a) / 2, [F(0), F(0), (a - 1 / a) / 2])
    for R in (herm(F(1), [F(0)] * 3), herm(F(2), [F(1, 2), F(0), F(1)])):
        Rp = cmm(cmm(L, R), L)
        tr2 = lambda M: ca(cmm(M, M)[0][0], cmm(M, M)[1][1])[0]
        ok(det(Rp) == det(R), "applied to the state: the determinant is kept")
        t0_, x_ = read(R)
        kept = (x_[2] == -t0_ * ((a - 1 / a) / (a + 1 / a)))   # x_parallel = -t0 tanh(eta/2)
        ok((tr2(Rp) == tr2(R)) == kept, "Tr R^2 is kept exactly when x_parallel = -t0 tanh(eta/2)")
# an example: a = 2, R = diag(2/5, 8/5): Tr R^2 is kept
L = herm((F(2) + F(1, 2)) / 2, [F(0), F(0), (F(2) - F(1, 2)) / 2])
R = herm(F(1), [F(0), F(0), F(-3, 5)])
Rp = cmm(cmm(L, R), L)
ok(read(R) == (F(1), [F(0), F(0), F(-3, 5)]) and read(Rp) == (F(1), [F(0), F(0), F(3, 5)]) and tr2(Rp) == tr2(R), "a state whose Tr R^2 is kept")
print("    applied to a state matrix the same L keeps det R; Tr R^2 changes except when x_parallel = -t0 tanh(eta/2)")
print("    (7 cases, one of them with Tr R^2 kept)")
print("    4 rational directions, 3 values of e^{eta/2}: L E L^dagger gives dt', dx' of (22) and keeps the determinant;")
print("    the frequency from the inverse transpose is cosh(eta) omega + c sinh(eta) k_parallel")

# ---------------------------------------------------------------- P4
print("P4  equation (23) and the matching condition")
c = F(3, 2)
for _ in range(40):
    a = F(random.randint(2, 5), random.randint(1, 2))
    if a == 1:
        continue
    ch, sh = (a * a + 1 / (a * a)) / 2, (a * a - 1 / (a * a)) / 2
    om = F(random.randint(1, 6), random.randint(1, 3))
    k = [F(random.randint(-3, 3), random.randint(1, 3)) for _ in range(3)]
    u = [F(random.randint(-3, 3), random.randint(1, 4)) for _ in range(3)]
    def difference(n, k_=k, u_=u):
        w_ratio = (ch * om + c * sh * dot(n, k_)) / om
        t_ratio = ch + sh * dot(n, u_) / c
        return w_ratio - t_ratio
    for n in DIRS:
        ok(difference(n) == sh * dot(n, [c * ki / om - ui / c for ki, ui in zip(k, u)]), "(23)")
    matched = [om * ui / (c * c) for ui in u]
    ok(all(difference(n, matched) == 0 for n in DIRS), "matching gives conservation")
    axes = [[F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)]]
    ok(all(difference(n) == 0 for n in axes) == (k == matched), "conservation for the three axes only under matching")
    ok(difference(axes[0], [F(0)] * 3, [F(0)] * 3) == 0, "rest mode: the two ratios agree")
# the invariant and packets: rational points of omega^2 = Om^2 + c^2 k^2
for (Om, ck, om) in ((F(3), F(4), F(5)), (F(5), F(12), F(13)), (F(8), F(15), F(17))):
    k1 = ck / c
    assert om * om - c * c * k1 * k1 == Om * Om
    # the rate d omega / d k computed by a symmetric difference of omega(k) = sqrt(Om^2 + c^2 k^2), in three dimensions
    kv3 = [float(k1) * t for t in (2 / 3, 1 / 3, 2 / 3)]
    wfun = lambda kk: math.sqrt(float(Om) ** 2 + float(c) ** 2 * sum(t * t for t in kk))
    hstep = 1e-5
    u3 = [(wfun([kv3[j] + (hstep if j == i else 0) for j in range(3)]) - wfun([kv3[j] - (hstep if j == i else 0) for j in range(3)])) / (2 * hstep) for i in range(3)]
    ok(all(close(kv3[i], wfun(kv3) * u3[i] / float(c) ** 2, 1e-7) for i in range(3)), "packets with u = grad_k omega satisfy the matching condition")
    for a in (F(2), F(1, 3)):
        ch, sh = (a * a + 1 / (a * a)) / 2, (a * a - 1 / (a * a)) / 2
        om2, k2 = ch * om + c * sh * k1, ch * k1 + sh * om / c
        ok(om2 * om2 - c * c * k2 * k2 == Om * Om, "the invariant")
# zero rest frequency: omega = c |k|, u = c k/|k|
for kv in ([F(3), F(4), F(0)], [F(2), F(-3), F(6)]):
    kf = [float(t) for t in kv]
    wfun0 = lambda kk: float(c) * math.sqrt(sum(t * t for t in kk))
    hstep = 1e-5
    u0 = [(wfun0([kf[j] + (hstep if j == i else 0) for j in range(3)]) - wfun0([kf[j] - (hstep if j == i else 0) for j in range(3)])) / (2 * hstep) for i in range(3)]
    ok(all(close(kf[i], wfun0(kf) * u0[i] / float(c) ** 2, 1e-7) for i in range(3)), "the branch of zero rest frequency satisfies the matching condition")
print("    (23) on 4 directions for random k, u; conservation on the three axes exactly under k = omega u / c^2;")
print("    rest mode; the invariant omega^2 - c^2 k^2 on 3 rational branches with packets; the branch omega = c |k|")

# ---------------------------------------------------------------- P5
print("P5  equation (24)")
a, omega0 = F(2), F(5)
theta = lambda t: omega0 * t                              # the phase in the first labelling
theta_p = lambda tp: theta(tp / a)                        # the same phase read at t' = a t
t1, t2 = F(1), F(3)
time_ratio = (a * t2 - a * t1) / (t2 - t1)
omega_p = (theta_p(a * t2) - theta_p(a * t1)) / (a * t2 - a * t1)
ok(time_ratio == 2 and omega_p / omega0 == F(1, 2), "relabelling t' = 2t: time ratio 2, frequency ratio 1/2")
ok(omega_p * (a * t2 - a * t1) == omega0 * (t2 - t1), "the phase increment is kept")
ok(time_ratio != omega_p / omega0, "so phase invariance alone does not give (24)")
# a matched pair: t' = f(t) = t + t^3/3, 1/omega(t) = q(t) = 1 + t; then 1/omega'(f(t)) = q(t)/f'(t)
f = lambda t: t + t ** 3 / 3
fp = lambda t: 1 + t * t
q = lambda t: 1 + t


def finv(y):
    lo, hi = 0.0, 3.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if f(mid) < y:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def simpson(g, lo, hi, n=2000):
    h = (hi - lo) / n
    return h / 3 * (g(lo) + g(hi) + sum((4 if i % 2 else 2) * g(lo + i * h) for i in range(1, n)))


inv_omega_prime = lambda tp: q(finv(tp)) / fp(finv(tp))
for lo, hi in ((0.0, 1.0), (0.2, 0.7), (1.0, 2.0)):
    left = simpson(inv_omega_prime, f(lo), f(hi))
    right = (hi + hi * hi / 2) - (lo + lo * lo / 2)       # exact integral of q
    ok(close(left, right, 1e-8), "the integral form on a subinterval")
# one total integral does not suffice: 1/omega = 1 and 1/omega' = 2 t' on [0, 1], t' = t
anti = lambda t: t / 2 + t * t / 2                        # antiderivative of 1/omega' = 1/2 + t' (positive frequency)
ok(anti(F(1)) - anti(F(0)) == F(1) - F(0), "equal integrals on [0, 1]")
ok(anti(F(1, 2)) - anti(F(0)) == F(3, 8), "3/8 on [0, 1/2], where the other gives 1/2")
print("    relabelling: ratios 2 and 1/2; a matched pair t' = t + t^3/3: the integrals agree on 3 subintervals;")
print("    1/omega = 1 against 1/omega' = 1/2 + t': equal integrals on [0, 1], 1/2 against 3/8 on [0, 1/2]")

# ---------------------------------------------------------------- P6
print("P6  the general test (25) with a changing scale")


def difference5(J, om, k, ka, u, sdot):
    """omega'/omega - dt'/dt from J_5: e_t^T J^-T P / omega - e_t^T J v."""
    P = [om] + [-t for t in k] + [-ka]
    v = [F(1)] + list(u) + [sdot]
    return apply(transpose(inverse(J)), P)[0] / om - apply(J, v)[0]


I5 = [[F(int(i == j)) for j in range(5)] for i in range(5)]
for _ in range(30):
    om = F(random.randint(1, 6), random.randint(1, 3))
    k = [F(random.randint(-3, 3)) for _ in range(3)]
    ka = F(random.randint(-4, 4), random.randint(1, 3))
    u = [F(random.randint(-3, 3), random.randint(1, 4)) for _ in range(3)]
    sdot = F(random.randint(-4, 4), random.randint(1, 3))
    al, be = F(random.randint(-3, 3), random.randint(1, 3)), F(random.randint(-3, 3), random.randint(1, 3))
    Ja = [row[:] for row in I5]; Ja[0][4] = al             # t' = t + alpha s
    ok(difference5(Ja, om, k, ka, u, sdot) == -al * sdot, "t' = t + alpha s: -alpha sdot")
    Jb = [row[:] for row in I5]; Jb[4][0] = be             # s' = s + beta t
    ok(difference5(Jb, om, k, ka, u, sdot) == be * ka / om, "s' = s + beta t: beta kappa / omega")
    a = F(random.randint(2, 4)); cs = F(random.randint(1, 4), random.randint(1, 2))
    ch, sh = (a * a + 1 / (a * a)) / 2, (a * a - 1 / (a * a)) / 2
    Jc = [row[:] for row in I5]; Jc[0][0] = ch; Jc[0][4] = sh / cs; Jc[4][0] = cs * sh; Jc[4][4] = ch
    ok(difference5(Jc, om, k, ka, u, sdot) == sh * (cs * ka / om - sdot / cs), "hyperbolic mixing of t and s")
    # the comparison of (22) along the first axis with the identity on the scale: no dependence on kappa, sdot
    c = F(3, 2)
    Jd = [row[:] for row in I5]; Jd[0][0] = ch; Jd[0][1] = sh / c; Jd[1][0] = c * sh; Jd[1][1] = ch
    d1 = difference5(Jd, om, k, ka, u, sdot)
    ok(d1 == sh * (c * k[0] / om - u[0] / c) and d1 == difference5(Jd, om, k, ka + 1, u, sdot + 2), "identity on the scale")
    # composed: the comparison of (22) followed by t' = t + alpha s
    Je = matmul(Ja, Jd)
    ok(difference5(Je, om, k, ka, u, sdot) == sh * (c * k[0] / om - u[0] / c) - al * sdot, "composition")
print("    30 cases each: t' = t + alpha s gives -alpha sdot; s' = s + beta t gives beta kappa / omega;")
print("    a hyperbolic mixing of t and s with constant c_s gives sinh(zeta) (c_s kappa/omega - sdot/c_s);")
print("    with the identity on the scale the difference is (23) whatever kappa and sdot; composed: the sum")

print("checks: %d" % checks)
print("OK")
