"""U36: the static spherical exterior family under conditions E and M (the study of scale
actions, sections 10.3 to 10.5).  Standard library only; floating point.
"""
import math
import random

random.seed(20261240)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ------------------------------------------------------------------ curvature of a metric given as a function, by differences
def inv4(g):
    n = 4
    m = [row[:] + [float(i == j) for j in range(n)] for i, row in enumerate(g)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(m[r][c]))
        m[c], m[piv] = m[piv], m[c]
        p = m[c][c]
        m[c] = [x / p for x in m[c]]
        for r in range(n):
            if r != c:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def christoffel(metric, x, h=1e-4):
    g = metric(x)
    gi = inv4(g)
    dg = []
    for c in range(4):
        xp, xm = x[:], x[:]
        xp[c] += h
        xm[c] -= h
        gp, gm = metric(xp), metric(xm)
        dg.append([[(gp[a][b] - gm[a][b]) / (2 * h) for b in range(4)] for a in range(4)])
    return [[[0.5 * sum(gi[a][d] * (dg[b][d][c] + dg[c][b][d] - dg[d][b][c]) for d in range(4)) for c in range(4)] for b in range(4)] for a in range(4)]


def riemann(metric, x, h=1e-3):
    G = christoffel(metric, x)
    dG = []
    for c in range(4):
        xp, xm = x[:], x[:]
        xp[c] += h
        xm[c] -= h
        Gp, Gm = christoffel(metric, xp), christoffel(metric, xm)
        dG.append([[[(Gp[a][b][d] - Gm[a][b][d]) / (2 * h) for d in range(4)] for b in range(4)] for a in range(4)])
    R = [[[[dG[c][a][d][b] - dG[d][a][c][b] + sum(G[a][c][e] * G[e][d][b] - G[a][d][e] * G[e][c][b] for e in range(4))
            for d in range(4)] for c in range(4)] for b in range(4)] for a in range(4)]
    return R, G


def family(Afun):
    def metric(x):
        T, r, th, ph = x
        A = Afun(r)
        return [[A, 0, 0, 0], [0, -1 / A, 0, 0], [0, 0, -r * r, 0], [0, 0, 0, -r * r * math.sin(th) ** 2]]
    return metric


def invariants(Afun, r, th=1.1):
    metric = family(Afun)
    x = [0.0, r, th, 0.4]
    R, G = riemann(metric, x)
    g = metric(x)
    gi = inv4(g)
    ricci = [[sum(R[a][b][a][d] for a in range(4)) for d in range(4)] for b in range(4)]
    low = [[[[sum(g[a][e] * R[e][b][c][d] for e in range(4)) for d in range(4)] for c in range(4)] for b in range(4)] for a in range(4)]
    kret = sum(low[a][b][c][d] * gi[a][a] * gi[b][b] * gi[c][c] * gi[d][d] * low[a][b][c][d] for a in range(4) for b in range(4) for c in range(4) for d in range(4))
    return ricci, kret, G


m = 0.4
A1 = lambda r: 1 - 2 * m / r
A2 = lambda r: math.exp(-2 * m / r)
good, kk = True, []
for r in (3.0, 5.0, 9.0):
    ricci, kret, G = invariants(A1, r)
    good &= max(abs(ricci[a][b]) for a in range(4) for b in range(4)) < 2e-5
    good &= abs(kret - 48 * m * m / r ** 6) < 2e-3 * 48 * m * m / r ** 6
    A, Ap = A1(r), 2 * m / r ** 2
    good &= abs(G[0][0][1] - Ap / (2 * A)) < 1e-6 and abs(G[1][0][0] - A * Ap / 2) < 1e-6 and abs(G[1][1][1] + Ap / (2 * A)) < 1e-6
    good &= abs(G[1][2][2] + A * r) < 1e-6 and abs(G[2][1][2] - 1 / r) < 1e-6
    th = 1.1
    expected = {(0, 0, 1): Ap / (2 * A), (0, 1, 0): Ap / (2 * A), (1, 0, 0): A * Ap / 2, (1, 1, 1): -Ap / (2 * A),
                (1, 2, 2): -A * r, (1, 3, 3): -A * r * math.sin(th) ** 2, (2, 1, 2): 1 / r, (2, 2, 1): 1 / r,
                (3, 1, 3): 1 / r, (3, 3, 1): 1 / r, (2, 3, 3): -math.sin(th) * math.cos(th),
                (3, 2, 3): math.cos(th) / math.sin(th), (3, 3, 2): math.cos(th) / math.sin(th)}
    good &= all(abs(G[a][b][c] - expected.get((a, b, c), 0.0)) < 1e-6 for a in range(4) for b in range(4) for c in range(4))
    kk.append(kret * r ** 6 / (m * m))
ok("the first profile A = 1 - 2m/r, with the connection and curvature computed from the metric by differences at three radii: all the connection symbols (the nine kinds of the study, every other one nought), a vanishing Ricci array, and the quadratic invariant 48 m^2/r^6 (%.3f, %.3f, %.3f in units of m^2/r^6); the curvature is not nought, so the geometry is not a change of coordinates" % tuple(kk), good)
good, vals = True, []
for r in (3.0, 5.0, 9.0):
    ricci, kret, G = invariants(A2, r)
    A = A2(r)
    Ap, App = 2 * m * A / r ** 2, (4 * m * m / r ** 4 - 4 * m / r ** 3) * A
    good &= abs(ricci[0][0] - A * (App / 2 + Ap / r)) < 2e-5 and abs(ricci[1][1] + (App / 2 + Ap / r) / A) < 2e-5
    good &= abs(ricci[2][2] - (1 - (Ap * r + A))) < 2e-5 and abs(A * (App / 2 + Ap / r) - 2 * m * m * A * A / r ** 4) < 1e-12
    good &= abs(ricci[3][3] - math.sin(1.1) ** 2 * ricci[2][2]) < 2e-5
    good &= max(abs(ricci[a][b]) for a in range(4) for b in range(4) if a != b) < 2e-5
    kform = App ** 2 + 4 * (Ap / r) ** 2 + 4 * ((1 - A) / r ** 2) ** 2      # the quadratic invariant for a general profile
    good &= abs(kret - kform) < 2e-3 * kform
    vals.append(ricci[0][0])
ok("the general identities of the family on the second profile A = e^(-2m/r): R_TT = A (A''/2 + A'/r), R_rr = -(A''/2 + A'/r)/A, R_thth = 1 - (A r)', R_phph = sin^2 R_thth, no other component, and the quadratic invariant A''^2 + 4 (A'/r)^2 + 4 ((1 - A)/r^2)^2, all computed from the metric, with A''/2 + A'/r = 2 m^2 A / r^4 not nought (R_TT = %.2e, %.2e, %.2e): this profile has the same leading weak field and is not Ricci-flat" % tuple(vals),
   good and all(v > 1e-6 for v in vals))

# ------------------------------------------------------------------ the flux law, and the generation law in the radius
good = True
for _ in range(200):
    r = random.uniform(2.5 * m, 20.0)
    C0, C1 = random.uniform(-2, 2), random.uniform(-2, 2)
    Ap, App = -C1 / r ** 2, 2 * C1 / r ** 3                    # the general solution C0 + C1/r of the flux law
    good &= abs(2 * r * Ap + r * r * App) < 1e-12 and abs(App / 2 + Ap / r) < 1e-12
    Ap, App = random.uniform(-1, 1), random.uniform(-1, 1)     # arbitrary derivatives: the rate of the flux is 2 r^2 times the other expression
    good &= abs((2 * r * Ap + r * r * App) - 2 * r * r * (App / 2 + Ap / r)) < 1e-9
    # and the rate of the flux r^2 A' itself, by differences, for a profile that is not of the form C0 + C1/r
    Aq = lambda x: 1 - 2 * m / x + 0.3 / x ** 2
    hq = 1e-4
    flux = lambda x: x * x * (Aq(x + hq) - Aq(x - hq)) / (2 * hq)
    dflux = (flux(r + hq) - flux(r - hq)) / (2 * hq)
    Aqp, Aqpp = 2 * m / r ** 2 - 0.6 / r ** 3, -4 * m / r ** 3 + 1.8 / r ** 4
    good &= abs(dflux - 2 * r * r * (Aqpp / 2 + Aqp / r)) < 1e-4 and abs(Aqpp / 2 + Aqp / r) > 1e-9
    if r > 2 * m * 1.05:
        sig = lambda x: 0.5 * math.log(1 - 2 * m / x)
        h = 1e-4
        s1 = (sig(r + h) - sig(r - h)) / (2 * h)
        s2 = (sig(r + h) - 2 * sig(r) + sig(r - h)) / (h * h)
        good &= abs(s1 - m / (r * (r - 2 * m))) < 1e-6 * (1 + abs(s1)) and abs(s2 + 2 * m * (r - m) / (r * r * (r - 2 * m) ** 2)) < 1e-4 * (1 + abs(s2))
ok("200 random radii: the profiles C0 + C1/r have constant flux r^2 A'; the rate of the flux is 2 r^2 (A''/2 + A'/r), also by differences for a profile with a further term, whose flux is not constant; for sigma = (1/2) log(1 - 2m/r) the rate is m/(r(r - 2m)) and the second rate -2m(r - m)/(r^2 (r - 2m)^2), the two rates that enter the radial generator sigma' H and its source", good)

# ------------------------------------------------------------------ clocks, the radial signal, a body at rest
def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return (f(a) + f(b) + 4 * sum(f(a + (2 * i + 1) * h) for i in range(n // 2)) + 2 * sum(f(a + 2 * i * h) for i in range(1, n // 2))) * h / 3


good = True
for _ in range(50):
    r1 = random.uniform(2.3 * m, 6.0)
    r2 = r1 + random.uniform(0.5, 10.0)
    num = simpson(lambda r: 1 / A1(r), r1, r2)
    good &= abs(num - (r2 - r1 + 2 * m * math.log((r2 - 2 * m) / (r1 - 2 * m)))) < 1e-8 * (1 + num)
    good &= abs(-(A1(r1) * 2 * m / r1 ** 2) / 2 - (-m / r1 ** 2 + 2 * m * m / r1 ** 3)) < 1e-12
ok("50 random pairs of radii: the time of an outgoing radial signal is r2 - r1 + 2m log((r2 - 2m)/(r1 - 2m)) (against a numerical integral of 1/A); the initial acceleration of a body at rest is -m/r^2 + 2 m^2/r^3 in units of c0^2", good)

# ------------------------------------------------------------------ orbits: the first integral, light bending, the advance
def orbit(y0, yp0, eps, hh, mm_, phi_end, steps):
    """Integrate y'' + y = m eps / h^2 + 3 m y^2 by the fourth-order Runge-Kutta rule; returns the lists of phi, y, y'."""
    f = lambda y: mm_ * eps / hh ** 2 + 3 * mm_ * y * y - y
    dphi = phi_end / steps
    y, yp, out = y0, yp0, [(0.0, y0, yp0)]
    for i in range(steps):
        k1y, k1p = yp, f(y)
        k2y, k2p = yp + dphi * k1p / 2, f(y + dphi * k1y / 2)
        k3y, k3p = yp + dphi * k2p / 2, f(y + dphi * k2y / 2)
        k4y, k4p = yp + dphi * k3p, f(y + dphi * k3y)
        y += dphi * (k1y + 2 * k2y + 2 * k3y + k4y) / 6
        yp += dphi * (k1p + 2 * k2p + 2 * k3p + k4p) / 6
        out.append(((i + 1) * dphi, y, yp))
    return out


# the equation of second order is that of the geodesics of the metric of this file: at random points of the plane
# theta = pi/2, with the accelerations from the Christoffel symbols computed above, y = 1/r as a function of phi
# has y'' = -r'' r^2 / h^2 (h = r^2 phi', which the geodesic keeps), and this equals m eps / h^2 + 3 m y^2 - y
rnd = random.Random(36)
worst_eq, worst_h = 0.0, 0.0
for eps_ in (1, 0):
    for _ in range(20):
        mg = rnd.uniform(0.05, 0.4); rr_ = rnd.uniform(6 * mg + 1.0, 20.0)
        vr, vp = rnd.uniform(-0.3, 0.3), rnd.uniform(0.02, 0.1)
        Ag = 1 - 2 * mg / rr_
        vt = math.sqrt((eps_ + vr * vr / Ag + rr_ * rr_ * vp * vp) / Ag)      # the norm of the tangent is eps
        Gc = christoffel(family(lambda r, mg=mg: 1 - 2 * mg / r), [0.0, rr_, math.pi / 2, 0.3])
        u_ = [vt, vr, 0.0, vp]
        acc = [-sum(Gc[a][b][c] * u_[b] * u_[c] for b in range(4) for c in range(4)) for a in range(4)]
        hg = rr_ * rr_ * vp
        worst_h = max(worst_h, abs(2 * rr_ * vr * vp + rr_ * rr_ * acc[3]) / abs(hg))
        ypp = -acc[1] * rr_ * rr_ / hg ** 2
        rhs = mg * eps_ / hg ** 2 + 3 * mg / rr_ ** 2 - 1 / rr_
        worst_eq = max(worst_eq, abs(ypp - rhs) / (abs(rhs) + abs(1 / rr_)))
ok("the orbit equation y'' + y = m eps / h^2 + 3 m y^2 is that of the geodesics of the metric: at 40 random points and tangents (20 of bodies, 20 of light), with the accelerations from the Christoffel symbols, the two sides agree within %.0e and r^2 phi' is kept within %.0e" % (1e-6, 1e-6),
   worst_eq < 1e-6 and worst_h < 1e-6)

# the first integral (y')^2 + y^2 - 2 m eps y / h^2 - 2 m y^3 is constant along the equation of second order
mm_, hh = 0.01, 0.5
tr = orbit(1.2 * mm_ / hh ** 2, 0.0, 1, hh, mm_, 30.0, 60000)
first = [yp * yp + y * y - 2 * mm_ * y / hh ** 2 - 2 * mm_ * y ** 3 for _, y, yp in tr]
ok("along a bound solution of y'' + y = m/h^2 + 3 m y^2 the first integral (y')^2 + y^2 - 2 m y/h^2 - 2 m y^3 stays constant (variation %.1e over 30 radians)" % (max(first) - min(first)),
   max(first) - min(first) < 1e-12)
# the advance of the pericentre: the angle between successive maxima of y, against 6 pi m / p
adv = []
for mval in (0.002, 0.001, 0.0005):
    p_, e_ = 1.0, 0.4
    hval = math.sqrt(mval * p_)
    tr = orbit((1 + e_) / p_, 0.0, 1, hval, mval, 14.0, 280000)
    # the next maximum of y after the start: y' changes sign from + to - near 2 pi
    phis = [ph for (ph, y, yp), (ph2, y2, yp2) in zip(tr, tr[1:]) if yp > 0 >= yp2 and ph > 3.0]
    j = next(i for i, (ph, y, yp) in enumerate(tr) if ph >= phis[0])
    ph0, _, yp0 = tr[j - 1]
    ph1, _, yp1 = tr[j]
    root = ph0 + (ph1 - ph0) * yp0 / (yp0 - yp1)
    adv.append((root - 2 * math.pi) / (6 * math.pi * mval / p_))
ok("the advance of the pericentre at eccentricity 0.4, from the orbit equation integrated numerically, over 6 pi m/p: %.4f, %.4f, %.4f for m/p = 0.002, 0.001, 0.0005 - the excess over one is proportional to m/p (it halves with it: ratios %.3f, %.3f), so the limit is one" % (tuple(adv) + ((adv[0] - 1) / (adv[1] - 1), (adv[1] - 1) / (adv[2] - 1))),
   abs((adv[0] - 1) / (adv[1] - 1) - 2) < 0.05 and abs((adv[1] - 1) / (adv[2] - 1) - 2) < 0.05 and abs(adv[2] - 1) < 0.01)
bend = []
for mval in (0.004, 0.002, 0.001):
    b_ = 1.0
    # a null ray: y'' + y = 3 m y^2, started at closest approach y = y_max with y' = 0 where (y')^2 = 1/b^2 - y^2 + 2 m y^3 vanishes
    ym = 1.0 / b_
    for _ in range(60):
        ym = ym - (1 / b_ ** 2 - ym * ym + 2 * mval * ym ** 3) / (-2 * ym + 6 * mval * ym * ym)
    tr = orbit(ym, 0.0, 0, 1.0, mval, 2.2, 220000)
    j = next(i for i, (ph, y, yp) in enumerate(tr) if y <= 0)
    ph0, y0_, _ = tr[j - 1]
    ph1, y1_, _ = tr[j]
    half = ph0 + (ph1 - ph0) * y0_ / (y0_ - y1_)             # the angle from closest approach to infinity
    bend.append((2 * half - math.pi) / (4 * mval / b_))
ok("the bending of a light ray, from the orbit equation integrated from closest approach to infinity, over 4 m/b: %.4f, %.4f, %.4f for m/b = 0.004, 0.002, 0.001 - the excess over one halves with m/b (ratios %.3f, %.3f) and equals (15 pi/16) m/b, the known term of second order (%.4f against %.4f at 0.001)" % (tuple(bend) + ((bend[0] - 1) / (bend[1] - 1), (bend[1] - 1) / (bend[2] - 1), bend[2] - 1, 15 * math.pi / 16 * 0.001)),
   abs((bend[0] - 1) / (bend[1] - 1) - 2) < 0.05 and abs((bend[1] - 1) / (bend[2] - 1) - 2) < 0.05 and abs(bend[2] - 1 - 15 * math.pi / 16 * 0.001) < 2e-4)
# circular orbits: constant solutions of the equation of second order
mval, hval = 0.01, 0.4
disc = 1 - 12 * mval * mval / hval ** 2
yc = (1 - math.sqrt(disc)) / (6 * mval)
# the same radius from the radial equation: a stationary point of U(y) = (1 - 2 m y)(1 + h^2 y^2) in rdot^2 = E^2 - U
Uy = lambda y: (1 - 2 * mval * y) * (1 + hval ** 2 * y * y)
dU = (Uy(yc + 1e-6) - Uy(yc - 1e-6)) / 2e-6
ok("a circular orbit: the constant solution of the equation of second order, y = %.5f, is a stationary point of the radial potential (1 - 2my)(1 + h^2 y^2) (its derivative there: %.1e); along it y' vanishes identically, so the equation of second order is obtained there from the radial equation and not by dividing the differentiated first integral by y'" % (yc, dU),
   abs(yc - mval / hval ** 2 - 3 * mval * yc * yc) < 1e-14 and abs(dU) < 1e-8)
dy = lambda phi, mv, b: mv * (3 + math.cos(2 * phi)) / (2 * b * b)
res = max(abs((dy(ph + 1e-3, 0.01, 1.3) - 2 * dy(ph, 0.01, 1.3) + dy(ph - 1e-3, 0.01, 1.3)) / 1e-6 + dy(ph, 0.01, 1.3) - 3 * 0.01 * (1 - math.cos(2 * ph)) / (2 * 1.3 ** 2)) for ph in (0.3, 1.1, 2.4))
def root_near(guess, mv, b):
    f = lambda phi: math.sin(phi) / b + dy(phi, mv, b)
    lo, hi = guess - 0.2, guess + 0.2
    for _ in range(80):
        mid = (lo + hi) / 2
        if (f(lo) > 0) == (f(mid) > 0):
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2
mv, bb = 0.002, 1.3
r0, r1 = root_near(0.0, mv, bb), root_near(math.pi, mv, bb)
ok("the first correction of a light ray, m (3 + cos 2 phi)/(2 b^2), solves its equation (residual %.1e by differences), and the roots of the corrected ray, found numerically, are at %.6f and pi + %.6f against -2m/b and pi + 2m/b with 2m/b = %.6f" % (res, r0, r1 - math.pi, 2 * mv / bb),
   res < 1e-7 and abs(r0 + 2 * mv / bb) < 1e-5 and abs(r1 - math.pi - 2 * mv / bb) < 1e-5)

print("CHECKS PASSED: %d" % N_OK)
