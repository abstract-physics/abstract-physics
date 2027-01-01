"""R01: one geometry on time, space and scale (Papers I to III).

Standard library only.  Each check prints one line; the program stops at the first failure.
"""
import cmath
import math
import random

random.seed(20261225)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ---------------------------------------------------------------- V1, V2: one geometry for two prescribed pairs
def posdef3(m):
    d1 = m[0][0]
    d2 = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    d3 = (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
          + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    return d1 > 0 and d2 > 0 and d3 > 0


def random_metric():
    a = [[random.uniform(-1, 1) for _ in range(3)] for _ in range(3)]
    return [[sum(a[k][i] * a[k][j] for k in range(3)) + (0.3 if i == j else 0.0) for j in range(3)] for i in range(3)]


cases, good = 0, True
for _ in range(300):
    q1, q2 = random_metric(), random_metric()
    n1, n2 = random.uniform(0.2, 3), random.uniform(0.2, 3)
    s1, s2 = random.uniform(-2, 2), random.uniform(-2, 2)
    if abs(s1 - s2) < 1e-3:
        continue
    for s in [s1, s2] + [random.uniform(-5, 5) for _ in range(5)]:
        w = (s - s1) ** 2 / ((s - s1) ** 2 + (s - s2) ** 2)
        g = [[(1 - w) * q1[i][j] + w * q2[i][j] for j in range(3)] for i in range(3)]
        n = (1 - w) * n1 + w * n2
        good = good and 0 <= w <= 1 and posdef3(g) and n > 0
        if s == s1:
            good = good and all(abs(g[i][j] - q1[i][j]) < 1e-12 for i in range(3) for j in range(3)) and abs(n - n1) < 1e-12
        if s == s2:
            good = good and all(abs(g[i][j] - q2[i][j]) < 1e-12 for i in range(3) for j in range(3)) and abs(n - n2) < 1e-12
    cases += 1
ok("%d pairs of random positive spatial metrics and clock rates: the interpolated coefficients are positive on every slice tested and give the first pair on the slice s_1 and the second on s_2" % cases, good and cases > 250)

# ---------------------------------------------------------------- V3, V6: reciprocal scaling
worst = 0.0
for _ in range(500):
    sg, tau, y, xi = (random.uniform(-2, 2) for _ in range(4))
    u, v = y + xi, y - xi
    u1, v1 = math.exp(sg) * u, math.exp(-sg) * v
    y1, xi1 = (u1 + v1) / 2, (u1 - v1) / 2
    worst = max(worst, abs(y1 - (math.cosh(sg) * y + math.sinh(sg) * xi)), abs(xi1 - (math.sinh(sg) * y + math.cosh(sg) * xi)),
                abs(u1 * v1 - (y * y - xi * xi)), abs(y1 * y1 - xi1 * xi1 - (y * y - xi * xi)))
    u2, v2 = math.exp(tau) * u1, math.exp(-tau) * v1
    worst = max(worst, abs((u2 + v2) / 2 - (math.cosh(sg + tau) * y + math.sinh(sg + tau) * xi)))
ok("500 random cases: the reciprocal scaling of the sum and the difference of two increments is the hyperbolic transformation, keeps the difference of the squares and composes by addition of the parameter (largest deviation %.1e)" % worst, worst < 1e-9)

worst = 0.0
for _ in range(300):
    p, q = random.uniform(0.1, 5), random.uniform(0.1, 5)
    lam, c = math.sqrt(p * q), math.sqrt(q / p)
    sg = random.uniform(-2, 2)
    dt = random.uniform(0.2, 2)                                          # a line at rest in the first description: xi = 0
    y = c * dt
    u1, v1 = math.exp(sg) * y, math.exp(-sg) * y
    y1, xi1 = (u1 + v1) / 2, (u1 - v1) / 2
    rate = xi1 / (y1 / c)
    h = 1e-6                                                              # the generator as a difference quotient at zero
    J = lambda e: [[math.cosh(lam * e), math.sinh(lam * e) / c], [c * math.sinh(lam * e), math.cosh(lam * e)]]
    Jp, Jm = J(h), J(-h)
    gen = [[(Jp[i][j] - Jm[i][j]) / (2 * h) for j in range(2)] for i in range(2)]
    worst = max(worst, abs(rate - c * math.tanh(sg)), abs(gen[0][0]), abs(gen[1][1]), abs(gen[0][1] - p) / p, abs(gen[1][0] - q) / q)
ok("300 random branches: the rate of place of a line at rest in the first description, from the transformed increments, is c tanh sigma; the derivative at zero of the member with parameter lambda eta has the entries 0, p, q, 0 (largest deviation %.1e)" % worst, worst < 1e-8)

# ---------------------------------------------------------------- V4, V5: the static family as a scale configuration
def f_m(m, r):
    return 2 * math.sqrt(2 * m * (r - 2 * m))


def clock(m, r, s):
    return 1 / math.sqrt(1 + s * s / (4 * (r - 2 * m) ** 2))


worst, pts = 0.0, 0
for m in (0.25, 1.0, 3.0):
    for k in range(1, 41):
        r = 2 * m * (1 + 0.05 * k * k)
        h = 1e-6 * r
        fp = (f_m(m, r + h) - f_m(m, r - h)) / (2 * h)
        A = 1 - 2 * m / r
        worst = max(worst, abs(fp ** 2 - 2 * m / (r - 2 * m)) / (2 * m / (r - 2 * m)), abs((1 + fp ** 2) * A - 1),
                    abs(clock(m, r, 0.0) - 1), abs(clock(m, r, f_m(m, r)) ** 2 - A), abs(clock(m, r, f_m(m, r)) ** 2 * (1 / A) - 1))
        pts += 1
ok("%d points, three values of m: for the configuration s = 2 sqrt(2m(r - 2m)) over the flat base the radial coefficient 1 + (ds/dr)^2 is 1 / (1 - 2m/r); the ambient clock is 1 on s = 0 and its square is 1 - 2m/r on the configuration; the product of the two is 1 (largest deviation %.1e)" % (pts, worst), worst < 1e-6)

worst = 0.0
for _ in range(300):
    c, n, q, dt, dr = random.uniform(0.5, 3), random.uniform(0.1, 2), random.uniform(0.1, 4), random.uniform(-1, 1), random.uniform(-1, 1)
    worst = max(worst, abs((c * n * dt + math.sqrt(q) * dr) * (c * n * dt - math.sqrt(q) * dr) - (c * c * n * n * dt * dt - q * dr * dr)))
ok("300 random cases: the product of the two reciprocal readings of a clock increment and a radial increment is c^2 N^2 dt^2 - q dr^2 (largest deviation %.1e)" % worst, worst < 1e-12)

# ---------------------------------------------------------------- V8: the scalar operator on the static form
def phi(t, r, th, az):
    return math.cos(0.7 * t) * math.exp(-0.3 * r) * (1 + 0.5 * r) * (0.4 + math.cos(th) ** 2) * math.cos(2 * az)


def d(fun, x, i, h):
    a = list(x); b = list(x); a[i] += h; b[i] -= h
    return (fun(*a) - fun(*b)) / (2 * h)


def divergence_form(m, c, x):
    """w^-1 d_alpha (w G^{alpha beta} d_beta phi), with w and the inverse computed from the entries of the form."""
    h = 1e-4

    def entries(r, th):
        A = 1 - 2 * m / r
        return [c * c * A, -1 / A, -r * r, -r * r * math.sin(th) ** 2]

    def w(t, r, th, az):
        e = entries(r, th)
        return math.sqrt(abs(e[0] * e[1] * e[2] * e[3]))
    flux = [(lambda i: (lambda t, r, th, az: w(t, r, th, az) * (1 / entries(r, th)[i]) * d(phi, (t, r, th, az), i, h)))(i) for i in range(4)]
    return sum(d(flux[i], x, i, h) for i in range(4)) / w(*x)


def displayed_form(m, c, x):
    """[d_t^2 / (c^2 A) - r^-2 d_r (r^2 A d_r) - r^-2 Delta_{S^2}] phi, with the derivatives of phi written out."""
    t, r, th, az = x
    Z = math.cos(2 * az)
    A = 1 - 2 * m / r
    T, R, Th = math.cos(0.7 * t), math.exp(-0.3 * r) * (1 + 0.5 * r), 0.4 + math.cos(th) ** 2
    R1 = math.exp(-0.3 * r) * (0.2 - 0.15 * r)
    R2 = math.exp(-0.3 * r) * (-0.21 + 0.045 * r)
    radial = (2 * r - 2 * m) * R1 + (r * r - 2 * m * r) * R2            # d_r (r^2 A R')
    angular = -2 * math.cos(th) ** 2 - 2 * math.cos(2 * th)             # (sin)^-1 d_th (sin d_th Theta)
    sphere = Z * angular - 4 * Z * Th / math.sin(th) ** 2               # Delta_{S^2} (Theta Z)
    return -0.49 * T * R * Th * Z / (c * c * A) - T * Th * Z * radial / (r * r) - T * R * sphere / (r * r)


worst = 0.0
for _ in range(60):
    m, c = random.uniform(0.3, 1.5), random.uniform(0.5, 2)
    x = (random.uniform(-1, 1), 2 * m * random.uniform(1.5, 6), random.uniform(0.4, 2.7), random.uniform(0, 6.28))
    a, b = divergence_form(m, c, x), displayed_form(m, c, x)
    worst = max(worst, abs(a - b) / (1 + abs(b)))
ok("60 random points: the divergence form of the scalar operator, with the density and the inverse computed from the entries of the static form and the derivatives taken numerically, agrees with the displayed operator evaluated with the derivatives of the test function written out (largest relative deviation %.1e)" % worst, worst < 1e-5)

# ---------------------------------------------------------------- V9: the Clifford symbol in the frame of a configuration
def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def mat_add(a, b, s=1):
    return [[a[i][j] + s * b[i][j] for j in range(4)] for i in range(4)]


I2 = [[1, 0], [0, 1]]
SX, SY, SZ = [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]


def block(a, b, c2, d2):
    return [a[0] + b[0], a[1] + b[1], c2[0] + d2[0], c2[1] + d2[1]]


Z2 = [[0, 0], [0, 0]]
neg = lambda s: [[-x for x in row] for row in s]
G0 = block(I2, Z2, Z2, neg(I2))
GAM = [G0] + [block(Z2, s, neg(s), Z2) for s in (SX, SY, SZ)]
ETA = [1, -1, -1, -1]
good = True
for i in range(4):
    for j in range(4):
        anti = mat_add(mat_mul(GAM[i], GAM[j]), mat_mul(GAM[j], GAM[i]))
        want = 2 * ETA[i] if i == j else 0
        good = good and all(abs(anti[a][b] - (want if a == b else 0)) < 1e-12 for a in range(4) for b in range(4))
worst = 0.0
for _ in range(200):
    c, m = random.uniform(0.5, 2), random.uniform(0.3, 1.5)
    r, th = 2 * m * random.uniform(1.5, 6), random.uniform(0.4, 2.7)
    A = 1 - 2 * m / r
    e = [1 / (c * math.sqrt(A)), math.sqrt(A), 1 / r, 1 / (r * math.sin(th))]
    p = [random.uniform(-2, 2) for _ in range(4)]
    C = [[sum(p[k] * e[k] * GAM[k][i][j] for k in range(4)) for j in range(4)] for i in range(4)]
    C2 = mat_mul(C, C)
    Q = p[0] ** 2 / (c * c * A) - A * p[1] ** 2 - p[2] ** 2 / r ** 2 - p[3] ** 2 / (r * math.sin(th)) ** 2
    worst = max(worst, max(abs(C2[i][j] - (Q if i == j else 0)) for i in range(4) for j in range(4)))
ok("four matrices with the relations of the form diag(1, -1, -1, -1); 200 random covectors on the static form: the square of the Clifford symbol in the frame of the configuration is the quadratic form of the scalar operator times the unit (largest deviation %.1e)" % worst, good and worst < 1e-9)

# connection terms of the first-order equation on the static form: half the divergence of each frame vector
worst = 0.0
for _ in range(100):
    c, m = random.uniform(0.5, 2), random.uniform(0.3, 1.5)
    r, th = 2 * m * random.uniform(1.5, 6), random.uniform(0.4, 2.7)
    A = lambda r_: 1 - 2 * m / r_
    w = lambda r_, th_: c * r_ * r_ * math.sin(th_)
    h = 1e-6
    radial = 0.5 * ((w(r + h, th) * math.sqrt(A(r + h)) - w(r - h, th) * math.sqrt(A(r - h))) / (2 * h)) / w(r, th)
    polar = 0.5 * ((w(r, th + h) / r - w(r, th - h) / r) / (2 * h)) / w(r, th)
    Ap = 2 * m / (r * r)
    worst = max(worst, abs(radial - math.sqrt(A(r)) * (1 / r + Ap / (4 * A(r)))), abs(polar - 0.5 / (r * math.tan(th))))
ok("100 random points: half the divergence of the radial and of the polar frame vector of the static form are sqrt(A) (1/r + A'/(4A)) and (1/r) (1/2) cot(theta), the connection terms of the first-order equation (largest deviation %.1e)" % worst, worst < 1e-6)

# ---------------------------------------------------------------- V10: the phase factor of a scale mode
worst = 0.0
for _ in range(200):
    kap, x = random.uniform(-3, 3), random.uniform(0.2, 2)
    f = lambda t: math.sin(1.3 * t) + 0.2 * t * t
    ph = lambda t: complex(math.cos(0.8 * t), 0.5 * t)
    F = lambda t: cmath.exp(1j * kap * f(t)) * ph(t)
    h = 1e-6
    num = (F(x + h) - F(x - h)) / (2 * h)
    fp = (f(x + h) - f(x - h)) / (2 * h)
    pp = (ph(x + h) - ph(x - h)) / (2 * h)
    worst = max(worst, abs(num - cmath.exp(1j * kap * f(x)) * (pp + 1j * kap * fp * ph(x))))
ok("200 random cases: the derivative of exp(i kappa f) phi is exp(i kappa f) (phi' + i kappa f' phi) (largest deviation %.1e)" % worst, worst < 1e-6)

# ---------------------------------------------------------------- V11, V12: a rate determined exactly excludes a finite spread of place
def packet(a, c, e0, P0, s, n=4001):
    lo, hi = P0 - 9 * s, P0 + 9 * s
    step = (hi - lo) / (n - 1)
    ps = [lo + k * step for k in range(n)]
    wts = [math.exp(-(p - P0) ** 2 / (2 * s * s)) for p in ps]            # |amplitude|^2
    z = sum(wts) * step
    E = lambda p: math.sqrt(e0 * e0 + c * c * p * p)
    V = lambda p: c * c * p / E(p)
    Vp = lambda p: c * c * e0 * e0 / E(p) ** 3
    mean = lambda fun: sum(fun(p) * w_ for p, w_ in zip(ps, wts)) * step / z
    mv = mean(V)
    dV = math.sqrt(mean(lambda p: (V(p) - mv) ** 2))                      # centred, to keep accuracy when the spread is small
    dQ = a / (2 * s)                                                       # the amplitude is real and Gaussian
    return dQ, dV, (a / 2) * mean(Vp)


good, rows = True, []
for P0 in (0.0, 0.5, 2.0):
    for s in (0.4, 0.1, 0.02, 0.004):
        dQ, dV, bound = packet(1.0, 1.0, 1.0, P0, s)
        good = good and dQ * dV >= bound * (1 - 1e-6)
        rows.append((P0, s, dQ, dV, dQ * dV, bound))
last = [r for r in rows if r[0] == 0.0]
ok("square-root branch, Gaussian packets at three momenta and four widths: the product of the spread of place and the spread of the group rate is at least (a/2) <c^2 e0^2 / E^3>; at momentum zero, as the spread of the rate falls from %.3f to %.5f the spread of place grows from %.2f to %.1f; the least ratio of the product to the bound in the twelve packets is %.4f" % (last[0][3], last[-1][3], last[0][2], last[-1][2], min(r[4] / r[5] for r in rows)),
   good and last[-1][3] < last[0][3] / 50 and last[-1][2] > 50 * last[0][2])
rows2 = [packet(1.0, 1.0, 1.0, P0, 1.0) for P0 in (1.0, 5.0, 20.0, 80.0)]
ok("the bound needs the momenta to stay in a bounded set: for packets of one fixed width at the momenta 1, 5, 20, 80 the spread of place stays %.2f while the spread of the rate falls from %.1e to %.1e" % (rows2[0][0], rows2[0][1], rows2[-1][1]),
   all(abs(r[0] - 0.5) < 1e-12 for r in rows2) and rows2[-1][1] < 1e-4 * rows2[0][1] and all(r[0] * r[1] >= r[2] * (1 - 1e-6) for r in rows2))

# ---------------------------------------------------------------- V13: a spread under an isometric correspondence
worst = 0.0
for _ in range(200):
    th, al = random.uniform(0, 6.28), random.uniform(0, 6.28)
    U = [[cmath.exp(1j * al) * math.cos(th), -math.sin(th)], [math.sin(th), cmath.exp(-1j * al) * math.cos(th)]]
    x = [complex(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(2)]
    ps_ = [complex(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(2)]
    a_ = complex(random.uniform(-1, 1), random.uniform(-1, 1))
    ap = lambda M, v: [M[0][0] * v[0] + M[0][1] * v[1], M[1][0] * v[0] + M[1][1] * v[1]]
    nrm = lambda v: math.sqrt(sum(abs(t) ** 2 for t in v))
    Ux, Up = ap(U, x), ap(U, ps_)
    worst = max(worst, abs(nrm([Ux[i] - a_ * Up[i] for i in range(2)]) - nrm([x[i] - a_ * ps_[i] for i in range(2)])))
ok("200 random unitary correspondences in dimension two: the norm of a carried vector minus a multiple of the carried state is unchanged (largest deviation %.1e)" % worst, worst < 1e-12)

print("CHECKS PASSED: %d" % N_OK)
