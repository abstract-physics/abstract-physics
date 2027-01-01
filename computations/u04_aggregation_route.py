#!/usr/bin/env python3
"""U04 — the aggregation route of the unified theory, section 8.

Standard library only; exact arithmetic (fractions) throughout, by choosing the exponentials
of the parameters rational: a = e^{2 theta_1}, b = e^{2 theta_2}, g = e^{2 theta_3},
k = e^{2 s}, m = e^{2 u}.

  P1  the aggregation identity (12) in squares, for rational m; the two branches m and 1/m
      (u and -u) give the same s, and s' = tanh 2u vanishes only at u = 0.
  P2  equation (13) for random finite exponential families (random readings Y, Z on a finite
      set, random positive weights): with x-increment dx = C dtheta + c ds,
      dtheta^T C dtheta + 2 dtheta^T c ds + q ds^2 = dx^T C^-1 dx + (q - c^T C^-1 c) ds^2.
  P3  the example (14) at theta = 0: x = 0, rho = tanh s = (k - 1)/(k + 1), C, c = 0,
      h = 1 - rho^2, g = C^-1; c vanishes exactly when theta_1 = theta_2 = 0 (a grid);
      elsewhere c is not zero and h differs.
  P4  the curvature of the example, from the Fisher metric alone (exact second-order jets
      in the coordinates (a, b, k, g)): the part of the readings y_1, y_2 with s is the
      full family on four outcomes, of constant curvature 1/4; the direction of y_3 is a
      flat factor.
  P5  the slices s = const of the example: (a surface in the (a, b) coordinates) x (a line);
      the Gauss curvature of the surface: zero everywhere for s = 0; for s != 0 zero on the
      lines theta_1 = 0 and theta_2 = 0 and, at the other points tested, not zero with the
      sign of -(theta_1 theta_2 s); the same values from third cumulants alone.
  P6  comparison with the matrix model of section 7 (U03): there the whole is flat and
      the slices have constant positive curvature; here the whole is not flat and the
      slices are flat for s = 0 and of varying curvature otherwise.
"""
from fractions import Fraction as F
from itertools import product
import random

random.seed(20261221)
checks = 0


def ok(cond, what):
    global checks
    if not cond:
        raise SystemExit("FAILED: " + what)
    checks += 1

# Assertions that confirm a definition, an algebraic identity or a constructed case. They are asserted,
# counted apart from the checks, and their number is printed at the end.
import atexit
CONSTRUCTED = [0]


def okc(a, b):
    cond, name = (a, b) if isinstance(b, str) else (b, a)
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1


atexit.register(lambda: print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0]))


def inverse(a):
    n = len(a)
    m = [list(a[i]) + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if m[i][c] != 0)
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [t / pv for t in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                f = m[i][c]
                m[i] = [s - f * t for s, t in zip(m[i], m[c])]
    return [r[n:] for r in m]


# ---------------------------------------------------------------- P1
print("P1  the aggregation identity (12) and its two branches")
for m in (F(2), F(3, 2), F(5), F(1, 2), F(2, 3), F(1, 5), F(7, 4)):
    cosh2u = (m + 1 / m) / 2                # e^{2u} = m
    # left sides: sum over z of exp(u z (y1 + y2)): y1 y2 = +1 gives m + 1/m, y1 y2 = -1 gives 2
    # right sides: 2 sqrt(cosh 2u) e^{+-s} with e^{2s} = cosh 2u; compared in squares
    ok((m + 1 / m) ** 2 == 4 * cosh2u * cosh2u, "y1 y2 = +1")
    okc(F(2) ** 2 == 4 * cosh2u / cosh2u, "y1 y2 = -1")
    minv = 1 / m                             # the other branch, -u
    ok((minv + 1 / minv) / 2 == cosh2u, "u and -u give the same s")
for m in (F(1), F(2), F(3, 2), F(5), F(1, 2), F(2, 3), F(1, 5), F(7, 4)):
    # s' = tanh 2u = (m^2 - 1)/(m^2 + 1), from the derivative of (1/2) log((m + 1/m)/2) along m dm/du = 2m
    num, den = m * m - 1, m * m + 1
    okc((num == 0) == (m == 1), "s' = tanh 2u vanishes only at u = 0")
    okc(F(num, 1) / den == (m - 1 / m) / (m + 1 / m), "the two forms of tanh 2u")
ok(len({(m + 1 / m) / 2 for m in (F(2), F(1, 2), F(3), F(1, 3))}) == 2, "pairs of branches")
print("    7 rational values of e^{2u}: the identity holds in squares; e^{2u} = m and 1/m give one s;")
print("    s' = (m - 1/m)/(m + 1/m) vanishes only for m = 1")

# ---------------------------------------------------------------- P2
print("P2  equation (13) for random finite exponential families")
cases = nonzero_c = 0
for _ in range(60):
    nstates, n = random.randint(4, 7), random.randint(1, 3)
    wts = [F(random.randint(1, 9)) for _ in range(nstates)]
    tot = sum(wts)
    p = [w / tot for w in wts]
    Y = [[F(random.randint(-2, 2)) for _ in range(n)] for _ in range(nstates)]
    Z = [F(random.randint(-2, 2)) for _ in range(nstates)]
    E = lambda f: sum(pi * f(i) for i, pi in enumerate(p))
    my = [E(lambda i, a=a: Y[i][a]) for a in range(n)]
    mz = E(lambda i: Z[i])
    C = [[E(lambda i, a=a, b=b: Y[i][a] * Y[i][b]) - my[a] * my[b] for b in range(n)] for a in range(n)]
    c = [E(lambda i, a=a: Y[i][a] * Z[i]) - my[a] * mz for a in range(n)]
    q = E(lambda i: Z[i] * Z[i]) - mz * mz
    try:
        Ci = inverse(C)
    except StopIteration:
        continue
    dth = [F(random.randint(-3, 3)) for _ in range(n)]
    ds = F(random.randint(-3, 3))
    lhs = (sum(dth[a] * C[a][b] * dth[b] for a in range(n) for b in range(n))
           + 2 * ds * sum(dth[a] * c[a] for a in range(n)) + q * ds * ds)
    # the mean square differential of log p: sum_i p_i (d log p_i)^2 with d log p_i = dtheta.(Y_i - EY) + ds (Z_i - EZ)
    direct = E(lambda i: (sum(dth[a] * (Y[i][a] - my[a]) for a in range(n)) + ds * (Z[i] - mz)) ** 2)
    ok(lhs == direct, "the quadratic form is the mean square differential of log p")
    dx = [sum(C[a][b] * dth[b] for b in range(n)) + c[a] * ds for a in range(n)]
    rhs = (sum(dx[a] * Ci[a][b] * dx[b] for a in range(n) for b in range(n))
           + (q - sum(c[a] * Ci[a][b] * c[b] for a in range(n) for b in range(n))) * ds * ds)
    ok(lhs == rhs, "equation (13)")
    cases += 1
    nonzero_c += any(c)
ok(cases >= 40 and nonzero_c >= 30, "enough cases, with dependent readings")
print("    %d families (%d with c not zero): the form in (theta, s) is the mean square differential of" % (cases, nonzero_c))
print("    log p and equals dx^T C^-1 dx + (q - c^T C^-1 c) ds^2: no cross term in (x, s)")

# ---------------------------------------------------------------- P3
print("P3  the example (14)")
STATES = list(product((1, -1), repeat=3))


def family(a, b, g, k):
    """Probabilities of the eight outcomes; e^{2 theta_i} = a, b, g; e^{2 s} = k.
    Weights exp(theta.y + s y1 y2), multiplied by a common factor so as to be rational:
    exp(theta_i y_i) ~ a^{(1 + y_i)/2}, exp(s y1 y2) ~ k^{(1 + y1 y2)/2}."""
    w = [a ** ((1 + y[0]) // 2) * b ** ((1 + y[1]) // 2) * g ** ((1 + y[2]) // 2) * k ** ((1 + y[0] * y[1]) // 2) for y in STATES]
    t = sum(w)
    return [x / t for x in w]


def moments(p):
    E = lambda f: sum(pi * f(y) for pi, y in zip(p, STATES))
    my = [E(lambda y, i=i: y[i]) for i in range(3)]
    mz = E(lambda y: y[0] * y[1])
    C = [[E(lambda y, i=i, j=j: y[i] * y[j]) - my[i] * my[j] for j in range(3)] for i in range(3)]
    c = [E(lambda y, i=i: y[i] * y[0] * y[1]) - my[i] * mz for i in range(3)]
    q = 1 - mz * mz
    return my, mz, C, c, q


for k in (F(1), F(2), F(3), F(1, 2), F(5, 3)):
    rho = (k - 1) / (k + 1)                         # tanh s
    my, mz, C, c, q = moments(family(F(1), F(1), F(1), k))
    ok(my == [0, 0, 0] and mz == rho, "x = 0, E y1 y2 = tanh s")
    ok(C == [[1, rho, 0], [rho, 1, 0], [0, 0, 1]] and c == [0, 0, 0], "C and c of (14)")
    ok(q == 1 - rho * rho, "h = 1 - rho^2")
    gi = inverse(C)
    d = 1 - rho * rho
    ok(gi == [[1 / d, -rho / d, 0], [-rho / d, 1 / d, 0], [0, 0, 1]], "g of (14)")
my, mz, C, c, q = moments(family(F(2), F(3, 2), F(1), F(2)))
Ci = inverse(C)
h = q - sum(c[i] * Ci[i][j] * c[j] for i in range(3) for j in range(3))
ok(any(c) and h != q, "away from theta = 0")
for a_, b_, g_, k_ in product((F(1), F(2), F(1, 3)), (F(1), F(3, 2)), (F(1), F(5)), (F(2), F(1, 2))):
    _, _, C2, c2, q2 = moments(family(a_, b_, g_, k_))
    ok((not any(c2)) == (a_ == 1 and b_ == 1), "c vanishes exactly when theta_1 = theta_2 = 0")
_, _, C3, c3, q3 = moments(family(F(1), F(1), F(5), F(2)))
ok(not any(c3), "theta = (0, 0, theta_3): c = 0")
print("    at theta = 0 for 5 values of s: x = 0, rho = tanh s, C, c = 0, h = 1 - rho^2 and g as in (14);")
print("    c = 0 exactly for theta_1 = theta_2 = 0 on a grid of 24 points (also with theta_3 not zero);")
print("    at e^{2 theta} = (2, 3/2, 1), e^{2s} = 2: c = (%s, %s, %s), h = %s against q = %s" % (c[0], c[1], c[2], h, q))

# ---------------------------------------------------------------- P4
print("P4  curvature of the example from the Fisher metric alone")


class Jet:
    N = 4

    def __init__(self, v, g=None, h=None):
        n = Jet.N
        self.v = F(v)
        self.g = g if g is not None else [F(0)] * n
        self.h = h if h is not None else [[F(0)] * n for _ in range(n)]

    @staticmethod
    def var(i, value):
        j = Jet(value)
        j.g[i] = F(1)
        return j

    def __add__(self, o):
        o = o if isinstance(o, Jet) else Jet(o)
        n = Jet.N
        return Jet(self.v + o.v, [x + y for x, y in zip(self.g, o.g)],
                   [[self.h[i][j] + o.h[i][j] for j in range(n)] for i in range(n)])
    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Jet) else Jet(o)))

    def __rsub__(self, o):
        return Jet(o) + (-self)

    def __mul__(self, o):
        o = o if isinstance(o, Jet) else Jet(o)
        n = Jet.N
        return Jet(self.v * o.v, [self.v * y + x * o.v for x, y in zip(self.g, o.g)],
                   [[self.v * o.h[i][j] + self.h[i][j] * o.v + self.g[i] * o.g[j] + self.g[j] * o.g[i]
                     for j in range(n)] for i in range(n)])
    __rmul__ = __mul__

    def inv(self):
        n = Jet.N
        v = 1 / self.v
        return Jet(v, [-x * v * v for x in self.g],
                   [[-self.h[i][j] * v * v + 2 * self.g[i] * self.g[j] * v ** 3 for j in range(n)] for i in range(n)])

    def __truediv__(self, o):
        o = o if isinstance(o, Jet) else Jet(o)
        return self * o.inv()


def riemann(metric, point, dim):
    Jet.N = dim
    vs = [Jet.var(i, point[i]) for i in range(dim)]
    g = metric(vs)
    val = [[g[i][j].v for j in range(dim)] for i in range(dim)]
    d1 = lambda i, j, k: g[i][j].g[k]
    d2 = lambda i, j, k, l: g[i][j].h[k][l]
    gi = inverse(val)
    low = [[[(d1(i, j, k) + d1(i, k, j) - d1(j, k, i)) / 2 for k in range(dim)] for j in range(dim)] for i in range(dim)]
    up = [[[sum(gi[p][i] * low[i][j][k] for i in range(dim)) for k in range(dim)] for j in range(dim)] for p in range(dim)]
    R = {}
    for i, j, k, l in product(range(dim), repeat=4):
        R[i, j, k, l] = ((d2(i, l, j, k) + d2(j, k, i, l) - d2(j, l, i, k) - d2(i, k, j, l)) / 2
                         + sum(val[p][q] * (up[p][j][k] * up[q][i][l] - up[p][j][l] * up[q][i][k])
                               for p in range(dim) for q in range(dim)))
    return R, val


# exponents of the monomial weight of each outcome in the variables (a, b, k, g)
EXPO = [((1 + y[0]) // 2, (1 + y[1]) // 2, (1 + y[0] * y[1]) // 2, (1 + y[2]) // 2) for y in STATES]


def fisher(vs, active):
    """Fisher metric sum_i d_m p_i d_n p_i / p_i in the variables listed in `active`
    (indices into (a, b, k, g)); vs are jets of all four variables (inactive ones constant)."""
    mono = []
    for e in EXPO:
        t = Jet(1)
        for v, power in zip(vs, e):
            if power:
                t = t * v
        mono.append(t)
    Zs = mono[0]
    for t in mono[1:]:
        Zs = Zs + t
    # d/dv of a monomial with exponent 0 or 1: monomial / v if the exponent is 1, else 0
    dm = [[(mono[i] / vs[m]) if EXPO[i][m] else Jet(0) for m in active] for i in range(8)]
    dZ = []
    for col in range(len(active)):
        t = Jet(0)
        for i in range(8):
            t = t + dm[i][col]
        dZ.append(t)
    dp = [[dm[i][col] / Zs - mono[i] * dZ[col] / (Zs * Zs) for col in range(len(active))] for i in range(8)]
    out = []
    for m in range(len(active)):
        row = []
        for n in range(len(active)):
            t = Jet(0)
            for i in range(8):
                t = t + dp[i][m] * dp[i][n] / (mono[i] / Zs)
            row.append(t)
        out.append(row)
    return out


def metric_all(vs):                 # the four coordinates (a, b, k, g)
    return fisher(vs, [0, 1, 2, 3])


for pt in ([F(1), F(1), F(1), F(1)], [F(2), F(3, 2), F(2), F(1, 2)], [F(1, 2), F(3), F(5, 4), F(2)]):
    R, g = riemann(metric_all, pt, 4)
    for i, j, k, l in product(range(4), repeat=4):
        if 3 in (i, j, k, l):
            ok(R[i, j, k, l] == 0, "no curvature in planes containing the direction of y_3")
        else:
            ok(R[i, j, k, l] == (g[i][k] * g[j][l] - g[i][l] * g[j][k]) / 4, "constant curvature 1/4 in the block of y_1, y_2, s")
    ok(all(g[i][3] == 0 for i in range(3)), "the direction of y_3 is orthogonal to the block")
print("    3 rational points: R_ijkl = (g_ik g_jl - g_il g_jk)/4 for the block (theta_1, theta_2, s);")
print("    all components with an index along theta_3 vanish: (a three-sphere of radius 2) x (a line), locally")

# ---------------------------------------------------------------- P5
print("P5  the slices s = const: the Gauss curvature of the surface of (theta_1, theta_2)")


def surface(k):
    def m(vs2):                     # coordinates (a, b) at fixed k and g = 1
        full = [vs2[0], vs2[1], Jet(k), Jet(1)]
        return fisher(full, [0, 1])
    return m


def gauss(k, a, b):
    R2, g2 = riemann(surface(k), [a, b], 2)
    return R2[0, 1, 0, 1] / (g2[0][0] * g2[1][1] - g2[0][1] ** 2)


# at x = 0 (a = b = 1) for every s
for k in (F(1), F(2), F(3), F(1, 2), F(1, 3), F(5, 3)):
    ok(gauss(k, F(1), F(1)) == 0, "the curvature vanishes at x = 0")
print("    at x = 0: K = 0 for the six values of s tested")
# the slice s = 0 (independent readings) is flat everywhere
for a, b in ((F(2), F(1, 3)), (F(1, 2), F(5)), (F(3), F(3))):
    ok(gauss(F(1), a, b) == 0, "the slice s = 0 is flat")
print("    the slice s = 0: K = 0 at the three further points tested")
# slices s != 0: the curvature vanishes on the two lines theta_1 = 0 and theta_2 = 0 and nowhere else at the points tested, where its sign is that of -(theta_1 theta_2 s)
grid = (F(1, 3), F(1, 2), F(1), F(2), F(3))
zero_on_lines = nonzero_off = 0
vals = {}
for k in (F(2), F(1, 2), F(3)):
    for a in grid:
        for b in grid:
            K_ = gauss(k, a, b)
            if a == 1 or b == 1:
                ok(K_ == 0, "zero on the lines theta_1 = 0 and theta_2 = 0")
                zero_on_lines += 1
            else:
                sign = (1 if a > 1 else -1) * (1 if b > 1 else -1) * (1 if k > 1 else -1)
                ok(K_ != 0 and (K_ > 0) == (sign < 0), "off the lines: not zero, of the sign of -(theta_1 theta_2 s)")
                nonzero_off += 1
                vals[k, a, b] = K_
ok(zero_on_lines == 27 and nonzero_off == 48, "the grid")
for key in ((F(2), F(2), F(1, 3)), (F(2), F(2), F(2)), (F(1, 2), F(2), F(1, 3)), (F(3), F(2), F(2))):
    print("    e^{2s} = %s, e^{2 theta} = (%s, %s): K = %s" % (key[0], key[1], key[2], vals[key]))
print("    on three slices s != 0, a grid of 25 points each: K = 0 at the %d points with theta_1 = 0 or theta_2 = 0;" % zero_on_lines)
print("    at the %d other points K is not zero and has the sign of -(theta_1 theta_2 s); largest value %s, smallest %s" % (nonzero_off, max(vals.values()), min(vals.values())))
ok(len(set(vals.values())) > 3, "the curvature varies over the slice and with s")
# the curvature of a slice from third cumulants alone (the formula for a metric that is a Hessian):
# R_ijkl = (1/4) g^pq (T_pjk T_qil - T_pjl T_qik), T the third derivatives of the log-partition function in theta


def third_cumulants(a, b, k):
    p = family(a, b, F(1), k)
    E = lambda f: sum(pi * f(y) for pi, y in zip(p, STATES))
    m = [E(lambda y, i=i: y[i]) for i in range(2)]
    C = [[E(lambda y, i=i, j=j: (y[i] - m[i]) * (y[j] - m[j])) for j in range(2)] for i in range(2)]
    T = [[[E(lambda y, i=i, j=j, l=l: (y[i] - m[i]) * (y[j] - m[j]) * (y[l] - m[l])) for l in range(2)] for j in range(2)] for i in range(2)]
    return C, T


for key in list(vals)[:12] + [(F(2), F(1), F(3)), (F(1), F(2), F(3))]:
    k, a, b = key
    C, T = third_cumulants(a, b, k)
    Ci = inverse(C)
    R0101 = F(1, 4) * sum(Ci[p][q] * (T[p][1][0] * T[q][0][1] - T[p][1][1] * T[q][0][0]) for p in range(2) for q in range(2))
    ok(R0101 / (C[0][0] * C[1][1] - C[0][1] ** 2) == gauss(k, a, b), "the curvature from third cumulants agrees")
print("    the same values from the third cumulants alone (14 points): agree")

# ---------------------------------------------------------------- P6
print("P6  comparison with the matrix model (U03)")
print("    matrix model: whole flat; slices of constant curvature e^{-2s}/l^2 > 0, the same at every x.")
print("    this example: whole of curvature 1/4 in the block and 0 along theta_3; every slice is a surface times")
print("    a line, so it has planes of zero curvature at every point; the surface is flat for s = 0 and on two")
print("    lines, and curved of both signs elsewhere. The two share the block form and differ in curvature.")
# planes containing the direction of theta_3 in a slice: zero curvature (the slice metric in (a, b, g) at fixed k)
Jet.N = 3
for k_, pt in ((F(2), [F(2), F(1, 3), F(3)]), (F(1, 2), [F(3), F(2), F(1, 2)])):
    vs3 = [Jet.var(i, pt[i]) for i in range(3)]
    g3 = fisher([vs3[0], vs3[1], Jet(k_), vs3[2]], [0, 1, 3])
    val = [[g3[i][j].v for j in range(3)] for i in range(3)]
    R3, _ = riemann(lambda vs_, g3=g3: g3, pt, 3)
    ok(all(R3[i, j, k2, l] == 0 for i, j, k2, l in product(range(3), repeat=4) if 2 in (i, j, k2, l)), "planes with theta_3: flat")
    ok(R3[0, 1, 0, 1] != 0, "the surface part is curved there")
print("    slice metric in three coordinates at 2 points: all curvature components with an index along theta_3 vanish")

print("checks: %d" % checks)
print("OK")
