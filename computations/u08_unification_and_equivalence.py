#!/usr/bin/env python3
"""U08 — unification and equivalence in the unified theory, sections 13 and 14.

Standard library only; exact arithmetic (fractions) throughout.

  P1  the right inverse of section 13: for random positive g_0, N_0 and integer exponents,
      the lift g = rho^{2b} g_0, N = rho^{a} N_0 (rho = e^{s - s_0}) returns g_0, N_0 on the
      slice rho = 1 whatever a, b, h; lifts with different exponents differ off the slice.
  P2  the theory's example for (27): x' = -a x + b s, s' = -c s. The coefficients of the
      power series in t of x_1 - x_2 for two states with equal x and different s, against
      b (s_1 - s_2)(e^{-ct} - e^{-at})/(a - c), and against b (s_1 - s_2) t e^{-at} for a = c;
      with the rate of x added to the readout, s is recovered.
  P3  the criterion (27) in the matrix model, for the evolution R -> L R L^dagger: the readout
      "shape" (R up to a positive factor) descends; the readout "scale" (Tr R^2) alone
      descends exactly when L^dagger L is a multiple of the identity.
  P4  which effective metrics the matrix model can reach on a configuration (two-by-two
      matrices): the determinant of the curvature operator on bivectors, which is the
      product of the three principal sectional curvatures, computed from the metric alone
      for the round three-sphere, the flat metric, a product of a sphere with a line, a
      product of the hyperbolic plane with a line, and hyperbolic three-space.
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


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


class Jet:
    N = 3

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

    def sqrt(self, root):
        """Square root, given the exact value `root` of the square root at the point."""
        n = Jet.N
        assert root * root == self.v
        return Jet(root, [x / (2 * root) for x in self.g],
                   [[self.h[i][j] / (2 * root) - self.g[i] * self.g[j] / (4 * root ** 3) for j in range(n)] for i in range(n)])


def riemann(g, dim):
    """R_ijkl from the jets g[i][j] of the metric at the point."""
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



# ---------------------------------------------------------------- P1
print("P1  the right inverse of section 13")
for _ in range(40):
    A = [[F(random.randint(-3, 3)) for _ in range(3)] for _ in range(3)]
    g0 = [[sum(A[k][i] * A[k][j] for k in range(3)) + (1 if i == j else 0) for j in range(3)] for i in range(3)]
    N0 = F(random.randint(1, 9), random.randint(1, 4))
    a, b = random.randint(-3, 3), random.randint(-3, 3)
    a2, b2 = a + random.randint(1, 3), b + random.randint(1, 3)
    lift = lambda rho, a_, b_: ([[rho ** (2 * b_) * t for t in row] for row in g0], rho ** a_ * N0)
    okc(lift(F(1), a, b) == (g0, N0) and lift(F(1), a2, b2) == (g0, N0), "both lifts return the slice data")
    rho = F(random.randint(2, 5), random.randint(1, 3))
    if rho == 1:
        rho = F(2)
    ga, Na = lift(rho, a, b)
    gb, Nb = lift(rho, a2, b2)
    ok(ga != gb and Na != Nb, "they differ off the slice")
print("    40 cases: two lifts with different exponents give the same metric and clock on the slice and differ off it")

# ---------------------------------------------------------------- P2
print("P2  the theory's example for the criterion (27)")
N = 14


def series_solution(a, b, c, x0, s0):
    """Power series in t of the solution of x' = -a x + b s, s' = -c s."""
    xs, ss = [F(x0)], [F(s0)]
    for n in range(N - 1):
        xs.append((-a * xs[n] + b * ss[n]) / (n + 1))
        ss.append(-c * ss[n] / (n + 1))
    return xs, ss


def exp_series(r):                                         # e^{r t}
    out, term = [], F(1)
    for n in range(N):
        out.append(term)
        term = term * r / (n + 1)
    return out


for a, b, c in ((F(2), F(1), F(1)), (F(3), F(-2), F(1, 2)), (F(1), F(5), F(4)), (F(2), F(3), F(2)), (F(1, 2), F(1), F(1, 2))):
    x0, s1, s2 = F(7, 3), F(2), F(-1, 2)
    xa, _ = series_solution(a, b, c, x0, s1)
    xb, _ = series_solution(a, b, c, x0, s2)
    diff = [p - q for p, q in zip(xa, xb)]
    if a != c:
        want = [b * (s1 - s2) * (p - q) / (a - c) for p, q in zip(exp_series(-c), exp_series(-a))]
    else:
        e = exp_series(-a)
        want = [F(0)] + [b * (s1 - s2) * e[n - 1] for n in range(1, N)]
    ok(diff == want, "the difference of the two reduced histories")
    ok(diff[0] == 0 and diff[1] == b * (s1 - s2) != 0, "equal now, different at first order: x alone fails (27)")
    # with the rate of x in the readout: s = (x' + a x)/b at the initial instant
    ok((xa[1] + a * xa[0]) / b == s1 and (xb[1] + a * xb[0]) / b == s2, "adding the rate of x recovers s")
# with b = 0 the reduced evolution exists
xa, _ = series_solution(F(2), F(0), F(1), F(7, 3), F(2))
xb, _ = series_solution(F(2), F(0), F(1), F(7, 3), F(-1, 2))
ok(xa == xb, "with b = 0, x alone satisfies (27)")
ok(series_solution(F(2), F(1), F(1), F(0), F(1))[0][:3] == [F(0), F(1), F(-3, 2)], "a check of the series against a hand computation")
print("    5 sets of constants (two with a = c), series to order 13: the difference is b (s1 - s2)(e^{-ct} - e^{-at})/(a - c),")
print("    or b (s1 - s2) t e^{-at} for a = c; with the rate of x added the scale is recovered; with b = 0 x alone suffices")

# ---------------------------------------------------------------- P3
print("P3  the criterion (27) in the matrix model")
mm2 = lambda p, q: [[sum(p[i][k] * q[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
tr2 = lambda M: sum(mm2(M, M)[i][i] for i in range(2))
T2 = lambda M: [list(r) for r in zip(*M)]
shape_ok = scale_fail = scale_ok = 0
fixed = [[[F(1), F(1)], [F(-1), F(1)]], [[F(2), F(0)], [F(0), F(2)]], [[F(0), F(3)], [F(-3), F(0)]],   # multiples of orthogonal matrices
         [[F(2), F(1)], [F(1), F(2)]], [[F(1), F(2)], [F(0), F(1)]]]                                       # not such
rand = []
while len(rand) < 30:
    L = [[F(random.randint(1, 4)), F(random.randint(-2, 2))], [F(random.randint(-2, 2)), F(random.randint(1, 4))]]
    if L[0][0] * L[1][1] - L[0][1] * L[1][0] != 0:
        rand.append(L)
for L in fixed + rand:
    act = lambda R: mm2(mm2(L, R), T2(L))                   # real symmetric states suffice for the test
    p, q, r_ = F(random.randint(2, 6)), F(random.randint(-1, 1)), F(random.randint(2, 6))
    R1 = [[p, q], [q, r_]]
    lam = F(random.randint(2, 5))
    R2 = [[lam * t for t in row] for row in R1]            # the same shape, another scale
    okc(act(R2) == [[lam * t for t in row] for row in act(R1)], "the same shape evolves to the same shape (the action is linear)")
    shape_ok += 1
    # pairs of states with one Tr R^2 and different shapes
    u, v = F(2), F(7)
    pairs = [([[u, F(0)], [F(0), v]], [[v, F(0)], [F(0), u]]),
             ([[F(5), F(2)], [F(2), F(5)]], [[F(5), F(-2)], [F(-2), F(5)]])]
    assert all(tr2(a_) == tr2(b_) for a_, b_ in pairs)
    separates = any(tr2(act(a_)) != tr2(act(b_)) for a_, b_ in pairs)
    M = mm2(T2(L), L)
    multiple_of_identity = (M[0][1] == 0 and M[0][0] == M[1][1])
    ok(separates == (not multiple_of_identity), "the scale alone fails (27) exactly when L^T L is not a multiple of the identity")
    scale_fail += separates
    scale_ok += not separates
ok(shape_ok == 35 and scale_ok >= 3 and scale_fail >= 20, "both kinds of evolution occur")
print("    %d evolutions R -> L R L^T: states of equal shape keep equal shape (the shape descends);" % shape_ok)
print("    two states of equal scale reading and different shape get different scale readings in %d of them," % scale_fail)
print("    exactly those in which L^T L is not a multiple of the identity (%d are multiples of an orthogonal matrix)" % scale_ok)

# ---------------------------------------------------------------- P4
print("P4  the determinant of the curvature operator for five metrics")


def curvature_operator_det(metric, point):
    Jet.N = 3
    vs = [Jet.var(i, point[i]) for i in range(3)]
    g = metric(vs)
    R, val = riemann(g, 3)
    pairs = [(0, 1), (0, 2), (1, 2)]
    lowm = [[R[a[0], a[1], b[0], b[1]] for b in pairs] for a in pairs]
    gb = [[val[a[0]][b[0]] * val[a[1]][b[1]] - val[a[0]][b[1]] * val[a[1]][b[0]] for b in pairs] for a in pairs]
    op = matmul(inverse(gb), lowm)
    det = (op[0][0] * (op[1][1] * op[2][2] - op[1][2] * op[2][1]) - op[0][1] * (op[1][0] * op[2][2] - op[1][2] * op[2][0])
           + op[0][2] * (op[1][0] * op[2][1] - op[1][1] * op[2][0]))
    return det, sorted(op[i][i] for i in range(3)), op


def conformal(sign):                                       # 4 delta / (1 + sign |x|^2)^2: curvature +1 or -1
    def m(vs):
        den = 1 + sign * (vs[0] * vs[0] + vs[1] * vs[1] + vs[2] * vs[2])
        f = Jet(4) / (den * den)
        return [[f * (1 if i == j else 0) + Jet(0) for j in range(3)] for i in range(3)]
    return m


def flat(vs):
    return [[Jet(1 if i == j else 0) for j in range(3)] for i in range(3)]


def product_metric(sign):                                  # (4 (dx^2 + dy^2)/(1 + sign (x^2 + y^2))^2) + dz^2
    def m(vs):
        den = 1 + sign * (vs[0] * vs[0] + vs[1] * vs[1])
        f = Jet(4) / (den * den)
        return [[f + Jet(0), Jet(0), Jet(0)], [Jet(0), f + Jet(0), Jet(0)], [Jet(0), Jet(0), Jet(1)]]
    return m


pt = [F(1, 5), F(-1, 4), F(1, 3)]
cases = [("the round three-sphere", conformal(1), 1, [1, 1, 1]),
         ("the flat metric", flat, 0, [0, 0, 0]),
         ("a sphere times a line", product_metric(1), 0, [0, 0, 1]),
         ("the hyperbolic plane times a line", product_metric(-1), 0, [-1, 0, 0]),
         ("hyperbolic three-space", conformal(-1), -1, [-1, -1, -1])]
for name, metric, det_want, diag_want in cases:
    det, diag, op = curvature_operator_det(metric, pt)
    ok(det == det_want and diag == diag_want, name)
    ok(all(op[i][j] == 0 for i in range(3) for j in range(3) if i != j), "the operator is diagonal here")
    verdict = "excluded: the product of the principal curvatures is negative" if det < 0 else "not excluded by this condition"
    print("    %-36s principal sectional curvatures %s, product %s: %s" % (name + ":", "(" + ", ".join(str(t) for t in diag) + ")", det, verdict))

print("checks: %d" % checks)
print("OK")
