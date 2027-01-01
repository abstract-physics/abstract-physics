#!/usr/bin/env python3
"""U05 — the readout to SDGT of the unified theory, section 9.

Standard library only; exact arithmetic (fractions) throughout.

  P1  equation (16): for random positive g, h and a random gradient, the length of a
      displacement on the graph ds = grad f . dx is dx^T (g + h grad f grad f^T) dx.
  P2  restriction to a graph against averaging: for a finite distribution of scale values,
      P(G^2) - (P G)^2 is the variance; for the factor e^{2s} of the matrix model the
      average of the metric over a distribution of scales is the metric of one slice, at a
      scale that is not the mean scale.
  P3  the matrix model on a configuration rho = e^f (a polynomial in x): the effective metric
      rho^2 (1 + x x^T / w^2) + grad rho grad rho^T equals the metric induced on the surface
      Y(x) = rho(x) (x, w(x)) of the four-dimensional Euclidean space of U03.
  P4  the Gauss equation for that surface: the Riemann tensor of the effective metric,
      computed from the metric alone, equals K_ik K_jl - K_il K_jk with K the second
      fundamental form computed from the surface; three configurations.
  P5  consequences read from P4: the three sectional curvatures in the principal directions
      are products of pairs of three numbers, so their product is not negative (computed for
      the three configurations through the invariants of the shape operator).
  P6  the deformation of the forward derivation, F = 1 + D with D = D_v + D_s + D_a, for
      the model at x = 0: F^T g_0 F = g_eff with the symmetric choice of frame, for gradients
      along an axis and for one general gradient; the volume and shear parts; the gradient
      enters at second order.
  P7  the generator relations (18) for the model at fixed x: F = e^{s - s0} 1, B_s = 1,
      D'' = (B_s' + B_s^2)(1 + D); and for a frame with a rotation, where the same
      metric is obtained.
  P8  frames that are gradients: for the configuration of fixed trace the frame dY/dx with
      Y = x / w is a gradient (its derivative is symmetric in the lower indices) and gives
      the flat effective metric; for a slice of fixed scale the effective metric is curved,
      so no frame to a reference with constant components is a gradient there.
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
print("P1  equation (16)")
for _ in range(60):
    A = [[F(random.randint(-3, 3)) for _ in range(3)] for _ in range(3)]
    g = [[sum(A[k][i] * A[k][j] for k in range(3)) + (2 if i == j else 0) for j in range(3)] for i in range(3)]
    h = F(random.randint(1, 9), random.randint(1, 4))
    p = [F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(3)]
    dx = [F(random.randint(-4, 4)) for _ in range(3)]
    ds = sum(a * b for a, b in zip(p, dx))
    length2 = sum(dx[i] * g[i][j] * dx[j] for i in range(3) for j in range(3)) + h * ds * ds
    geff = [[g[i][j] + h * p[i] * p[j] for j in range(3)] for i in range(3)]
    ok(length2 == sum(dx[i] * geff[i][j] * dx[j] for i in range(3) for j in range(3)), "(16)")
print("    60 cases: the length on the graph is dx^T (g + h grad f grad f^T) dx")

# ---------------------------------------------------------------- P2
print("P2  restriction to a graph against averaging")
for _ in range(40):
    n = random.randint(2, 5)
    w = [F(random.randint(1, 6)) for _ in range(n)]
    tot = sum(w)
    mu = [x / tot for x in w]
    G = [F(random.randint(-5, 5), random.randint(1, 3)) for _ in range(n)]
    mean = sum(m * x for m, x in zip(mu, G))
    var = sum(m * (x - mean) ** 2 for m, x in zip(mu, G))
    ok(sum(m * x * x for m, x in zip(mu, G)) - mean ** 2 == var, "P(G^2) - (PG)^2 is the variance")
    ok((var == 0) == (len(set(G)) == 1), "it vanishes only for one value")
# the matrix model: the metric at scale s is rho^2 ghat with rho = e^s; two scales rho = 1, 3 with weights 1/2:
# the average metric is 5 ghat, the slice with rho^2 = 5; the mean of rho is 2 (rho^2 = 4); the scale of mean s has rho^2 = 3
avg_rho2 = (F(1) ** 2 + F(3) ** 2) / 2
ok(avg_rho2 == 5 and ((F(1) + F(3)) / 2) ** 2 == 4 and F(1) * F(3) == 3, "three different slices")
print("    40 finite distributions: P(G^2) - (PG)^2 is the variance, zero only for a single value;")
print("    matrix model, scales rho = 1 and 3 with equal weights: the averaged metric is the slice rho^2 = 5,")
print("    the slice of the mean of rho has rho^2 = 4, the slice of the mean of s has rho^2 = 3")

# ---------------------------------------------------------------- P3, P4, P5
print("P3  the effective metric of the matrix model on a configuration, as an induced metric")
print("P4  the Gauss equation;  P5  the sectional curvatures")
# points with rational w: x = (2/7, 3/7, 0) -> |x|^2 = 13/49 ... choose (1/3, 2/3, 0): |x|^2 = 5/9, outside; (2/7, 3/7, 6/7) has |x| = 1.
# rational points of the sphere with small |x|: x = (4/9, 1/9, 0) -> 17/81, w^2 = 64/81, w = 8/9
POINT = ([F(4, 9), F(1, 9), F(0)], F(8, 9))
CONFIGS = {
    "rho = 1 + x1/2 + x2 x3 + x1^2/3": lambda x: 1 + x[0] / 2 + x[1] * x[2] + x[0] * x[0] / 3,
    "rho = 2 + x1 x2 - x3^2 + x2/5": lambda x: 2 + x[0] * x[1] - x[2] * x[2] + x[1] / 5,
    "rho = 1 + (x1^2 + x2^2 + x3^2)/2": lambda x: 1 + (x[0] * x[0] + x[1] * x[1] + x[2] * x[2]) / 2,
}


def grad_jets(fn, vs, h=None):
    """Jets of the three partial derivatives of a polynomial of degree at most two, exactly:
    for such a polynomial the gradient is affine, so its jets follow from the Hessian."""
    r = fn(vs)
    out = []
    for i in range(3):
        out.append(Jet(r.g[i], [r.h[i][j] for j in range(3)]))
    return r, out


Jet.N = 3
x0, w0 = POINT
ok(sum(t * t for t in x0) + w0 * w0 == 1 and sum(t * t for t in x0) < F(1, 2), "the point lies in the domain")
for name, fn in CONFIGS.items():
    vs = [Jet.var(i, x0[i]) for i in range(3)]
    rho, drho = grad_jets(fn, vs)
    ok(rho.v > 0, "rho positive")
    den = 1 - (vs[0] * vs[0] + vs[1] * vs[1] + vs[2] * vs[2])
    w = den.sqrt(w0)
    geff = [[rho * rho * ((1 if i == j else 0) + vs[i] * vs[j] / den) + drho[i] * drho[j] for j in range(3)] for i in range(3)]
    # the surface Y = rho (x, w) in R^4, with first and second derivatives from the jets
    Y = [rho * vs[0], rho * vs[1], rho * vs[2], rho * w]
    T = [[Y[a].g[i] for a in range(4)] for i in range(3)]                    # tangent vectors
    induced = [[sum(T[i][a] * T[j][a] for a in range(4)) for j in range(3)] for i in range(3)]
    ok(induced == [[geff[i][j].v for j in range(3)] for i in range(3)], "P3: induced metric = effective metric")
    # a normal vector: the generalized cross product of the three tangent vectors
    def minor(rows, skip):
        m = [[rows[i][a] for a in range(4) if a != skip] for i in range(3)]
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    nu = [(-1) ** a * minor(T, a) for a in range(4)]
    ok(all(sum(nu[a] * T[i][a] for a in range(4)) == 0 for i in range(3)), "normal")
    nu2 = sum(t * t for t in nu)
    Kn = [[sum(nu[a] * Y[a].h[i][j] for a in range(4)) for j in range(3)] for i in range(3)]   # |nu| K_ij
    R, val = riemann(geff, 3)
    ok(all(R[i, j, k, l] * nu2 == Kn[i][k] * Kn[j][l] - Kn[i][l] * Kn[j][k] for i, j, k, l in product(range(3), repeat=4)),
       "P4: Gauss equation")
    # shape operator S = g^-1 K; sectional curvatures in principal directions are products of pairs of its eigenvalues;
    # their product is (det S)^2; in terms of the Riemann tensor: det of the curvature operator on bivectors
    gi = inverse(val)
    S2 = matmul(gi, Kn)                                                          # |nu| S
    detS = (S2[0][0] * (S2[1][1] * S2[2][2] - S2[1][2] * S2[2][1]) - S2[0][1] * (S2[1][0] * S2[2][2] - S2[1][2] * S2[2][0])
            + S2[0][2] * (S2[1][0] * S2[2][1] - S2[1][1] * S2[2][0]))
    # curvature operator on bivectors (12), (13), (23) with one index raised: its determinant is the product of the
    # three principal sectional curvatures
    pairs = [(0, 1), (0, 2), (1, 2)]
    lowm = [[R[a[0], a[1], b[0], b[1]] for b in pairs] for a in pairs]
    gb = [[val[a[0]][b[0]] * val[a[1]][b[1]] - val[a[0]][b[1]] * val[a[1]][b[0]] for b in pairs] for a in pairs]
    op = matmul(inverse(gb), lowm)
    detop = (op[0][0] * (op[1][1] * op[2][2] - op[1][2] * op[2][1]) - op[0][1] * (op[1][0] * op[2][2] - op[1][2] * op[2][0])
             + op[0][2] * (op[1][0] * op[2][1] - op[1][1] * op[2][0]))
    ok(detop * nu2 ** 3 == detS ** 2 and detop >= 0, "P5: the product of the principal sectional curvatures is a square")
    scal = 2 * sum(op[i][i] for i in range(3))
    print("    %s: induced = effective; Gauss equation holds; scalar curvature %s;" % (name, scal))
    print("        product of the three principal sectional curvatures %s >= 0" % detop)

# ---------------------------------------------------------------- P6
print("P6  the deformation F = 1 + D at x = 0, with reference the slice s0")
# at x = 0: ghat = 1; g_0 = 1 (rho_0 = 1); g_eff = a^2 (1 + p p^T), a = rho/rho_0, p = grad f
for a, p1 in ((F(3, 2), F(3, 4)), (F(2, 3), F(4, 3)), (F(5, 4), F(0))):
    root = {F(3, 4): F(5, 4), F(4, 3): F(5, 3), F(0): F(1)}[p1]              # sqrt(1 + p^2)
    Fm = [[a * (root if i == j == 0 else (1 if i == j else 0)) for j in range(3)] for i in range(3)]
    geff = [[a * a * ((1 if i == j else 0) + (p1 * p1 if i == j == 0 else 0)) for j in range(3)] for i in range(3)]
    ok(matmul(transpose(Fm), Fm) == geff, "F^T g_0 F = g_eff")
    D = [[Fm[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
    tr = sum(D[i][i] for i in range(3))
    Dv = [[tr / 3 if i == j else F(0) for j in range(3)] for i in range(3)]
    Ds = [[(D[i][j] + D[j][i]) / 2 - Dv[i][j] for j in range(3)] for i in range(3)]
    ok((p1 == 0) == all(Ds[i][j] == 0 for i in range(3) for j in range(3)), "shear only from the gradient")
    ok(Ds[0][0] == a * (root - 1) * F(2, 3) and Dv[0][0] == (a - 1) + a * (root - 1) / 3, "the parts")
# a gradient that is not along an axis: p = (1/2, 1/2, 1/4), |p|^2 = 9/16, sqrt(1 + |p|^2) = 5/4
pv, p2, root, a = [F(1, 2), F(1, 2), F(1, 4)], F(9, 16), F(5, 4), F(3, 2)
Fg = [[a * ((1 if i == j else 0) + (root - 1) * pv[i] * pv[j] / p2) for j in range(3)] for i in range(3)]
ok(matmul(transpose(Fg), Fg) == [[a * a * ((1 if i == j else 0) + pv[i] * pv[j]) for j in range(3)] for i in range(3)], "the frame for a general gradient")
Dg = [[Fg[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
trg = sum(Dg[i][i] for i in range(3))
ok(trg / 3 == (a - 1) + a * (root - 1) / 3, "D_v for a general gradient")
ok(all(Dg[i][j] - (trg / 3 if i == j else 0) == a * (root - 1) * (pv[i] * pv[j] / p2 - (F(1, 3) if i == j else 0)) for i in range(3) for j in range(3)), "D_s for a general gradient")
# first order: with a = 1 + e and p = e q, D_v - e 1 and D_s are of second order in e (exact for the squares)
for e in (F(1, 10), F(1, 100)):
    # (1 + e)^2 (1 + e^2 |q|^2) = F^T F on the direction of q; the excess of the stretch along q over 1 + e:
    stretch2 = (1 + e) ** 2 * (1 + e * e * F(9, 16))
    ok(0 < stretch2 - (1 + e) ** 2 < 2 * e * e, "the gradient enters at second order")
print("    3 cases along an axis and one general gradient: F^T g_0 F = g_eff; D_s = a (sqrt(1 + |p|^2) - 1)(p p^T/|p|^2 - 1/3), zero without gradient;")
print("    D_v = [(a - 1) + a (sqrt(1 + |p|^2) - 1)/3] 1, a the ratio of scales")
# a rotated frame gives the same metric
c, s = F(3, 5), F(4, 5)
O = [[c, -s, 0], [s, c, 0], [0, 0, 1]]
a, root, p1 = F(3, 2), F(5, 4), F(3, 4)
Fm = [[a * (root if i == j == 0 else (1 if i == j else 0)) for j in range(3)] for i in range(3)]
Fo = matmul(O, Fm)
ok(matmul(transpose(Fo), Fo) == matmul(transpose(Fm), Fm) and Fo != Fm, "the metric does not fix the rotation")
Do = [[Fo[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
ok(any(Do[i][j] != Do[j][i] for i in range(3) for j in range(3)), "with a rotation D has an antisymmetric part")
print("    with a rotation inserted the metric is the same and D has an antisymmetric part")

# ---------------------------------------------------------------- P7
print("P7  the generator relations (18) for the model at fixed x")
# F(u) = e^u 1 as a truncated power series in u (exact coefficients): F' = F, D = F - 1, D'' = F = (B' + B^2)(1 + D) with B = 1
N = 12
Fser = [F(1, 1) for _ in range(N)]
fact = 1
for k in range(1, N):
    fact *= k
    Fser[k] = F(1, fact)
d = lambda ser: [ser[k + 1] * (k + 1) for k in range(len(ser) - 1)]
Dser = [F(0)] + Fser[1:]
okc(d(Fser) == Fser[:-1], "F' = B F with B = 1")
okc(d(d(Dser)) == [Fser[k] for k in range(N - 2)], "D'' = (B' + B^2)(1 + D)")
print("    F = e^{s - s0} 1 (series to order 11): F' = F, D'' = 1 + D, that is B_s = 1")

# ---------------------------------------------------------------- P8
print("P8  frames that are gradients")
x0, w0 = POINT
vs = [Jet.var(i, x0[i]) for i in range(3)]
den = 1 - (vs[0] * vs[0] + vs[1] * vs[1] + vs[2] * vs[2])
w = den.sqrt(w0)
Yf = [vs[i] / w for i in range(3)]                               # Y = x / w
Fr = [[Yf[a].g[j] for j in range(3)] for a in range(3)]           # the frame dY^a/dx^j
ok(all(Yf[a].h[i][j] == Yf[a].h[j][i] for a in range(3) for i in range(3) for j in range(3)), "d_i F^a_j = d_j F^a_i")
x2 = sum(t * t for t in x0)
geff = [[((1 if i == j else 0) + x0[i] * x0[j] / (1 - x2) + x0[i] * x0[j] / (1 - x2) ** 2) / (1 - x2) for j in range(3)] for i in range(3)]
ok(matmul(transpose(Fr), Fr) == geff, "F^T F is the effective metric of the configuration of fixed trace")
gs = [[(1 if i == j else 0) + vs[i] * vs[j] / den for j in range(3)] for i in range(3)]
Rs, _ = riemann(gs, 3)
ok(any(v != 0 for v in Rs.values()), "a slice of fixed scale is curved")
print("    fixed trace: the frame d(x/w)/dx is a gradient and F^T F is the effective metric (flat, as the pull-back of the Euclidean metric by x -> x/w);")
print("    fixed scale: the effective metric is curved, so it is F^T F for no gradient F")

print("checks: %d" % checks)
print("OK")
