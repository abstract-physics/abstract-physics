#!/usr/bin/env python3
"""U03 — the matrix model of the unified theory, section 7.

Standard library only. Exact arithmetic (fractions) wherever the statement is algebraic;
floating point only where a square root or a quadrature is needed (P2, P5, P7, P8).

  P1  n = 2: the reading Q(x) of (8) at rational points; its eigenvalues
      w/sqrt(2) +- |x|/sqrt(2); Q(x) > 0 exactly for |x|^2 < 1/2 (det Q = (1 - 2|x|^2)/2).
  P2  n = 3: the domain Q(x) > 0 is not a ball: along diag(1, 1, -2) it ends at
      |x|^2 = 1/3 in one sense and at |x|^2 = 2/3 in the other.
  P3  the map (x, s) -> y = e^s (x, w(x)), w = sqrt(1 - |x|^2), into R^4: its Jacobian J
      satisfies J^T J = e^{2s} (g, 1) with g = 1 + x x^T / (1 - |x|^2): the metric (11) is
      the Euclidean metric of the four-dimensional space of Hermitian 2x2 matrices with the
      Hilbert-Schmidt pairing, in these coordinates.
  P4  curvature computed from the metric alone (second-order jets in exact arithmetic,
      coordinates (x, rho) with rho = e^s): the Riemann tensor of the whole vanishes; that
      of a slice rho = const is (g_ik g_jl - g_il g_jk)/rho^2.
  P5  commuting shifts of position: for R -> R' with the same r and x -> x + v,
      L = R'^{1/2} R^{-1/2}; two shifts in the two orders reach the same state; with this
      choice of L the two products are one matrix; the matrix of a shift depends on the
      state; the matrices of two shifts at one state do not commute; with another
      admissible choice of L (a unitary inserted) the products of the two orders differ.
  P6  the composition of steps of 7.3, the realization of A0 (conjugation by a unitary and
      the identity agree at R = 1 and differ elsewhere) and of A1 (L'' L^-1 = D' + D^2).
  P7  the slice: volume element rho^3/w; the admissible part |x|^2 < 1/2 is the cap of
      polar angle pi/4 of the three-sphere, a fraction 1/4 - 1/(2 pi) of it.
  P8  distances: the distance of two states is the Hilbert-Schmidt norm of the difference
      of the matrices; the edge det R = 0 lies at finite distance r * cos(pi/4 + chi).
  P9  the graph s = f(x) with e^f = c / w: the effective metric (16) is flat (it is the
      slice Tr R = const, the ball of the normalized states), by the Riemann tensor.
"""
from fractions import Fraction as F
from itertools import product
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


# rational points of the unit sphere x^2 + w^2 = 1 in R^4 with w > 0 (stereographic)
def sphere_point(a, b, c):
    q = a * a + b * b + c * c
    return [2 * a / (1 + q), 2 * b / (1 + q), 2 * c / (1 + q)], (1 - q) / (1 + q)


POINTS = []
for a, b, c in product([F(0), F(1, 5), F(-1, 4), F(1, 3), F(2, 5)], repeat=3):
    x, w = sphere_point(a, b, c)
    if w > 0:
        POINTS.append((x, w))

# ---------------------------------------------------------------- P1
print("P1  n = 2: the reading Q(x) and its domain")
# The matrix M = sqrt(2) Q(x) = x.sigma + w 1 has rational entries when x and w are rational.
# Complex numbers as pairs (re, im) of fractions.
PAULI = [[[(0, 0), (1, 0)], [(1, 0), (0, 0)]], [[(0, 0), (0, -1)], [(0, 1), (0, 0)]], [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]]


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def build(x, w):
    M = [[(F(0), F(0))] * 2 for _ in range(2)]
    M = [[cadd((F(w) if i == j else F(0), F(0)),
               (sum(x[k] * PAULI[k][i][j][0] for k in range(3)), sum(x[k] * PAULI[k][i][j][1] for k in range(3))))
          for j in range(2)] for i in range(2)]
    return M


inside = outside = 0
for x, w in POINTS:
    x2 = sum(t * t for t in x)
    M = build(x, w)
    ok(all(M[i][j] == (M[j][i][0], -M[j][i][1]) for i in range(2) for j in range(2)), "self-adjoint")
    M2 = [[cadd(cmul(M[i][0], M[0][j]), cmul(M[i][1], M[1][j])) for j in range(2)] for i in range(2)]
    ok(cadd(M2[0][0], M2[1][1]) == (2, 0), "Tr Q^2 = 1")                       # Tr M^2 = 2
    tr = cadd(M[0][0], M[1][1])
    det = cadd(cmul(M[0][0], M[1][1]), (-cmul(M[0][1], M[1][0])[0], -cmul(M[0][1], M[1][0])[1]))
    ok(tr == (2 * w, 0) and det == (1 - 2 * x2, 0), "trace and determinant of sqrt(2) Q")
    # eigenvalues of M: w +- |x|, the roots of t^2 - 2 w t + (w^2 - |x|^2)
    ok(det[0] == w * w - x2, "product of the eigenvalues w +- |x|")
    positive = tr[0] > 0 and det[0] > 0     # a self-adjoint 2x2 matrix is positive iff trace and determinant are
    ok(positive == (x2 < F(1, 2)), "Q > 0 exactly for |x|^2 < 1/2")
    # the traceless part of Q read back
    back = [sum(cmul(M[i][j], PAULI[k][j][i])[0] for i in range(2) for j in range(2)) / 2 for k in range(3)]
    ok(back == x, "the traceless part of Q is x")
    inside += positive
    outside += not positive
print("    %d rational points, Q built from the Pauli matrices: Tr Q^2 = 1; 2 det Q = 1 - 2|x|^2;" % len(POINTS))
print("    positive at %d points and not at %d, exactly according to |x|^2 < 1/2; the traceless part read back is x" % (inside, outside))
ok(inside > 0 and outside > 0, "both kinds of point occur")

# ---------------------------------------------------------------- P2
print("P2  n = 3: the domain along the direction diag(1, 1, -2)/sqrt(6)")
# Q = a diag(1,1,-2)/sqrt 6 + sqrt((1 - a^2)/3) 1 ; eigenvalues a/sqrt6 + q0 (twice), -2a/sqrt6 + q0
def min_eig(a):          # eigenvalues a/sqrt6 + q0 (twice) and -2a/sqrt6 + q0, q0 = sqrt((1 - a^2)/3)
    q0 = math.sqrt((1 - a * a) / 3)
    return min(a / math.sqrt(6) + q0, -2 * a / math.sqrt(6) + q0)
for sign, a2 in ((1, 1 / 3), (-1, 2 / 3)):
    ok(min_eig(sign * math.sqrt(a2 * 0.98)) > 0 and min_eig(sign * math.sqrt(a2 * 1.02)) < 0, "positivity changes at the limit")
    ok(close(min_eig(sign * math.sqrt(a2)), 0, 1e-12), "the smallest eigenvalue vanishes at the limit")
print("    Q(x) > 0 up to |x|^2 = 1/3 in one sense and up to |x|^2 = 2/3 in the other: not a ball")

# ---------------------------------------------------------------- P3
print("P3  the metric (11) as the Euclidean metric of R^4")
for x, w in POINTS[:40]:
    x2 = sum(t * t for t in x)
    # columns of the Jacobian of y = rho (x, w) at rho = 1: d/dx_i = (e_i, -x_i/w), d/ds = (x, w)
    cols = [[F(int(i == j)) for j in range(3)] + [-x[i] / w] for i in range(3)] + [x + [w]]
    G = [[sum(a * b for a, b in zip(cols[i], cols[j])) for j in range(4)] for i in range(4)]
    for i in range(3):
        for j in range(3):
            ok(G[i][j] == F(int(i == j)) + x[i] * x[j] / (1 - x2), "slice part")
        ok(G[i][3] == 0, "no mixed term")
    ok(G[3][3] == 1, "scale part")
print("    40 rational points: J^T J = (1 + x x^T/(1 - |x|^2), 1), no mixed term")

# ---------------------------------------------------------------- P4
print("P4  curvature from the metric alone (exact second-order jets)")


class Jet:
    """Value, gradient and Hessian of a function of N variables, exact."""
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
        return Jet(self.v + o.v, [a + b for a, b in zip(self.g, o.g)],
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
        return Jet(self.v * o.v, [self.v * b + a * o.v for a, b in zip(self.g, o.g)],
                   [[self.v * o.h[i][j] + self.h[i][j] * o.v + self.g[i] * o.g[j] + self.g[j] * o.g[i]
                     for j in range(n)] for i in range(n)])
    __rmul__ = __mul__

    def inv(self):
        n = Jet.N
        v = 1 / self.v
        return Jet(v, [-a * v * v for a in self.g],
                   [[-self.h[i][j] * v * v + 2 * self.g[i] * self.g[j] * v ** 3 for j in range(n)] for i in range(n)])

    def __truediv__(self, o):
        o = o if isinstance(o, Jet) else Jet(o)
        return self * o.inv()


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


def riemann(metric, point, dim):
    """R_ijkl at the point for the metric given as a function of jets, by
    R_ijkl = (d_j d_k g_il + d_i d_l g_jk - d_i d_k g_jl - d_j d_l g_ik)/2
             + g_pq (G^p_jk G^q_il - G^p_jl G^q_ik)."""
    Jet.N = dim
    vs = [Jet.var(i, point[i]) for i in range(dim)]
    g = metric(vs)
    val = [[g[i][j].v for j in range(dim)] for i in range(dim)]
    d1 = lambda i, j, k: g[i][j].g[k]
    d2 = lambda i, j, k, l: g[i][j].h[k][l]
    gi = inverse(val)
    low = [[[(d1(i, j, k) + d1(i, k, j) - d1(j, k, i)) / 2 for k in range(dim)] for j in range(dim)] for i in range(dim)]  # [i][j][k] = Gamma_{i,jk}
    up = [[[sum(gi[p][i] * low[i][j][k] for i in range(dim)) for k in range(dim)] for j in range(dim)] for p in range(dim)]
    R = {}
    for i, j, k, l in product(range(dim), repeat=4):
        R[i, j, k, l] = ((d2(i, l, j, k) + d2(j, k, i, l) - d2(j, l, i, k) - d2(i, k, j, l)) / 2
                         + sum(val[p][q] * (up[p][j][k] * up[q][i][l] - up[p][j][l] * up[q][i][k])
                               for p in range(dim) for q in range(dim)))
    return R, val


def whole(vs):          # coordinates (x1, x2, x3, rho): rho^2 (1 + x x^T/(1 - |x|^2)) + d rho^2
    x, rho = vs[:3], vs[3]
    den = 1 - (x[0] * x[0] + x[1] * x[1] + x[2] * x[2])
    g = [[rho * rho * ((1 if i == j else 0) + x[i] * x[j] / den) for j in range(3)] + [Jet(0)] for i in range(3)]
    g.append([Jet(0), Jet(0), Jet(0), Jet(1)])
    return g


def slice_metric(rho):
    def m(vs):
        den = 1 - (vs[0] * vs[0] + vs[1] * vs[1] + vs[2] * vs[2])
        return [[rho * rho * ((1 if i == j else 0) + vs[i] * vs[j] / den) for j in range(3)] for i in range(3)]
    return m


# the sign convention is fixed on the unit two-sphere in the same coordinates: R_0101 = + det g
def sphere2(vs):
    den = 1 - (vs[0] * vs[0] + vs[1] * vs[1])
    return [[(1 if i == j else 0) + vs[i] * vs[j] / den for j in range(2)] for i in range(2)]


R2, g2 = riemann(sphere2, [F(1, 3), F(1, 4)], 2)
ok(R2[0, 1, 0, 1] == g2[0][0] * g2[1][1] - g2[0][1] ** 2, "convention: the unit sphere has curvature +1")
pts = [([F(1, 5), F(-1, 3), F(1, 4)], F(3, 2)), ([F(0), F(1, 2), F(1, 7)], F(2, 3)), ([F(2, 5), F(1, 5), F(-2, 5)], F(5))]
for x, rho in pts:
    R, _ = riemann(whole, x + [rho], 4)
    ok(all(v == 0 for v in R.values()), "the whole is flat")
    R3, g3 = riemann(slice_metric(rho), x, 3)
    ok(all(R3[i, j, k, l] == (g3[i][k] * g3[j][l] - g3[i][l] * g3[j][k]) / rho ** 2
           for i, j, k, l in product(range(3), repeat=4)), "the slice has constant curvature 1/rho^2")
print("    3 rational points: all 256 components of the Riemann tensor of the whole are 0;")
print("    the slice rho = const has R_ijkl = (g_ik g_jl - g_il g_jk)/rho^2 (a three-sphere of radius rho)")

# ---------------------------------------------------------------- P5
print("P5  commuting shifts of position, non-commuting matrices")
S = [[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def state(x, r=1.0):
    w = math.sqrt(1 - sum(t * t for t in x))
    return [[r * (sum(x[k] * S[k][i][j] for k in range(3)) + w * (i == j)) / math.sqrt(2) for j in range(2)] for i in range(2)]


def sqrtm(m):       # square root of a positive 2x2 matrix
    d = (m[0][0] * m[1][1] - m[0][1] * m[1][0]).real
    t = (m[0][0] + m[1][1]).real
    s = math.sqrt(d)
    k = math.sqrt(t + 2 * s)
    return [[(m[i][j] + s * (i == j)) / k for j in range(2)] for i in range(2)]


def inv2(m):
    d = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    return [[m[1][1] / d, -m[0][1] / d], [-m[1][0] / d, m[0][0] / d]]


def dagger(m):
    return [[m[j][i].conjugate() if isinstance(m[j][i], complex) else m[j][i] for j in range(2)] for i in range(2)]


def update(R, Rp):
    return mm(sqrtm(Rp), inv2(sqrtm(R)))


def act(L, R):
    return mm(mm(L, R), dagger(L))


x0, v1, v2 = [0.1, -0.2, 0.15], [0.2, 0.1, 0.0], [0.0, 0.1, -0.25]
add = lambda a, b: [s + t for s, t in zip(a, b)]
Ra, Rb, Rc, Rd = state(x0), state(add(x0, v1)), state(add(x0, v2)), state(add(add(x0, v1), v2))
L1, L2b = update(Ra, Rb), update(Rb, Rd)          # first v1, then v2
L2, L1c = update(Ra, Rc), update(Rc, Rd)          # first v2, then v1
A, B = mm(L2b, L1), mm(L1c, L2)
ok(all(close(abs(act(A, Ra)[i][j] - Rd[i][j]), 0) and close(abs(act(B, Ra)[i][j] - Rd[i][j]), 0) for i in range(2) for j in range(2)),
   "both orders reach the same state")
dist = lambda P, Q: max(abs(P[i][j] - Q[i][j]) for i in range(2) for j in range(2))
direct = update(Ra, Rd)
ok(close(dist(A, direct), 0) and close(dist(B, direct), 0), "with L = R'^(1/2) R^(-1/2) the products telescope")
same_shift = dist(L1, L1c)          # the shift v1 realized from two different states
ok(same_shift > 1e-3, "the matrix of a shift depends on the state")
comm = dist(mm(L1, L2), mm(L2, L1)) # the two matrices taken at the same state
ok(comm > 1e-3, "the matrices of two shifts at one state do not commute")
# another admissible choice: a unitary inserted, L = R'^(1/2) U R^(-1/2), realizes the same update
c_, s_ = math.cos(0.7), math.sin(0.7)
Uni = [[c_, -s_], [s_, c_]]
L1u = mm(mm(sqrtm(Rb), Uni), inv2(sqrtm(Ra)))
ok(close(dist(act(L1u, Ra), Rb), 0), "the update is realized with a unitary inserted")
Au = mm(L2b, L1u)
ok(close(dist(act(Au, Ra), Rd), 0) and dist(Au, B) > 1e-3, "then the products of the two orders differ")
# the two matrices taken at the one state a, multiplied: neither product carries R_a to the summed position
miss1, miss2 = dist(act(mm(L2, L1), Ra), Rd), dist(act(mm(L1, L2), Ra), Rd)
ok(miss1 > 1e-3 and miss2 > 1e-3, "the products of the matrices taken at one state do not realize the sum")


def read_x(R):
    r = math.sqrt(sum(abs(R[i][j]) ** 2 for i in range(2) for j in range(2)))
    return [sum((R[i][j] * S[k][j][i]) for i in range(2) for j in range(2)).real / (math.sqrt(2) * r) for k in range(3)]


target = add(add(x0, v1), v2)
ok(all(close(a_, b_) for a_, b_ in zip(read_x(act(A, Ra)), target)) and all(close(a_, b_) for a_, b_ in zip(read_x(act(Au, Ra)), target)),
   "the position read back is x0 + v1 + v2")
print("    the products of the two matrices taken at the one state miss the summed state by %.4f and %.4f" % (miss1, miss2))
print("    the shifts v1 then v2 and v2 then v1 reach the same state. With L = R'^(1/2) R^(-1/2) the two")
print("    products are the same matrix; the matrix of one shift taken from two states differs by %.4f;" % same_shift)
print("    the matrices of the two shifts at one state fail to commute by %.4f; with a unitary inserted" % comm)
print("    in one step (also an update) the products of the two orders differ by %.4f" % dist(Au, B))

# ---------------------------------------------------------------- P6
print("P6  the steps of 7.3")
# composition: (t, R) -> (t + l, L R L^dagger), exact with rational matrices
La = [[F(1), F(1, 2)], [F(0), F(1)]]
Lb = [[F(2), F(0)], [F(1, 3), F(1)]]
R0 = [[F(2), F(1, 2)], [F(1, 2), F(1)]]
T = lambda m: [list(r) for r in zip(*m)]
step = lambda t, R, l, L: (t + l, mm(mm(L, R), T(L)))
one = step(*step(F(0), R0, F(1, 2), La), F(1, 3), Lb)
ok(one == step(F(0), R0, F(1, 2) + F(1, 3), mm(Lb, La)), "composition of steps")
ok(step(F(0), R0, F(1), [[F(1), F(0)], [F(0), F(1)]])[1] == R0 and step(F(0), R0, F(0), La)[0] == 0, "the clock alone; the aggregate alone")
# A0: conjugation by the unitary sigma_1 and the identity agree at R = 1 and differ at R0
U = [[F(0), F(1)], [F(1), F(0)]]
I2 = [[F(1), F(0)], [F(0), F(1)]]
ok(mm(mm(U, I2), T(U)) == I2 and mm(mm(U, R0), T(U)) != R0, "A0: equal on one object, different actions")
# A1: for L(u) = 1 + u M + u^2 K (polynomial flow): D = L' L^-1, L'' L^-1 = D' + D^2, exactly, by jets in one variable
Jet.N = 1
u = Jet.var(0, F(1, 3))
M = [[F(1, 2), F(1)], [F(-1, 3), F(2)]]
K = [[F(1), F(0)], [F(1, 4), F(-1)]]
L = [[(1 if i == j else 0) + u * M[i][j] + u * u * K[i][j] for j in range(2)] for i in range(2)]
val = [[L[i][j].v for j in range(2)] for i in range(2)]
d1 = [[L[i][j].g[0] for j in range(2)] for i in range(2)]
d2 = [[L[i][j].h[0][0] for j in range(2)] for i in range(2)]
Li = inverse(val)
D = mm(d1, Li)
# D' computed on its own: D(u) = L'(u) L(u)^-1 as jets, differentiated once
Lp = [[Jet(d1[i][j], [d2[i][j]]) for j in range(2)] for i in range(2)]          # L' with its derivative L''
det = L[0][0] * L[1][1] - L[0][1] * L[1][0]
Linv = [[L[1][1] / det, -1 * L[0][1] / det], [-1 * L[1][0] / det, L[0][0] / det]]
Dj = [[Lp[i][0] * Linv[0][j] + Lp[i][1] * Linv[1][j] for j in range(2)] for i in range(2)]
ok([[Dj[i][j].v for j in range(2)] for i in range(2)] == D, "D as a jet")
Dp = [[Dj[i][j].g[0] for j in range(2)] for i in range(2)]
ok(mm(d2, Li) == [[Dp[i][j] + mm(D, D)[i][j] for j in range(2)] for i in range(2)], "A1")
ok(Dp != [[0, 0], [0, 0]] and mm(D, D) != [[0, 0], [0, 0]], "both terms present")
print("    composition (l2 + l1, L2 L1); the clock and the aggregate move separately; A0 at R = 1; L'' L^-1 = D' + D^2")

# ---------------------------------------------------------------- P7
print("P7  the slice: volume")
for x, w in POINTS[:30]:
    x2 = sum(t * t for t in x)
    g = [[F(int(i == j)) + x[i] * x[j] / (1 - x2) for j in range(3)] for i in range(3)]
    det = (g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1]) - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
           + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0]))
    ok(det == 1 / (w * w), "det g = 1/w^2")
# volume of |x| < a in the slice rho = 1: 4 pi int_0^a u^2/sqrt(1 - u^2) du, by Simpson's rule
def vol(a, n=20000):
    f = lambda t: t * t / math.sqrt(1 - t * t)
    h = a / n
    return 4 * math.pi * h / 3 * (f(0) + f(a) + sum((4 if i % 2 else 2) * f(i * h) for i in range(1, n)))
cap = vol(1 / math.sqrt(2))
ok(close(cap, math.pi ** 2 / 2 - math.pi, 1e-9), "volume of the admissible cap")
ok(close(cap / (2 * math.pi ** 2), 0.25 - 1 / (2 * math.pi), 1e-9), "fraction of the sphere")
print("    det g = 1/w^2 at 30 points; the admissible part of the slice has volume pi^2/2 - pi = %.6f," % cap)
print("    a fraction 1/4 - 1/(2 pi) = %.6f of the three-sphere" % (cap / (2 * math.pi ** 2)))

# ---------------------------------------------------------------- P8
print("P8  distances and the edge")
for _ in range(50):
    xa = [random.uniform(-0.35, 0.35) for _ in range(3)]
    xb = [random.uniform(-0.35, 0.35) for _ in range(3)]
    ra, rb = random.uniform(0.5, 2), random.uniform(0.5, 2)
    A_, B_ = state(xa, ra), state(xb, rb)
    hs = math.sqrt(sum(abs(A_[i][j] - B_[i][j]) ** 2 for i in range(2) for j in range(2)))
    ya = [ra * t for t in xa] + [ra * math.sqrt(1 - sum(t * t for t in xa))]
    yb = [rb * t for t in xb] + [rb * math.sqrt(1 - sum(t * t for t in xb))]
    ok(close(hs, math.dist(ya, yb)), "Hilbert-Schmidt distance = Euclidean distance of the coordinates y")
    # distance from A to the edge of the cone y0 = |y|: r cos(pi/4 + chi), sin chi = |x|
    chi = math.asin(math.sqrt(sum(t * t for t in xa)))
    dist_edge = ra * math.cos(math.pi / 4 + chi)
    lam = (ya[3] - math.sqrt(sum(t * t for t in ya[:3]))) / math.sqrt(2)
    ok(close(dist_edge, lam), "distance to the edge")
    tr = (A_[0][0] + A_[1][1]).real
    dt = (A_[0][0] * A_[1][1] - A_[0][1] * A_[1][0]).real
    eig_min = (tr - math.sqrt(tr * tr - 4 * dt)) / 2          # from the matrix itself
    ok(close(eig_min, lam), "the distance to the edge is the smallest eigenvalue of R")
print("    50 pairs: the distance is the Hilbert-Schmidt norm of the difference; the edge det R = 0 lies at")
print("    the finite distance r cos(pi/4 + chi), which is the smallest eigenvalue of R")

# ---------------------------------------------------------------- P9
print("P9  the graph e^f = c/w: the effective metric (16) is flat")


def effective(vs):      # g|_f + h grad f grad f^T with rho = c/w, c = 1: rho^2 = 1/(1 - |x|^2), grad f = x/(1 - |x|^2)
    den = 1 - (vs[0] * vs[0] + vs[1] * vs[1] + vs[2] * vs[2])
    return [[((1 if i == j else 0) + vs[i] * vs[j] / den + vs[i] * vs[j] / (den * den)) / den for j in range(3)] for i in range(3)]


for x in ([F(1, 5), F(-1, 3), F(1, 4)], [F(0), F(1, 2), F(1, 7)], [F(2, 5), F(1, 5), F(-2, 5)]):
    Rf, _ = riemann(effective, x, 3)
    ok(all(v == 0 for v in Rf.values()), "flat effective metric")
# and it is |dy|^2 for y = x / w: checked through the Jacobian at points with rational w
for x, w in POINTS[:30]:
    x2 = sum(t * t for t in x)
    J = [[F(int(i == j)) / w + x[i] * x[j] / w ** 3 for j in range(3)] for i in range(3)]
    G = [[sum(J[k][i] * J[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    den = 1 - x2
    ok(all(G[i][j] == (F(int(i == j)) + x[i] * x[j] / den + x[i] * x[j] / den ** 2) / den for i in range(3) for j in range(3)),
       "the effective metric is |dy|^2 with y = x/w")
print("    Riemann tensor 0 at 3 points; the metric is |dy|^2 with y = x/w at 30 points: the slice of")
print("    fixed trace, the ball |y| < 1 of the normalized states")

print("checks: %d" % checks)
print("OK")
