#!/usr/bin/env python3
"""U02 — the selection theorems of the unified theory completed.

Exact checks (integers and fractions; standard library only) of the statements of U02;
one comparison in P5 uses the floating-point value of log 3 / log 2.

  P1  Theorem X in every dimension d = 1 … 8: the space of bilinear alternating maps
      B : R^d x R^d -> R^d that are equivariant under the diagonal sign matrices with
      exactly two entries -1 (rotations) and, for d = 3, under the cyclic permutation,
      computed as the null space of a linear system: dimension 0 for d != 3, dimension 1
      for d = 3, spanned by the cross product.  The proof of the note uses exactly these
      rotations.
  P2  The cross product under rotations with rational entries (from unit quaternions):
      (Ru) x (Rv) = R (u x v); and under a reflection the sign changes.
  P3  Theorem T: on Q^2 the lexicographic cone satisfies both conditions (4); the closed
      half plane is total and not pointed; the closed orthant is pointed and not total.
  P4  Theorem S by the eigenspace argument: for the two Pauli matrices sigma_1, sigma_3
      (a set closed under adjoints with no common invariant line) the self-adjoint
      matrices commuting with both are the real multiples of the identity; for a set
      with a common invariant line (the diagonal matrices) there are two directions.
  P5  An additive reading of dilations on the powers of 2 and 3: f(2^a 3^b) = a f(2) + b f(3);
      monotone readings force f(3)/f(2) between the rational bounds of log 3 / log 2.
  P6  The rank statements (2), (3): rank of V^T V equals rank of V; the residual Gram
      matrix equals Q - B^T C^-1 B; the total rank is rank C + rank H_S.
  P7  Section 3 of the theory: A = 1, B = diag(1, …, 1, 2) for m = 1 … 6; the projector.
  P8  A clock rate that depends on position: the elapsed reading along paths with the same
      end points differs from path to path (rate 1 + x^2, exact integrals); with a rate
      that depends on the calibration only it does not.
  P9  The constraint s = f(t): when several controls move clock and scale only through
      the tied pair, the Gram matrix of the readings has rank at most one; with
      independent control of both it has rank two.
  P10 Two additive increasing calibrations differ by one positive factor (rational grid);
      an increasing reading that is not additive does not; the rank of a readout
      composed with the readings.
"""
from fractions import Fraction as F
from itertools import combinations, product, permutations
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


def rank(rows):
    m = [list(r) for r in rows]
    r = 0
    ncol = len(m[0]) if m else 0
    for c in range(ncol):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
        if r == len(m):
            break
    return r


def nullspace(rows, n):
    m = [list(r) for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        piv.append(c)
        r += 1
        if r == len(m):
            break
    free = [c for c in range(n) if c not in piv]
    basis = []
    for fcol in free:
        v = [F(0)] * n
        v[fcol] = F(1)
        for i, c in enumerate(piv):
            v[c] = -m[i][fcol]
        basis.append(v)
    return basis


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


def inverse(a):
    n = len(a)
    m = [list(map(F, a[i])) + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if m[i][c] != 0)
        m[c], m[p] = m[p], m[c]
        pv = m[c][c]
        m[c] = [x / pv for x in m[c]]
        for i in range(n):
            if i != c and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return [r[n:] for r in m]


# ---------------------------------------------------------------- P1
print("P1  Theorem X: the space of admissible operations, by dimension")
for d in range(1, 9):
    # unknowns T[i][j][k] = component k of B(e_i, e_j); index = (i*d + j)*d + k
    n = d ** 3
    idx = lambda i, j, k: (i * d + j) * d + k
    rows = []
    for i in range(d):                      # alternating: B(e_i, e_i) = 0, B(e_i, e_j) + B(e_j, e_i) = 0
        for j in range(i, d):
            for k in range(d):
                r = [F(0)] * n
                r[idx(i, j, k)] += 1
                if i != j:
                    r[idx(j, i, k)] += 1
                rows.append(r)
    for a, b in combinations(range(d), 2):  # sign matrices with -1 at a and b
        s = [(-1 if x in (a, b) else 1) for x in range(d)]
        for i, j, k in product(range(d), repeat=3):
            c = s[i] * s[j] - s[k]          # s_i s_j T_ijk = s_k T_ijk
            if c:
                r = [F(0)] * n
                r[idx(i, j, k)] = F(c)
                rows.append(r)
    if d == 3:                              # the cyclic permutation e_0 -> e_1 -> e_2 -> e_0
        p = [1, 2, 0]
        for i, j, k in product(range(3), repeat=3):
            r = [F(0)] * n                  # B(e_p(i), e_p(j))_p(k) = B(e_i, e_j)_k
            r[idx(p[i], p[j], p[k])] += 1
            r[idx(i, j, k)] -= 1
            rows.append(r)
    ns = nullspace(rows, n)
    print("    d = %d: dimension of the space %d" % (d, len(ns)))
    ok(len(ns) == (1 if d == 3 else 0), "Theorem X, d = %d" % d)
    if d == 3:
        v = ns[0]
        eps = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}
        g = v[idx(0, 1, 2)]
        ok(g != 0 and all(v[idx(i, j, k)] == g * eps.get((i, j, k), 0) for i, j, k in product(range(3), repeat=3)),
           "the solution in d = 3 is the cross product")
# without the cyclic permutation the sign matrices alone leave three constants in d = 3
d, n = 3, 27
idx = lambda i, j, k: (i * d + j) * d + k
rows = []
for i in range(d):
    for j in range(i, d):
        for k in range(d):
            r = [F(0)] * n
            r[idx(i, j, k)] += 1
            if i != j:
                r[idx(j, i, k)] += 1
            rows.append(r)
for a, b in combinations(range(d), 2):
    s = [(-1 if x in (a, b) else 1) for x in range(d)]
    for i, j, k in product(range(d), repeat=3):
        c = s[i] * s[j] - s[k]
        if c:
            r = [F(0)] * n
            r[idx(i, j, k)] = F(c)
            rows.append(r)
ok(len(nullspace(rows, n)) == 3, "sign matrices alone in d = 3")
print("    d = 3 with the sign matrices alone: dimension 3 (the cyclic permutation reduces it to 1)")

# ---------------------------------------------------------------- P2
print("P2  the cross product under rational rotations")


def rot(a, b, c, e):
    n = a * a + b * b + c * c + e * e
    return [[F(a * a + b * b - c * c - e * e, n), F(2 * (b * c - a * e), n), F(2 * (b * e + a * c), n)],
            [F(2 * (b * c + a * e), n), F(a * a - b * b + c * c - e * e, n), F(2 * (c * e - a * b), n)],
            [F(2 * (b * e - a * c), n), F(2 * (c * e + a * b), n), F(a * a - b * b - c * c + e * e, n)]]


def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def apply(m, v):
    return [sum(m[i][k] * v[k] for k in range(len(v))) for i in range(len(m))]


count = 0
for _ in range(200):
    q = [random.randint(-5, 5) for _ in range(4)]
    if not any(q):
        continue
    R = rot(*q)
    ok(matmul(transpose(R), R) == [[F(int(i == j)) for j in range(3)] for i in range(3)], "R orthogonal")
    u = [F(random.randint(-9, 9), random.randint(1, 5)) for _ in range(3)]
    v = [F(random.randint(-9, 9), random.randint(1, 5)) for _ in range(3)]
    ok(cross(apply(R, u), apply(R, v)) == apply(R, cross(u, v)), "cross product equivariant")
    M = [[-x for x in row] for row in R]          # an orthogonal matrix of determinant -1
    ok(cross(apply(M, u), apply(M, v)) == [-x for x in apply(M, cross(u, v))], "axial under reflection")
    count += 1
print("    %d rational rotations: (Ru) x (Rv) = R (u x v); with determinant -1 the sign changes" % count)

# ---------------------------------------------------------------- P3
print("P3  Theorem T: the conditions (4) on a grid of rational points of the plane")
pts = [(F(a, 3), F(b, 3)) for a in range(-6, 7) for b in range(-6, 7)]
lex = lambda p: p[0] > 0 or (p[0] == 0 and p[1] >= 0)
half = lambda p: p[0] >= 0
orth = lambda p: p[0] >= 0 and p[1] >= 0
neg = lambda p: (-p[0], -p[1])
pointed = lambda c: all(p == (0, 0) for p in pts if c(p) and c(neg(p)))
total = lambda c: all(c(p) or c(neg(p)) for p in pts)
ok(pointed(lex) and total(lex), "lexicographic cone")
ok(total(half) and not pointed(half), "half plane")
ok(pointed(orth) and not total(orth), "orthant")
ok(all(lex((F(1, n), F(-1))) for n in range(1, 50)) and not lex((F(0), F(-1))), "the lexicographic cone is not closed")
print("    lexicographic cone: pointed and total, not closed; closed half plane: total, not pointed;")
print("    closed orthant: pointed, not total")

# ---------------------------------------------------------------- P4
print("P4  Theorem S: self-adjoint matrices commuting with a set")
# a self-adjoint 2x2 matrix Z = [[p, q + i r], [q - i r, s]], unknowns (p, q, r, s) real.
# complex numbers as pairs of fractions


def cm(a, b):
    return [[(sum((a[i][k][0] * b[k][j][0] - a[i][k][1] * b[k][j][1]) for k in range(2)),
              sum((a[i][k][0] * b[k][j][1] + a[i][k][1] * b[k][j][0]) for k in range(2))) for j in range(2)] for i in range(2)]


def basis_sa():
    z, o, i_, mi = (F(0), F(0)), (F(1), F(0)), (F(0), F(1)), (F(0), F(-1))
    return [[[o, z], [z, z]], [[z, o], [o, z]], [[z, i_], [mi, z]], [[z, z], [z, o]]]


def commutant_dim(mats):
    rows = []
    bs = basis_sa()
    for A in mats:
        comm = []
        for Zb in bs:
            l, r = cm(A, Zb), cm(Zb, A)
            comm.append([l[i][j][c] - r[i][j][c] for i in range(2) for j in range(2) for c in range(2)])
        rows += transpose(comm)
    return len(nullspace(rows, 4))


z, o = (F(0), F(0)), (F(1), F(0))
s1 = [[z, o], [o, z]]
s3 = [[o, z], [z, (F(-1), F(0))]]
ok(commutant_dim([s1, s3]) == 1, "irreducible set: one direction")
ok(commutant_dim([s3]) == 2, "diagonal set: two directions")
ok(commutant_dim([]) == 4, "empty set: four directions")
print("    {sigma_1, sigma_3}: 1 direction (the identity);  {sigma_3}: 2 directions;  no condition: 4")

# ---------------------------------------------------------------- P5
print("P5  additive readings of dilations on the numbers 2^a 3^b")
# 2^a < 3^b forces a f(2) <= b f(3) for a monotone additive reading: bounds for f(3)/f(2)
lo, hi = F(0), F(10)
for a in range(1, 60):
    for b in range(1, 40):
        if 2 ** a < 3 ** b:
            lo = max(lo, F(a, b))
        if 2 ** a > 3 ** b:
            hi = min(hi, F(a, b))
ok(lo < hi and hi - lo < F(1, 300), "bounds for f(3)/f(2)")
import math
ok(float(lo) < math.log(3) / math.log(2) < float(hi), "log 3 / log 2 within the bounds")
print("    a monotone additive reading has f(3)/f(2) in [%s, %s] (width %.1e): the value of log 3 / log 2" % (lo, hi, float(hi - lo)))

# ---------------------------------------------------------------- P6
print("P6  the rank statements (2), (3)")
cases = 0
for _ in range(60):
    m, n, k = random.randint(2, 6), random.randint(1, 4), random.randint(1, 3)
    V = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(m)]
    if random.random() < 0.4 and n > 1:
        for row in V:
            row[-1] = row[0]                       # a dependent reading
    M = matmul(transpose(V), V)
    ok(rank(M) == rank(V), "rank of the Gram matrix")
    c = [F(random.randint(-3, 3)) for _ in range(n)]
    Vc = apply(V, c)
    ok(sum(c[i] * M[i][j] * c[j] for i in range(n) for j in range(n)) == sum(x * x for x in Vc), "quadratic form")
    if rank(V) < n:
        continue
    W = [[F(random.randint(-3, 3)) for _ in range(k)] for _ in range(m)]
    Ci = inverse(M)
    Bm = matmul(transpose(V), W)
    Q = matmul(transpose(W), W)
    H = [[Q[i][j] - matmul(matmul(transpose(Bm), Ci), Bm)[i][j] for j in range(k)] for i in range(k)]
    P = matmul(matmul(V, Ci), transpose(V))
    ok(matmul(P, P) == P and transpose(P) == P, "projector")
    Wr = [[W[i][j] - matmul(P, W)[i][j] for j in range(k)] for i in range(m)]
    ok(matmul(transpose(Wr), Wr) == H, "residual Gram matrix")
    VW = [V[i] + W[i] for i in range(m)]
    ok(rank(VW) == rank(M) + rank(H), "total rank")
    cases += 1
print("    60 cases (%d with independent readings): rank M = rank V; H_S is the Gram matrix of the" % cases)
print("    residual directions; total rank = rank C + rank H_S")

# ---------------------------------------------------------------- P7
print("P7  the two AP relations for m = 1 … 6")
for m in range(1, 7):
    n = m + 1
    A = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    B = [[F((2 if i == m else 1) * int(i == j)) for j in range(n)] for i in range(n)]
    D = [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]
    ns = nullspace(D, n)
    ok(A != B and len(ns) == m and all(v[m] == 0 for v in ns), "solution space")
    P = [[F(int(i == j and i != m)) for j in range(n)] for i in range(n)]
    ok(matmul(P, P) == P, "projector")
    ok(all(P[i][j] - matmul(P, P)[i][j] == 0 for i in range(n) for j in range(n)), "A1 with L = 1, R = -1, K = 0")
print("    A = 1, B = diag(1, …, 1, 2): solution space of dimension m; X = P satisfies X - X^2 = 0")

# ---------------------------------------------------------------- P8
print("P8  a clock rate that depends on position: N = 1 + x^2")


def integral01(poly):
    """Exact integral over [0, 1] of a polynomial in t given as {power: coefficient}."""
    return sum(F(c, k + 1) for k, c in poly.items())


def along(rate, p):
    """The rate N(t, x), given as {(i, j): c} for c t^i x^j, on the path x = t^p: a polynomial in t."""
    out = {}
    for (i, j), c in rate.items():
        out[i + j * p] = out.get(i + j * p, 0) + c
    return out


N_x = {(0, 0): 1, (0, 2): 1}        # 1 + x^2
N_t = {(0, 0): 1, (2, 0): 1}        # 1 + t^2
# paths from (t, x) = (0, 0) to (1, 1) of the form x = t^p
readings = []
for p in range(1, 6):
    r = integral01(along(N_x, p))
    ok(r == 1 + F(1, 2 * p + 1), "reading along x = t^%d" % p)
    readings.append(r)
ok(len(set(readings)) == 5, "the readings differ from path to path")
# the two limiting orders: the clock first at x = 0, or the position first and the clock at x = 1
first, second = integral01({0: 1}), integral01({0: 2})
ok(first == 1 and second == 2 and all(first < r < second for r in readings), "the limiting orders")
# a rate that does not depend on position: the same reading along every such path
ok({integral01(along(N_t, p)) for p in range(1, 6)} == {F(4, 3)}, "a rate without dependence on position")
print("    elapsed readings between the same end points along x = t^p, p = 1 … 5: %s;" % ", ".join(str(r) for r in readings))
print("    clock first: 1; position first: 2.  With N = 1 + t^2 every path gives 4/3")

# ---------------------------------------------------------------- P9
print("P9  the constraint s = f(t)")
two = one = 0
for _ in range(40):
    m, k = random.randint(2, 5), random.randint(2, 4)
    J = [[F(random.randint(-4, 4)) for _ in range(2)] for _ in range(m)]     # readings against (t, s)
    fp = F(random.randint(-5, 5), random.randint(1, 4))
    # k controls; under the constraint they move the clock by g and the scale by f' g
    g = [F(random.randint(-3, 3)) for _ in range(k)]
    tied = [[J[i][0] * g[a] + J[i][1] * fp * g[a] for a in range(k)] for i in range(m)]
    ok(rank(matmul(transpose(tied), tied)) <= 1, "one direction under the constraint")
    one += 1
    # without the constraint the k controls move clock and scale independently
    G = [[F(random.randint(-3, 3)) for _ in range(k)] for _ in range(2)]
    free = matmul(J, G)
    if rank(J) == 2 and rank(G) == 2:
        ok(rank(matmul(transpose(free), free)) == 2, "two directions without it")
        two += 1
ok(two >= 10, "enough cases with independent control")
print("    %d cases with several controls tied by s = f(t): the Gram matrix of the readings has rank at most 1;" % one)
print("    %d cases with independent control of clock and scale: rank 2" % two)

# ---------------------------------------------------------------- P10
print("P10 calibrations, and the rank of a readout composed with the readings")
grid = [F(a, 6) for a in range(-12, 13)]
for _ in range(30):
    c1, c2 = F(random.randint(1, 9), random.randint(1, 5)), F(random.randint(1, 9), random.randint(1, 5))
    t1, t2 = (lambda x, c=c1: c * x), (lambda x, c=c2: c * x)
    okc(all(t1(a + b) == t1(a) + t1(b) for a in grid[:6] for b in grid[:6]), "additive")
    ratios = {t2(x) / t1(x) for x in grid if x != 0}
    ok(len(ratios) == 1 and ratios.pop() == c2 / c1 > 0, "two additive increasing calibrations: one positive factor")
cube = lambda x: x ** 3 + x                                   # increasing and continuous, not additive
ok(all(cube(a) < cube(b) for a, b in zip(grid, grid[1:])) and cube(F(1)) + cube(F(1)) != cube(F(2)), "an increasing reading that is not additive")
ok(len({cube(x) / x for x in grid if x != 0}) > 1, "without additivity the ratio to a calibration is not constant")
for _ in range(40):
    m, n, pdim = random.randint(2, 5), random.randint(2, 5), random.randint(1, 5)
    DR = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(m)]
    DP = [[F(random.randint(-3, 3)) for _ in range(m)] for _ in range(pdim)]
    ok(rank(matmul(DP, DR)) <= rank(DR), "rank of the composition")
print("    30 pairs of additive increasing calibrations on a rational grid: the ratio is one positive number;")
print("    for the increasing reading x^3 + x, not additive, the ratio is not constant;")
print("    40 cases: rank(DP DR) <= rank(DR)")

print("checks: %d" % checks)
print("OK")
