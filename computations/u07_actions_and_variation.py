#!/usr/bin/env python3
"""U07 — action functionals, variation and coupling of the unified theory, section 12.

Standard library only; exact arithmetic (fractions) except one comparison in P4.

  P1  equation (26) for a linear residual R0(G) = M G: the exact change of (1/2)|R0|^2 under
      G -> G + dG; the gradient M^T M G; it vanishes exactly on the solutions M G = 0
      (random matrices, some of deficient rank).
  P2  the two counterexamples of the theory: R0(y) = y^2 - 1 (the squared residual is
      stationary at y = 0 with residual -1), and x^2 + s (stationary on the restriction
      s = 0, nowhere in the full space), by exact polynomial derivatives.
  P3  the squared residual of the two actions of 7.3 in the matrix model (conjugation by a
      unitary against the identity), for two-by-two matrices built from the Pauli matrices
      (the conjugations are rational maps): R0(R) = U R U^dagger - R computed as a matrix, against the
      rotation of the position coordinate; A = r^2 (1 - cos theta) |x_perp|^2; the
      solutions are the states with x along the axis of the unitary (a two-parameter
      family of the four coordinates), and they are the only stationary points.
  P4  a pairing given by the metric (11): for a small rotation the squared residual is the
      squared length of the displacement in the metric of the slice, to second order;
      responses to the metric coefficients as partial derivatives of a quadratic form.
  P5  beside the functional of the forward derivation, S = (1/2)<X, L X> + (1/3)<X, R X^2> - <K, X>
      with pointwise squares and a diagonal R: its gradient is the residual of A1 and the gradient of the
      squared residual is (Hessian of S) applied to the residual, by exact expansion in a
      parameter; stationary points of the squared residual that are not solutions lie where
      the Hessian has the residual in its kernel (the example y^2 - 1 at y = 0).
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


def apply(m, v):
    return [sum(m[i][k] * v[k] for k in range(len(v))) for i in range(len(m))]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def transpose(a):
    return [list(r) for r in zip(*a)]


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def nullspace_dim(rows, n):
    m = [list(r) for r in rows]
    r = 0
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
        r += 1
        if r == len(m):
            break
    return n - r


# ---------------------------------------------------------------- P1
print("P1  equation (26) for a linear residual")
sol = nonsol = 0
for _ in range(80):
    m, n = random.randint(2, 4), random.randint(2, 4)
    M = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(m)]
    if random.random() < 0.5:
        M[-1] = [2 * t for t in M[0]]                      # deficient rank
    G = [F(random.randint(-3, 3)) for _ in range(n)]
    if random.random() < 0.4:                              # put G in the kernel when there is one
        # a kernel vector by brute force over a small box
        box = [[F(a), F(b), F(c), F(d)][:n] for a in range(-2, 3) for b in range(-2, 3) for c in range(-2, 3) for d in range(-2, 3)]
        ker = [v for v in box if any(v) and not any(apply(M, v))]
        if ker:
            G = random.choice(ker)
    dG = [F(random.randint(-3, 3)) for _ in range(n)]
    A = lambda g: dot(apply(M, g), apply(M, g)) / 2
    change = A([a + b for a, b in zip(G, dG)]) - A(G)
    ok(change == dot(apply(M, G), apply(M, dG)) + dot(apply(M, dG), apply(M, dG)) / 2, "exact change")
    grad = apply(matmul(transpose(M), M), G)
    ok(dot(grad, dG) == dot(apply(M, G), apply(M, dG)), "the first variation is <gradient, dG>")
    is_sol = not any(apply(M, G))
    ok((not any(grad)) == is_sol, "stationary exactly on the solutions")
    sol += is_sol
    nonsol += not is_sol
ok(sol >= 5 and nonsol >= 30, "both kinds occur")
print("    80 cases (%d solutions, %d not): the change is <R0, M dG> + |M dG|^2/2; the gradient M^T M G" % (sol, nonsol))
print("    vanishes exactly when M G = 0")

# ---------------------------------------------------------------- P2
print("P2  the two counterexamples")
# polynomials in one variable as coefficient lists
pmul = lambda a, b: [sum(a[i] * b[k - i] for i in range(len(a)) if 0 <= k - i < len(b)) for k in range(len(a) + len(b) - 1)]
pder = lambda a: [a[k] * k for k in range(1, len(a))]
pev = lambda a, x: sum(c * x ** k for k, c in enumerate(a))
R0 = [F(-1), F(0), F(1)]                                   # y^2 - 1
half_sq = [c / 2 for c in pmul(R0, R0)]
d_half_sq = pder(half_sq)
roots = [y for y in (F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2)) if pev(d_half_sq, y) == 0]
ok(roots == [F(-1), F(0), F(1)], "stationary points of the squared residual among the test values")
ok(pev(R0, F(0)) == -1 and pev(R0, F(1)) == 0 and pev(R0, F(-1)) == 0, "the residual at them")
# x^2 + s: restriction to s = 0 stationary at x = 0; the s-derivative is 1
ok(pev(pder([F(0), F(0), F(1)]), F(0)) == 0 and pder([F(0), F(1)]) == [F(1)], "x^2 + s")
print("    (y^2 - 1)^2/2 is stationary at y = -1, 0, 1; the residual is 0, -1, 0;")
print("    x^2 + s: the restriction to s = 0 is stationary at x = 0, the derivative in s is 1")

# ---------------------------------------------------------------- P3
print("P3  the two actions of 7.3 in the matrix model")
PAULI = [[[(0, 0), (1, 0)], [(1, 0), (0, 0)]], [[(0, 0), (0, -1)], [(0, 1), (0, 0)]], [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]]
cm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
ca = lambda a, b: (a[0] + b[0], a[1] + b[1])


def quat(a, q):                                            # a 1 + i q.sigma
    return [[ca((F(a) if i == j else F(0), F(0)), (-sum(q[k] * PAULI[k][i][j][1] for k in range(3)), sum(q[k] * PAULI[k][i][j][0] for k in range(3))))
             for j in range(2)] for i in range(2)]


def herm(t0, x):
    return [[ca((F(t0) if i == j else F(0), F(0)), (sum(x[k] * PAULI[k][i][j][0] for k in range(3)), sum(x[k] * PAULI[k][i][j][1] for k in range(3))))
             for j in range(2)] for i in range(2)]


def cmm(a, b):
    return [[ca(cm(a[i][0], b[0][j]), cm(a[i][1], b[1][j])) for j in range(2)] for i in range(2)]


def dag(m):
    return [[(m[j][i][0], -m[j][i][1]) for j in range(2)] for i in range(2)]


def read(M):
    return (M[0][0][0] + M[1][1][0]) / 2, [M[0][1][0], M[1][0][1], (M[0][0][0] - M[1][1][0]) / 2]


def hs2(M):                                                # Tr M^2 for self-adjoint M
    P = cmm(M, M)
    return P[0][0][0] + P[1][1][0]


fam = 0
for a, q in ((F(1), [F(1), F(0), F(0)]), (F(2), [F(1), F(2), F(-1)]), (F(1), [F(2), F(2), F(1)]), (F(3), [F(0), F(1), F(1)])):
    norm = a * a + dot(q, q)
    Q = quat(a, q)
    cos = (a * a - dot(q, q)) / norm                       # cosine of the angle of the rotation
    for _ in range(6):
        y0 = F(random.randint(1, 5))
        y = [F(random.randint(-3, 3), random.randint(1, 3)) for _ in range(3)]
        R = herm(y0, y)
        URU = [[(t[0] / norm, t[1] / norm) for t in row] for row in cmm(cmm(Q, R), dag(Q))]
        t0, yr = read(URU)
        ok(t0 == y0 and dot(yr, yr) == dot(y, y), "conjugation keeps the trace part and rotates the rest")
        ok(dot(yr, q) == dot(y, q), "about the axis q")
        res = [[ca(URU[i][j], (-R[i][j][0], -R[i][j][1])) for j in range(2)] for i in range(2)]
        A = hs2(res) / 2
        perp2 = dot(y, y) - dot(y, q) ** 2 / dot(q, q)
        ok(A == 2 * (1 - cos) * perp2, "A = (Tr of the square)/2 = 2 (1 - cos theta) |y_perp|^2")
        # in the coordinates of the model: Tr R^2 = 2 (y0^2 + |y|^2) = r^2, x = sqrt(2) y / r: A = r^2 (1 - cos) |x_perp|^2
        # in the coordinates of the model, read from the matrix: r^2 = Tr R^2, x_i = Tr(R sigma_i)/(sqrt 2 r)
        r2 = hs2(R)
        trs = [sum(cm(R[i][j], PAULI[k][j][i])[0] for i in range(2) for j in range(2)) for k in range(3)]   # Tr(R sigma_k)
        x_sq = dot(trs, trs) / (2 * r2)                                   # |x|^2
        x_par_sq = dot(trs, q) ** 2 / (2 * r2 * dot(q, q))                # (x.n)^2
        ok(A == r2 * (1 - cos) * (x_sq - x_par_sq), "A = r^2 (1 - cos theta) |x_perp|^2 with r, x read from the matrix")
        ok(x_sq < 1, "the reading x lies in the unit ball")
    # along the axis: a solution; the gradient of A in the four Cartesian coordinates is (Rot - 1)^T (Rot - 1) y
    ysol = [2 * t for t in q]
    Rs = herm(F(3), ysol)
    URUs = [[(t[0] / norm, t[1] / norm) for t in row] for row in cmm(cmm(Q, Rs), dag(Q))]
    ok(URUs == Rs, "a state with y along the axis is fixed")
    # the rotation matrix from the action on the basis, and the dimension of the stationary set
    Rot = transpose([read([[(t[0] / norm, t[1] / norm) for t in row] for row in cmm(cmm(Q, herm(F(0), e)), dag(Q))])[1]
                     for e in ([F(1), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1)])])
    D = [[Rot[i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
    H = matmul(transpose(D), D)
    ok(nullspace_dim(H, 3) == 1 and nullspace_dim(D, 3) == 1, "stationary directions of y: the axis only")
    fam += 1
print("    %d unitaries (a + i q.sigma)/norm with rational a, q, 6 states each: U R U^dagger - R computed as matrices;" % fam)
print("    A = r^2 (1 - cos theta) |x_perp|^2; zero exactly for x along the axis; the stationary set is the")
print("    axis together with the trace part: two of the four coordinates")

# ---------------------------------------------------------------- P4
print("P4  a pairing given by the metric (11)")
# for a rotation by theta about a unit axis the displacement of x is, to first order, theta n x x; its squared length in
# the slice metric e^{2s}(|V|^2 + (x.V)^2/w^2) is e^{2s} theta^2 |x_perp|^2 because x.V = 0
for _ in range(30):
    n = random.choice(([F(0), F(0), F(1)], [F(2, 3), F(1, 3), F(2, 3)], [F(3, 5), F(0), F(4, 5)]))
    x = [F(random.randint(-3, 3), 10) for _ in range(3)]
    V = [n[1] * x[2] - n[2] * x[1], n[2] * x[0] - n[0] * x[2], n[0] * x[1] - n[1] * x[0]]
    okc(dot(x, V) == 0, "the displacement is orthogonal to x")
    w2 = 1 - dot(x, x)
    ok(dot(V, V) + dot(x, V) ** 2 / w2 == dot(x, x) - dot(x, n) ** 2, "its squared length in the slice metric is |x_perp|^2")
for theta in (0.3, 0.1, 0.01):
    exact, quad = 1 - math.cos(theta), theta * theta / 2
    ok(abs(exact - quad) <= theta ** 4 / 24 + 1e-15, "(1 - cos theta) = theta^2/2 to second order")
# responses: A = (1/2)(g_ij V^i V^j + h V_s^2) + (1/2) N^2 l^2; partial derivatives by exact differences (A is linear in g, h)
for _ in range(20):
    V = [F(random.randint(-3, 3)) for _ in range(3)]
    Vs, N, ell = F(random.randint(-3, 3)), F(random.randint(1, 4)), F(random.randint(1, 4))
    g = [[F(2 if i == j else 0) for j in range(3)] for i in range(3)]
    h = F(3)
    Afun = lambda g_, h_, N_: (sum(V[i] * g_[i][j] * V[j] for i in range(3) for j in range(3)) + h_ * Vs * Vs) / 2 + N_ * N_ * ell * ell / 2
    base = Afun(g, h, N)
    for i in range(3):
        for j in range(3):
            g2 = [row[:] for row in g]
            g2[i][j] += 1
            okc(Afun(g2, h, N) - base == V[i] * V[j] / 2, "response to g_ij")
    okc(Afun(g, h + 1, N) - base == Vs * Vs / 2, "response to h")
    e = F(1, 1000)
    okc((Afun(g, h, N + e) - Afun(g, h, N - e)) / (2 * e) == N * ell * ell, "response to N")
    # mixed second differences in (g, h) vanish
    g2 = [row[:] for row in g]; g2[0][0] += 1
    okc(Afun(g2, h + 1, N) - Afun(g2, h, N) - Afun(g, h + 1, N) + base == 0, "no mixed term between g and h")
print("    the displacement of a small rotation has squared length theta^2 |x_perp|^2 e^{2s} in the slice metric;")
print("    responses of the quadratic form: V^i V^j/2 to g_ij, V_s^2/2 to h, N l^2 to N; no mixed term between g and h")

# ---------------------------------------------------------------- P5
print("P5  beside the functional of the forward derivation")
# S(x) = (1/2) x^T L x + (1/3) sum r_i x_i^3 - K.x ; residual rho = L x + r x^2 - K ; Hessian = L + 2 diag(r x)
for _ in range(40):
    n = random.randint(1, 3)
    A_ = [[F(random.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
    L = [[A_[i][j] + A_[j][i] for j in range(n)] for i in range(n)]
    r = [F(random.randint(-2, 2)) for _ in range(n)]
    K = [F(random.randint(-3, 3)) for _ in range(n)]
    x = [F(random.randint(-3, 3), random.randint(1, 2)) for _ in range(n)]
    d = [F(random.randint(-3, 3)) for _ in range(n)]
    S = lambda v: dot(v, apply(L, v)) / 2 + sum(r[i] * v[i] ** 3 for i in range(n)) / 3 - dot(K, v)
    rho = lambda v: [apply(L, v)[i] + r[i] * v[i] ** 2 - K[i] for i in range(n)]
    hess = [[L[i][j] + (2 * r[i] * x[i] if i == j else 0) for j in range(n)] for i in range(n)]
    # exact first-order coefficients in e of S(x + e d) and of |rho(x + e d)|^2/2, from values at e = 1, -1 (odd part)
    # S is cubic in e: S(x + e d) - S(x - e d) = 2 e s1 + 2 e^3 s3; use e = 1 and e = 2 to isolate s1
    def first_order(fun, _unused=None):
        # for a polynomial of degree at most four in e the odd part is e a1 + e^3 a3; a1 from e = 1 and e = 2
        o1 = (fun(1) - fun(-1)) / 2
        o2 = (fun(2) - fun(-2)) / 2
        return (8 * o1 - o2) / 6
    s1 = first_order(lambda e: S([x[i] + e * d[i] for i in range(n)]), 2)
    ok(s1 == dot(rho(x), d), "the gradient of S is the residual of A1")
    q1 = first_order(lambda e: dot(rho([x[i] + e * d[i] for i in range(n)]), rho([x[i] + e * d[i] for i in range(n)])) / 2, 2)
    ok(q1 == dot(apply(hess, rho(x)), d), "the gradient of the squared residual is (Hessian of S) residual")
# the example: L = 0, r = 1, K = 1 in one variable: S = y^3/3 - y, residual y^2 - 1, Hessian 2y
print("    40 cases in one to three variables: grad S = L x + r x^2 - K; grad (|residual|^2/2) = (Hessian of S) residual;")
print("    for S = y^3/3 - y the Hessian 2y vanishes at y = 0, the stationary point of the squared residual that is no solution")

print("checks: %d" % checks)
print("OK")
