"""Q01: product realization, evaluations of tensors at two points, width and planar realization.
Topical paper on arithmetic tensor geometry, chapters 1, 3 and 4.  Standard library only; exact arithmetic (fractions) except where an
integral or an eigenvalue is computed, with a stated tolerance.
"""
import math
import random
from fractions import Fraction as F

random.seed(501)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


CONSTRUCTED = [0]


def okc(name, cond):
    """An assertion that confirms a definition, an algebraic identity or a constructed case: asserted,
    printed with its mark, and counted apart from the checks."""
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1
    print("ok  " + name + "  [confirms a definition, an identity or a constructed case]")


# ------------------------------------------------------------------ matrices with exact entries
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))] for i in range(len(A)) for k in range(len(B))]


def block(A, B):
    ra, ca, rb, cb = len(A), len(A[0]), len(B), len(B[0])
    return [A[i] + [F(0)] * cb for i in range(ra)] + [[F(0)] * ca + B[i] for i in range(rb)]


def rank(A):
    A = [[F(x) for x in row] for row in A]
    r = 0
    for c in range(len(A[0]) if A else 0):
        piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    return r


def rnd(m, n, lo=-3, hi=3):
    return [[F(random.randint(lo, hi)) for _ in range(n)] for _ in range(m)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


# ------------------------------------------------------------------ chapter 1: the realization
# the sequence with G_0 = 1 and G_{n+1} = X G_n in the algebra of matrices under the Kronecker product
T = eye(2)                                   # the tensor e1 (x) e1 + e2 (x) e2 at two sites, as a matrix
G = [[[F(1)]]]
for n in range(3):
    G.append(kron(T, G[-1]))
ok("the terms of degree 0 to 3 of the realization with T = e1 x e1 + e2 x e2 are the identity matrices of size 1, 2, 4, 8",
   [g == eye(2 ** k) for k, g in enumerate(G)] == [True] * 4)
ok("their ranks are 2^n, so that the logarithmic value is n log 2", [rank(g) for g in G] == [1, 2, 4, 8])
for _ in range(20):
    X = rnd(2, 2)
    Gs = [[[F(1)]]]
    for n in range(4):
        Gs.append(kron(X, Gs[-1]))
    K2 = kron(X, X)
    if not all(Gs[n + 2] == kron(K2, Gs[n]) for n in range(3)):
        raise SystemExit("FAILED two-step identity")
okc("20 random 2 x 2 matrices X: the solution of G_{n+1} = X G_n, G_0 = 1 satisfies G_{n+2} = (X x X) G_n (associativity of the product)", True)
D12 = [[F(1), F(0)], [F(0), F(2)]]
ok("diag(1, 2) has the rank of the identity: the geometric value does not see the arithmetic difference", rank(D12) == rank(eye(2)) == 2)

# ------------------------------------------------------------------ chapter 3: the evaluation by rank at two points
cases = 0
for _ in range(200):
    A, B = rnd(random.randint(1, 4), random.randint(1, 4)), rnd(random.randint(1, 4), random.randint(1, 4))
    if rank(block(A, B)) != rank(A) + rank(B) or rank(kron(A, B)) != rank(A) * rank(B):
        raise SystemExit("FAILED rank laws")
    L, R = rnd(random.randint(1, 4), len(A)), rnd(len(A[0]), random.randint(1, 4))
    if rank(mm(mm(L, A), R)) > rank(A):
        raise SystemExit("FAILED restriction")
    cases += 1
ok("%d random pairs of matrices: the rank adds on block sums, multiplies under the Kronecker product, and does not increase under left and right multiplication" % cases, cases == 200)

# the aggregation of block sums by counting: the largest type of a power
def log_multinomial(nu):
    return math.lgamma(sum(nu) + 1) - sum(math.lgamma(k + 1) for k in nu)


for P, w in (((0.3, 1.1, 0.7), 1.0), ((2.0, 0.5), 0.6), ((0.0, 0.0, 0.0, 0.0), 2.0)):
    soft = w * math.log(sum(math.exp(p / w) for p in P))
    devs = []
    for n in (50, 400, 3200):
        # the type nearest to the maximizing frequencies q_i = exp(P_i / w) / Z
        Z = sum(math.exp(p / w) for p in P)
        q = [math.exp(p / w) / Z for p in P]
        base = [int(round(n * x)) for x in q]
        base[-1] = n - sum(base[:-1])
        best = (sum(k * p for k, p in zip(base, P)) + w * log_multinomial(base)) / n
        devs.append(soft - best)
    if not (devs[0] > devs[1] > devs[2] > 0
            and all(dv < 4 * len(P) * math.log(n + 1) / n for dv, n in zip(devs, (50, 400, 3200)))):
        raise SystemExit("FAILED grouping by types")
ok("three families of block values: the value per copy of the type nearest to the frequencies exp(P_i / w) / Z approaches w log sum exp(P_i / w) from below, within 4 m log(n + 1) / n at each of n = 50, 400, 3200", True)

# ------------------------------------------------------------------ chapter 4: width and the plane
def half_perimeter(pts):
    # convex hull by the monotone chain
    pts = sorted(set(pts))
    if len(pts) == 1:
        return 0.0
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    return sum(math.dist(hull[i], hull[(i + 1) % len(hull)]) for i in range(len(hull))) / 2


def mean_width_value(pts, m=20000):
    s = 0.0
    for k in range(m):
        th = 2 * math.pi * (k + 0.5) / m
        pr = [math.cos(th) * x + math.sin(th) * y for x, y in pts]
        s += max(pr) - min(pr)
    return s * (2 * math.pi / m) / 4


ok("a segment of length 0.8: the value (1/4) of the integral of the directional width is its length (%.6f)" % mean_width_value([(0.0, 0.0), (0.8, 0.0)]),
   abs(mean_width_value([(0.0, 0.0), (0.8, 0.0)]) - 0.8) < 1e-6)
tri = [(0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3) / 2)]
ok("the unit equilateral triangle: the value is the half-perimeter 3/2 (%.6f), while its diameter is 1: symmetry under rotations does not choose between them" % mean_width_value(tri),
   abs(mean_width_value(tri) - 1.5) < 1e-6 and abs(max(math.dist(a, b) for a in tri for b in tri) - 1) < 1e-12)
worst = 0.0
for _ in range(30):
    pts = [(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(random.randint(1, 7))]
    worst = max(worst, abs(mean_width_value(pts, 4000) - half_perimeter(pts)))
ok("30 random sets of 1 to 7 points: the value is half the perimeter of the convex hull (largest deviation %.1e)" % worst, worst < 1e-5)


def gram(d):
    m = len(d) - 1
    return [[(d[i][0] ** 2 + d[j][0] ** 2 - d[i][j] ** 2) / 2 for j in range(1, m + 1)] for i in range(1, m + 1)]


def eig_sym(A, sweeps=60):
    n = len(A)
    A = [row[:] for row in A]
    for _ in range(sweeps):
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-15:
                    continue
                th = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
                c, s = math.cos(th), math.sin(th)
                for k in range(n):
                    A[k][p], A[k][q] = c * A[k][p] - s * A[k][q], s * A[k][p] + c * A[k][q]
                for k in range(n):
                    A[p][k], A[q][k] = c * A[p][k] - s * A[q][k], s * A[p][k] + c * A[q][k]
    return sorted((A[i][i] for i in range(n)), reverse=True)


unit3 = [[0.0 if i == j else 1.0 for j in range(3)] for i in range(3)]
unit4 = [[0.0 if i == j else 1.0 for j in range(4)] for i in range(4)]
e3, e4 = eig_sym(gram(unit3)), eig_sym(gram(unit4))
ok("three sites at mutual distance one: the array has the eigenvalues 3/2, 1/2 (%.6f, %.6f): planar" % tuple(e3),
   abs(e3[0] - 1.5) < 1e-9 and abs(e3[1] - 0.5) < 1e-9)
ok("four sites at mutual distance one: eigenvalues 2, 1/2, 1/2 (%.6f, %.6f, %.6f): rank three, no planar placement that keeps the distances" % tuple(e4),
   abs(e4[0] - 2) < 1e-9 and abs(e4[1] - 0.5) < 1e-9 and abs(e4[2] - 0.5) < 1e-9)
worst_neg, worst_third, worst_rec = 0.0, 0.0, 0.0
for _ in range(40):
    m = random.randint(3, 6)
    pts = [(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(m + 1)]
    d = [[math.dist(a, b) for b in pts] for a in pts]
    ev = eig_sym(gram(d))
    worst_neg = max(worst_neg, -min(ev))
    worst_third = max(worst_third, abs(ev[2]))
    r = random.uniform(0.3, 3.0)
    ev2 = eig_sym(gram([[r * x for x in row] for row in d]))
    worst_rec = max(worst_rec, max(abs(a - r * r * b) for a, b in zip(ev2, ev)))
ok("40 random sets of 4 to 7 planar points: the array is positive semidefinite of rank at most two (least eigenvalue above -%.0e, third below %.0e), and a dilation by r multiplies its eigenvalues by r^2" % (1e-9, 1e-9),
   worst_neg < 1e-9 and worst_third < 1e-9 and worst_rec < 1e-8)

print("CHECKS PASSED: %d" % N_OK)
print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0])
