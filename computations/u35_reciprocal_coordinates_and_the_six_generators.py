"""U35: reciprocal scales, clocks and lengths under condition O; the principal part; the six generators
in three dimensions (the study of scale actions, sections 10.1, 10.2).  Standard library only.
"""
import itertools
import math
import random

random.seed(20261239)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def sub(a, b):
    return [[a[i][j] - b[i][j] for j in range(len(a))] for i in range(len(a))]


def add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a))] for i in range(len(a))]


def sc(c, a):
    return [[c * x for x in row] for row in a]


def comm(a, b):
    return sub(mm(a, b), mm(b, a))


# ------------------------------------------------------------------ the reciprocal block in the basis of sum and difference
good = True
for _ in range(100):
    sg = random.uniform(-2, 2)
    c = 1 / math.sqrt(2)
    C = [[c, c], [c, -c]]
    F = [[math.exp(sg), 0.0], [0.0, math.exp(-sg)]]
    M = mm(mm(C, F), C)                                      # C is symmetric
    good &= all(abs(M[i][j] - [[math.cosh(sg), math.sinh(sg)], [math.sinh(sg), math.cosh(sg)]][i][j]) < 1e-12 for i in range(2) for j in range(2))
    eta = random.uniform(-1.5, 1.5)
    T, x = random.uniform(-3, 3), random.uniform(-3, 3)
    T1, x1 = T * math.cosh(eta) - x * math.sinh(eta), x * math.cosh(eta) - T * math.sinh(eta)
    good &= abs((T1 ** 2 - x1 ** 2) - (T ** 2 - x ** 2)) < 1e-10
    u, w, u1, w1 = T + x, T - x, T1 + x1, T1 - x1
    good &= abs(u1 - math.exp(-eta) * u) < 1e-12 and abs(w1 - math.exp(eta) * w) < 1e-12 and abs(u1 * w1 - u * w) < 1e-10
    # two actions in succession: the parameters add
    eta2 = random.uniform(-1.5, 1.5)
    T2, x2 = T1 * math.cosh(eta2) - x1 * math.sinh(eta2), x1 * math.cosh(eta2) - T1 * math.sinh(eta2)
    e3 = eta + eta2
    good &= abs(T2 - (T * math.cosh(e3) - x * math.sinh(e3))) < 1e-10 and abs(x2 - (x * math.cosh(e3) - T * math.sinh(e3))) < 1e-10
ok("100 random cases: the reciprocal block diag(e^s, e^-s) in the basis of sum and difference is the hyperbolic matrix; the map with parameter eta keeps T^2 - x^2, multiplies u = T + x by e^-eta and w = T - x by e^eta, keeps the product uw, and two maps in succession add their parameters", good)

# ------------------------------------------------------------------ clocks, rods and phases, by their own selections of events
good = True
for _ in range(100):
    eta = random.uniform(-1.5, 1.5)
    ch, sh = math.cosh(eta), math.sinh(eta)
    inv = lambda T1, x1: (T1 * ch + x1 * sh, x1 * ch + T1 * sh)          # the inverse map
    # a clock at rest in the primed readings: two events with the same x'
    dT1 = random.uniform(0.5, 2)
    (Ta, xa), (Tb, xb) = inv(0.0, 0.3), inv(dT1, 0.3)
    good &= abs((Tb - Ta) - ch * dT1) < 1e-12
    # the inverse map undoes the direct map
    Tq, xq = random.uniform(-2, 2), random.uniform(-2, 2)
    Tb_, xb_ = inv(Tq * ch - xq * sh, xq * ch - Tq * sh)
    good &= abs(Tb_ - Tq) < 1e-12 and abs(xb_ - xq) < 1e-12
    # a rod at rest in the primed readings, of rest length L0: its two ends read at one T.  The event of the
    # right end (x' = L0) that has T = 0 is found on its world line with the inverse map: T = T' cosh + L0 sinh = 0
    L0 = random.uniform(0.5, 2)
    Tp = -L0 * sh / ch
    T_r, x_r = inv(Tp, L0)
    T_l, x_l = inv(0.0, 0.0)
    good &= abs(T_r) < 1e-12 and abs(T_l) < 1e-12 and abs((x_r - x_l) - L0 / ch) < 1e-12
    lam = math.exp(eta)
    good &= abs(1 / ch - 2 / (lam + 1 / lam)) < 1e-12
    # a phase k w = k' w' for the positive direction: k'/k = e^-eta ; the other direction uses u: e^eta
    k = random.uniform(0.5, 3)
    T, x = random.uniform(-2, 2), random.uniform(-2, 2)
    T1, x1 = T * ch - x * sh, x * ch - T * sh
    good &= abs(k * (T - x) - (k * math.exp(-eta)) * (T1 - x1)) < 1e-10
    good &= abs(k * (T + x) - (k * math.exp(eta)) * (T1 + x1)) < 1e-10
ok("100 random parameters: a clock at rest in the transformed readings shows dT = cosh(eta) dT' between two of its events; a rod at rest there, its ends read at one T, has length L0/cosh(eta); both ratios are 2/(lam + 1/lam) with lam = e^eta, from two different selections of events; a phase in the positive direction has k'/k = e^-eta and in the other direction e^eta", good)

# ------------------------------------------------------------------ the principal part
good, n_kept = True, 0
for trial in range(120):
    a, b, d = (random.uniform(-2, 2) for _ in range(3))
    if trial % 4 == 1:
        a = 0.0
    if trial % 4 == 2:
        d = 0.0
    if trial % 4 == 3:
        a = d = 0.0
    eta = random.choice([-1, 1]) * random.uniform(0.3, 1.5)
    # the symbol at the transformed covector (e^-eta p, e^eta q), compared with the symbol at (p, q) at random points
    sym = lambda p, q: a * p * p + b * p * q + d * q * q
    pts = [(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
    kept = all(abs(sym(math.exp(-eta) * p, math.exp(eta) * q) - sym(p, q)) < 1e-10 for p, q in pts)
    good &= kept == (a == 0.0 and d == 0.0)
    n_kept += kept
# 4 d_u d_w = d_T^2 - d_x^2 on the test function f = T^3 x + 2 T x^2 (exact derivatives)
T, x = 0.7, -1.3
fTT, fxx = 6 * T * x, 4 * T
# in u = T + x, w = T - x: T = (u + w)/2, x = (u - w)/2; f_uw by the chain rule = (f_TT - f_xx)/4
h = 1e-4
f = lambda T, x: T ** 3 * x + 2 * T * x * x
g = lambda u, w: f((u + w) / 2, (u - w) / 2)
u0, w0 = T + x, T - x
fuw = (g(u0 + h, w0 + h) - g(u0 + h, w0 - h) - g(u0 - h, w0 + h) + g(u0 - h, w0 - h)) / (4 * h * h)
ok("the principal part: a symbol a p^2 + b p q + d q^2, evaluated at covectors transformed by (e^-eta, e^eta), is unchanged at six random points exactly when a = d = 0 (120 cases: generic, a = 0 only, d = 0 only, both; kept in %d); and 4 d_u d_w = d_T^2 - d_x^2 on a test function (%.6f against %.6f)" % (n_kept, 4 * fuw, fTT - fxx),
   good and n_kept == 30 and abs(4 * fuw - (fTT - fxx)) < 1e-5)

# ------------------------------------------------------------------ the six generators in three dimensions (exact, integers)
def E(i, j):
    return [[1 if (a, b) == (i, j) else 0 for b in range(4)] for a in range(4)]


B = {i: add(E(0, i), E(i, 0)) for i in (1, 2, 3)}
J = {(i, j): sub(E(i, j), E(j, i)) for i in (1, 2, 3) for j in (1, 2, 3)}
Z = [[0] * 4 for _ in range(4)]
dl = lambda i, j: 1 if i == j else 0
good = True
for i, j in itertools.product((1, 2, 3), repeat=2):
    good &= comm(B[i], B[j]) == J[(i, j)]
for i, j, k in itertools.product((1, 2, 3), repeat=3):
    good &= comm(J[(i, j)], B[k]) == sub(sc(dl(j, k), B[i]), sc(dl(i, k), B[j]))
for i, j, k, l in itertools.product((1, 2, 3), repeat=4):
    rhs = add(sub(sub(sc(dl(j, k), J[(i, l)]), sc(dl(i, k), J[(j, l)])), sc(dl(j, l), J[(i, k)])), sc(dl(i, l), J[(j, k)]))
    good &= comm(J[(i, j)], J[(k, l)]) == rhs
eta4 = [[1 if a == b == 0 else (-1 if a == b else 0) for b in range(4)] for a in range(4)]
tp = lambda a: [list(c) for c in zip(*a)]
keeps = all(add(mm(tp(G), eta4), mm(eta4, G)) == Z for G in list(B.values()) + [J[(1, 2)], J[(2, 3)], J[(1, 3)]])
ok("the six generators as 4 x 4 whole-number matrices: [B_i, B_j] = J_ij (9 cases), [J_ij, B_k] = delta_jk B_i - delta_ik B_j (27), [J_ij, J_kl] with its four terms (81); each of the six satisfies G^t eta + eta G = 0 for eta = diag(1, -1, -1, -1); and B_1 B_2 differs from B_2 B_1", good and keeps and mm(B[1], B[2]) != mm(B[2], B[1]))


def expm(G, al, n=4):
    term = [[float(i == j) for j in range(n)] for i in range(n)]
    tot = [row[:] for row in term]
    for dgr in range(1, 50):
        term = [[x * al / dgr for x in row] for row in mm(term, G)]
        tot = add(tot, term)
    return tot


L1, L2 = expm(B[1], 0.7), expm(B[2], 0.5)
P = mm(L1, L2)
sym = max(abs(P[i][j] - P[j][i]) for i in range(4) for j in range(4))
form = max(abs(mm(mm(tp(P), eta4), P)[i][j] - eta4[i][j]) for i in range(4) for j in range(4))
ok("two actions along different directions (parameters 0.7 and 0.5): their product keeps the form (error %.1e) and is not symmetric (asymmetry %.3f), so it is not an action along one direction: a turning is contained in it; one abelian group of scale does not generate this" % (form, sym),
   form < 1e-12 and sym > 0.05)

print("CHECKS PASSED: %d" % N_OK)
