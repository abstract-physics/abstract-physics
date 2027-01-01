"""U24: integral weights and the geometric generator of one scale action (the study of scale
actions, section 3; condition A).  Standard library only; exact rational arithmetic unless said.
"""
import math
import random
from fractions import Fraction as Fr

random.seed(20261228)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def add(a, b, cb=1):
    return [[a[i][j] + cb * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def scal(c, a):
    return [[c * x for x in row] for row in a]


def ident(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def zero(n):
    return [[Fr(0)] * n for _ in range(n)]


def inv(a):
    n = len(a)
    m = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        p = m[c][c]
        m[c] = [x / p for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def rnd_invertible(n):
    while True:
        a = [[Fr(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
        try:
            inv(a)
            return a
        except StopIteration:
            pass


def family(n, weights):
    """Complementary projections P_k on the weight spaces of a random basis; weights[i] is the weight of basis vector i."""
    S = rnd_invertible(n)
    Si = inv(S)
    P = {}
    for k in set(weights):
        D = [[Fr(int(i == j and weights[i] == k)) for j in range(n)] for i in range(n)]
        P[k] = mm(mm(S, D), Si)
    return P


def F(P, r):
    out = zero(len(next(iter(P.values()))))
    for k, Pk in P.items():
        out = add(out, scal(Fr(r) ** k, Pk))
    return out


def rnd_ratio():
    return Fr(random.randint(1, 9), random.randint(1, 9))


# ------------------------------------------------------------------ the converse: projections give composition
def transpose(a):
    return [list(col) for col in zip(*a)]


good = True
cases = []
while len(cases) < 40:
    n = random.randint(2, 5)
    weights = [random.randint(-3, 3) for _ in range(n)]
    P = family(n, weights)
    # kept only if at least two weights are occupied and some projection is not symmetric (not orthogonal)
    if len(P) < 2 or all(Pk == transpose(Pk) for Pk in P.values()):
        continue
    cases.append((n, weights, P))
for n, weights, P in cases:
    r, t = rnd_ratio(), rnd_ratio()
    good &= F(P, r * t) == mm(F(P, r), F(P, t)) and F(P, 1) == ident(n)
    good &= mm(F(P, r), F(P, 1 / r)) == ident(n)
ok("40 random families of complementary projections in dimensions 2 to 5 with weights between -3 and 3, each with at least two occupied weights and a projection that is not symmetric: F(rt) = F(r)F(t), F(1) = I and F(r)F(1/r) = I at random rational ratios, exactly", good)

# ------------------------------------------------------------------ the theorem: composition gives projections
# Coefficients are recovered from samples of the family alone (2N+1 ratios), and then tested for the algebra.
def coefficients_from_samples(Fsample, N, n):
    rs = [Fr(j + 2, 1) for j in range(2 * N + 1)]            # distinct positive ratios
    V = [[r ** d for d in range(2 * N + 1)] for r in rs]     # Vandermonde for r^N F(r) = sum r^(k+N) P_k
    Vi = inv(V)
    samples = [scal(r ** N, Fsample(r)) for r in rs]
    C = {}
    for d in range(2 * N + 1):
        C[d - N] = [[sum(Vi[d][a] * samples[a][i][j] for a in range(2 * N + 1)) for j in range(n)] for i in range(n)]
    return C


good = True
for n, weights, P in cases[:20]:
    C = coefficients_from_samples(lambda r: F(P, r), 3, n)
    for k in range(-3, 4):
        good &= C[k] == P.get(k, zero(n))                    # the samples give back every projection
    for i in range(-3, 4):
        for j in range(-3, 4):
            good &= mm(C[i], C[j]) == (C[i] if i == j else zero(n))
    tot = zero(n)
    for k in C:
        tot = add(tot, C[k])
    good &= tot == ident(n)
ok("for 20 of them: the coefficients recovered from 7 samples of the family (a Vandermonde system for r^3 F(r)) are the projections that built it (the inversion by samples)", good)


# The theorem itself, on families that compose but were not built from projections: the tensor square
# F(r) (x) F(r) of a family, given only as a function of the ratio.  Its coefficients are recovered from
# samples and then tested for the algebra of projections; nothing about them is put in.
def kron(a, b):
    n, m = len(a), len(b)
    return [[a[i // m][j // m] * b[i % m][j % m] for j in range(n * m)] for i in range(n * m)]


good, count = True, 0
for n, weights, P in cases:
    if n > 3:
        continue
    count += 1
    G = lambda r, P=P: kron(F(P, r), F(P, r))
    r, t = rnd_ratio(), rnd_ratio()
    good &= G(r * t) == mm(G(r), G(t))                       # it composes
    C = coefficients_from_samples(G, 6, n * n)               # weights of the square lie between -6 and 6
    for i in range(-6, 7):
        for j in range(-6, 7):
            good &= mm(C[i], C[j]) == (C[i] if i == j else zero(n * n))
    tot = zero(n * n)
    for k in C:
        tot = add(tot, C[k])
    good &= tot == ident(n * n)
    occupied = sorted(k for k in C if C[k] != zero(n * n))
    good &= set(occupied) == set(a + b for a in P for b in P)
ok("the theorem on %d composing families not built from projections (tensor squares, dimensions 4 and 9, given as functions of the ratio): the coefficients recovered from 13 samples annihilate one another, are idempotent, add to the identity, and the occupied weights are the sums of two weights" % count, good and count >= 10)

# a family with Laurent entries that does NOT compose: its recovered coefficients are not projections
good = True
for n, weights, P in cases[:20]:
    Q = {k: [row[:] for row in Pk] for k, Pk in P.items()}
    k0 = next(iter(Q))
    Q[k0][0][0] += Fr(1, 2)                                  # one entry of one coefficient altered
    r, t = Fr(2), Fr(3)
    composes = F(Q, r * t) == mm(F(Q, r), F(Q, t))
    idem = all(mm(Q[i], Q[j]) == (Q[i] if i == j else zero(n)) for i in Q for j in Q)
    good &= (not composes) and (not idem)
ok("control, 20 families with one entry of one coefficient altered: the family no longer composes and the coefficients are no longer projections", good)

# ------------------------------------------------------------------ the generator and the two inversions
good = True
for n, weights, P in cases:
    X = zero(n)
    K = zero(n)
    for k, Pk in P.items():
        X = add(X, scal(Fr(k), Pk))
        K = add(K, scal(Fr(k * k), Pk))
    good &= mm(X, X) == K                                    # the second form, with D X = 0
    occupied = sorted(P)
    for k in occupied:                                       # each projection as the Lagrange polynomial of X
        prod = ident(n)
        for j in occupied:
            if j != k:
                prod = mm(prod, scal(Fr(1, k - j), add(X, scal(Fr(j), ident(n)), -1)))
        good &= prod == P[k]
ok("for all 40, exactly: X = sum k P_k satisfies X^2 = sum k^2 P_k, and each projection is the Lagrange polynomial of X at its weight", good)


# the exponential form (floating point): F(e^s) = exp(s X) by the series, and d/ds F(e^s) = X F(e^s)
def fl(a):
    return [[float(x) for x in row] for row in a]


def Ffloat(P, r):
    n = len(next(iter(P.values())))
    out = [[0.0] * n for _ in range(n)]
    for k, Pk in P.items():
        out = [[out[i][j] + r ** k * float(Pk[i][j]) for j in range(n)] for i in range(n)]
    return out


worst_exp, worst_der = 0.0, 0.0
for n, weights, P in cases:
    X = zero(n)
    for k, Pk in P.items():
        X = add(X, scal(Fr(k), Pk))
    Xf = fl(X)
    for sg in (-0.7, 0.3, 1.1):
        term = [[float(i == j) for j in range(n)] for i in range(n)]
        total = [row[:] for row in term]
        for d in range(1, 60):                               # exp(s X) by its series
            term = [[sum(term[i][k] * Xf[k][j] for k in range(n)) * sg / d for j in range(n)] for i in range(n)]
            total = [[total[i][j] + term[i][j] for j in range(n)] for i in range(n)]
        Fs = Ffloat(P, math.exp(sg))
        scale = max(1.0, max(abs(x) for row in Fs for x in row))
        worst_exp = max(worst_exp, max(abs(total[i][j] - Fs[i][j]) for i in range(n) for j in range(n)) / scale)
        h = 1e-5
        Fp, Fm = Ffloat(P, math.exp(sg + h)), Ffloat(P, math.exp(sg - h))
        XF = [[sum(Xf[i][k] * Fs[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        worst_der = max(worst_der, max(abs((Fp[i][j] - Fm[i][j]) / (2 * h) - XF[i][j]) for i in range(n) for j in range(n)) / scale)
ok("the exponential form, in floating point, for all 40 at three values of the logarithm of the ratio (not only at ratio one): F(e^s) = exp(s X) by the series (largest relative difference %.1e) and d/ds F(e^s) = X F(e^s) by differences (%.1e)" % (worst_exp, worst_der),
   worst_exp < 1e-9 and worst_der < 1e-6)

# the second form loses the sign: opposite weights, same K, different generators
n, weights, P = cases[0]
Pneg = {-k: Pk for k, Pk in P.items()}
Kp, Kn, Xp, Xn = zero(n), zero(n), zero(n), zero(n)
for k, Pk in P.items():
    Kp, Xp = add(Kp, scal(Fr(k * k), Pk)), add(Xp, scal(Fr(k), Pk))
for k, Pk in Pneg.items():
    Kn, Xn = add(Kn, scal(Fr(k * k), Pk)), add(Xn, scal(Fr(k), Pk))
nonzero_weights = any(k != 0 for k in P)
ok("opposite weights on the same spaces (an identity of the construction, kept as a check of the code): the same K and opposite generators, and the two actions differ, F(2) != F'(2)",
   Kp == Kn and Xp == scal(Fr(-1), Xn) and nonzero_weights and F(P, 2) != F(Pneg, 2))

# ------------------------------------------------------------------ why the hypothesis matters
f = lambda r: r ** math.sqrt(2)
comp = max(abs(f(r * t) - f(r) * f(t)) for r in (0.5, 1.7, 3.0) for t in (0.4, 2.2, 5.0))
# the best fit of r^sqrt2 by a Laurent polynomial with exponents -3..3 through 7 samples, tested at an eighth point
rs = [1.0 + 0.5 * j for j in range(7)]
A = [[r ** k for k in range(-3, 4)] for r in rs]
b = [f(r) for r in rs]
M = [row[:] + [bb] for row, bb in zip(A, b)]
for c in range(7):
    piv = max(range(c, 7), key=lambda q: abs(M[q][c]))
    M[c], M[piv] = M[piv], M[c]
    M[c] = [x / M[c][c] for x in M[c]]
    for q in range(7):
        if q != c:
            M[q] = [x - M[q][c] * y for x, y in zip(M[q], M[c])]
coef = [M[i][7] for i in range(7)]
miss = abs(sum(coef[i] * 9.0 ** (i - 3) for i in range(7)) - f(9.0))
# growth: r^(sqrt2 - m) tends to nought or to infinity for every whole m, so no whole exponent can be the leading one
growth = all((1e12 ** (math.sqrt(2) - m) < 1e-3) or (1e12 ** (math.sqrt(2) - m) > 1e3) for m in range(-6, 7))
ok("control on the hypothesis: r^sqrt(2) composes on positive ratios (error %.1e); the interpolant of degrees -3..3 through 7 samples misses it at r = 9 by %.2f (this shows only that these degrees do not fit); and r^(sqrt2 - m) at r = 10^12 is below 10^-3 or above 10^3 for every whole m from -6 to 6, the growth argument of the note for every degree" % (comp, miss),
   comp < 1e-12 and miss > 0.1 and growth)

print("CHECKS PASSED: %d" % N_OK)
