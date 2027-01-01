#!/usr/bin/env python3
"""U01: the unified study, "Time, space and scale geometry from
abstract actions", equations (1)-(28) and the examples and
counterexamples of its text; the program of its section 15 is run at the end as written.

 P1  (2), (3): Gram matrix and its rank; the Schur complement H_S as the Gram matrix of the
     residual directions; total rank = rank C + rank H_S (exact).
 P2  section 3: A = 1, B = diag(1, .., 1, 2): the solutions of A G = B G; the projector with
     L = 1, R = -1, K = 0; rank of a composition.
 P3  section 4: the examples around Theorem T (an orthant, the lexicographic order, a closed
     half-plane, the half-line) against the two conditions (4) and closedness.
 P4  section 5, Theorem X: the dimension of the space of alternating bilinear maps V x V -> V
     equivariant under all rotations, for d = 1..7 (exact linear algebra on the infinitesimal
     condition): 0 except for d = 3, where it is 1 and the map is the cross product; the
     scope remarks (bivector output; reflections).
 P5  section 6, Theorem S: the commutant of the full matrix block is the scalars; of two blocks
     it has two directions; normalization removes the overall factor.
 P6  section 7: (7), (8) the inverse; the change of scale; the update L; (9) the Pauli
     relations, n^2 - 1 = 3 only for n = 2, equivariance for n = 2 and its failure for n = 3;
     A0 and A1 in the model; (11) the metric.
 P7  section 8: (12); (13) on a family of three binary readings; (14).
 P8  section 9: (16), (17) with completeness, (18).
 P9  section 10: (20) and the effective frequency on a graph.
 P10 section 11: (21) and its necessity; (22), (23), the matching condition, the dispersion
     relation; (24); the counterexample of 11.3 and the criterion (25).
 P11 section 12: (26) and its counterexample; the reduced action.
 P12 section 13: the right inverse; the criterion (27) and the example.
 P13 section 15: the theory's program, as written.
Standard library only.
"""
import cmath
import itertools
import math
import random
from fractions import Fraction as F

random.seed(20270116)
ok = {}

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

rq = lambda: F(random.randrange(-4, 5), random.randrange(1, 4))


# ---------- exact linear algebra
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def tr_(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def rank(A):
    M = [list(r) for r in A]
    rk = 0
    for c in range(len(M[0]) if M else 0):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        M[rk] = [x / M[rk][c] for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


def inv(A):
    n = len(A)
    M = [list(A[i]) + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def reduce_rows(rows):
    piv = {}
    for r in rows:
        r = {k: v for k, v in r.items() if v != 0}
        while r:
            c = min(r)
            if c in piv:
                f = r[c]
                for k, v in piv[c].items():
                    nv = r.get(k, 0) - f * v
                    if nv == 0:
                        r.pop(k, None)
                    else:
                        r[k] = nv
            else:
                f = r[c]
                piv[c] = {k: v / f for k, v in r.items()}
                break
    return piv


def rnons(n, shift=3):
    while True:
        M = [[rq() + (shift if i == j else 0) for j in range(n)] for i in range(n)]
        if rank(M) == n:
            return M


# ---------- P1
p1 = True
for _ in range(30):
    m, n1, n2 = 6, 3, 2
    V = [[rq() for _ in range(n1)] for _ in range(m)]
    if random.random() < 0.3:
        for r in V:
            r[2] = r[0] + 2 * r[1]                                # a null vector
    c = [rq() for _ in range(n1)]
    M = mm(tr_(V), V)
    vc = [sum(V[i][j] * c[j] for j in range(n1)) for i in range(m)]
    p1 &= sum(c[i] * M[i][j] * c[j] for i in range(n1) for j in range(n1)) == sum(x * x for x in vc)
    p1 &= rank(M) == rank(V)
    V = [[rq() for _ in range(n1)] for _ in range(m)]
    if rank(V) < n1:
        continue
    W = [[rq() for _ in range(n2)] for _ in range(m)]
    if random.random() < 0.4:
        for i in range(m):
            W[i][1] = V[i][0] - V[i][2]                           # a direction already present
    C, B, Q = mm(tr_(V), V), mm(tr_(V), W), mm(tr_(W), W)
    Ci = inv(C)
    HS = [[Q[i][j] - mm(mm(tr_(B), Ci), B)[i][j] for j in range(n2)] for i in range(n2)]
    Pr = mm(mm(V, Ci), tr_(V))
    p1 &= mm(Pr, Pr) == Pr and tr_(Pr) == Pr                      # an orthogonal projector
    IP = [[F(int(i == j)) - Pr[i][j] for j in range(m)] for i in range(m)]
    p1 &= HS == mm(mm(tr_(W), IP), W)
    VW = [V[i] + W[i] for i in range(m)]
    p1 &= rank(VW) == rank(C) + rank(HS)
ok[1] = p1
print("P1. (2), (3): c^T M c = |sum c_i V_i|^2 and rank M = rank V; H_S = W^*(1 - V C^-1 V^*) W; total rank = "
      "rank C + rank H_S (30 exact cases, with null vectors and with dependent directions): %s" % p1)

# ---------- P2
p2 = True
for m in range(1, 7):
    Bm = [[F(int(i == j)) * (2 if i == m else 1) for j in range(m + 1)] for i in range(m + 1)]
    Am = [[F(int(i == j)) for j in range(m + 1)] for i in range(m + 1)]
    diff = [[Am[i][j] - Bm[i][j] for j in range(m + 1)] for i in range(m + 1)]
    p2 &= Am != Bm and (m + 1) - rank(diff) == m                 # the solutions of A G = B G: dimension m
    Pm = [[F(int(i == j and i < m)) for j in range(m + 1)] for i in range(m + 1)]
    p2 &= mm(Pm, Pm) == Pm and [[Pm[i][j] - mm(Pm, Pm)[i][j] for j in range(m + 1)] for i in range(m + 1)] == [[0] * (m + 1)] * (m + 1)
    p2 &= mm(diff, Pm) == [[0] * (m + 1)] * (m + 1)              # the projector maps into the solutions
for _ in range(20):
    DR = [[rq() for _ in range(3)] for _ in range(5)]
    DP = [[rq() for _ in range(5)] for _ in range(4)]
    p2 &= rank(mm(DP, DR)) <= rank(DR)
ok[2] = p2
print("P2. section 3: A = 1, B = diag(1,..,1,2) has an m-dimensional solution space for m = 1..6; the projector "
      "satisfies X - X^2 = 0; rank of a composition does not exceed the rank of the first map: %s" % p2)

# ---------- P3: cones in the plane as predicates on vectors
def pointed(inc, sample):
    return all(not (inc(v) and inc((-v[0], -v[1]))) for v in sample if v != (0, 0))


def total(inc, sample):
    return all(inc(v) or inc((-v[0], -v[1])) for v in sample)


sample = [(F(a), F(b)) for a in range(-3, 4) for b in range(-3, 4)]
orthant = lambda v: v[0] >= 0 and v[1] >= 0
lex = lambda v: v[0] > 0 or (v[0] == 0 and v[1] >= 0)
half = lambda v: v[0] >= 0
p3 = pointed(orthant, sample) and not total(orthant, sample)       # a partial order: several accumulators
p3 &= pointed(lex, sample) and total(lex, sample)                  # both conditions, in two dimensions ...
seq = [(F(1, n), F(-1)) for n in range(1, 50)]                     # ... but not closed: these lie in it, the limit (0,-1) does not
p3 &= all(lex(v) for v in seq) and not lex((F(0), F(-1)))
p3 &= total(half, sample) and not pointed(half, sample)            # closed and total, not pointed
line = lambda v: v[0] >= 0
p3 &= all((line((x,)) or line((-x,))) and not (x != 0 and line((x,)) and line((-x,))) for x in [F(a, 2) for a in range(-6, 7)])
ok[3] = p3
print("P3. section 4: the orthant is pointed and not total; the lexicographic cone is pointed and total but not "
      "closed; a closed half-plane is total and not pointed; the half-line satisfies both: %s" % p3)

# ---------- P4: Theorem X
def equivariant_dim(d, reflections=False):
    """dimension of {B alternating bilinear V x V -> V, d = dim V, with B(Lu, v) + B(u, Lv) = L B(u, v) for all
    generators L of so(d)}; unknowns b[i][j][k] = component k of B(e_i, e_j), i < j."""
    pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    idx = {(i, j, k): n for n, (i, j, k) in enumerate((i, j, k) for (i, j) in pairs for k in range(d))}
    if not idx:
        return 0, idx, {}

    def bcoef(i, j, k):                                           # returns (index, sign) or None
        if i == j:
            return None
        return (idx[(i, j, k)], 1) if i < j else (idx[(j, i, k)], -1)
    rows = []
    for (ga, gb) in pairs:                                        # L e_gb = e_ga, L e_ga = -e_gb
        Lm = {(ga, gb): 1, (gb, ga): -1}                          # L[row][col]
        for i in range(d):
            for j in range(d):
                for k in range(d):
                    r = {}
                    for (row, col), val in Lm.items():
                        if col == i:                              # (L e_i) has component row
                            t = bcoef(row, j, k)
                            if t:
                                r[t[0]] = r.get(t[0], 0) + val * t[1]
                        if col == j:
                            t = bcoef(i, row, k)
                            if t:
                                r[t[0]] = r.get(t[0], 0) + val * t[1]
                        if row == k:                              # (L B)_k = sum_col L[k][col] B_col
                            t = bcoef(i, j, col)
                            if t:
                                r[t[0]] = r.get(t[0], 0) - val * t[1]
                    if r:
                        rows.append({a: F(b) for a, b in r.items()})
    piv = reduce_rows(rows)
    return len(idx) - len(piv), idx, piv


dims = [equivariant_dim(d)[0] for d in range(1, 8)]
p4 = dims == [0, 0, 1, 0, 0, 0, 0]
# d = 3: the solution is the cross product: the free unknowns are tied as b[01][2] = -b[02][1] = b[12][0]
_, idx3, piv3 = equivariant_dim(3)
cross = {idx3[(0, 1, 2)]: F(1), idx3[(0, 2, 1)]: F(-1), idx3[(1, 2, 0)]: F(1)}
p4 &= all(sum(v * cross.get(k, 0) for k, v in r.items()) == 0 for r in piv3.values())
# finite rotations (Cayley) for d = 3, exactly
def rorth(n):
    while True:
        S = [[F(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                S[i][j] = rq()
                S[j][i] = -S[i][j]
        Ip = [[F(int(i == j)) + S[i][j] for j in range(n)] for i in range(n)]
        Im = [[F(int(i == j)) - S[i][j] for j in range(n)] for i in range(n)]
        if rank(Ip) == n:
            return mm(Im, inv(Ip))


def crossv(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


app = lambda Rm, v: [sum(Rm[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]
for _ in range(20):
    Rm = rorth(3)
    u, v = [rq() for _ in range(3)], [rq() for _ in range(3)]
    p4 &= crossv(app(Rm, u), app(Rm, v)) == app(Rm, crossv(u, v))
    refl = [[F(-int(i == j)) for j in range(3)] for i in range(3)]    # R = -1: the cross product is not equivariant
    p4 &= crossv(app(refl, u), app(refl, v)) == crossv(u, v) and (crossv(u, v) == [0, 0, 0] or app(refl, crossv(u, v)) != crossv(u, v))
# bivector output: u ^ v is equivariant in every dimension
for d in (2, 4, 5):
    Rm = rorth(d)
    u, v = [rq() for _ in range(d)], [rq() for _ in range(d)]
    wedge = lambda a, b: [[a[i] * b[j] - a[j] * b[i] for j in range(d)] for i in range(d)]
    Ru, Rv = app(Rm, u), app(Rm, v)
    p4 &= wedge(Ru, Rv) == mm(mm(Rm, wedge(u, v)), tr_(Rm))
ok[4] = p4
print("P4. Theorem X: dimension of the alternating bilinear maps V x V -> V equivariant under all rotations, "
      "d = 1..7: %s; for d = 3 it is the cross product (20 exact rotations; not equivariant under -1); the "
      "bivector u ^ v is equivariant in d = 2, 4, 5: %s" % (dims, p4))

# ---------- P5: Theorem S (commutants over the rationals; complex matrices as pairs is not needed: the
# matrix units are real, and a complex matrix commutes with all real matrix units iff its real and imaginary
# parts do)
def commutant_dim(blocks):
    n = sum(blocks)
    units = []
    off = 0
    for bsz in blocks:
        for i in range(bsz):
            for j in range(bsz):
                E = [[F(int((a, b) == (off + i, off + j))) for b in range(n)] for a in range(n)]
                units.append(E)
        off += bsz
    rows = []
    for E in units:
        for a in range(n):
            for b in range(n):
                r = {}
                for c in range(n):
                    if E[c][b]:
                        r[a * n + c] = r.get(a * n + c, 0) + E[c][b]       # (Z E)_ab
                    if E[a][c]:
                        r[c * n + b] = r.get(c * n + b, 0) - E[a][c]       # (E Z)_ab
                if r:
                    rows.append({k: F(v) for k, v in r.items() if v != 0})
    return n * n - len(reduce_rows(rows))


p5 = [commutant_dim([n]) for n in (1, 2, 3, 4)] == [1, 1, 1, 1]
p5 &= commutant_dim([2, 1]) == 2 and commutant_dim([2, 2, 1]) == 3 and commutant_dim([1, 1, 1]) == 3
Rm = [[F(2), F(1)], [F(1), F(3)]]
trR = Rm[0][0] + Rm[1][1]
norm = lambda M, c: [[c * x / (c * trR) for x in r] for r in M]
okc(norm(Rm, F(1)) == norm(Rm, F(7, 3)), "R / Tr R does not see the factor")  # was part of p5:                                 # R / Tr R does not see the factor
ok[5] = p5
print("P5. Theorem S: the commutant of a full matrix block has one direction (n = 1..4); of blocks (2,1), (2,2,1), "
      "(1,1,1): 2, 3, 3; the normalized state does not see the overall factor: %s" % p5)

# ---------- complex helpers
def cmm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def dag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def ctr(A):
    return sum(A[i][i] for i in range(len(A)))


def cadd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A))] for i in range(len(A))]


def cscal(A, s):
    return [[s * x for x in r] for r in A]


def cid(n):
    return [[complex(i == j) for j in range(n)] for i in range(n)]


def cnorm(A):
    return max(abs(x) for r in A for x in r)


def rherm(n, traceless=False):
    A = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    H = cscal(cadd(A, dag(A)), 0.5)
    if traceless:
        t = ctr(H) / n
        H = cadd(H, cscal(cid(n), t), -1)
    return H


def sqrt2(M):                                   # the positive square root of a positive 2 x 2 Hermitian matrix
    dt = (M[0][0] * M[1][1] - M[0][1] * M[1][0]).real
    s = math.sqrt(dt)
    t = math.sqrt((M[0][0] + M[1][1]).real + 2 * s)
    return cscal(cadd(M, cscal(cid(2), s)), 1 / t)


def inv2(M):
    dt = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return [[M[1][1] / dt, -M[0][1] / dt], [-M[1][0] / dt, M[0][0] / dt]]


sig = [[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]
sig = [[[complex(x) for x in r] for r in s] for s in sig]

# ---------- P6
p6 = True
for n in (2, 3):
    for _ in range(20):
        vecs = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n + 2)]
        R = [[sum(v[i] * v[j].conjugate() for v in vecs) for j in range(n)] for i in range(n)]
        r = math.sqrt(ctr(cmm(R, R)).real)
        Q = cscal(R, 1 / r)
        rstar = 0.7
        s = math.log(r / rstar)
        x = cadd(Q, cscal(cid(n), ctr(Q) / n), -1)
        trx2 = ctr(cmm(x, x)).real
        Qx = cadd(x, cscal(cid(n), math.sqrt((1 - trx2) / n)))
        p6 &= cnorm(cadd(Qx, Q, -1)) < 1e-12 and abs(ctr(cmm(Q, Q)).real - 1) < 1e-12        # (8) is an exact inverse
        p6 &= cnorm(cadd(cscal(Qx, rstar * math.exp(s)), R, -1)) < 1e-10
        u = 0.37
        R2 = [[sum(math.exp(u / 2) * v[i] * (math.exp(u / 2) * v[j]).conjugate() for v in vecs) for j in range(n)] for i in range(n)]
        r2 = math.sqrt(ctr(cmm(R2, R2)).real)
        p6 &= abs(math.log(r2 / rstar) - (s + u)) < 1e-12 and cnorm(cadd(cscal(R2, 1 / r2), Q, -1)) < 1e-12
        # (11): the metric, by a direct differential
        dx = cscal(rherm(n, traceless=True), 1.0)
        ds = 0.31
        txdx = ctr(cmm(x, dx)).real
        dQ = cadd(dx, cscal(cid(n), -txdx / math.sqrt(n * (1 - trx2))))
        dR = cscal(cadd(cscal(Q, ds), dQ), rstar * math.exp(s))
        lstar = 1.9
        lhs = (lstar / rstar) ** 2 * ctr(cmm(dR, dR)).real
        rhs = lstar ** 2 * math.exp(2 * s) * (ctr(cmm(dx, dx)).real + txdx ** 2 / (1 - trx2) + ds * ds)
        p6 &= abs(lhs - rhs) < 1e-9 * max(1, abs(rhs)) and abs(ctr(cmm(Q, dQ)).real) < 1e-12
        # the differential dQ against a finite difference of Q(x + h dx)
        h = 1e-6
        xp = cadd(x, cscal(dx, h))
        Qp = cadd(xp, cscal(cid(n), math.sqrt((1 - ctr(cmm(xp, xp)).real) / n)))
        p6 &= cnorm(cadd(cscal(cadd(Qp, Q, -1), 1 / h), dQ, -1)) < 1e-4
# the update L = (R')^(1/2) R^(-1/2) for n = 2
for _ in range(20):
    vecs = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(2)] for _ in range(3)]
    R = [[sum(v[i] * v[j].conjugate() for v in vecs) for j in range(2)] for i in range(2)]
    vecs = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(2)] for _ in range(3)]
    Rp = [[sum(v[i] * v[j].conjugate() for v in vecs) for j in range(2)] for i in range(2)]
    L = cmm(sqrt2(Rp), inv2(sqrt2(R)))
    p6 &= cnorm(cadd(cmm(cmm(L, R), dag(L)), Rp, -1)) < 1e-9
# (9): the Pauli relations and the counts
epsl = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (2, 1, 0): -1, (1, 0, 2): -1, (0, 2, 1): -1}
for i in range(3):
    for j in range(3):
        comm = cscal(cadd(cmm(sig[i], sig[j]), cmm(sig[j], sig[i]), -1), 1 / 2j)
        target = [[sum(epsl.get((i, j, k), 0) * sig[k][a][b] for k in range(3)) for b in range(2)] for a in range(2)]
        p6 &= cnorm(cadd(comm, target, -1)) < 1e-12
p6 &= [n for n in range(1, 200) if n * n - 1 == 3] == [2] and all((n - 1) + n * (n - 1) == n * n - 1 for n in range(1, 30))
# equivariance for n = 2: conjugation by a unitary acts on the coefficients by a rotation of determinant one
for _ in range(20):
    al, be = complex(random.gauss(0, 1), random.gauss(0, 1)), complex(random.gauss(0, 1), random.gauss(0, 1))
    nm = math.sqrt(abs(al) ** 2 + abs(be) ** 2)
    U = [[al / nm, -be.conjugate() / nm], [be / nm, al.conjugate() / nm]]
    Rot = [[(ctr(cmm(sig[i], cmm(cmm(U, sig[j]), dag(U)))) / 2).real for j in range(3)] for i in range(3)]
    RtR = [[sum(Rot[k][i] * Rot[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    detR = sum(Rot[0][i] * (Rot[1][(i + 1) % 3] * Rot[2][(i + 2) % 3] - Rot[1][(i + 2) % 3] * Rot[2][(i + 1) % 3]) for i in range(3))
    p6 &= max(abs(RtR[i][j] - (i == j)) for i in range(3) for j in range(3)) < 1e-12 and abs(detR - 1) < 1e-12
# n = 3: eight directions; the bracket is not equivariant under every rotation of the eight
gm = [[[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, -1j, 0], [1j, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, -1, 0], [0, 0, 0]],
      [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 0, -1j], [0, 0, 0], [1j, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 1, 0]],
      [[0, 0, 0], [0, 0, -1j], [0, 1j, 0]]]
gm.append([[1 / math.sqrt(3), 0, 0], [0, 1 / math.sqrt(3), 0], [0, 0, -2 / math.sqrt(3)]])
gm = [[[complex(x) for x in r] for r in g] for g in gm]
gram = [[(ctr(cmm(gm[i], gm[j])) / 2).real for j in range(8)] for i in range(8)]
p6 &= max(abs(gram[i][j] - (i == j)) for i in range(8) for j in range(8)) < 1e-12        # eight orthonormal directions
def bracket8(a, b):                              # coefficients of [X, Y]/(2i)
    Xm = [[sum(a[k] * gm[k][i][j] for k in range(8)) for j in range(3)] for i in range(3)]
    Ym = [[sum(b[k] * gm[k][i][j] for k in range(8)) for j in range(3)] for i in range(3)]
    Cm = cscal(cadd(cmm(Xm, Ym), cmm(Ym, Xm), -1), 1 / 2j)
    return [(ctr(cmm(gm[k], Cm)) / 2).real for k in range(8)]
e = lambda k: [float(i == k) for i in range(8)]
# the rotation of the plane (e_0, e_3) by a quarter turn, which is in SO(8)
rot = lambda v: [-v[3] if i == 0 else (v[0] if i == 3 else v[i]) for i in range(8)]
lhs8 = bracket8(rot(e(0)), rot(e(1)))
rhs8 = rot(bracket8(e(0), e(1)))
p6 &= max(abs(a - b) for a, b in zip(lhs8, rhs8)) > 0.1
# A0 at R = 1 and A1
Uu = [[complex(0, 1), 0], [0, complex(0, -1)]]
I2 = cid(2)
p6 &= cnorm(cadd(cmm(cmm(Uu, I2), dag(Uu)), I2, -1)) < 1e-12
Rg = [[complex(2), complex(1, 1)], [complex(1, -1), complex(3)]]
p6 &= cnorm(cadd(cmm(cmm(Uu, Rg), dag(Uu)), Rg, -1)) > 0.5
# A1: for the curve L(xi) = L0 + xi L1 + xi^2 L2/2 + xi^3 L3/6 (exact rationals), D = L' L^-1, and D' by a
# symmetric difference: L'' L^-1 = D' + D^2 at xi = 0; with D = L^-1 L' (the other order) it fails
def curve(L0, L1, L2, L3, xi):
    val = [[L0[i][j] + xi * L1[i][j] + xi * xi * L2[i][j] / 2 + xi ** 3 * L3[i][j] / 6 for j in range(3)] for i in range(3)]
    der = [[L1[i][j] + xi * L2[i][j] + xi * xi * L3[i][j] / 2 for j in range(3)] for i in range(3)]
    return val, der
wrong_order = 0
for _ in range(20):
    L0, L1, L2, L3 = rnons(3), [[rq() for _ in range(3)] for _ in range(3)], [[rq() for _ in range(3)] for _ in range(3)], [[rq() for _ in range(3)] for _ in range(3)]
    hh = F(1, 10 ** 8)
    Dgen = lambda xi: (lambda vd: mm(vd[1], inv(vd[0])))(curve(L0, L1, L2, L3, xi))
    Dalt = lambda xi: (lambda vd: mm(inv(vd[0]), vd[1]))(curve(L0, L1, L2, L3, xi))
    D0 = Dgen(F(0))
    Dp = [[(Dgen(hh)[i][j] - Dgen(-hh)[i][j]) / (2 * hh) for j in range(3)] for i in range(3)]
    lhs = mm(L2, inv(L0))
    rhs = [[Dp[i][j] + mm(D0, D0)[i][j] for j in range(3)] for i in range(3)]
    err = max(abs(lhs[i][j] - rhs[i][j]) for i in range(3) for j in range(3))
    scale = 1 + max(abs(v) for r_ in lhs for v in r_)
    p6 &= err < F(1, 10 ** 9) * scale ** 3 * 1000
    A0 = Dalt(F(0))
    Ap = [[(Dalt(hh)[i][j] - Dalt(-hh)[i][j]) / (2 * hh) for j in range(3)] for i in range(3)]
    rhs2 = [[Ap[i][j] + mm(A0, A0)[i][j] for j in range(3)] for i in range(3)]
    wrong_order += max(abs(lhs[i][j] - rhs2[i][j]) for i in range(3) for j in range(3)) > F(1, 1000)
p6 &= wrong_order >= 18
# 11.2, compatibility of the two roles: a determinant-one L applied to R changes r
Rg2 = [[complex(2), complex(1, 1)], [complex(1, -1), complex(3)]]
Lb = [[complex(math.exp(0.6)), 0], [0, complex(math.exp(-0.6))]]
r_before = math.sqrt(ctr(cmm(Rg2, Rg2)).real)
Rafter = cmm(cmm(Lb, Rg2), dag(Lb))
r_after = math.sqrt(ctr(cmm(Rafter, Rafter)).real)
p6 &= abs((Lb[0][0] * Lb[1][1]).real - 1) < 1e-12 and abs(r_after - r_before) > 0.5
ok[6] = p6
print("P6. section 7: (8) is an exact inverse and the change of scale shifts s alone (n = 2, 3); the update L; the "
      "Pauli relations; n^2 - 1 = 3 only for n = 2; conjugation gives rotations of determinant one for n = 2; for "
      "n = 3 the bracket is not equivariant under a rotation of the eight directions; A0 at R = 1; "
      "L'' L^-1 = D' + D^2; the metric (11): %s" % p6)

# ---------- P7
p7 = True
for u in (0.3, 0.7, -1.1):
    s = 0.5 * math.log(math.cosh(2 * u))
    for y in itertools.product((-1, 1), repeat=3):
        th = [0.2, -0.5, 0.9]
        base = sum(t * yy for t, yy in zip(th, y))
        lhs = sum(math.exp(base + u * z * (y[0] + y[1])) for z in (-1, 1))
        p7 &= abs(lhs - 2 * math.exp(base) * math.cosh(u * (y[0] + y[1]))) < 1e-12
        p7 &= abs(lhs - 2 * math.sqrt(math.cosh(2 * u)) * math.exp(base + s * y[0] * y[1])) < 1e-12
    h = 1e-6
    sp = (0.5 * math.log(math.cosh(2 * (u + h))) - 0.5 * math.log(math.cosh(2 * (u - h)))) / (2 * h)
    p7 &= abs(sp - math.tanh(2 * u)) < 1e-8
p7 &= abs(0.5 * math.log(math.cosh(0.6)) - 0.5 * math.log(math.cosh(-0.6))) < 1e-15            # the sign branches merge
# (13) on three binary readings with Z = y1 y2 at a general point
ys = list(itertools.product((-1, 1), repeat=3))
def family(th, s):
    w = [math.exp(sum(t * yy for t, yy in zip(th, y)) + s * y[0] * y[1]) for y in ys]
    Zs = sum(w)
    pr = [x / Zs for x in w]
    mean = lambda f: sum(p * f(y) for p, y in zip(pr, ys))
    x = [mean(lambda y, i=i: y[i]) for i in range(3)]
    zb = mean(lambda y: y[0] * y[1])
    C = [[mean(lambda y, i=i, j=j: y[i] * y[j]) - x[i] * x[j] for j in range(3)] for i in range(3)]
    c = [mean(lambda y, i=i: y[i] * y[0] * y[1]) - x[i] * zb for i in range(3)]
    q = 1 - zb * zb
    return x, C, c, q
def inv3(A):
    M = [[F(0)] * 0 for _ in range(3)]
    d = sum(A[0][i] * (A[1][(i + 1) % 3] * A[2][(i + 2) % 3] - A[1][(i + 2) % 3] * A[2][(i + 1) % 3]) for i in range(3))
    return [[(A[(j + 1) % 3][(i + 1) % 3] * A[(j + 2) % 3][(i + 2) % 3] - A[(j + 1) % 3][(i + 2) % 3] * A[(j + 2) % 3][(i + 1) % 3]) / d for j in range(3)] for i in range(3)]
for _ in range(10):
    th = [random.uniform(-0.8, 0.8) for _ in range(3)]
    s = random.uniform(-0.7, 0.7)
    x, C, c, q = family(th, s)
    dth = [random.uniform(-1, 1) for _ in range(3)]
    ds = random.uniform(-1, 1)
    d1 = sum(dth[i] * C[i][j] * dth[j] for i in range(3) for j in range(3)) + 2 * sum(dth[i] * c[i] for i in range(3)) * ds + q * ds * ds
    dx = [sum(C[i][j] * dth[j] for j in range(3)) + c[i] * ds for i in range(3)]
    Ci = inv3(C)
    d2 = sum(dx[i] * Ci[i][j] * dx[j] for i in range(3) for j in range(3)) + (q - sum(c[i] * Ci[i][j] * c[j] for i in range(3) for j in range(3))) * ds * ds
    p7 &= abs(d1 - d2) < 1e-10
    # dx is the differential of the means: finite difference
    h = 1e-6
    xp = family([t + h * d_ for t, d_ in zip(th, dth)], s + h * ds)[0]
    p7 &= max(abs((xp[i] - x[i]) / h - dx[i]) for i in range(3)) < 1e-4
    # the Fisher form is the mean square of the differential of log p
    w0 = [math.exp(sum(t * yy for t, yy in zip(th, y)) + s * y[0] * y[1]) for y in ys]
    Z0 = sum(w0)
    fisher = sum((w / Z0) * (sum(dth[i] * (y[i] - x[i]) for i in range(3)) + ds * (y[0] * y[1] - (1 - q) ** 0.5 * (1 if sum(p * yy[0] * yy[1] for p, yy in zip([a / Z0 for a in w0], ys)) >= 0 else -1))) ** 2 for w, y in zip(w0, ys))
    p7 &= abs(fisher - d1) < 1e-10
for s in (0.4, -0.9):
    x, C, c, q = family([0.0, 0.0, 0.0], s)
    rho = math.tanh(s)
    tgtC = [[1, rho, 0], [rho, 1, 0], [0, 0, 1]]
    p7 &= max(abs(v) for v in x) < 1e-12 and max(abs(v) for v in c) < 1e-12
    p7 &= max(abs(C[i][j] - tgtC[i][j]) for i in range(3) for j in range(3)) < 1e-12 and abs(q - (1 - rho * rho)) < 1e-12
    g = inv3(C)
    tg = [[1 / (1 - rho * rho), -rho / (1 - rho * rho), 0], [-rho / (1 - rho * rho), 1 / (1 - rho * rho), 0], [0, 0, 1]]
    p7 &= max(abs(g[i][j] - tg[i][j]) for i in range(3) for j in range(3)) < 1e-12
ok[7] = p7
print("P7. section 8: (12) on all values with s' = tanh 2u; (13) the two forms of the Fisher metric agree at "
      "general points (the cross term cancels), dx is the differential of the means; (14) at theta = 0: %s" % p7)

# ---------- P8
p8 = True
for _ in range(20):
    A = [[rq() for _ in range(3)] for _ in range(3)]
    g = [[sum(A[k][i] * A[k][j] for k in range(3)) + (i == j) for j in range(3)] for i in range(3)]
    hsc = F(random.randrange(1, 9), 3)
    gf = [rq() for _ in range(3)]
    geff = [[g[i][j] + hsc * gf[i] * gf[j] for j in range(3)] for i in range(3)]
    # (16): the length of dx on the graph ds = grad f . dx
    dx = [rq() for _ in range(3)]
    dsg = sum(a * b for a, b in zip(gf, dx))
    p8 &= sum(dx[i] * g[i][j] * dx[j] for i in range(3) for j in range(3)) + hsc * dsg * dsg == sum(dx[i] * geff[i][j] * dx[j] for i in range(3) for j in range(3))
    # (17) with frames instead of square roots: g0 = E0^T E0, geff = E^T E; F = E0^-1 O E solves F^T g0 F = geff
    E0 = rnons(3, 2)
    g0 = mm(tr_(E0), E0)
    Ee = rnons(3, 2)
    ge = mm(tr_(Ee), Ee)
    O = rorth(3)
    Fm = mm(mm(inv(E0), O), Ee)
    p8 &= mm(mm(tr_(Fm), g0), Fm) == ge
    # completeness: any F with F^T g0 F = geff gives an orthogonal E0 F E^-1
    Oc = mm(mm(E0, Fm), inv(Ee))
    okc(mm(tr_(Oc), Oc) == [[F(int(i == j)) for j in range(3)] for i in range(3)], "E0 F E^-1 is the orthogonal matrix the frame was built from")
    # (18): for a curve F(xi) (cubic, exact), B = F' F^-1 and B' by a symmetric difference: F'' = (B' + B^2) F
    F0, F1, F2, F3 = rnons(3), [[rq() for _ in range(3)] for _ in range(3)], [[rq() for _ in range(3)] for _ in range(3)], [[rq() for _ in range(3)] for _ in range(3)]
    hh = F(1, 10 ** 8)
    Bgen = lambda xi: (lambda vd: mm(vd[1], inv(vd[0])))(curve(F0, F1, F2, F3, xi))
    B0 = Bgen(F(0))
    Bp = [[(Bgen(hh)[i][j] - Bgen(-hh)[i][j]) / (2 * hh) for j in range(3)] for i in range(3)]
    rhs = mm([[Bp[i][j] + mm(B0, B0)[i][j] for j in range(3)] for i in range(3)], F0)
    err = max(abs(rhs[i][j] - F2[i][j]) for i in range(3) for j in range(3))
    p8 &= err < F(1, 10 ** 6) * (1 + max(abs(v) for r_ in mm(F2, inv(F0)) for v in r_)) ** 3
    # control: a frame that is not a solution gives no rotation
    Fbad = [[Fm[i][j] + (F(1) if (i, j) == (0, 1) else 0) for j in range(3)] for i in range(3)]
    Ob = mm(mm(E0, Fbad), inv(Ee))
    p8 &= mm(tr_(Ob), Ob) != [[F(int(i == j)) for j in range(3)] for i in range(3)]
for s in (0.0, 0.4, -1.2):                       # F = e^(s - s0) 1: B = 1, D'' = e^(s - s0) 1 = (0 + 1)(1 + D)
    s0 = 0.3
    Dv = math.exp(s - s0) - 1
    okc(abs(math.exp(s - s0) - (0 + 1 * 1) * (1 + Dv)) < 1e-12, "(18) for F = e^(s - s0) 1")
# the square roots in (17) for a diagonal case
g0d, ged = [4.0, 9.0], [1.0, 16.0]
Fd = [math.sqrt(ged[i]) / math.sqrt(g0d[i]) for i in range(2)]
p8 &= all(abs(Fd[i] * g0d[i] * Fd[i] - ged[i]) < 1e-12 for i in range(2))
ok[8] = p8
print("P8. section 9: (16) is the length on the graph; (17) solves F^T g0 F = g_eff for every rotation and every "
      "solution is of that form; (18): %s" % p8)

# ---------- P9
p9 = True
for _ in range(20):
    J5 = rnons(5)
    Pv = [rq() for _ in range(5)]
    dZ = [rq() for _ in range(5)]
    Pp = [sum(tr_(inv(J5))[i][j] * Pv[j] for j in range(5)) for i in range(5)]
    dZp = [sum(J5[i][j] * dZ[j] for j in range(5)) for i in range(5)]
    p9 &= sum(a * b for a, b in zip(Pp, dZp)) == sum(a * b for a, b in zip(Pv, dZ))
    w, k, kap = rq(), [rq() for _ in range(3)], rq()
    ft, gf = rq(), [rq() for _ in range(3)]
    dt, dxv = rq(), [rq() for _ in range(3)]
    dsg = ft * dt + sum(a * b for a, b in zip(gf, dxv))
    dth = w * dt - sum(a * b for a, b in zip(k, dxv)) - kap * dsg
    weff = w - kap * ft
    keff = [k[i] + kap * gf[i] for i in range(3)]
    p9 &= dth == weff * dt - sum(a * b for a, b in zip(keff, dxv))
ok[9] = p9
print("P9. section 10: P' = J^-T P keeps the phase differential; on a graph omega_eff = omega - kappa f_t, "
      "k_eff = k + kappa grad f (20 exact cases): %s" % p9)

# ---------- P10
def expm2(B, xi, terms=40):
    out = [[1.0, 0.0], [0.0, 1.0]]
    term = [[1.0, 0.0], [0.0, 1.0]]
    for n in range(1, terms):
        term = [[sum(term[i][k] * B[k][j] for k in range(2)) * xi / n for j in range(2)] for i in range(2)]
        out = [[out[i][j] + term[i][j] for j in range(2)] for i in range(2)]
    return out


p10 = True
for _ in range(20):
    b = random.uniform(-1, 1)
    b12, b21 = random.uniform(-1, 1), random.uniform(-1, 1)
    Bm = [[b - b12, b12], [b21, b - b21]]
    for xi in (0.3, 1.1):
        Em = expm2(Bm, xi)
        y = [Em[0][0] + Em[0][1], Em[1][0] + Em[1][1]]
        p10 &= abs(y[0] - math.exp(b * xi)) < 1e-10 and abs(y[1] - math.exp(b * xi)) < 1e-10
    Bn = [[b - b12, b12], [b21, b - b21 + 0.3]]                               # unequal row sums: the readings separate
    y = expm2(Bn, 0.5)
    p10 &= abs((y[0][0] + y[0][1]) - (y[1][0] + y[1][1])) > 1e-3
cs = 2.0
def boost(eta, nvec):
    ns = [[sum(nvec[k] * sig[k][i][j] for k in range(3)) for j in range(2)] for i in range(2)]
    return cadd(cscal(cid(2), math.cosh(eta / 2)), cscal(ns, math.sinh(eta / 2)))
for _ in range(30):
    eta = random.uniform(-1.2, 1.2)
    nv = [random.gauss(0, 1) for _ in range(3)]
    nn = math.sqrt(sum(x * x for x in nv))
    nv = [x / nn for x in nv]
    dt, dxv = random.uniform(0.5, 2), [random.uniform(-1, 1) for _ in range(3)]
    Ev = cadd(cscal(cid(2), cs * dt), [[sum(dxv[k] * sig[k][i][j] for k in range(3)) for j in range(2)] for i in range(2)])
    L = boost(eta, nv)
    Ep = cmm(cmm(L, Ev), dag(L))
    dtp = (ctr(Ep) / 2).real / cs
    dxp = [(ctr(cmm(sig[k], Ep)) / 2).real for k in range(3)]
    dpar = sum(a * b for a, b in zip(nv, dxv))
    p10 &= abs(dtp - (math.cosh(eta) * dt + math.sinh(eta) * dpar / cs)) < 1e-12
    p10 &= abs(sum(a * b for a, b in zip(nv, dxp)) - (cs * math.sinh(eta) * dt + math.cosh(eta) * dpar)) < 1e-12
    perp = [dxv[i] - dpar * nv[i] for i in range(3)]
    perpp = [dxp[i] - sum(a * b for a, b in zip(nv, dxp)) * nv[i] for i in range(3)]
    p10 &= max(abs(a - b) for a, b in zip(perp, perpp)) < 1e-12
    detE = lambda M: (M[0][0] * M[1][1] - M[0][1] * M[1][0]).real
    p10 &= abs(detE(Ep) - detE(Ev)) < 1e-10 and abs(detE(Ev) - (cs * cs * dt * dt - sum(x * x for x in dxv))) < 1e-12
    p10 &= abs((L[0][0] * L[1][1] - L[0][1] * L[1][0]) - 1) < 1e-12
    # the frequency from the inverse transpose of the event map: (t', x') = Lam (t, x); (omega', -k') = Lam^-T (omega, -k)
    Lam = [[0.0] * 4 for _ in range(4)]
    for col in range(4):
        e_ = [0.0] * 4
        e_[col] = 1.0
        Ec = cadd(cscal(cid(2), cs * e_[0]), [[sum(e_[k + 1] * sig[k][i][j] for k in range(3)) for j in range(2)] for i in range(2)])
        Ecp = cmm(cmm(L, Ec), dag(L))
        Lam[0][col] = (ctr(Ecp) / 2).real / cs
        for k in range(3):
            Lam[k + 1][col] = (ctr(cmm(sig[k], Ecp)) / 2).real
    w, kv = random.uniform(1, 3), [random.uniform(-0.4, 0.4) for _ in range(3)]
    Pvec = [w] + [-x for x in kv]
    # solve Lam^T P' = P
    A = [[Lam[j][i] for j in range(4)] + [Pvec[i]] for i in range(4)]
    for c_ in range(4):
        p_ = max(range(c_, 4), key=lambda r_: abs(A[r_][c_]))
        A[c_], A[p_] = A[p_], A[c_]
        A[c_] = [x_ / A[c_][c_] for x_ in A[c_]]
        for r_ in range(4):
            if r_ != c_:
                A[r_] = [x_ - A[r_][c_] * y_ for x_, y_ in zip(A[r_], A[c_])]
    wp = A[0][4]
    kpar = sum(a * b for a, b in zip(nv, kv))
    p10 &= abs(wp - (math.cosh(eta) * w + cs * math.sinh(eta) * kpar)) < 1e-10
    kp = [-A[i + 1][4] for i in range(3)]
    p10 &= abs((wp * wp - cs * cs * sum(x * x for x in kp)) - (w * w - cs * cs * sum(x * x for x in kv))) < 1e-9
    # (23)
    uv = [d_ / dt for d_ in dxv]
    lhs = wp / w - dtp / dt
    rhs = math.sinh(eta) * sum(nv[i] * (cs * kv[i] / w - uv[i] / cs) for i in range(3))
    p10 &= abs(lhs - rhs) < 1e-10
    # the matching condition k = omega u / c^2 gives conservation; a mismatch does not (for eta != 0)
    km = [w * x / cs ** 2 for x in uv]
    Pm = [w] + [-x for x in km]
    A = [[Lam[j][i] for j in range(4)] + [Pm[i]] for i in range(4)]
    for c_ in range(4):
        p_ = max(range(c_, 4), key=lambda r_: abs(A[r_][c_]))
        A[c_], A[p_] = A[p_], A[c_]
        A[c_] = [x_ / A[c_][c_] for x_ in A[c_]]
        for r_ in range(4):
            if r_ != c_:
                A[r_] = [x_ - A[r_][c_] * y_ for x_, y_ in zip(A[r_], A[c_])]
    p10 &= abs(A[0][4] / w - dtp / dt) < 1e-10 and abs(dtp / A[0][4] - dt / w) < 1e-10
# packets: omega^2 = c^2 k^2 + Omega^2, u = d omega/dk = c^2 k / omega: the matching condition; and omega = c |k|
for Om in (0.0, 1.3):
    kv = [0.3, -0.7, 0.5]
    w = math.sqrt(cs * cs * sum(x * x for x in kv) + Om * Om)
    h = 1e-6
    grad = []
    for i in range(3):
        kp_ = list(kv)
        kp_[i] += h
        km_ = list(kv)
        km_[i] -= h
        grad.append((math.sqrt(cs * cs * sum(x * x for x in kp_) + Om * Om) - math.sqrt(cs * cs * sum(x * x for x in km_) + Om * Om)) / (2 * h))
    p10 &= max(abs(grad[i] - cs * cs * kv[i] / w) for i in range(3)) < 1e-8
# the "only if" of the matching condition: for a mismatch m = c k/omega - u/c != 0 the difference (23) is not zero in
# the direction of m (eta != 0)
for _ in range(10):
    w = random.uniform(1, 3)
    uv = [random.uniform(-0.5, 0.5) for _ in range(3)]
    kv = [w * x / cs ** 2 + random.uniform(0.05, 0.3) * random.choice((-1, 1)) for x in uv]
    mvec = [cs * kv[i] / w - uv[i] / cs for i in range(3)]
    nm = math.sqrt(sum(x * x for x in mvec))
    nv = [x / nm for x in mvec]
    eta = 0.7
    diff = math.sinh(eta) * sum(nv[i] * mvec[i] for i in range(3))
    wp = math.cosh(eta) * w + cs * math.sinh(eta) * sum(a * b for a, b in zip(nv, kv))
    dtr = math.cosh(eta) + math.sinh(eta) * sum(a * b for a, b in zip(nv, uv)) / cs
    p10 &= abs((wp / w - dtr) - diff) < 1e-12 and abs(diff) > 1e-3
# (24): a strictly increasing match t' = f(t); the law omega'(f(t)) = f'(t) omega(t) (J_t = dt'/dt = omega'/omega);
# the integral over t' computed in t' itself, with f inverted by bisection
f = lambda t: t + 0.3 * math.sin(t)
fp = lambda t: 1 + 0.3 * math.cos(t)
om = lambda t: 2 + math.cos(3 * t)
def finv(tp):
    lo, hi = -1.0, 4.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if f(mid) < tp:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2
def simpson(fn, lo, hi, n=2000):
    hh = (hi - lo) / n
    return hh / 3 * (fn(lo) + fn(hi) + sum((4 if k % 2 else 2) * fn(lo + k * hh) for k in range(1, n)))
om_matched = lambda tp: fp(finv(tp)) * om(finv(tp))                      # the conservation law
om_relabel = lambda tp: om(finv(tp)) / fp(finv(tp))                      # the passive relabelling (phase kept)
a_, b_ = 0.2, 1.7
lhs = simpson(lambda tp: 1 / om_matched(tp), f(a_), f(b_))
rhs = simpson(lambda t: 1 / om(t), a_, b_)
p10 &= abs(lhs - rhs) < 1e-9
p10 &= abs(simpson(lambda tp: 1 / om_relabel(tp), f(a_), f(b_)) - rhs) > 1e-3   # the relabelling law does not conserve it
# and on a subinterval
p10 &= abs(simpson(lambda tp: 1 / om_matched(tp), f(0.5), f(0.9)) - simpson(lambda t: 1 / om(t), 0.5, 0.9)) < 1e-9
# one total integral does not suffice: another density with the same total
bump = lambda t: math.sin(2 * math.pi * (t - 0.2) / 1.5)
tot1 = simpson(lambda t: 1 / om(t), 0.2, 1.7)
tot2 = simpson(lambda t: 1 / om(t) + 0.1 * bump(t), 0.2, 1.7)
half1 = simpson(lambda t: 1 / om(t), 0.2, 0.95)
half2 = simpson(lambda t: 1 / om(t) + 0.1 * bump(t), 0.2, 0.95)
p10 &= abs(tot1 - tot2) < 1e-10 and abs(half1 - half2) > 1e-3
# 11.3: t' = a t with theta'(t') = theta(t), theta(t) = omega t + 0.2 sin t: omega' = d theta'/dt' by differences
a_r = 2.0
theta = lambda t: 5.0 * t + 0.2 * math.sin(t)
thetap = lambda tp: theta(tp / a_r)
t0, hd = 0.8, 1e-6
w_old = (theta(t0 + hd) - theta(t0 - hd)) / (2 * hd)
w_new = (thetap(a_r * t0 + hd) - thetap(a_r * t0 - hd)) / (2 * hd)
p10 &= abs(w_new / w_old - 1 / a_r) < 1e-8 and abs(w_new * a_r - w_old) < 1e-7 and abs(a_r - w_new / w_old) > 1
# (25): e_t^T J^-T P against omega e_t^T J v for the map of (22) extended by the identity on s, with v = (1, u, sdot),
# P = (omega, -k, -kappa): equal under the matching condition, unequal otherwise
def J5_boost(eta, nv):
    L = boost(eta, nv)
    Lam = [[0.0] * 5 for _ in range(5)]
    for col in range(4):
        e_ = [0.0] * 4
        e_[col] = 1.0
        Ec = cadd(cscal(cid(2), cs * e_[0]), [[sum(e_[k_ + 1] * sig[k_][i][j] for k_ in range(3)) for j in range(2)] for i in range(2)])
        Ecp = cmm(cmm(L, Ec), dag(L))
        Lam[0][col] = (ctr(Ecp) / 2).real / cs
        for k_ in range(3):
            Lam[k_ + 1][col] = (ctr(cmm(sig[k_], Ecp)) / 2).real
    Lam[4][4] = 1.0
    return Lam
def solveT(Lam, Pv):                             # J^-T P: solve Lam^T x = P
    n_ = len(Pv)
    A = [[Lam[j][i] for j in range(n_)] + [Pv[i]] for i in range(n_)]
    for c_ in range(n_):
        p_ = max(range(c_, n_), key=lambda r_: abs(A[r_][c_]))
        A[c_], A[p_] = A[p_], A[c_]
        A[c_] = [x_ / A[c_][c_] for x_ in A[c_]]
        for r_ in range(n_):
            if r_ != c_:
                A[r_] = [x_ - A[r_][c_] * y_ for x_, y_ in zip(A[r_], A[c_])]
    return [A[i][n_] for i in range(n_)]
for trial in range(10):
    eta = random.uniform(0.3, 1.0)
    nv = [random.gauss(0, 1) for _ in range(3)]
    nn = math.sqrt(sum(x * x for x in nv))
    nv = [x / nn for x in nv]
    w = random.uniform(1, 3)
    uv = [random.uniform(-0.5, 0.5) for _ in range(3)]
    J5 = J5_boost(eta, nv)
    for matched in (True, False):
        kv = [w * x / cs ** 2 for x in uv] if matched else [w * x / cs ** 2 + 0.2 * nv[i] for i, x in enumerate(uv)]
        Pv = [w] + [-x for x in kv] + [-0.4]
        vv = [1.0] + uv + [0.3]
        left = solveT(J5, Pv)[0]
        right = w * sum(J5[0][j] * vv[j] for j in range(5))
        p10 &= (abs(left - right) < 1e-10) == matched
ok[10] = p10
print("P10. section 11: (21) and its necessity; (22) from E' = L E L^dagger with det = 1, the frequency from the "
      "inverse transpose, the invariants; (23); conservation exactly under k = omega u/c^2; packets; (24) and "
      "that one total integral does not suffice; the relabelling t' = 2t gives the ratios 2 and 1/2; the criterion (25) for the map of (22): %s" % p10)

# ---------- P11
p11 = True
A_ = lambda y: 0.5 * (y * y - 1) ** 2
h = 1e-6
p11 &= abs((A_(h) - A_(-h)) / (2 * h)) < 1e-9 and abs(0 * 0 - 1) == 1            # stationary at y = 0, residual -1
p11 &= abs((A_(1 + h) - A_(1 - h)) / (2 * h)) < 1e-9 and A_(1.0) == 0.0          # the solution is a minimum
Ah = lambda x, s: x * x + s
p11 &= abs((Ah(h, 0) - Ah(-h, 0)) / (2 * h)) < 1e-12 and abs((Ah(0, h) - Ah(0, -h)) / (2 * h) - 1) < 1e-9
# (26): A[G] = |A G - B G|^2/2 for matrices acting on a vector G; the variation against a difference; an A0 solution
# has the value zero, the least possible
for _ in range(10):
    Am = [[random.gauss(0, 1) for _ in range(4)] for _ in range(4)]
    Bm_ = [[random.gauss(0, 1) for _ in range(4)] for _ in range(4)]
    Gv = [random.gauss(0, 1) for _ in range(4)]
    dG = [random.gauss(0, 1) for _ in range(4)]
    R0 = lambda G_: [sum((Am[i][j] - Bm_[i][j]) * G_[j] for j in range(4)) for i in range(4)]
    Afun = lambda G_: 0.5 * sum(x * x for x in R0(G_))
    hq = 1e-6
    num = (Afun([g_ + hq * d_ for g_, d_ in zip(Gv, dG)]) - Afun([g_ - hq * d_ for g_, d_ in zip(Gv, dG)])) / (2 * hq)
    p11 &= abs(num - sum(x * y for x, y in zip(R0(Gv), R0(dG)))) < 1e-6
    # make B agree with A on G: then A[G] = 0 and the variation vanishes
    r0 = R0(Gv)
    g2 = sum(x * x for x in Gv)
    Bfix = [[Bm_[i][j] + r0[i] * Gv[j] / g2 for j in range(4)] for i in range(4)]
    R1 = lambda G_: [sum((Am[i][j] - Bfix[i][j]) * G_[j] for j in range(4)) for i in range(4)]
    p11 &= max(abs(x) for x in R1(Gv)) < 1e-12 and Am != Bfix and abs(sum(x * y for x, y in zip(R1(Gv), R1(dG)))) < 1e-10
ok[11] = p11
print("P11. section 12: (26) against a difference, zero at an A0 solution; the squared residual of y^2 - 1 is stationary at y = 0 with residual -1; x^2 + s is "
      "stationary on the slice s = 0 at x = 0 and not in the full space: %s" % p11)

# ---------- P12
p12 = True
def lift(g0, N0, a_l, b_l, s0, s):
    return [[math.exp(2 * b_l * (s - s0)) * float(x) for x in r] for r in g0], math.exp(a_l * (s - s0)) * float(N0)
for _ in range(20):
    g0 = [[rq() for _ in range(3)] for _ in range(3)]
    N0 = F(random.randrange(1, 9), 3)
    s0 = float(rq())
    lifts = [lift(g0, N0, a_l, b_l, s0, s0) for (a_l, b_l) in ((1.0, 2.0), (-3.0, 0.5))]
    for gs, Ns in lifts:                             # restriction to the slice returns the metric and the clock
        okc(max(abs(gs[i][j] - float(g0[i][j])) for i in range(3) for j in range(3)) < 1e-12 and abs(Ns - float(N0)) < 1e-12, "a lift returns the slice data on the slice")
    off = [lift(g0, N0, a_l, b_l, s0, s0 + 0.5) for (a_l, b_l) in ((1.0, 2.0), (-3.0, 0.5))]
    p12 &= abs(off[0][1] - off[1][1]) > 1e-6                                           # the two lifts differ off the slice
    p12 &= abs(off[0][1] - float(N0)) > 1e-6                                           # and are not the slice values there
a, b, c = 2.0, 1.0, 1.0
def sol(x0, s0, t):
    return x0 * math.exp(-a * t) + b * s0 * (math.exp(-c * t) - math.exp(-a * t)) / (a - c), s0 * math.exp(-c * t)
for t in (0.3, math.log(2), 1.5):
    x1, _ = sol(0.4, 1.0, t)
    x2, _ = sol(0.4, 0.2, t)
    p12 &= abs((x1 - x2) - b * 0.8 * (math.exp(-c * t) - math.exp(-a * t)) / (a - c)) < 1e-12 and abs(x1 - x2) > 1e-3
    # the closed form solves the equations (finite differences), and s = (x' + a x)/b
    h = 1e-6
    xd = (sol(0.4, 1.0, t + h)[0] - sol(0.4, 1.0, t - h)[0]) / (2 * h)
    xv, sv = sol(0.4, 1.0, t)
    p12 &= abs(xd - (-a * xv + b * sv)) < 1e-8 and abs((xd + a * xv) / b - sv) < 1e-8
# a = c: the difference is b (s1 - s2) t e^(-a t)
a2 = 1.0
for t in (0.5, 2.0):
    lim = b * 0.8 * (math.exp(-c * t) - math.exp(-(a2 + 1e-7) * t)) / ((a2 + 1e-7) - c)
    p12 &= abs(lim - b * 0.8 * t * math.exp(-a2 * t)) < 1e-6
p12 &= abs(b * (math.exp(-c * math.log(2)) - math.exp(-a * math.log(2))) / (a - c) - 0.25) < 1e-12
ok[12] = p12
print("P12. section 13: the lift returns the metric and the clock on the slice; the example of (27): two states "
      "with the same x separate, the difference is as stated (also for a = c), and s = (x' + a x)/b: %s" % p12)

# ---------- P13: the program of section 15 of the theory, as written
from math import log, cosh, sinh, tanh, exp, sqrt, isclose
from itertools import product

def check(x, y):
    assert isclose(x, y, rel_tol=1e-11, abs_tol=1e-11), (x, y)

assert [n for n in range(1, 50) if n*n-1 == 3] == [2]
u = 0.7
s = log(cosh(2*u))/2
rho = tanh(s)
states = list(product((-1, 1), repeat=3))
weights = []
for a, b, c in states:
    w = sum(exp(u*z*(a+b)) for z in (-1, 1))
    check(w, 2*sqrt(cosh(2*u))*exp(s*a*b))
    weights.append(w)
mean = sum(w*a*b for w,(a,b,c) in zip(weights, states))/sum(weights)
check(mean, rho)
check(1-mean**2, 1/cosh(s)**2)
okc(isclose((1-rho*rho)/(1-rho**2), 1), "1 - rho^2 written twice")
x, dx, ds = 0.3, 0.17, -0.21
norm2 = (dx+x*ds)**2 + (sqrt(1-x*x)*ds-x*dx/sqrt(1-x*x))**2
check(norm2, dx**2/(1-x*x) + ds**2)
okc(isclose(exp(2*s), exp(s)**2), "exp(2s) = exp(s)^2")
speed, omega, velocity = 2.0, 5.0, 0.4
k = omega*velocity/speed**2
for eta in (-0.9, 0., 0.8):
    t_ratio = cosh(eta)+sinh(eta)*velocity/speed
    w_ratio = cosh(eta)+sinh(eta)*speed*k/omega
    check(t_ratio, w_ratio)
    check(t_ratio/(w_ratio*omega), 1/omega)
a,b,c,t = 2.,1.,1.,log(2)
check(b*(exp(-c*t)-exp(-a*t))/(a-c), 0.25)
print("Checks passed")
ok[13] = True
print("P13. section 15: the theory's program runs as written and all its checks pass: True")
print("U01 " + ("OK" if all(ok.values()) else "FAILED " + str([k_ for k_ in ok if not ok[k_]])))
raise SystemExit(0 if all(ok.values()) else 1)
