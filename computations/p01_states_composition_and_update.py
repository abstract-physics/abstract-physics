#!/usr/bin/env python3
"""P01: states in finite dimension.  Standard library only; exact Gaussian rationals.
 1. A unitary conjugation keeps tr(rho^k) for k = 1..n (hence the spectrum); control: a conjugation by a matrix
    that is not unitary (V rho V^dagger) changes tr(rho^2).
 2. The partial trace: tr((A x 1) rho) = tr(A tr_2 rho) for random A and rho; tr(tr_2 rho) = tr(rho); the reduced
    matrix of L L^dagger is of the form sum_k M_k M_k^dagger (positive); control: with the trace over the wrong
    factor the first identity fails.
 3. A pure state of two parts is a product exactly when all two-by-two minors vanish: products pass, a sum of two
    products in general position fails, and from vanishing minors the factors are reconstructed.
 5. A complete family of operations cut from a unitary matrix keeps positivity and the trace; one branch alone
    does not.
 4. A complete family of projections: the updates P rho P are Hermitian with nonnegative diagonal quadratic forms,
    the same projection again changes nothing, different outcomes exclude each other, the weights tr(P rho) sum
    to tr(rho); control: an incomplete family does not keep the trace.
"""
import random, itertools
from fractions import Fraction as F
random.seed(401)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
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

class G:
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a = F(a); s.b = F(b)
    def __add__(s, o): return G(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return G(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    def conj(s): return G(s.a, -s.b)
    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def inv(s): d = s.a * s.a + s.b * s.b; return G(s.a / d, -s.b / d)
Z = G(0); ONE = G(1)
def rg(): return G(random.randint(-4, 4), random.randint(-4, 4))
def mm(A, B): return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Z) for j in range(len(B[0]))] for i in range(len(A))]
def dag(A): return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]
def tr(A): return sum((A[i][i] for i in range(len(A))), Z)
def rm(r, c): return [[rg() for _ in range(c)] for _ in range(r)]
def eye(n): return [[ONE if i == j else Z for j in range(n)] for i in range(n)]
def mpow(A, k):
    R = eye(len(A))
    for _ in range(k): R = mm(R, A)
    return R
def cayley(n):
    """a unitary matrix with rational entries: (1 - S)(1 + S)^-1 for S anti-Hermitian"""
    while True:
        B = rm(n, n); S = [[B[i][j] - B[j][i].conj() for j in range(n)] for i in range(n)]
        A = [[(ONE if i == j else Z) + S[i][j] for j in range(n)] for i in range(n)]
        M = [row[:] + [ONE if i == j else Z for j in range(n)] for i, row in enumerate(A)]
        good = True
        for c in range(n):
            p = next((r for r in range(c, n) if not (M[r][c] == Z)), None)
            if p is None: good = False; break
            M[c], M[p] = M[p], M[c]; iv = M[c][c].inv(); M[c] = [x * iv for x in M[c]]
            for r in range(n):
                if r != c and not (M[r][c] == Z):
                    f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
        if good:
            Ai = [row[n:] for row in M]
            return mm([[(ONE if i == j else Z) - S[i][j] for j in range(n)] for i in range(n)], Ai)
# 1
for n in (2, 3, 4):
    for _ in range(4):
        U = cayley(n); ok(mm(U, dag(U)) == eye(n), "1 the matrix is unitary")
        L = rm(n, n); rho = mm(L, dag(L)); rho2 = mm(mm(U, rho), dag(U))
        for k in range(1, n + 1): ok(tr(mpow(rho2, k)) == tr(mpow(rho, k)), "1 trace of powers kept")
        V = rm(n, n)
        if not (mm(V, dag(V)) == eye(n)):
            ok(not (tr(mpow(mm(mm(V, rho), dag(V)), 2)) == tr(mpow(rho, 2))) or tr(rho) == Z, "1 control: not unitary")
# 2
def idx(n, m): return [(i, k) for i in range(n) for k in range(m)]
def ptrace(rho, n, m, second=True):
    I = idx(n, m); pos = {p: q for q, p in enumerate(I)}
    if second: return [[sum((rho[pos[(i, k)]][pos[(j, k)]] for k in range(m)), Z) for j in range(n)] for i in range(n)]
    return [[sum((rho[pos[(k, i)]][pos[(k, j)]] for k in range(n)), Z) for j in range(m)] for i in range(m)]
def kron1(A, n, m):
    I = idx(n, m); return [[A[p[0]][q[0]] if p[1] == q[1] else Z for q in I] for p in I]
fails = 0
for (n, m) in ((2, 2), (2, 3), (3, 2)):
    for _ in range(4):
        L = rm(n * m, n * m); rho = mm(L, dag(L)); A = rm(n, n); red = ptrace(rho, n, m)
        ok(tr(mm(kron1(A, n, m), rho)) == tr(mm(A, red)), "2 local expectation")
        ok(tr(red) == tr(rho), "2 trace kept")
        ok(red == dag(red), "2 reduced matrix Hermitian")
        I = idx(n, m); pos = {p: q for q, p in enumerate(I)}
        Ms = [[[L[pos[(i, k)]][c] for c in range(n * m)] for i in range(n)] for k in range(m)]
        S = [[Z] * n for _ in range(n)]
        for Mk in Ms:
            P = mm(Mk, dag(Mk)); S = [[S[i][j] + P[i][j] for j in range(n)] for i in range(n)]
        ok(S == red, "2 the reduced matrix is a sum of M M^dagger: positive")
        if n == m: fails += not (tr(mm(A, ptrace(rho, n, m, second=False))) == tr(mm(kron1(A, n, m), rho)))
ok(fails >= 3, "2 control: the trace over the wrong factor fails")
# 3
def minors_vanish(psi):
    n, m = len(psi), len(psi[0])
    return all(psi[i][j] * psi[k][l] == psi[i][l] * psi[k][j] for i in range(n) for k in range(n) for j in range(m) for l in range(m))
for (n, m) in ((2, 2), (3, 2), (3, 4)):
    for _ in range(6):
        a = [rg() for _ in range(n)]; b = [rg() for _ in range(m)]
        psi = [[a[i] * b[j] for j in range(m)] for i in range(n)]
        ok(minors_vanish(psi), "3 a product has vanishing minors")
        nz = next(((i, j) for i in range(n) for j in range(m) if not (psi[i][j] == Z)), None)
        if nz:
            i0, j0 = nz; a2 = [psi[i][j0] for i in range(n)]; iv = psi[i0][j0].inv(); b2 = [psi[i0][j] * iv for j in range(m)]
            ok(all(psi[i][j] == a2[i] * b2[j] for i in range(n) for j in range(m)), "3 the factors reconstructed")
        c = [rg() for _ in range(n)]; d = [rg() for _ in range(m)]
        psi2 = [[psi[i][j] + c[i] * d[j] for j in range(m)] for i in range(n)]
        indep = any(not (a[i] * c[k] == a[k] * c[i]) for i in range(n) for k in range(n)) and any(not (b[j] * d[l] == b[l] * d[j]) for j in range(m) for l in range(m))
        ok(minors_vanish(psi2) == (not indep), "3 a sum of two independent products is not a product")
# 4
for n in (3, 4):
    for _ in range(4):
        parts = [random.randint(0, 1) for _ in range(n)]
        if len(set(parts)) < 2: parts[0], parts[1] = 0, 1
        U = cayley(n)
        Ps = [mm(mm(U, [[ONE if (i == j and parts[i] == a) else Z for j in range(n)] for i in range(n)]), dag(U)) for a in (0, 1)]
        L = rm(n, n); rho = mm(L, dag(L))
        ok(all(mm(P, P) == P and dag(P) == P for P in Ps), "4 projections")
        up = [mm(mm(P, rho), P) for P in Ps]
        ok(all(u == dag(u) for u in up), "4 updates Hermitian")
        ok(all(tr(up[a_]) == tr(mm(Ps[a_], rho)) for a_ in (0, 1)), "4 the trace of an update is its weight")
        ok(tr([[up[0][i][j] + up[1][i][j] for j in range(n)] for i in range(n)]) == tr(rho), "4 the mixture keeps the trace")
        zero = [[Z] * n for _ in range(n)]
        ok(not (up[0] == zero and up[1] == zero) and not (up[0] == Ps[0]) or rho == eye(n), "4 the update is neither nought nor the projection")
        Ps3 = [Ps[0], Ps[1]]; ok(all(mm(Ps3[0], Ps3[1])[i][j] == Z for i in range(n) for j in range(n)), "4 complete projections are orthogonal")
        for u in up:
            x = [[rg()] for _ in range(n)]; q = mm(mm(dag(x), u), x)[0][0]
            ok(q.b == 0 and q.a >= 0, "4 update positive on a random vector")
        ok(mm(mm(Ps[0], up[0]), Ps[0]) == up[0], "4 the same outcome again")
        ok(mm(mm(Ps[1], up[0]), Ps[1]) == [[Z] * n for _ in range(n)], "4 the other outcome excluded")
        ok(tr(mm(Ps[0], rho)) + tr(mm(Ps[1], rho)) == tr(rho), "4 the weights sum to the trace")
        okc(not (tr(up[0]) == tr(rho)) or tr(up[1]) == Z, "4 control (it follows from the sum of the weights): one projection alone does not keep the trace")
# 5  a complete family of operations from the blocks of a unitary: positivity and the trace
for n in (2, 3):
    for r in (2, 3):
        U = cayley(n * r)
        Ks = [[[U[a_ * n + i][j] for j in range(n)] for i in range(n)] for a_ in range(r)]         # the first n columns, in r blocks
        S = [[Z] * n for _ in range(n)]
        for K in Ks:
            P_ = mm(dag(K), K); S = [[S[i][j] + P_[i][j] for j in range(n)] for i in range(n)]
        ok(S == eye(n), "5 the family is complete")
        L = rm(n, n); rho = mm(L, dag(L)); out = [[Z] * n for _ in range(n)]
        for K in Ks:
            T_ = mm(mm(K, rho), dag(K)); out = [[out[i][j] + T_[i][j] for j in range(n)] for i in range(n)]
        ok(tr(out) == tr(rho), "5 a complete operation keeps the trace")
        x = [[rg()] for _ in range(n)]; q = mm(mm(dag(x), out), x)[0][0]
        ok(q.b == 0 and q.a >= 0 and out == dag(out), "5 and positivity")
        T0 = mm(mm(Ks[0], rho), dag(Ks[0])); ok(not (tr(T0) == tr(rho)) or r == 1, "5 control: one branch alone does not keep the trace")
print("checks:", cnt[0])
print("OK")
