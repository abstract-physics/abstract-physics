"""Q09: charge on places and scales, conversion of light, lattices of two and of three sublattices.
Topical paper on arithmetic tensor geometry, chapter 16.  Standard library only.
Exact fractions except in part 2.
"""
import math
from fractions import Fraction as F
from itertools import product

N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ---- 1. ATG.09.T01: a network of two places and three steps of the scale
def network(sign, M=3):
    idx = [(p, s) for p in range(2) for s in range(M)]
    A = [[F(0)] * len(idx) for _ in idx]

    def link(a, b, w):
        i, j = idx.index(a), idx.index(b)
        A[i][i] += 1
        A[j][j] += 1
        A[i][j] -= w
        A[j][i] -= w

    for p in range(2):
        for s in range(M):
            link((p, s), (p, (s + 1) % M), sign if s == M - 1 else 1)
    for s in range(M):
        link((0, s), (1, s), 1)
    for i in range(len(idx)):
        A[i][i] += 1
    return A


def solve(A, b):
    A = [r[:] + [v] for r, v in zip(A, b)]
    n, det = len(A), F(1)
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0)
        if p != i:
            A[i], A[p], det = A[p], A[i], -det
        det *= A[i][i]
        A[i] = [v / A[i][i] for v in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i]
                A[r] = [u - f * v for u, v in zip(A[r], A[i])]
    return det, [r[-1] for r in A]


e0 = [F(1)] + [F(0)] * 5
d1, x1 = solve(network(1), e0)
d2, x2 = solve(network(-1), e0)
ok("two places, three steps: determinant %s for the even kind, %s for the odd kind; response of a unit to itself %s in the even kind" % (d1, d2, x1[0]), (d1, d2, x1[0]) == (1728, 2240, F(13, 36)))
ok("the prime three divides the determinant of the even kind for 3 to 7 steps", all(solve(network(1, M), [F(1)] + [F(0)] * (2 * M - 1))[0] % 3 == 0 for M in range(3, 8)))
ok("equal labels at the two places raise the energy (all entries of the response are positive)", all(v > 0 for v in x1))

# ---- 2. ATG.09.C03: the readings of a unit on three steps, cubic lattice of places
L = 32
C = [2 - 2 * math.cos(2 * math.pi * i / L) for i in range(L)]


def V(r, mu):
    s = 0.0
    for i in range(L):
        c = math.cos(2 * math.pi * i * r / L)
        for j in range(L):
            a = C[i] + C[j] + mu
            s += c * sum(1 / (a + ck) for ck in C if a + ck > 1e-12)
    return s / L ** 3


rows = []
for r in (1, 2, 3, 4):
    # the constant mode of the finite lattice is left out; 2.8373 / (4 pi L) restores the value of the infinite one
    v0, v1 = V(r, 0.0) + 2.8373 / (4 * math.pi * L), V(r, 3.0)
    rows.append(((v0 + 2 * v1) / v0, (v0 - v1) / v0))
print("    reading at the step of the unit, and at another step, over the far value, distances 1 to 4: " + "; ".join("%.2f, %.2f" % q for q in rows))
ok("both readings approach the whole unit", all(rows[i][0] > rows[i + 1][0] > 1 > rows[i + 1][1] > rows[i][1] for i in range(3)) and rows[3][0] - 1 < 0.01)

# ---- 3. ATG.09.C04: conversions of light, by enumeration
bad = 0
for u, ub, d, db, e, eb, m in product(range(4), repeat=7):
    a, b, c = u - ub, d - db, e - eb
    if 2 * a - b - 3 * c == 0 and (u + ub + d + db + e + eb + m) % 2 == 0:
        bad += (a + b - 3 * (c + m)) % 6 != 0 or (a - m) % 2 != 0 or (e == eb == m == 0 and (a + b) % 6 != 0)
ok("all sets of up to three parts of each of seven sorts with total charge zero and even kind obey the rule modulo six", bad == 0)


# ---- 4. ATG.09.C05: the largest W over all distributions, spins and total spins
def totals(spins):
    """All total spins (doubled) that the given spins (doubled) can add up to."""
    reach = {0}
    for s in spins:
        reach = {t for r in reach for t in range(abs(r - s), r + s + 1, 2)}
    return reach


def best(N, k, cap=None):
    out = None
    for occ in product(range(N + 1), repeat=k):
        if sum(occ) != N or (cap is not None and max(occ) > cap) or list(occ) != sorted(occ, reverse=True):
            continue
        for sp in product(*[range(n % 2, n + 1, 2) for n in occ]):
            sq = sum(F(s, 2) * (F(s, 2) + 1) for s in sp)
            for S in totals(sp):
                t = F(S, 2) * (F(S, 2) + 1)
                w = 2 * sq - t if k == 2 else F(3, 2) * sq - t / 2
                if out is None or w > out[0]:
                    out = (w, occ, sp, S)
    return out


good2 = good3 = True
for N in range(1, 19):
    good2 &= best(N, 2)[0] == F(N * (N + 4), 4) - F(N % 2, 2)
    if N >= 5:
        w, occ, _, S = best(N, 3)
        good3 &= w == F(N * (N + 2), 4) and occ == (N, 0, 0) and S == N
ok("two sublattices, up to 18 carriers: W = N (N + 4) / 4, less one half for odd N", good2)
ok("three sublattices, 5 to 18 carriers: W = N (N + 2) / 4, one sublattice, parallel spins", good3)
good = True
for P in (5, 6, 8):
    W = [F(0)] + [best(N, 3, cap=P)[0] for N in range(1, 3 * P + 1)]
    d2 = [None] + [W[N + 1] + W[N - 1] - 2 * W[N] for N in range(1, 3 * P)]
    good &= all(d2[N] == F(1, 2) for N in range(6, P)) and d2[P] < 0
    good &= all(d2[N] == (0 if (N - 2 * P) % 2 == 0 else F(3, 2)) for N in range(2 * P + 1, 3 * P))
ok("three sublattices of 5, 6 and 8 places: second differences 1/2 below one full sublattice, negative at it, 0 and 3/2 above two", good)
print("%d checks passed" % N_OK)
