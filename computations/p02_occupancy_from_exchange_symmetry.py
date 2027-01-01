#!/usr/bin/env python3
"""P02: occupancy from exchange symmetry.  Standard library only; exact integers and rationals.
 1. The symmetrizer and the antisymmetrizer on tensors of n labels out of k: their ranks (by exact elimination)
    are multichoose(k, n) and choose(k, n); every antisymmetrized tensor vanishes on repeated labels; control:
    a symmetrized tensor does not.
 2. The lowering operators with the sign rule on occupations in {0,1}^k, for k = 1..5: all anticommutators
    {b_i, b_j^T} = delta_ij, {b_i, b_j} = 0 (exact integers); the number operators N_j = b_j^T b_j are projections
    that commute, with eigenvalues 0 and 1; control: without the sign the relations fail for i != j.
 3. The antisymmetric sector and the occupations agree: the number of occupation patterns with n ones is
    choose(k, n), and for bosons the number of patterns with total n is multichoose(k, n).
"""
import itertools, math, random
from fractions import Fraction as F
random.seed(402)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
def rank(rows):
    rows = [r[:] for r in rows]; rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
# 1
for k in (2, 3, 4):
    for n in (1, 2, 3):
        labels = list(itertools.product(range(k), repeat=n)); pos = {l: i for i, l in enumerate(labels)}
        perms = list(itertools.permutations(range(n)))
        def project(anti):
            M = []
            for l in labels:
                row = [F(0)] * len(labels)
                for p in perms:
                    row[pos[tuple(l[p[i]] for i in range(n))]] += F(sign(p) if anti else 1, len(perms))
                M.append(row)
            return M
        A = project(True); S = project(False)
        ok(rank(A) == math.comb(k, n), "1 rank of the antisymmetrizer")
        ok(rank(S) == math.comb(n + k - 1, n), "1 rank of the symmetrizer")
        for _ in range(3):
            v = [F(random.randint(-5, 5)) for _ in labels]
            av = [sum(A[i][j] * v[j] for j in range(len(labels))) for i in range(len(labels))]
            sv = [sum(S[i][j] * v[j] for j in range(len(labels))) for i in range(len(labels))]
            ok(all(av[pos[l]] == 0 for l in labels if len(set(l)) < n), "1 antisymmetric: nought on repeated labels")
            if n >= 2: ok(any(sv[pos[l]] != 0 for l in labels if len(set(l)) < n) or all(x == 0 for x in v), "1 control: symmetric tensors do not vanish there")
# 2
def ops(k, with_sign=True):
    states = list(itertools.product((0, 1), repeat=k)); pos = {s: i for i, s in enumerate(states)}; d = len(states)
    b = []
    for j in range(k):
        M = [[0] * d for _ in range(d)]
        for s in states:
            if s[j] == 1:
                t = list(s); t[j] = 0
                M[pos[tuple(t)]][pos[s]] = (-1) ** sum(s[:j]) if with_sign else 1
        b.append(M)
    return b, d
def mm(A, B): return [[sum(A[i][l] * B[l][j] for l in range(len(B)) if A[i][l]) for j in range(len(B))] for i in range(len(A))]
def tp(A): return [[A[j][i] for j in range(len(A))] for i in range(len(A))]
def add(A, B, s=1): return [[x + s * y for x, y in zip(r, t)] for r, t in zip(A, B)]
for k in (1, 2, 3, 4, 5):
    b, d = ops(k); I = [[int(i == j) for j in range(d)] for i in range(d)]; Zm = [[0] * d for _ in range(d)]
    for i in range(k):
        for j in range(k):
            ok(add(mm(b[i], tp(b[j])), mm(tp(b[j]), b[i])) == (I if i == j else Zm), "2 {b_i, b_j^T}")
            ok(add(mm(b[i], b[j]), mm(b[j], b[i])) == Zm, "2 {b_i, b_j}")
    N = [mm(tp(x), x) for x in b]
    ok(all(mm(x, x) == x for x in N), "2 number operators are projections")
    states_ = list(itertools.product((0, 1), repeat=k))
    ok(all(N[j][i][i] == states_[i][j] and all(N[j][i][l] == 0 for l in range(d) if l != i) for j in range(k) for i in range(d)), "2 N_j has the occupation n_j as its value on each pattern")
    ok(all(mm(N[i], N[j]) == mm(N[j], N[i]) for i in range(k) for j in range(k)), "2 number operators commute")
    if k >= 2:
        c, _ = ops(k, with_sign=False)
        ok(add(mm(c[0], tp(c[1])), mm(tp(c[1]), c[0])) != Zm, "2 control: without the sign rule the relation fails")
# 3
for k in range(1, 7):
    for n in range(0, k + 2):
        ok(sum(1 for s in itertools.product((0, 1), repeat=k) if sum(s) == n) == math.comb(k, n), "3 occupation patterns with n ones")
    for n in range(0, 5):
        ok(sum(1 for s in itertools.product(range(n + 1), repeat=k) if sum(s) == n) == math.comb(n + k - 1, n), "3 bosonic patterns with total n")
print("checks:", cnt[0])
print("OK")
