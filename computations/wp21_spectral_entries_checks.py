#!/usr/bin/env python3
"""SDGT-S: the map of the kinematic branch written in frequency and wave number.
Standard library only; exact rational arithmetic in parts 1-4, floating point in parts 5-6.

A process of baseline frequency w0 has, in the comparison description, the frequency w and the wave vector k
(kappa = |k|, direction n).  The map of MS (34) in three dimensions with transverse scales unchanged:
    w0 dt = w dt0 + k.dx0,      dx = dx0 + (w/w0 - 1) n (n.dx0) + [(w^2 - w0^2)/(w0 kappa^2)] k dt0.
 1. The map has determinant 1; reflection of n carries it into its inverse (MS (35)).
 2. The phase: w dt - k.dx = w0 dt0 for all increments.
 3. On dx0 = 0: dt = (w/w0) dt0 (the temporal law).  At dt = 0: lengths along n times w0/w, across n unchanged.
 4. Two maps along one direction: the composite has equal diagonal entries exactly when (w^2 - w0^2)/kappa^2 is
    the same for both (control: ratios 1 and 4 give the entries 59/32 and 43/16).
 5. With one constant C = (w^2 - w0^2)/kappa^2, two maps along different directions (first 1, then 2):
        w' w0 = w1 w2 + C k1.k2,   k' = k1 + (r2 - 1)(n2.k1) n2 + r1 k2  (r_i = w_i/w0),   w'^2 - C |k'|^2 = w0^2,
    where k', w' are read off the first row of the inverse of the composite (the phase of the baseline process).
 6. A process with another baseline frequency under the same map has the same constant.
"""
from fractions import Fraction as F
import math, random

cnt = [0]
def ok(c, msg):
    cnt[0] += 1
    assert c, msg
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

def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def det(A):
    n = len(A)
    if n == 1: return A[0][0]
    return sum((-1) ** j * A[0][j] * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(n))
def the_map(w0, w, k):
    kap2 = sum(x * x for x in k)
    M = [[0] * 4 for _ in range(4)]
    M[0][0] = w / w0
    for i in range(3):
        M[0][i + 1] = k[i] / w0
        M[i + 1][0] = (w * w - w0 * w0) / (w0 * kap2) * k[i]
        for j in range(3):
            M[i + 1][j + 1] = (1 if i == j else 0) + (w / w0 - 1) * k[i] * k[j] / kap2
    return M
I4 = [[F(int(i == j)) for j in range(4)] for i in range(4)]
random.seed(20)
for _ in range(40):
    w0 = F(random.randint(1, 9), random.randint(1, 4)); w = w0 * F(random.randint(5, 20), 4)
    k = [F(random.randint(-6, 6), random.randint(1, 3)) for _ in range(3)]
    if k == [0, 0, 0] or w == w0: continue
    M = the_map(w0, w, k); Mi = the_map(w0, w, [-x for x in k])
    ok(det(M) == 1 and mm(M, Mi) == I4, "1: determinant and inverse by reflection")
    X0 = [F(random.randint(-5, 5)) for _ in range(4)]
    X = [sum(M[i][j] * X0[j] for j in range(4)) for i in range(4)]
    ok(w * X[0] - sum(k[i] * X[i + 1] for i in range(3)) == w0 * X0[0], "2: phase for all increments")
    okc(M[0][0] == w / w0, "3: temporal law")
    kap2 = sum(x * x for x in k)
    # at dt = 0: dt0 = -(k.dx0)/w
    dx0 = k; dt0 = -kap2 / w
    dx = [M[i + 1][0] * dt0 + sum(M[i + 1][j + 1] * dx0[j] for j in range(3)) for i in range(3)]
    ok(M[0][0] * dt0 + sum(M[0][j + 1] * dx0[j] for j in range(3)) == 0 and dx == [w0 / w * x for x in dx0], "3: contraction")
    t = [k[1], -k[0], F(0)] if (k[0], k[1]) != (0, 0) else [F(1), F(0), F(0)]
    ok([sum(M[i + 1][j + 1] * t[j] for j in range(3)) for i in range(3)] == t and sum(M[0][j + 1] * t[j] for j in range(3)) == 0, "3: across")
# 4
def col(w0, w, kap): return [[w / w0, kap / w0], [(w * w - w0 * w0) / (w0 * kap), w / w0]]
def m2(A, B): return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
A = col(F(1), F(5, 4), F(3, 4)); B = col(F(1), F(5, 4), F(3, 8)); C2 = col(F(1), F(13, 12), F(5, 12))
P = m2(B, A)
ok((P[0][0], P[1][1]) == (F(59, 32), F(43, 16)), "4: ratios 1 and 4: %s" % P)
P = m2(C2, A)
ok(P[0][0] == P[1][1] and P[0][0] * P[1][1] - P[0][1] * P[1][0] == 1, "4: one ratio: equal diagonal")
for _ in range(40):
    w0 = F(1); w1 = F(random.randint(5, 20), 4); w2 = F(random.randint(5, 20), 4); k1 = F(random.randint(1, 9), 3); k2 = F(random.randint(1, 9), 3)
    if w1 == 1 or w2 == 1: continue
    P = m2(col(w0, w2, k2), col(w0, w1, k1))
    ok((P[0][0] == P[1][1]) == ((w1 * w1 - 1) / k1 ** 2 == (w2 * w2 - 1) / k2 ** 2), "4: equal diagonal iff one ratio")
# 5, 6 floating point
def fmap(w0, w, k): return [[float(x) for x in r] for r in the_map(w0, w, k)]
def unit():
    v = [random.gauss(0, 1) for _ in range(3)]; n = math.sqrt(sum(x * x for x in v)); return [x / n for x in v]
worst = 0.0
for _ in range(300):
    C = random.uniform(0.2, 9); w0 = random.uniform(0.5, 3); r1, r2 = random.uniform(1.05, 4), random.uniform(1.05, 4)
    n1, n2 = unit(), unit()
    k1 = [w0 * math.sqrt((r1 * r1 - 1) / C) * x for x in n1]; k2 = [w0 * math.sqrt((r2 * r2 - 1) / C) * x for x in n2]
    comp = mm(fmap(w0, r2 * w0, k2), fmap(w0, r1 * w0, k1))          # first 1, then 2
    inv = mm(fmap(w0, r1 * w0, [-x for x in k1]), fmap(w0, r2 * w0, [-x for x in k2]))
    wp = w0 * inv[0][0]; kp = [-w0 * inv[0][i + 1] for i in range(3)]
    d12 = sum(a * b for a, b in zip(k1, k2)); n2k1 = sum(a * b for a, b in zip(n2, k1))
    kf = [k1[i] + (r2 - 1) * n2k1 * n2[i] + r1 * k2[i] for i in range(3)]
    e = [abs(wp * w0 - (r1 * r2 * w0 * w0 + C * d12)) / (wp * w0), max(abs(kp[i] - kf[i]) for i in range(3)) / math.sqrt(sum(x * x for x in kp)),
         abs(wp * wp - C * sum(x * x for x in kp) - w0 * w0) / (wp * wp), abs(comp[0][0] - inv[0][0])]
    worst = max(worst, max(e))
    # 6: another baseline frequency under the first map
    M = fmap(w0, r1 * w0, k1); u0 = random.uniform(0.3, 5)
    Mi = fmap(w0, r1 * w0, [-x for x in k1]); wu = u0 * Mi[0][0]; ku = [-u0 * Mi[0][i + 1] for i in range(3)]
    worst = max(worst, abs((wu * wu - u0 * u0) / sum(x * x for x in ku) - C) / C)
ok(worst < 1e-11, "5, 6: worst relative deviation %g" % worst)
print("1-3: the map in spectral entries: determinant, inverse by reflection, phase, temporal law, contraction (exact)")
print("4: composite along one direction has equal diagonal entries exactly for one ratio; control 59/32, 43/16")
print("5-6: two directions and another baseline frequency, 300 random cases, worst relative deviation %.1e" % worst)
print("checks:", cnt[0])
print("OK")
