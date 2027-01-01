"""Q06: lines of junctions, the hidden part of a cycle, conversions between charges, the equations with sources.
Topical paper on arithmetic tensor geometry, chapters 10, 11 and 12.  Standard library only.
"""
import cmath
import math
import random
from fractions import Fraction as F

random.seed(519)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def lcm(a, b):
    return a * b // math.gcd(a, b)


# ---- 1. ATG.05.C05: average a random function over the turnings of both states; which lines remain
M, bad = 240, 0
for _ in range(200):
    g, r = random.choice([1, 2, 3, 4, 5, 6, 8, 10, 12]), random.choice([1, 2, 3, 4, 6])
    f = [random.gauss(0, 1) for _ in range(M)]
    f = [sum(f[(i + k * M // g) % M] for k in range(g)) / g for i in range(M)]
    f = [sum(f[(i + k * M // r) % M] for k in range(r)) / r for i in range(M)]
    for m in range(0, 26):
        c = abs(sum(f[i] * cmath.exp(-2j * math.pi * m * i / M) for i in range(M))) / M
        bad += (c > 1e-10) and (m % lcm(g, r) != 0)
        bad += (m % lcm(g, r) == 0) and c < 1e-9
ok("200 responses with the symmetry of two states: the lines are at the multiples of both labels", bad == 0)
even = [g for g in range(2, 200, 2)]
ok("even labels compatible with lines 6 and 10: only 2; with 4 and 6: only 2; with 6: 2 and 6",
   [g for g in even if 6 % g == 0 and 10 % g == 0] == [2] and [g for g in even if 4 % g == 0 and 6 % g == 0] == [2] and [g for g in even if 6 % g == 0] == [2, 6])


# ---- 2. ATG.03.C08: the example and the bound
def val(p, m):
    k = 0
    while m % p == 0:
        m, k = m // p, k + 1
    return k


def loss(p, lam, c, w=1.0):
    return w * math.log(len(c) / sum(p ** (-lam * val(p, x) / w) for x in c))


A, B = (1, 2, 32), (1, 8, 8)
ok("the sums at the scale w: 49/32 and 40/32", sum(F(1, 2 ** val(2, x)) for x in A) == F(49, 32) and sum(F(1, 2 ** val(2, x)) for x in B) == F(40, 32))
ok("equal slopes at small scale", abs(loss(2, 1e-6, A) / 1e-6 - 2 * math.log(2)) < 1e-4 and abs(loss(2, 1e-6, B) / 1e-6 - 2 * math.log(2)) < 1e-4)
ok("vanishing ratio to the scale at large scale", loss(2, 1e6, A) / 1e6 < 1e-5 and loss(2, 1e6, B) / 1e6 < 1e-5)
grid = [10 ** (-3 + 0.1 * k) for k in range(60)]
d = [(loss(2, x, A) - loss(2, x, B)) / x for x in grid]
print("    largest difference of the losses in units of the scale: %.4f at the scale %.2f; at the scale one %.4f = log(40/49)" % (min(d), grid[d.index(min(d))], loss(2, 1, A) - loss(2, 1, B)))
ok("at the scale one the difference is log(40/49), and it keeps its sign", abs(loss(2, 1, A) - loss(2, 1, B) - math.log(40 / 49)) < 1e-12 and max(d) <= 1e-9)
bad = 0
for _ in range(200):                         # U with records A' and V with records B': products of diagonal records, U = X B^n, V = X A^n
    a, b = [2 ** random.randint(0, 4) * 3 ** random.randint(0, 2) for _ in range(3)], [2 ** random.randint(0, 4) * 3 ** random.randint(0, 2) for _ in range(3)]
    n = random.randint(1, 3)
    prim = {p: 10 ** random.uniform(-2, 2) for p in (2, 3)}
    left = sum(n * max(loss(p, s, a) - loss(p, s, b), 0) / s for p, s in prim.items())
    height = n * sum(sum(val(p, x) for x in a) / 3 * math.log(p) for p in (2, 3))     # the sum of the initial slopes of V = A^n
    bad += left > height + 1e-9
ok("200 pairs of records with the hidden parts A^n and B^n: the unbalanced losses are at most the slopes of the final part", bad == 0)

# ---- 3. ATG.04.C08: random connected networks of comparisons
bad = 0
for _ in range(300):
    n = random.randint(2, 7)
    r = {0: F(1)}
    for i in range(1, n):
        j = random.randrange(i)
        a, b = random.choice([-3, -2, -1, 1, 2, 3, 5]), random.choice([-4, -2, -1, 1, 2, 3])
        r[i] = r[j] * F(b, a)                                   # a q_i = b q_j
    D = 1
    for x in r.values():
        D = lcm(D, x.denominator)
    unit = F(1, D)
    ns = [x / unit for x in r.values()]
    bad += any(x.denominator != 1 for x in ns) or math.gcd(*[abs(int(x)) for x in ns]) != 1
    s = sum(max(0, max(-(val(p, x.numerator) - val(p, x.denominator)) for x in r.values())) * math.log(p) for p in (2, 3, 5))
    bad += abs(math.log(D) - s) > 1e-9
ok("300 networks: the unit is q0/D, no larger one exists, and log D is the sum of the deficits", bad == 0)


# ---- 4. ATG.04.C09: the free evolution on all vectors, exact linear algebra at one wave vector
def rank(rows):
    rows, r = [x for x in rows if any(x)], 0
    for c in range(72):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c] != 0:
                q = rows[i][c] / rows[r][c]
                rows[i] = [a - q * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def lin(*terms):
    v = [F(0)] * 72
    for c, k in terms:
        v[k] += F(c)
    return v


ix = lambda m, i, j, im: 18 * m + 9 * im + 3 * i + j
c, s = F(3, 5), F(4, 5)
R = [[c, -s, 0], [s, c, 0], [0, 0, 1]]
fl, par, p, q = [1, -1, -1], [1, -1, -1, 1], F(2), F(3)
eq = []
for m in range(4):
    for i in range(3):
        for j in range(3):
            for im in (0, 1):
                eq.append(lin(*[(R[k][j], ix(m, i, k, im)) for k in range(3)], *[(-R[i][k], ix(m, k, j, im)) for k in range(3)]))
                eq.append(lin((fl[i] * fl[j] - par[m], ix(m, i, j, im))))
                eq.append(lin((fl[i] * fl[j] - (1 if im == 0 else -1), ix(m, i, j, im))))
for i in range(3):
    for j in range(3):
        for im, sg in ((0, 1), (1, -1)):
            eq.append(lin((1, ix(0, i, j, im)), (sg, ix(0, j, i, im))))
            eq.append(lin((1, ix(3, i, j, im)), (sg, ix(3, j, i, im))))
            eq.append(lin((p, ix(1, i, j, im)), (q * sg, ix(2, j, i, im))))
free = 72 - rank(eq)
trans = 72 - rank(eq + [lin((1, ix(1, 0, 1, 1)))])
ok("fields with a part along the wave vector: one real coefficient remains, that of the two curls", free == 1 and trans == 0)
print("%d checks passed" % N_OK)
