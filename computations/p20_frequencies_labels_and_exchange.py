#!/usr/bin/env python3
"""P20: frequencies in repeated preparation, labels that are not eigenvalues of a vector, and the sector of
exchange.  Standard library only.
 1. N copies of one state, an outcome of weight p in each.  Exact rationals: the weighted mean of
    (k/N - p)^2 over the number k of copies with the outcome is p (1 - p)/N.  With vectors, for three copies of
    a state of two components: the squared norm of (F - p) applied to the product is p (1 - p)/3, F the mean of
    the three projections.  The weight of the part with a frequency further than delta from p is at most
    p (1 - p)/(N delta^2) and falls with N.  Control: for a state that is not a product the squared norm is
    not p (1 - p)/N.
 2. A label with continuous values: multiplication by the place on a grid of spacing h.  No single label
    keeps a weight as h falls, the weights of an interval tend to the integral, and they add up to one.
    A mixed case: multiplication by the smaller of the place and nought; the label nought has the weight of
    the half-line, every other single label none.
 3. Exact rationals, three objects with three states each: the vectors that every exchange of two objects
    multiplies by a number.  Of the eight choices of signs only all plus (dimension 10) and all minus
    (dimension 1) have such vectors; with two states each, only all plus (dimension 4).
"""
import math, random, itertools
from fractions import Fraction as F
random.seed(420)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
for N in (1, 2, 5, 12, 40):
    for p in (F(1, 2), F(1, 3), F(7, 10)):
        q = 1 - p
        ok(sum(math.comb(N, k) * p ** k * q ** (N - k) * (F(k, N) - p) ** 2 for k in range(N + 1)) == p * q / N, "1 the mean square deviation of the frequency (exact)")
a, b = complex(0.6, 0.2), complex(-0.3, 0.7); nrm = math.sqrt(abs(a) ** 2 + abs(b) ** 2); psi = [a / nrm, b / nrm]; p = abs(psi[0]) ** 2
prod = {s: psi[s[0]] * psi[s[1]] * psi[s[2]] for s in itertools.product((0, 1), repeat=3)}
dev = lambda vec: sum(abs((sum(1 for x in s if x == 0) / 3 - p) * v) ** 2 for s, v in vec.items())
ok(abs(dev(prod) - p * (1 - p) / 3) < 1e-14, "1 with vectors, three copies")
ghz = {s: 0j for s in prod}; ghz[(0, 0, 0)] = math.sqrt(p); ghz[(1, 1, 1)] = math.sqrt(1 - p)
ok(abs(dev(ghz) - p * (1 - p)) < 1e-14 and abs(dev(ghz) - p * (1 - p) / 3) > 0.05, "1 control: a state that is not a product")
two = {s: psi[s[0]] * psi[s[1]] * (-1 if s == (1, 1) else 1) for s in itertools.product((0, 1), repeat=2)}
dev2 = sum(abs((sum(1 for x in s if x == 0) / 2 - p) * v) ** 2 for s, v in two.items())
ok(abs(two[(0, 0)] * two[(1, 1)] - two[(0, 1)] * two[(1, 0)]) > 0.05 and abs(dev2 - p * (1 - p) / 2) < 1e-14, "1 a state that is not a product can have the same value: the product is sufficient, not necessary")
pp, delta, prev = 0.3, 0.05, 2.0
for N in (100, 400, 1600):
    lw = [math.lgamma(N + 1) - math.lgamma(k + 1) - math.lgamma(N - k + 1) + k * math.log(pp) + (N - k) * math.log(1 - pp) for k in range(N + 1)]
    tail = sum(math.exp(x) for k, x in enumerate(lw) if abs(k / N - pp) > delta)
    ok(tail <= pp * (1 - pp) / (N * delta * delta) and tail < prev, "1 the weight of the part with a wrong frequency is bounded and falls"); prev = tail
ok(prev < 1e-4, "1 for 1600 copies it is small")
f = lambda x: math.exp(-(x - 0.3) ** 2 / 2) / math.pi ** 0.25
exact = 0.5 * (math.erf(1.0 - 0.3) - math.erf(-0.5 - 0.3)); prevmax = 1.0
for h in (0.2, 0.05, 0.0125):
    xs = [(-8 + h * (i + 0.5)) for i in range(int(16 / h))]; w = [f(x) ** 2 * h for x in xs]
    ok(abs(sum(w) - 1) < 1e-9, "2 the weights add up to one")
    ok(max(w) < prevmax and max(w) < 0.6 * h + 1e-12, "2 no single label keeps a weight"); prevmax = max(w)
    part = sum(v for x, v in zip(xs, w) if -0.5 < x < 1.0)
    ok(abs(part - exact) < 2 * h, "2 the weight of an interval tends to the integral")
    lab = {}
    for x, v in zip(xs, w): lab[min(x, 0.0)] = lab.get(min(x, 0.0), 0.0) + v
    ok(abs(lab[0.0] - 0.5 * (1 + math.erf(0.3))) < 2 * h, "2 mixed: the label nought has the weight of the half-line")
    ok(max(v for k, v in lab.items() if k != 0.0) < 0.6 * h + 1e-12, "2 mixed: every other single label has none in the limit")
def rank(rows, m):
    rows = [r[:] for r in rows]; rk = 0
    for c in range(m):
        pv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if pv is None: continue
        rows[rk], rows[pv] = rows[pv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                fct = rows[i][c] / rows[rk][c]; rows[i] = [x - fct * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
def joint_dim(d, signs):
    basis = list(itertools.product(range(d), repeat=3)); pos = {s: i for i, s in enumerate(basis)}; m = len(basis); rows = []
    for (i, j), c in zip(((0, 1), (0, 2), (1, 2)), signs):
        for s in basis:
            t = list(s); t[i], t[j] = t[j], t[i]; r = [F(0)] * m; r[pos[tuple(t)]] += 1; r[pos[s]] -= c; rows.append(r)
    return m - rank(rows, m)
for signs in itertools.product((1, -1), repeat=3):
    d3 = joint_dim(3, signs); d2 = joint_dim(2, signs)
    if signs == (1, 1, 1): ok(d3 == 10 and d2 == 4, "3 all plus: the symmetric vectors")
    elif signs == (-1, -1, -1): ok(d3 == 1 and d2 == 0, "3 all minus: the antisymmetric vectors")
    else: ok(d3 == 0 and d2 == 0, "3 mixed signs: no vector")
print("checks:", cnt[0])
print("OK")
