#!/usr/bin/env python3
"""P03: the trace partition function of the mode models.  Standard library only.
 1. Two modes, energies e1 n + e2 m + g n m: the partial sums over occupations up to N converge (the tail beyond
    N is below the geometric bound), Z <= Z at g = 0 = 1/((1-r1)(1-r2)), with equality at g = 0.
 2. U = -d ln Z / d beta equals the mean energy, and -dU/d beta equals the variance of the energy (differences
    against sums); control: the derivative of ln Z at g = 0 is not U at g > 0.
 3. One mode: -d ln Z / dx = 1/(e^x - 1), and the variance of the occupation is <N>(1 + <N>).
 4. A particle on a line of length L with periodic modes k = 2 pi j / L and energy eps + kappa k^2: the sum over
    modes is finite for every L, grows in proportion to L, and Z_1(L)/L tends to (1/2pi) int exp(-beta(eps +
    kappa k^2)) dk = exp(-beta eps) / sqrt(4 pi beta kappa): on the whole line the trace does not exist, the
    density of it does.
 5. Free bosons in finitely many modes with a positive lowest energy: the many-body partition function is the
    product of the one-mode ones (checked against the sum over occupations for three modes).
"""
import math, random, itertools
random.seed(403)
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

def Z2(e1, e2, g, b, N=140): return sum(math.exp(-b * (e1 * n + e2 * m + g * n * m)) for n in range(N) for m in range(N))
def mom(e1, e2, g, b, k, N=140): return sum((e1 * n + e2 * m + g * n * m) ** k * math.exp(-b * (e1 * n + e2 * m + g * n * m)) for n in range(N) for m in range(N))
for _ in range(6):
    e1, e2, g, b = random.uniform(0.3, 2), random.uniform(0.3, 2), random.uniform(0, 2), random.uniform(0.5, 2)
    r1, r2 = math.exp(-b * e1), math.exp(-b * e2); free = 1 / ((1 - r1) * (1 - r2))
    z = Z2(e1, e2, g, b)
    ok(z <= free + 1e-12, "1 below the partition function without coupling")
    ok(abs(Z2(e1, e2, 0.0, b) - free) < 1e-9 * free, "1 equality without coupling")
    tail = z - Z2(e1, e2, g, b, N=6)
    ok(0 < tail < r1 ** 6 * free + r2 ** 6 * free, "1 the tail beyond six quanta is positive and below the geometric bound")
    h = 1e-5
    U = mom(e1, e2, g, b, 1) / z
    dlnZ = (math.log(Z2(e1, e2, g, b + h)) - math.log(Z2(e1, e2, g, b - h))) / (2 * h)
    ok(abs(-dlnZ - U) < 1e-6 * (1 + U), "2 U = -d ln Z / d beta")
    Uh = lambda bb: mom(e1, e2, g, bb, 1) / Z2(e1, e2, g, bb)
    var = mom(e1, e2, g, b, 2) / z - U * U
    ok(abs(-(Uh(b + h) - Uh(b - h)) / (2 * h) - var) < 1e-5 * (1 + var), "2 -dU/d beta = variance")
    if g > 0.2:
        d0 = (math.log(Z2(e1, e2, 0.0, b + h)) - math.log(Z2(e1, e2, 0.0, b - h))) / (2 * h)
        ok(abs(-d0 - U) > 1e-6, "2 control: the uncoupled derivative is not U")
for x in (0.1, 0.7, 2.0, 5.0):
    lnZ = lambda y: -math.log(1 - math.exp(-y)); h = 1e-6
    Nmean = -(lnZ(x + h) - lnZ(x - h)) / (2 * h)
    ok(abs(Nmean - 1 / (math.exp(x) - 1)) < 1e-6 * (1 + Nmean), "3 mean occupation")
    r = math.exp(-x); p = [(1 - r) * r ** n for n in range(4000)]
    m1 = sum(n * q for n, q in enumerate(p)); m2 = sum(n * n * q for n, q in enumerate(p))
    ok(abs((m2 - m1 * m1) - m1 * (1 + m1)) < 1e-6 * (1 + m1 * m1), "3 variance of the occupation")
beta, eps, kap = 0.8, 0.3, 0.5
target = math.exp(-beta * eps) / math.sqrt(4 * math.pi * beta * kap)
prev = None
for L in (20.0, 80.0, 320.0):
    J = int(40 * L)
    z1 = sum(math.exp(-beta * (eps + kap * (2 * math.pi * j / L) ** 2)) for j in range(-J, J + 1))
    okc(math.isfinite(z1), "4 finite on a box")
    ok(abs(z1 / L - target) < 1e-6 * target + 1e-9, "4 the density of the trace tends to the integral")
    ok(prev is None or z1 > 3.9 * prev, "4 the trace grows in proportion to the length: no trace on the whole line")
    prev = z1
# free bosons on the line: the logarithm of the grand function has a density, the two-particle trace has not
dens = []; z2 = []
for L in (20.0, 80.0, 320.0):
    J = int(12 * L); ks = [2 * math.pi * j / L for j in range(-J, J + 1)]
    x = [math.exp(-beta * (eps + kap * k * k)) for k in ks]
    dens.append(-sum(math.log(1 - xi) for xi in x) / L)
    s1 = sum(x); s2 = sum(xi * xi for xi in x); z2.append((s1 * s1 + s2) / 2)
ok(abs(dens[0] - dens[2]) < 1e-6 and abs(dens[1] - dens[2]) < 1e-8, "4 the density of ln Xi for free bosons")
ok(z2[1] / 80.0 > 3 * z2[0] / 20.0 and z2[2] / 320.0 > 3 * z2[1] / 80.0, "4 control: the two-particle trace per length keeps growing")
es = [0.4, 0.9, 1.3]; b = 1.1
prod = math.prod(1 / (1 - math.exp(-b * e)) for e in es)
direct = sum(math.exp(-b * sum(e * n for e, n in zip(es, occ))) for occ in itertools.product(range(60), repeat=3))
ok(abs(prod - direct) < 1e-9 * prod, "5 free bosons: the product over modes")
print("checks:", cnt[0])
print("OK")
