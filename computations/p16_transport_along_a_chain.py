#!/usr/bin/env python3
"""P16: transport in space in a model of hopping quanta.  Standard library only.
 1. A lattice in three dimensions, N layers between two reservoir layers, periodic across; independent quanta hop
    to each neighbouring site at the rate k.  The mean occupations obey n' = k (sum over neighbours - 6 n).
    From a random start they relax to the profile that is of first degree along the line between the reservoirs
    and uniform across; the current through every layer is k (nL - nR)/(N + 1) per site of the layer.
 2. For N = 4, 8, 16 (a chain, which is the same profile) the stationary current times (N + 1) is the same number:
    the current is inversely proportional to the length; it is proportional to nL - nR, and nought at equal
    occupations.  Controls: with unequal rates to the right and to the left (detailed balance for tilted
    weights r^j) the current at equal occupations n is (kr - kl) n, and it is nought when the occupations are
    in the ratio of those weights.
 3. Spreading on a lattice without reservoirs: from one occupied site the mean square distance grows as 6 k t in
    three dimensions (2 k t along each axis); weights below 1e-14 are dropped, hence the tolerance.
 4. Along a run from a start that is not stationary, the total number changes by the integrated currents through the
    two ends (an identity of the equation; it tests the bookkeeping of the run).
 5. The slowest decay of a deviation on a chain is at the rate 2 k (1 - cos(pi/(N+1))) (measured on a run).
 6. Exact rationals: the stationary equations of lattices of 2x2x2 and 3x2x2 inner sites are solved; the solution
    is the profile of first degree along the line, uniform across, with no assumption of uniformity.
 7. A temperature that varies in space.  Sites of two levels (gap one); neighbours exchange their states at the
    rate k; the two end sites are in contact with reservoirs at beta_L, beta_R (upward rate k m, downward
    k (1 - m), m = 1/(exp(beta) + 1): detailed balance at each beta).  The full equation on all 2^N
    configurations is solved exactly in rationals for N = 2, 3: the mean excitation is of first degree along
    the chain, the current of energy is k (m_L - m_R)/(N + 1), nought at equal temperatures, from the hotter to
    the colder; and the sites are correlated (so this is not the model of independent quanta).
 8. Response to a force F: sites of energy -F s j (spacing s), rates k exp(+-beta F s / 2) in detailed balance at
    beta.  The drift at uniform occupation n is 2 k n sinh(beta F s/2); for one carrier on an open line the rate of its
    mean place per unit force and half the rate of its mean square distance are measured separately: their ratio
    is the beta of the rates, for a symmetric and a one-sided split and for two values of beta; no current flows
    when the occupations are in the ratio of the Gibbs weights.
"""
import math, random, itertools
from fractions import Fraction as Fr
random.seed(416)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
k = 0.9
def relax3(N, nL, nR, W=3, steps=6000, dt=0.02):
    n = [[[random.random() for _ in range(W)] for _ in range(W)] for _ in range(N)]
    def lay(i): return None if 0 <= i < N else (nL if i < 0 else nR)
    for _ in range(steps):
        new = [[[0.0] * W for _ in range(W)] for _ in range(N)]
        for i in range(N):
            for y in range(W):
                for z in range(W):
                    s = n[i][(y + 1) % W][z] + n[i][(y - 1) % W][z] + n[i][y][(z + 1) % W] + n[i][y][(z - 1) % W]
                    s += (n[i - 1][y][z] if i > 0 else nL) + (n[i + 1][y][z] if i < N - 1 else nR)
                    new[i][y][z] = n[i][y][z] + dt * k * (s - 6 * n[i][y][z])
        n = new
    return n
N, nL, nR = 5, 2.0, 0.5; n = relax3(N, nL, nR)
for i in range(N):
    for y in range(3):
        for z in range(3):
            ok(abs(n[i][y][z] - (nL + (nR - nL) * (i + 1) / (N + 1))) < 1e-9, "1 the stationary profile is of first degree along the line and uniform across")
cur = [k * ((nL if i == 0 else n[i - 1][0][0]) - (n[i][0][0] if i < N else nR)) for i in range(N + 1)]
ok(all(abs(c - k * (nL - nR) / (N + 1)) < 1e-9 for c in cur), "1 the current through every layer is k (nL - nR)/(N + 1)")
def chain(N, nL, nR, kr=k, kl=k, steps=40000, dt=0.02):
    n = [random.random() for _ in range(N)]
    for _ in range(steps):
        ext = [nL] + n + [nR]
        n = [ext[j] + dt * (kr * ext[j - 1] + kl * ext[j + 1] - (kr + kl) * ext[j]) for j in range(1, N + 1)]
    ext = [nL] + n + [nR]; return [kr * ext[j] - kl * ext[j + 1] for j in range(N + 1)]
prods = []
for N in (4, 8, 16):
    c = chain(N, 2.0, 0.5); ok(max(c) - min(c) < 1e-9, "2 the stationary current is the same on every link"); prods.append(c[0] * (N + 1))
ok(max(prods) - min(prods) < 1e-8 and abs(prods[0] - k * 1.5) < 1e-8, "2 the current is inversely proportional to the length")
ok(abs(chain(8, 3.0, 0.5)[0] / chain(8, 2.0, 0.5)[0] - 2.5 / 1.5) < 1e-8, "2 and proportional to the difference of the occupations")
ok(abs(chain(8, 1.3, 1.3)[0]) < 1e-10, "2 no current at equal occupations")
ok(abs(chain(8, 1.3, 1.3, kr=1.2, kl=0.6)[0] - (1.2 - 0.6) * 1.3) < 1e-8, "2 control: unequal rates give the current (kr - kl) n at equal occupations")
ok(abs(chain(4, 0.02, 0.02 * 2.0 ** 5, kr=1.2, kl=0.6, steps=80000)[0]) < 1e-9, "2 control: no current when the occupations are in the ratio of the tilted weights")
# 3 spreading
p = {(0, 0, 0): 1.0}; dt = 0.01; T = 2.0
for _ in range(int(T / dt)):
    new = {}
    for (x, y, z), v in p.items():
        if v < 1e-14: continue
        new[(x, y, z)] = new.get((x, y, z), 0.0) + v * (1 - 6 * k * dt)
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            q = (x + d[0], y + d[1], z + d[2]); new[q] = new.get(q, 0.0) + v * k * dt
    p = new
msd = sum(v * (x * x + y * y + z * z) for (x, y, z), v in p.items()); tot = sum(p.values())
ok(abs(tot - 1) < 1e-6 and abs(msd - 6 * k * T) < 1e-5, "3 the mean square distance is 6 k t")
ok(abs(sum(v * x * x for (x, y, z), v in p.items()) - 2 * k * T) < 1e-5, "3 and 2 k t along each axis")
# 4 the number along a run
N = 6; n = [random.random() for _ in range(N)]; nL, nR = 1.7, 0.4; dt = 1e-3; tot0 = sum(n); flow = 0.0
for _ in range(2000):
    ext = [nL] + n + [nR]; flow += dt * (k * (nL - n[0]) - k * (n[-1] - nR))
    n = [ext[j] + dt * k * (ext[j - 1] - 2 * ext[j] + ext[j + 1]) for j in range(1, N + 1)]
ok(abs(sum(n) - tot0 - flow) < 1e-10 and abs(flow) > 0.1, "4 the number changes by the integrated currents through the ends")
# 5 the slowest decay
for N in (4, 8):
    d = [math.sin(math.pi * (j + 1) / (N + 1)) + 0.3 * random.random() for j in range(N)]; dt = 2e-3
    def step(d): ext = [0.0] + d + [0.0]; return [ext[j] + dt * k * (ext[j - 1] - 2 * ext[j] + ext[j + 1]) for j in range(1, N + 1)]
    for _ in range(int(60 / dt)): d = step(d)
    n1 = math.sqrt(sum(x * x for x in d)); steps = int(5 / dt)
    for _ in range(steps): d = step(d)
    n2 = math.sqrt(sum(x * x for x in d)); rate = -math.log(n2 / n1) / (steps * dt)
    ok(abs(rate / (2 * k * (1 - math.cos(math.pi / (N + 1)))) - 1) < 5e-3, "5 the slowest rate of decay on a chain")
# 6 exact stationary solution on small lattices
def solve(Mx, b):
    nn = len(b); A = [Mx[i][:] + [b[i]] for i in range(nn)]
    for c in range(nn):
        pv = next(r for r in range(c, nn) if A[r][c] != 0); A[c], A[pv] = A[pv], A[c]
        f = A[c][c]; A[c] = [v / f for v in A[c]]
        for r in range(nn):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [v - f * w for v, w in zip(A[r], A[c])]
    return [A[i][nn] for i in range(nn)]
for (Nx, W) in ((2, 2), (3, 2)):
    sites = [(i, y, z) for i in range(Nx) for y in range(W) for z in range(W)]; idx = {q: a for a, q in enumerate(sites)}
    nLq, nRq = Fr(2), Fr(1, 2); Mx = [[Fr(0)] * len(sites) for _ in sites]; b = [Fr(0)] * len(sites)
    for (i, y, z), a in idx.items():
        for q in ((i - 1, y, z), (i + 1, y, z), (i, (y + 1) % W, z), (i, (y - 1) % W, z), (i, y, (z + 1) % W), (i, y, (z - 1) % W)):
            Mx[a][a] -= 1
            if q[0] < 0: b[a] -= nLq
            elif q[0] >= Nx: b[a] -= nRq
            else: Mx[a][idx[q]] += 1
    sol = solve(Mx, b)
    ok(all(sol[idx[(i, y, z)]] == nLq + (nRq - nLq) * Fr(i + 1, Nx + 1) for (i, y, z) in sites), "6 the exact stationary solution is of first degree along the line and uniform across")
# 7 a temperature that varies in space
def thermal_chain(N, mL, mR, kk=Fr(1)):
    confs = list(itertools.product((0, 1), repeat=N)); idx = {c: a for a, c in enumerate(confs)}; G = [[Fr(0)] * len(confs) for _ in confs]
    def add(c_from, c_to, r):
        if r == 0: return
        G[idx[c_to]][idx[c_from]] += r; G[idx[c_from]][idx[c_from]] -= r
    for c in confs:
        for j in range(N - 1):
            if c[j] != c[j + 1]:
                d = list(c); d[j], d[j + 1] = c[j + 1], c[j]; add(c, tuple(d), kk)
        for site, m in ((0, mL), (N - 1, mR)):
            d = list(c); d[site] = 1 - c[site]; add(c, tuple(d), kk * (m if c[site] == 0 else 1 - m))
    A = [G[i][:] for i in range(len(confs))]; A[-1] = [Fr(1)] * len(confs); b = [Fr(0)] * (len(confs) - 1) + [Fr(1)]
    P = solve(A, b); means = [sum(P[idx[c]] * c[j] for c in confs) for j in range(N)]
    corr = sum(P[idx[c]] * c[0] * c[-1] for c in confs) - means[0] * means[-1]
    return means, corr
for N in (2, 3):
    mL, mR = Fr(1, 3), Fr(1, 5); means, corr = thermal_chain(N, mL, mR)
    ok(all(means[j] == mL + (mR - mL) * Fr(j + 1, N + 1) for j in range(N)), "7 the mean excitation is of first degree along the chain (exact)")
    cur = [(mL - means[0])] + [means[j] - means[j + 1] for j in range(N - 1)] + [means[-1] - mR]
    ok(all(c == (mL - mR) / (N + 1) for c in cur) and cur[0] > 0, "7 the current of energy is k (m_L - m_R)/(N + 1), from the hotter to the colder (exact)")
    ok(corr != 0, "7 the sites are correlated")
    me, ce = thermal_chain(N, Fr(1, 4), Fr(1, 4))
    ok(all(v == Fr(1, 4) for v in me) and ce == 0, "7 at equal temperatures: no current, the product of Gibbs weights")
# 8 response to a force: tilted rates in detailed balance at beta for the energies -F s j
beta_, sp = 1.4, 0.5
def drift(F, nn=1.0, N=6):
    kr, kl = k * math.exp(beta_ * F * sp / 2), k * math.exp(-beta_ * F * sp / 2)
    return chain(N, nn, nn, kr=kr, kl=kl, steps=20000)[0]
for F in (0.3, -0.2):
    ok(abs(drift(F) - 2 * k * math.sinh(beta_ * F * sp / 2)) < 1e-8, "8 the drift at uniform occupation is 2 k n sinh(beta F s / 2)")
def one_carrier(kr, kl, T=1.0, dt=2e-3, half=510):
    """one carrier on an open line: the rate of its mean place and of its mean square distance about the mean"""
    p = [0.0] * (2 * half + 1); p[half] = 1.0
    def mom(p):
        m1 = sum(v * (j - half) * sp for j, v in enumerate(p)); return m1, sum(v * ((j - half) * sp - m1) ** 2 for j, v in enumerate(p))
    for _ in range(int(T / dt)):
        q = [0.0] * len(p)
        for j, v in enumerate(p):
            if v == 0.0: continue
            q[j] += v * (1 - (kr + kl) * dt); q[j + 1] += v * kr * dt; q[j - 1] += v * kl * dt
        p = q
    m1, m2 = mom(p); return m1 / T, m2 / T
D_meas = one_carrier(k, k)[1] / 2
ok(abs(D_meas - k * sp * sp) < 1e-3 * k * sp * sp, "8 half the rate of the mean square distance without force is k s^2")
hF = 1e-3
for name, split in (("symmetric", lambda F, b: (k * math.exp(b * F * sp / 2), k * math.exp(-b * F * sp / 2))), ("one-sided", lambda F, b: (k * math.exp(b * F * sp), k))):
    for b in (beta_, 0.6):
        vp = one_carrier(*split(hF, b))[0]; vm = one_carrier(*split(-hF, b))[0]; mob = (vp - vm) / (2 * hF)
        ok(abs(mob / D_meas - b) < 2e-3 * b, "8 the measured mobility over the measured coefficient of diffusion is the beta of the rates, " + name)
F = 0.4; r = math.exp(beta_ * F * sp)
ok(abs(chain(4, 0.02, 0.02 * r ** 5, kr=k * math.exp(beta_ * F * sp / 2), kl=k * math.exp(-beta_ * F * sp / 2), steps=80000)[0]) < 1e-9, "8 no current when the occupations are in the ratio of the Gibbs weights of the tilted energies")
print("checks:", cnt[0])
print("OK")
