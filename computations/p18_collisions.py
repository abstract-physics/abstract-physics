#!/usr/bin/env python3
"""P18: an equation with collisions.  Standard library only.
Carriers with a label a in a finite set; each label has a momentum (two components, each -1, 0 or 1) and an
energy (half the squared momentum).  A collision takes two carriers with labels a, b into c, d; its rate is
symmetric, w(ab -> cd) = w(cd -> ab) = w(ba -> dc), and it is nought unless momentum and energy are kept.  For
the mean occupations: df_a/dt = sum over b, c, d of w(ab -> cd) (f_c f_d - f_a f_b).
 1. Exact rationals: the collisions of the model, and the functions of the label whose sum is kept in every
    collision: they are the combinations of one, the two momenta and the energy, and no others.
 2. Number, momentum and energy are kept by the equation; the sum of f log f does not rise along the
    solution; control: with rates that are not symmetric it rises in some case.
 3. The solution tends to occupations whose logarithm is a combination of the kept functions; two beginnings
    with the same number, momentum and energy end at the same occupations; such occupations are stationary
    exactly, and occupations whose logarithm is not of that form are not.
 4. Scaling: with all rates doubled the solution runs twice as fast; with all occupations doubled it runs
    twice as fast and is doubled.
 5. In space, on a ring of sites: a carrier with label a hops along the first axis in the direction of its
    momentum at the rate k times its size, and collisions act at each site.  Number, momentum and energy summed
    over the ring are kept, the sum of f log f over the ring does not rise, and the end is the same at every
    site, with the logarithm a combination of the kept functions.
 6. A coefficient of diffusion from the rate of collisions: a carrier with a label of two values hops to the
    right at the rate k in one and to the left in the other, and collisions reverse the label at the rate nu.
    Half the late rate of its mean square distance is k s^2/2 + k^2 s^2/(2 nu).
 7. Transport of momentum between layers: a row of sites between two reservoirs whose occupations are of the
    equilibrium form with opposite terms in the second momentum; hopping along the first axis and collisions
    as in part 5.  In the stationary state the flow of the second momentum is the same across every link; for
    small differences it is proportional to the difference of the mean second momentum per carrier of
    neighbouring inner sites, with a coefficient that is the same on every inner link and for two lengths
    (smaller at the links to the reservoirs); the flow falls with the length; over four rates of collision
    the coefficient is a constant part plus a part inversely proportional to the rate.
"""
import math, random, itertools
from fractions import Fraction as F
random.seed(418)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
S = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)]; n = len(S); idx = {s: i for i, s in enumerate(S)}
en = [F(s[0] ** 2 + s[1] ** 2, 2) for s in S]
orbit = {}; col = []
for a in S:
    for b in S:
        for c in S:
            d = (a[0] + b[0] - c[0], a[1] + b[1] - c[1])
            if d in idx and en[idx[a]] + en[idx[b]] == en[idx[c]] + en[idx[d]] and {a, b} != {c, d}:
                A, B, C, D = idx[a], idx[b], idx[c], idx[d]
                key = tuple(sorted([tuple(sorted((A, B))), tuple(sorted((C, D)))]))
                orbit.setdefault(key, random.uniform(0.5, 1.5)); col.append((A, B, C, D, key))
ok(len(col) == 80 and len(orbit) == 10, "1 the collisions of the model")
def rank(rows, m):
    rows = [r[:] for r in rows]; rk = 0
    for c in range(m):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                f = rows[i][c] / rows[rk][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
rows = []
for (ab, cd) in orbit:
    r = [F(0)] * n; r[ab[0]] += 1; r[ab[1]] += 1; r[cd[0]] -= 1; r[cd[1]] -= 1; rows.append(r)
kept = [[F(1)] * n, [F(s[0]) for s in S], [F(s[1]) for s in S], en]
ok(n - rank(rows, n) == 4 and rank(kept, n) == 4, "1 four independent kept functions and no others")
ok(all(sum(r[i] * k[i] for i in range(n)) == 0 for r in rows for k in kept), "1 one, the momenta and the energy are kept in every collision")
keptf = [[float(x) for x in k] for k in kept]
def rhs(f, w=None, scale=1.0):
    out = [0.0] * n
    for A, B, C, D, key in col:
        out[A] += scale * (orbit[key] if w is None else w[(A, B, C, D)]) * (f[C] * f[D] - f[A] * f[B])
    return out
def step(f, dt, **kw):
    k1 = rhs(f, **kw); k2 = rhs([x + dt / 2 * y for x, y in zip(f, k1)], **kw)
    k3 = rhs([x + dt / 2 * y for x, y in zip(f, k2)], **kw); k4 = rhs([x + dt * y for x, y in zip(f, k3)], **kw)
    return [x + dt / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(f, k1, k2, k3, k4)]
H = lambda f: sum(x * math.log(x) for x in f)
tot = lambda f: [sum(k[i] * f[i] for i in range(n)) for k in keptf]
def solve(v, m):
    """Gauss for a small system"""
    m = [r[:] + [b] for r, b in zip(m, v)]; N = len(m)
    for c in range(N):
        p = max(range(c, N), key=lambda i: abs(m[i][c])); m[c], m[p] = m[p], m[c]
        for i in range(N):
            if i != c:
                f = m[i][c] / m[c][c]; m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return [m[i][N] / m[i][i] for i in range(N)]
def residual(f):
    """distance of log f from the combinations of the kept functions (least squares)"""
    y = [math.log(x) for x in f]
    G = [[sum(a[i] * b[i] for i in range(n)) for b in keptf] for a in keptf]
    c = solve([sum(a[i] * y[i] for i in range(n)) for a in keptf], G)
    return max(abs(y[i] - sum(c[j] * keptf[j][i] for j in range(4))) for i in range(n))
def run(f, T, dt=0.01, **kw):
    for _ in range(int(round(T / dt))): f = step(f, dt, **kw)
    return f
ends = []
for trial in range(3):
    f = [random.uniform(0.2, 1.5) for _ in range(n)]; t0 = tot(f); h = H(f); r0 = residual(f)
    for _ in range(12):
        f = run(f, 0.5); h2 = H(f)
        ok(h2 <= h + 1e-12, "2 the sum of f log f does not rise"); h = h2
        ok(max(abs(x - y) for x, y in zip(tot(f), t0)) < 1e-9, "2 number, momentum and energy are kept")
    f = run(f, 30.0, dt=0.02)
    ok(r0 > 0.1 and residual(f) < 1e-6, "3 the end: the logarithm is a combination of the kept functions")
    ok(max(abs(x) for x in rhs(f)) < 1e-7, "3 the end is stationary")
f = [random.uniform(0.2, 1.5) for _ in range(n)]
g = f[:]; i1, i2, i3, i4 = idx[(1, 0)], idx[(-1, 0)], idx[(0, 1)], idx[(0, -1)]
g[i1] += 0.1; g[i2] += 0.1; g[i3] -= 0.1; g[i4] -= 0.1
ok(max(abs(x - y) for x, y in zip(tot(f), tot(g))) < 1e-12 and max(abs(x - y) for x, y in zip(f, g)) > 0.05, "3 two beginnings with the same kept totals")
fe = run(f, 40.0, dt=0.02); ge = run(g, 40.0, dt=0.02)
ok(max(abs(x - y) for x, y in zip(fe, ge)) < 1e-6, "3 they end at the same occupations")
for _ in range(10):
    c = [random.uniform(-0.5, 0.5) for _ in range(4)]
    f = [math.exp(sum(c[j] * keptf[j][i] for j in range(4))) for i in range(n)]
    ok(max(abs(x) for x in rhs(f)) < 1e-13, "3 occupations of that form are stationary")
    f[idx[(1, 1)]] *= 1.2
    ok(max(abs(x) for x in rhs(f)) > 1e-3, "3 control: other occupations are not")
rose = 0
for trial in range(30):
    w = {(A, B, C, D): random.uniform(0.1, 2.0) for A, B, C, D, _ in col}
    def unsym(f):
        d = [0.0] * n
        for A, B, C, D, _ in col: d[A] += w[(C, D, A, B)] * f[C] * f[D] - w[(A, B, C, D)] * f[A] * f[B]
        return d
    r = unsym([1.0] * n); f = [1 + 0.02 * x for x in r]; d = unsym(f)
    ok(abs(sum(d)) < 1e-12, "2 control: the number is still kept")
    if sum(d[i] * (math.log(f[i]) + 1) for i in range(n)) > 0: rose += 1
ok(rose == 30, "2 control: with rates that are not symmetric the sum of f log f rises (from occupations a little off the uniform ones, in every one of thirty sets of rates)")
f0 = [random.uniform(0.2, 1.5) for _ in range(n)]
a = run(f0, 0.6, dt=0.005); b = run(f0, 0.3, dt=0.0025, scale=2.0)
ok(max(abs(x - y) for x, y in zip(a, b)) < 1e-10, "4 with the rates doubled the solution runs twice as fast")
b = run([2 * x for x in f0], 0.3, dt=0.0025)
ok(max(abs(2 * x - y) for x, y in zip(a, b)) < 1e-10, "4 with the occupations doubled it runs twice as fast and is doubled")
M = 4; kh = 0.8
def rhs_ring(f):
    out = []
    for x in range(M):
        o = rhs(f[x])
        for i, s in enumerate(S):
            if s[0] != 0: o[i] += kh * abs(s[0]) * (f[(x - s[0]) % M][i] - f[x][i])
        out.append(o)
    return out
def step_ring(f, dt):
    add = lambda f, k, c: [[x + c * y for x, y in zip(fx, kx)] for fx, kx in zip(f, k)]
    k1 = rhs_ring(f); k2 = rhs_ring(add(f, k1, dt / 2)); k3 = rhs_ring(add(f, k2, dt / 2)); k4 = rhs_ring(add(f, k3, dt))
    return [[x + dt / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(*r)] for r in zip(f, k1, k2, k3, k4)]
f = [[random.uniform(0.2, 1.5) for _ in range(n)] for _ in range(M)]
tr = lambda f: [sum(t) for t in zip(*[tot(fx) for fx in f])]; Hr = lambda f: sum(H(fx) for fx in f)
t0 = tr(f); h = Hr(f)
for _ in range(10):
    for _ in range(40): f = step_ring(f, 0.01)
    h2 = Hr(f); ok(h2 <= h + 1e-12, "5 on the ring the sum of f log f does not rise"); h = h2
    ok(max(abs(x - y) for x, y in zip(tr(f), t0)) < 1e-9, "5 the totals over the ring are kept")
for _ in range(4500): f = step_ring(f, 0.02)
ok(max(abs(f[x][i] - f[0][i]) for x in range(M) for i in range(n)) < 1e-6, "5 the end is the same at every site")
ok(residual(f[0]) < 1e-6, "5 and its logarithm is a combination of the kept functions")
def late_rate(k, nu, s=0.5, half=260, dt=0.004, T1=6.0, T2=8.0):
    p = [[0.0] * (2 * half + 1) for _ in range(2)]; p[0][half] = 0.5; p[1][half] = 0.5
    def var(p):
        m1 = sum((p[0][j] + p[1][j]) * (j - half) * s for j in range(2 * half + 1))
        return sum((p[0][j] + p[1][j]) * ((j - half) * s - m1) ** 2 for j in range(2 * half + 1))
    v1 = None
    for stp in range(int(round(T2 / dt))):
        q = [[0.0] * (2 * half + 1) for _ in range(2)]
        for j in range(1, 2 * half):
            u, d = p[0][j], p[1][j]
            if u == 0.0 and d == 0.0: continue
            q[0][j] += u * (1 - (k + nu) * dt) + d * nu * dt; q[1][j] += d * (1 - (k + nu) * dt) + u * nu * dt
            q[0][j + 1] += u * k * dt; q[1][j - 1] += d * k * dt
        p = q
        if stp + 1 == int(round(T1 / dt)): v1 = var(p)
    return (var(p) - v1) / (T2 - T1) / 2
kk, ss = 3.0, 0.5; found = {}
for nu in (2.0, 4.0):
    D = late_rate(kk, nu); found[nu] = D
    ok(abs(D - (kk * ss * ss / 2 + kk * kk * ss * ss / (2 * nu))) < 2e-3 * D, "6 the coefficient of diffusion with collisions at the rate nu")
ok(abs((found[2.0] - kk * ss * ss / 2) / (found[4.0] - kk * ss * ss / 2) - 2) < 0.02, "6 the part from persistence is inversely proportional to the rate of collisions")
right = [i for i, s in enumerate(S) if s[0] == 1]; left = [i for i, s in enumerate(S) if s[0] == -1]
def layers(M, lam, g=0.2, k=1.0):
    form = lambda c: [math.exp(c * s[1] - float(e)) for s, e in zip(S, en)]
    L, R = form(-g), form(g); f = [form(-g + 2 * g * (x + 1) / (M + 1)) for x in range(M)]
    def rr(f):
        out = []
        for x in range(M):
            o = rhs(f[x], scale=lam); lf = f[x - 1] if x > 0 else L; rf = f[x + 1] if x < M - 1 else R
            for i in right: o[i] += k * (lf[i] - f[x][i])
            for i in left: o[i] += k * (rf[i] - f[x][i])
            out.append(o)
        return out
    dt = 0.2 / (6 * lam + k)
    for it in range(400000):
        r = rr(f); r2 = rr([[a + dt / 2 * b for a, b in zip(fx, rx)] for fx, rx in zip(f, r)])
        f = [[a + dt * b for a, b in zip(fx, rx)] for fx, rx in zip(f, r2)]
        if it % 200 == 0 and max(abs(v) for rx in r2 for v in rx) < 1e-10: break
    al = [L] + f + [R]
    J = [k * sum(S[i][1] * al[x][i] for i in right) - k * sum(S[i][1] * al[x + 1][i] for i in left) for x in range(M + 1)]
    u = [sum(S[i][1] * fx[i] for i in range(n)) / sum(fx) for fx in al]
    return J, u
def inner(M, lam, g=0.2):
    J, u = layers(M, lam, g)
    ok(max(J) - min(J) < 1e-7 * abs(J[0]), "7 the flow of momentum is the same across every link")
    ok(J[0] < 0 and all(u[x + 1] > u[x] for x in range(M + 1)), "7 it runs from the layer with more of this momentum to the one with less")
    c = [-J[x] / (u[x + 1] - u[x]) for x in range(M + 1)]
    ok(max(c[1:M]) - min(c[1:M]) < 3e-3 * c[1], "7 between inner sites the coefficient is the same on every link")
    ok(c[0] < 0.99 * c[1] and c[M] < 0.99 * c[1], "7 at the links to the reservoirs it is smaller")
    return J[0], c[M // 2]
res = {(M, lam): inner(M, lam) for M, lam in ((4, 0.5), (4, 1.0), (4, 2.0), (4, 8.0), (8, 2.0))}
ok(abs(res[(4, 2.0)][1] / res[(8, 2.0)][1] - 1) < 1e-3, "7 the coefficient is the same for two lengths")
ok(abs(res[(8, 2.0)][0]) < 0.7 * abs(res[(4, 2.0)][0]), "7 the flow falls with the length")
b_ = (res[(4, 0.5)][1] - res[(4, 8.0)][1]) / (1 / 0.5 - 1 / 8.0); a_ = res[(4, 8.0)][1] - b_ / 8.0
ok(a_ > 0 and b_ > 0, "7 a constant part and a part inversely proportional to the rate of collisions")
for lam in (1.0, 2.0):
    ok(abs(a_ + b_ / lam - res[(4, lam)][1]) < 5e-3 * res[(4, lam)][1], "7 the two parts, fixed at two rates, give the coefficient at the other rates")
ok(res[(4, 0.5)][1] > 1.2 * res[(4, 2.0)][1], "7 for rarer collisions the coefficient is larger")
small, large = inner(4, 2.0, g=0.05)[1], inner(4, 2.0, g=0.6)[1]
ok(abs(small / res[(4, 2.0)][1] - 1) < 0.02 and large > 1.05 * small, "7 proportionality holds for small differences only")
print("checks:", cnt[0])
print("OK")
