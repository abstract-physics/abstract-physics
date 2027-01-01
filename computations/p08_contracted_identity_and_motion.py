#!/usr/bin/env python3
"""P08: the contracted identity and the motion of a pressureless source, in four dimensions.
Standard library only.  A metric g = eta + h(x) of Lorentzian signature with h a random trigonometric polynomial
(its first derivatives analytic); connection, curvature and covariant derivatives computed from the definitions,
further derivatives by fourth-order central differences.
 1. The curvature has its symmetries: antisymmetric in each pair, symmetric under exchange of the pairs, the
    cyclic sum over three indices nought.
 2. The differential identity: the cyclic sum of the covariant derivative of the curvature over the last pair and
    the direction is nought (random index sets), though the single terms are not.
 3. The contracted identity: twice the divergence of the Ricci tensor is the gradient of the scalar curvature;
    so the divergence of Ric - (1/2) Scal g is nought; control: the divergence of the Ricci tensor alone is not.
 4. A pressureless source mu u u with g(u,u) = -1, for an arbitrary field u and density mu: its divergence is
    m u + mu a with m the divergence of mu u and a the acceleration of u; g(u,a) = 0; so the divergence vanishes
    exactly when m = 0 and mu a = 0 (checked: the component along u is -m, the rest is mu a).
 5. The geodesic equation: a curve integrated with x'' = -Gamma x' x' keeps g(x',x') (so the unit tangent of a
    geodesic has acceleration nought and stays normalized).
"""
import math, random
random.seed(408)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
N = 4; eta = [-1.0, 1.0, 1.0, 1.0]; R4 = range(4)
terms = []
for _ in range(5):
    A = [[random.uniform(-0.04, 0.04) for _ in R4] for _ in R4]; A = [[(A[i][j] + A[j][i]) / 2 for j in R4] for i in R4]
    terms.append((A, [random.uniform(-1, 1) for _ in R4], random.uniform(0, 6)))
def metric(x):
    g = [[(eta[i] if i == j else 0.0) for j in R4] for i in R4]
    for A, k, ph in terms:
        s = math.sin(sum(k[i] * x[i] for i in R4) + ph)
        for i in R4:
            for j in R4: g[i][j] += A[i][j] * s
    return g
def dmetric(x):       # dg[c][i][j] = d_c g_ij
    dg = [[[0.0] * 4 for _ in R4] for _ in R4]
    for A, k, ph in terms:
        c_ = math.cos(sum(k[i] * x[i] for i in R4) + ph)
        for c in R4:
            for i in R4:
                for j in R4: dg[c][i][j] += A[i][j] * k[c] * c_
    return dg
def inv(g):
    M = [g[i][:] + [1.0 if i == j else 0.0 for j in R4] for i in R4]
    for c in R4:
        pv = max(range(c, 4), key=lambda r: abs(M[r][c])); M[c], M[pv] = M[pv], M[c]
        f = M[c][c]; M[c] = [v / f for v in M[c]]
        for r in R4:
            if r != c:
                f = M[r][c]; M[r] = [v - f * w for v, w in zip(M[r], M[c])]
    return [M[i][4:] for i in R4]
def gamma(x):         # G[a][b][c] = Gamma^a_bc
    gi = inv(metric(x)); dg = dmetric(x)
    low = [[[0.5 * (dg[b][d][c] + dg[c][d][b] - dg[d][b][c]) for c in R4] for b in R4] for d in R4]
    return [[[sum(gi[a][d] * low[d][b][c] for d in R4) for c in R4] for b in R4] for a in R4]
hD = 0.02; ST = ((-2, 1 / 12.0), (-1, -8 / 12.0), (1, 8 / 12.0), (2, -1 / 12.0))
def D(f, x, c):       # derivative of a nested-list valued function in the direction c
    acc = None
    for s, w in ST:
        y = list(x); y[c] += s * hD; v = f(y)
        acc = scale(v, w / hD) if acc is None else add(acc, scale(v, w / hD))
    return acc
def scale(v, w): return [scale(e, w) for e in v] if isinstance(v, list) else v * w
def add(u, v): return [add(a, b) for a, b in zip(u, v)] if isinstance(u, list) else u + v
def riemann(x):       # Rm[a][b][c][d] = R^a_bcd
    G = gamma(x); dG = [D(gamma, x, c) for c in R4]
    return [[[[dG[c][a][d][b] - dG[d][a][c][b] + sum(G[a][c][e] * G[e][d][b] - G[a][d][e] * G[e][c][b] for e in R4) for d in R4] for c in R4] for b in R4] for a in R4]
def riem_low(x):
    g = metric(x); Rm = riemann(x)
    return [[[[sum(g[a][e] * Rm[e][b][c][d] for e in R4) for d in R4] for c in R4] for b in R4] for a in R4]
def ricci(x):
    Rm = riemann(x); return [[sum(Rm[a][b][a][d] for a in R4) for d in R4] for b in R4]
def ric_mixed(x):     # R^a_b
    gi = inv(metric(x)); Rc = ricci(x); return [[sum(gi[a][c] * Rc[c][b] for c in R4) for b in R4] for a in R4]
def scal(x):
    Rm = ric_mixed(x); return sum(Rm[a][a] for a in R4)
x0 = [random.uniform(-1, 1) for _ in R4]
Rl = riem_low(x0); big = max(abs(Rl[a][b][c][d]) for a in R4 for b in R4 for c in R4 for d in R4)
ok(big > 1e-3, "1 the curvature is not nought")
for _ in range(40):
    a, b, c, d = [random.randrange(4) for _ in range(4)]
    ok(abs(Rl[a][b][c][d] + Rl[b][a][c][d]) < 1e-7 * (1 + big) and abs(Rl[a][b][c][d] + Rl[a][b][d][c]) < 1e-12, "1 antisymmetric in each pair")
    ok(abs(Rl[a][b][c][d] - Rl[c][d][a][b]) < 1e-7 * (1 + big), "1 symmetric under exchange of the pairs")
    ok(abs(Rl[a][b][c][d] + Rl[a][c][d][b] + Rl[a][d][b][c]) < 1e-7 * (1 + big), "1 the cyclic sum over three indices")
# 2 covariant derivative of the curvature
G0 = gamma(x0); dRl = [D(riem_low, x0, e) for e in R4]
def cov(e, a, b, c, d):
    return dRl[e][a][b][c][d] - sum(G0[f][e][a] * Rl[f][b][c][d] + G0[f][e][b] * Rl[a][f][c][d] + G0[f][e][c] * Rl[a][b][f][d] + G0[f][e][d] * Rl[a][b][c][f] for f in R4)
bigd = max(abs(cov(e, a, b, c, d)) for e in R4 for a in R4 for b in R4 for c in (0, 1) for d in (2, 3))
single = 0.0
for _ in range(40):
    a, b = random.sample(range(4), 2); c, d, e = random.sample(range(4), 3)
    cyc = cov(e, a, b, c, d) + cov(c, a, b, d, e) + cov(d, a, b, e, c)
    ok(abs(cyc) < 2e-6 * (1 + bigd), "2 the cyclic sum of the covariant derivative of the curvature")
    single = max(single, abs(cov(e, a, b, c, d)))
ok(single > 1e-3, "2 the single terms are not nought")
# 3 contracted identity
for trial in range(2):
    x = [random.uniform(-1, 1) for _ in R4]; G = gamma(x); Rmx = ric_mixed(x)
    dR = [D(ric_mixed, x, c) for c in R4]; dS = [D(scal, x, c) for c in R4]
    divR = [sum(dR[a][a][b] + sum(G[a][a][c] * Rmx[c][b] - G[c][a][b] * Rmx[a][c] for c in R4) for a in R4) for b in R4]
    sz = max(abs(v) for v in dS) + max(abs(v) for v in divR)
    for b in R4:
        ok(abs(2 * divR[b] - dS[b]) < 2e-5 * (1 + sz), "3 twice the divergence of the Ricci tensor is the gradient of the scalar")
    ok(max(abs(v) for v in divR) > 1e-3, "3 control: the divergence of the Ricci tensor alone is not nought")
# 4 a pressureless source
wk = [[random.uniform(-0.3, 0.3) for _ in R4] for _ in R4]
def ufield(x):
    w = [1.0 + 0.2 * math.sin(sum(wk[0][i] * x[i] for i in R4))] + [0.3 * math.sin(sum(wk[j][i] * x[i] for i in R4) + j) for j in (1, 2, 3)]
    g = metric(x); n2 = sum(g[i][j] * w[i] * w[j] for i in R4 for j in R4); return [v / math.sqrt(-n2) for v in w]
mu = lambda x: 1.5 + 0.5 * math.cos(0.7 * x[0] - 0.4 * x[2] + 0.3 * x[3])
Tf = lambda x: (lambda u, m_: [[m_ * u[a] * u[b] for b in R4] for a in R4])(ufield(x), mu(x))
for trial in range(4):
    x = [random.uniform(-1, 1) for _ in R4]; G = gamma(x); g = metric(x); u = ufield(x); m_ = mu(x); T = Tf(x)
    dT = [D(Tf, x, c) for c in R4]; du = [D(ufield, x, c) for c in R4]; dmu = [D(mu, x, c) for c in R4]
    divT = [sum(dT[a][a][b] + sum(G[a][a][c] * T[c][b] + G[b][a][c] * T[a][c] for c in R4) for a in R4) for b in R4]
    mdiv = sum(dmu[a] * u[a] + m_ * (du[a][a] + sum(G[a][a][c] * u[c] for c in R4)) for a in R4)
    acc = [sum(u[a] * (du[a][b] + sum(G[b][a][c] * u[c] for c in R4)) for a in R4) for b in R4]
    for b in R4: ok(abs(divT[b] - mdiv * u[b] - m_ * acc[b]) < 1e-7, "4 the divergence of the source is m u + mu a")
    ok(abs(sum(g[a][b] * u[a] * acc[b] for a in R4 for b in R4)) < 1e-7, "4 the acceleration is orthogonal to u")
    ok(abs(sum(g[a][b] * u[a] * divT[b] for a in R4 for b in R4) + mdiv) < 1e-7, "4 the component of the divergence along u is -m")
    ok(max(abs(v) for v in acc) > 1e-3 and abs(mdiv) > 1e-4, "4 neither part is nought for an arbitrary field")
# 5 a geodesic keeps the normalization
x = [0.1, -0.2, 0.3, 0.0]; v = ufield(x); dt = 0.01
def rhs(x, v):
    G = gamma(x); return v, [-sum(G[a][b][c] * v[b] * v[c] for b in R4 for c in R4) for a in R4]
nrm = lambda x, v: sum(metric(x)[a][b] * v[a] * v[b] for a in R4 for b in R4)
n0 = nrm(x, v)
for step in range(300):
    k1 = rhs(x, v); k2 = rhs([x[i] + dt / 2 * k1[0][i] for i in R4], [v[i] + dt / 2 * k1[1][i] for i in R4])
    k3 = rhs([x[i] + dt / 2 * k2[0][i] for i in R4], [v[i] + dt / 2 * k2[1][i] for i in R4]); k4 = rhs([x[i] + dt * k3[0][i] for i in R4], [v[i] + dt * k3[1][i] for i in R4])
    x = [x[i] + dt / 6 * (k1[0][i] + 2 * k2[0][i] + 2 * k3[0][i] + k4[0][i]) for i in R4]; v = [v[i] + dt / 6 * (k1[1][i] + 2 * k2[1][i] + 2 * k3[1][i] + k4[1][i]) for i in R4]
ok(abs(n0 + 1) < 1e-12 and abs(nrm(x, v) + 1) < 1e-9, "5 a geodesic keeps the normalization of its tangent")
ok(max(abs(a - b) for a, b in zip(v, ufield([0.1, -0.2, 0.3, 0.0]))) > 1e-4, "5 the tangent does change along the curve")
print("checks:", cnt[0])
print("OK")
