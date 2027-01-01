#!/usr/bin/env python3
"""K01, K02, K03: the theory's sections 2, 3 and 4.  Standard library only.

 K01 (s.2)
  1. A structured zero: Z = (u - v, u + v) along u = v = t: the first component is 0, the second changes.
  2. The tangent equation: for P(Z, lam) = Z1 - lam*Z2 and a path on which P = 0, the sum of the parts
     D_Z P[dZ] + (d_lam P)[dlam] is 0 (central differences); control: a path off the zero set gives a nonzero sum.
  3. The bridge: for random X(t), G' = X G integrated; then G'' = (X' + X^2) G (finite differences).
  4. The converse: with G'' = (X' + X^2) G and Y = G' - X G: Y' = -X Y; with Y(t0) = 0, Y stays 0;
     control: G = t with X = 0 solves the second-order equation and has Y = 1.
 K02 (s.3)
  5. The reduction: for g = diag, h, and s = f(x): the line element with ds = grad f . dx equals
     dx.(g + h grad f grad f^T).dx (exact rationals).
  6. The criterion for a reduced evolution on finite sets, exhaustively for all maps on 3 states with a reading
     into 2 values: a map V with V(P g) = P(U g) exists exactly when equal readings stay equal.
  7. The additive generator on a product: Q1 x I + I x Q2 formed as a Kronecker matrix for triangular Q1, Q2
     with known eigenvectors; applied to u x v it gives (q1 + q2) u x v (exact), with a control.
 K03 (s.4)
  8. Lowering and raising on two modes with a cutoff: [a_i, a_j^dagger] = delta_ij on vectors below the cutoff;
     distinct modes commute; the raising matrices (transposes of the lowering ones) have the coefficients
     sqrt(n_j + 1) of the theory; the commutator has trace 0.
  9. The two-mode field with complex modes: the matrices of Psi(x) and Psi^dagger(y) have the commutator
     sum u_j(x) conj(u_j(y)) on vectors below the cutoff; the kernel is Hermitian and reproduces itself for
     orthonormal modes on a grid; control without the conjugate order.
 10. The fermionic realization with the sign rule for 2 and 3 modes: all anticommutators (exact integers).
"""
import math, random, itertools
from fractions import Fraction as F
random.seed(13)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
# 1
for t in (F(-3), F(0), F(5, 2)):
    Z = lambda t: (t - t, t + t)
    ok(Z(t)[0] == 0 and Z(t + 1)[1] - Z(t)[1] == 2, "1 structured zero")
# 2
P = lambda Z, lam: Z[0] - lam * Z[1]
def parts(Zf, lf, t, h=1e-5):
    dZ = [(Zf(t + h)[i] - Zf(t - h)[i]) / (2 * h) for i in range(2)]; dl = (lf(t + h) - lf(t - h)) / (2 * h)
    Z0, l0 = Zf(t), lf(t)
    return (dZ[0] - l0 * dZ[1]) + (-Z0[1]) * dl
lf = lambda t: math.sin(t) + 2
Zon = lambda t: (lf(t) * math.exp(t), math.exp(t))            # P = 0 along it
Zoff = lambda t: (lf(t) * math.exp(t) + t * t, math.exp(t))
for t in (0.3, 1.1, 2.0):
    ok(abs(parts(Zon, lf, t)) < 1e-6, "2 tangent equation")
    ok(abs(parts(Zoff, lf, t)) > 1e-2, "2 control")
# the three parts of the tangent equation with a structured Z = E(lambda; a, b):
#   E = (a b + lambda, a),  P(Z, lambda) = Z0 - lambda^2 Z1;  on the path b = (lambda^2 a - lambda) / a the readout vanishes
af = lambda t: 2 + math.cos(t); adf = lambda t: -math.sin(t)
ldf = lambda t: math.cos(t)
bf = lambda t: (lf(t) ** 2 * af(t) - lf(t)) / af(t)
for t in (0.3, 1.1, 2.0):
    h = 1e-5; bd = (bf(t + h) - bf(t - h)) / (2 * h)
    a0, b0, l0 = af(t), bf(t), lf(t)
    dP = lambda dz: dz[0] - l0 ** 2 * dz[1]                      # derivative of P in Z
    partA = dP((b0 * adf(t), adf(t))); partB = dP((a0 * bd, 0.0)); partL = dP((ldf(t), 0.0))
    direct = -2 * l0 * a0 * ldf(t)                               # derivative of P in lambda at fixed Z
    ok(abs(partA + partB + partL + direct) < 1e-6, "2 the four terms of the tangent equation sum to nought")
    ok(min(abs(partA), abs(partB), abs(partL), abs(direct)) > 1e-3, "2 no term vanishes by itself")
    ok(abs(partA + partB + partL) > 1e-3, "2 control: without the direct term the sum is not nought")
# 3, 4
def rk4(f, y, t0, t1, n=4000):
    h = (t1 - t0) / n; t = t0
    for _ in range(n):
        k1 = f(t, y); k2 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)]); k4 = f(t + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]; t += h
    return y
for _ in range(5):
    a, b, c = [random.uniform(-1, 1) for _ in range(3)]
    X = lambda t: a + b * math.sin(t) + c * t; Xp = lambda t: b * math.cos(t) + c
    G = lambda t: math.exp(a * t - b * (math.cos(t) - 1) + c * t * t / 2)       # G' = X G, G(0) = 1
    for t in (0.2, 0.9):
        h = 1e-4
        G2 = (G(t + h) - 2 * G(t) + G(t - h)) / h ** 2
        ok(abs(G2 - (Xp(t) + X(t) ** 2) * G(t)) < 1e-5, "3 bridge")
    # second-order equation with general initial data: y = (G, G')
    g0, g1 = random.uniform(0.5, 1.5), random.uniform(-1, 1)
    sol = lambda T: rk4(lambda t, y: [y[1], (Xp(t) + X(t) ** 2) * y[0]], [g0, g1], 0.0, T)
    Y = lambda T: (lambda y: y[1] - X(T) * y[0])(sol(T))
    T = 0.8; h = 1e-3
    ok(abs((Y(T + h) - Y(T - h)) / (2 * h) + X(T) * Y(T)) < 1e-5, "4 defect equation")
    comp = rk4(lambda t, y: [y[1], (Xp(t) + X(t) ** 2) * y[0]], [g0, X(0.0) * g0], 0.0, T)
    ok(abs(comp[1] - X(T) * comp[0]) < 1e-8, "4 Y(0) = 0 gives Y = 0")
Gt = lambda t: t; hh = 1e-4; t0 = 0.7
G2n = (Gt(t0 + hh) - 2 * Gt(t0) + Gt(t0 - hh)) / hh ** 2; G1n = (Gt(t0 + hh) - Gt(t0 - hh)) / (2 * hh)
ok(abs(G2n - (0 + 0 ** 2) * Gt(t0)) < 1e-6 and abs((G1n - 0 * Gt(t0)) - 1) < 1e-9, "4 control: G = t, X = 0 solves the second-order equation and has Y = 1")
# 5  general symmetric g and h of either sign
for _ in range(30):
    g = [[F(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(i, 3): g[i][j] = g[j][i] = F(random.randint(-6, 9))
    h = F(random.randint(-9, 9), 2)
    p = [F(random.randint(-5, 5), 3) for _ in range(3)]; dx = [F(random.randint(-5, 5)) for _ in range(3)]
    ds = sum(a * b for a, b in zip(p, dx))
    lhs = sum(g[i][j] * dx[i] * dx[j] for i in range(3) for j in range(3)) + h * ds ** 2
    rhs = sum(dx[i] * (g[i][j] + h * p[i] * p[j]) * dx[j] for i in range(3) for j in range(3))
    ok(lhs == rhs, "5 reduction")
# 6
states = range(3)
for Pm in itertools.product(range(2), repeat=3):
    for U in itertools.product(states, repeat=3):
        crit = all(Pm[U[a]] == Pm[U[b]] for a in states for b in states if Pm[a] == Pm[b])
        exists = any(all(V[Pm[g]] == Pm[U[g]] for g in states) for V in itertools.product(range(2), repeat=2))
        ok(crit == exists, "6 criterion")
# 7  Kronecker products of triangular matrices with known eigenvectors
def kron(A, B): return [[A[i][k] * B[j][l] for k in range(len(A)) for l in range(len(B))] for i in range(len(A)) for j in range(len(B))]
def eye(n): return [[F(int(i == j)) for j in range(n)] for i in range(n)]
def madd(A, B): return [[x + y for x, y in zip(r, t)] for r, t in zip(A, B)]
def mv(A, v): return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]
for _ in range(20):
    a, b, c = [F(random.randint(-4, 4)) for _ in range(3)]
    if a == c: continue
    Q1 = [[a, b], [F(0), c]]; u = [b, c - a]; q1 = c
    ok(mv(Q1, u) == [q1 * x for x in u], "7 eigenvector of Q1")
    d, e, f, g2, h2, k2 = [F(random.randint(-4, 4)) for _ in range(6)]
    Q2 = [[d, e, f], [F(0), g2, h2], [F(0), F(0), k2]]; v = [F(1), F(0), F(0)]; q2 = d
    T = madd(kron(Q1, eye(3)), kron(eye(2), Q2)); uv = [x * y for x in u for y in v]
    ok(mv(T, uv) == [(q1 + q2) * x for x in uv], "7 additive generator on the product")
    ok(u == [0, 0] or mv(T, uv) != [(q1 + q2 + 1) * x for x in uv], "7 control")
# 8
K = 5
st = [(n, m) for n in range(K) for m in range(K)]; ix = {s: i for i, s in enumerate(st)}
def low(mode):
    M = [[0.0] * len(st) for _ in st]
    for (n, m), c in ix.items():
        o = (n, m)[mode]
        if o: M[ix[(n - 1, m) if mode == 0 else (n, m - 1)]][c] = math.sqrt(o)
    return M
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B)) if A[i][k]) for j in range(len(B))] for i in range(len(A))]
def tr(A): return [[A[j][i] for j in range(len(A))] for i in range(len(A))]
a = [low(0), low(1)]; ad = [tr(a[0]), tr(a[1])]
for i in range(2):
    for j in range(2):
        C = [[x - y for x, y in zip(r1, r2)] for r1, r2 in zip(mul(a[i], ad[j]), mul(ad[j], a[i]))]
        for (n, m), c in ix.items():
            if n < K - 1 and m < K - 1:
                ok(all(abs(C[r][c] - (1.0 if (r == c and i == j) else 0.0)) < 1e-12 for r in range(len(st))), "8 commutator below the cutoff")
        ok(abs(sum(C[r][r] for r in range(len(st)))) < 1e-9, "8 trace 0")
    ok(mul(a[0], a[1]) == mul(a[1], a[0]), "8 lowerings commute")
# raising against its coefficients: a_j^dagger |n> = sqrt(n_j + 1) |n + e_j>, not taken from the transpose
for (n, m), col in ix.items():
    if n < K - 1:
        ok(all(abs(ad[0][r][col] - (math.sqrt(n + 1) if st[r] == (n + 1, m) else 0.0)) < 1e-12 for r in range(len(st))), "8 raising coefficients, first mode")
    if m < K - 1:
        ok(all(abs(ad[1][r][col] - (math.sqrt(m + 1) if st[r] == (n, m + 1) else 0.0)) < 1e-12 for r in range(len(st))), "8 raising coefficients, second mode")
# 9  complex modes; the field operators as matrices; the commutator against the kernel
import cmath
uc = [lambda x: cmath.exp(2j * math.pi * x), lambda x: cmath.exp(4j * math.pi * x)]
Kc = lambda x, y: sum(f(x) * f(y).conjugate() for f in uc)
def lin(coefs, mats): return [[sum(c * M[r][q] for c, M in zip(coefs, mats)) for q in range(len(st))] for r in range(len(st))]
def cmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B)) if A[i][k] != 0) for j in range(len(B))] for i in range(len(A))]
for (x, y) in ((0.2, 0.7), (0.31, 0.31), (0.9, 0.15)):
    Psi = lin([f(x) for f in uc], a); PsiD = lin([f(y).conjugate() for f in uc], ad)
    C = [[p - q for p, q in zip(r1, r2)] for r1, r2 in zip(cmul(Psi, PsiD), cmul(PsiD, Psi))]
    for (n, m), col in ix.items():
        if n < K - 1 and m < K - 1:
            ok(all(abs(C[r][col] - (Kc(x, y) if r == col else 0)) < 1e-12 for r in range(len(st))), "9 field commutator = kernel")
N = 400; xs = [(k + 0.5) / N for k in range(N)]
for (x, y) in ((0.2, 0.7), (0.31, 0.31), (0.9, 0.15)):
    ok(abs(sum(Kc(x, z) * Kc(z, y) for z in xs) / N - Kc(x, y)) < 1e-9, "9 the kernel reproduces itself")
    ok(abs(Kc(y, x) - Kc(x, y).conjugate()) < 1e-12, "9 the kernel is Hermitian")
    ok(abs(sum(Kc(x, z) * Kc(y, z) for z in xs) / N - Kc(x, y)) > 1e-3 or abs(Kc(x, y).imag) < 1e-9, "9 control: without the conjugate order the reproduction fails")
ok(abs(sum(uc[0](z).conjugate() * uc[1](z) for z in xs) / N) < 1e-12 and abs(sum(abs(uc[0](z)) ** 2 for z in xs) / N - 1) < 1e-12, "9 orthonormal modes")
# 10
for nm in (2, 3):
    bas = list(itertools.product((0, 1), repeat=nm)); bi = {b: i for i, b in enumerate(bas)}
    def flow(j):
        M = [[0] * len(bas) for _ in bas]
        for b, c in bi.items():
            if b[j]:
                t = list(b); t[j] = 0; M[bi[tuple(t)]][c] = (-1) ** sum(b[:j])
        return M
    imul = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B))] for i in range(len(A))]
    bb = [flow(j) for j in range(nm)]
    I = [[int(i == j) for j in range(len(bas))] for i in range(len(bas))]; Z0 = [[0] * len(bas) for _ in bas]
    for i in range(nm):
        for j in range(nm):
            A = imul(bb[i], tr(bb[j])); B = imul(tr(bb[j]), bb[i])
            ok([[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(A, B)] == (I if i == j else Z0), "10 anticommutator")
            A = imul(bb[i], bb[j]); B = imul(bb[j], bb[i])
            ok([[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(A, B)] == Z0, "10 two lowerings")
print("checks:", cnt[0])
print("OK")
