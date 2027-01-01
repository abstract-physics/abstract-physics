#!/usr/bin/env python3
"""P06: the scalar Hamiltonian H = c(-Laplacian) + V with a bounded nonnegative potential.
Standard library only.
 1. On a circle of length L, in the basis of the modes e^{i k_j x}, k_j = 2 pi j / L, with V = v0 (1 + cos(2 pi x/L)):
    the matrix elements of V by quadrature against the closed form; the truncated matrix is real symmetric.
    Its eigenvalues are >= 0 and lie between those of H0 and those of H0 + 2 v0, in order (the form bounds of
    K11); the lowest ones do not move when the truncation grows; ||(H - H0) u|| <= 2 v0 ||u||, so the two
    graph norms are equivalent (the same domain).
 2. The evolution exp(-i t H) by the spectral decomposition: the norm is constant, the group law holds, the
    equation i u' = H u holds (difference quotient) for an initial vector with fast-decaying coefficients;
    control: with the potential replaced by -i V (not symmetric) the norm decays.
 3. On the line, for random functions (polynomial x Gaussian x phase): the identity
    <x psi, psi'> + <psi', x psi> = -||psi||^2; the uncertainty product with the means subtracted is at least
    ||psi||^2 / 2 (hbar = 1); a Gaussian attains it; for the slowly decaying psi = 1/(1 + x^2), which is in the
    common domain, the identity holds (exact values pi/2); control: on the half-line [1, oo) the identity fails
    by the boundary term.
 4. The free Gaussian packet in closed form: the norm is constant in time, the equation holds, the spread grows
    as sigma sqrt(1 + (t/sigma^2)^2)/sqrt 2, the momentum spread is constant, the product is >= 1/2 with equality
    at t = 0 only.
"""
import math, cmath, random
random.seed(406)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
def jacobi(A):
    n = len(A); A = [r[:] for r in A]; Vv = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for sweep in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-26: break
        for p in range(n - 1):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300: continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q]); t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk
                for k in range(n):
                    vkp, vkq = Vv[k][p], Vv[k][q]; Vv[k][p] = c * vkp - s * vkq; Vv[k][q] = s * vkp + c * vkq
    return [A[i][i] for i in range(n)], Vv
# 1
L = 7.0; c0 = 0.8; v0 = 1.3
Vx = lambda x: v0 * (1 + math.cos(2 * math.pi * x / L))
for (j, k) in ((0, 0), (1, 0), (3, 2), (2, 4), (5, 1), (-2, -3)):
    N = 400; val = sum(cmath.exp(-1j * 2 * math.pi * (j - k) * (m + 0.5) / N) * Vx(L * (m + 0.5) / N) for m in range(N)) / N
    exact = v0 if j == k else (v0 / 2 if abs(j - k) == 1 else 0.0)
    ok(abs(val - exact) < 1e-12, "1 the matrix elements of the potential")
def velem(d, N=64):      # the matrix element of the potential between modes whose indices differ by d, by quadrature
    return (sum(cmath.exp(-1j * 2 * math.pi * d * (m + 0.5) / N) * Vx(L * (m + 0.5) / N) for m in range(N)) / N).real
def Hmat(J, pot=True):
    n = 2 * J + 1
    return [[(c0 * (2 * math.pi * (i - J) / L) ** 2 if i == j else 0.0) + (velem(i - j) if pot else 0.0) for j in range(n)] for i in range(n)]
J = 12; ev, U = jacobi(Hmat(J)); n = 2 * J + 1
order = sorted(range(n), key=lambda i: ev[i]); evs = [ev[i] for i in order]
e0 = sorted(c0 * (2 * math.pi * (i - J) / L) ** 2 for i in range(n))
ok(min(evs) >= 0, "1 the eigenvalues are nonnegative")
ok(all(e0[i] - 1e-10 <= evs[i] <= e0[i] + 2 * v0 + 1e-10 for i in range(n)), "1 between the eigenvalues of H0 and of H0 + 2 v0, in order")
ok(sum(1 for i in range(n) if evs[i] > e0[i] + 1e-6) > n // 2 and evs[0] < 2 * v0 - 1e-3, "1 the potential does move the eigenvalues, and the lowest is below the upper bound")
ev2, _ = jacobi(Hmat(18)); ev2 = sorted(ev2)
ok(all(abs(ev2[i] - evs[i]) < 1e-9 for i in range(6)), "1 the lowest eigenvalues do not depend on the truncation")
H = Hmat(J); H0 = Hmat(J, False)
for _ in range(10):
    u = [random.gauss(0, 1) for _ in range(n)]
    d = [sum((H[i][k] - H0[i][k]) * u[k] for k in range(n)) for i in range(n)]
    ok(math.sqrt(sum(x * x for x in d)) <= 2 * v0 * math.sqrt(sum(x * x for x in u)) + 1e-12, "1 the difference of the two operators is bounded by 2 v0")
# 2
def evolve(u, t, evals=ev, Um=U):
    co = [sum(Um[k][a] * u[k] for k in range(n)) for a in range(n)]
    return [sum(Um[i][a] * cmath.exp(-1j * t * evals[a]) * co[a] for a in range(n)) for i in range(n)]
nrm = lambda u: math.sqrt(sum(abs(x) ** 2 for x in u))
u0 = [complex(random.gauss(0, 1), random.gauss(0, 1)) * math.exp(-0.6 * (i - J) ** 2) for i in range(n)]
for t in (0.3, 1.7, 12.0):
    ut = evolve(u0, t)
    ok(abs(nrm(ut) - nrm(u0)) < 1e-11, "2 the norm is constant")
    us = evolve(evolve(u0, 0.4 * t), 0.6 * t)
    ok(max(abs(a - b) for a, b in zip(ut, us)) < 1e-10, "2 the group law")
    h = 1e-5; up, um = evolve(u0, t + h), evolve(u0, t - h)
    lhs = [1j * (a - b) / (2 * h) for a, b in zip(up, um)]; rhs = [sum(H[i][k] * ut[k] for k in range(n)) for i in range(n)]
    ok(max(abs(a - b) for a, b in zip(lhs, rhs)) < 1e-5 * (1 + max(abs(x) for x in rhs)), "2 the equation i u' = H u")
ok(max(abs(a - b) for a, b in zip(evolve(u0, 1.7), u0)) > 0.1, "2 the evolution is not trivial")
# control: an absorbing term, by explicit small steps of u' = -i H0 u - V u
u = u0[:]; dt = 1e-4
for step in range(5000):
    du = [-1j * H0[i][i] * u[i] - sum((H[i][k] - H0[i][k]) * u[k] for k in range(n)) for i in range(n)]
    u = [a + dt * b for a, b in zip(u, du)]
ok(nrm(u) < 0.9 * nrm(u0), "2 control: with -i V in place of V the norm decays")
# 3
def quad(f, R=14.0, N=5600):
    hstep = 2 * R / N; return sum(f(-R + (m + 0.5) * hstep) for m in range(N)) * hstep
for trial in range(12):
    deg = random.randint(0, 3); co = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(deg + 1)]
    s2 = random.uniform(0.5, 2.0); k0 = random.uniform(-2, 2); x0 = random.uniform(-1, 1)
    poly = lambda x: sum(cf * x ** m for m, cf in enumerate(co)); dpoly = lambda x: sum(m * cf * x ** (m - 1) for m, cf in enumerate(co) if m)
    env = lambda x: cmath.exp(-(x - x0) ** 2 / (2 * s2) + 1j * k0 * x)
    psi = lambda x: poly(x) * env(x); dpsi = lambda x: (dpoly(x) + poly(x) * (-(x - x0) / s2 + 1j * k0)) * env(x)
    n2 = quad(lambda x: abs(psi(x)) ** 2)
    idl = quad(lambda x: x * (psi(x).conjugate() * dpsi(x) + dpsi(x).conjugate() * psi(x)))
    ok(abs(idl + n2) < 1e-8 * n2, "3 the identity on the line")
    com = quad(lambda x: (x * psi(x)).conjugate() * (-1j) * dpsi(x)) - quad(lambda x: ((-1j) * dpsi(x)).conjugate() * x * psi(x))
    ok(abs(com - 1j * n2) < 1e-8 * n2, "3 the identity in the form of the two operators")
    xm = quad(lambda x: x * abs(psi(x)) ** 2) / n2; pm = (quad(lambda x: psi(x).conjugate() * (-1j) * dpsi(x)) / n2).real
    dx2 = quad(lambda x: (x - xm) ** 2 * abs(psi(x)) ** 2); dp2 = quad(lambda x: abs(-1j * dpsi(x) - pm * psi(x)) ** 2)
    ok(math.sqrt(dx2 * dp2) >= n2 / 2 - 1e-9 * n2, "3 the uncertainty relation with the means subtracted")
    h3 = 1e-5; xs = 0.37
    ok(abs((psi(xs + h3) - psi(xs - h3)) / (2 * h3) - dpsi(xs)) < 1e-6 * (1 + abs(dpsi(xs))), "3 the derivative used is the derivative")
    dpb = lambda b: quad(lambda x: abs(-1j * dpsi(x) - b * psi(x)) ** 2)
    ok(dp2 <= dpb(pm + 0.1) and dp2 <= dpb(pm - 0.1) and dpb(pm + 0.1) > dp2 * (1 + 1e-6), "3 the mean momentum is the value that makes the spread least")
    if deg > 0 and abs(co[1]) > 0.1 * abs(co[0]): ok(math.sqrt(dx2 * dp2) > n2 / 2 * (1 + 1e-4), "3 strictly above the bound for a state that is not a Gaussian")
g = lambda x: cmath.exp(-(x - 0.3) ** 2 / 2.6 + 0.7j * x); dg = lambda x: (-(x - 0.3) / 1.3 + 0.7j) * g(x)
n2 = quad(lambda x: abs(g(x)) ** 2); dx2 = quad(lambda x: (x - 0.3) ** 2 * abs(g(x)) ** 2); dp2 = quad(lambda x: abs(-1j * dg(x) - 0.7 * g(x)) ** 2)
ok(abs(math.sqrt(dx2 * dp2) - n2 / 2) < 1e-10, "3 a Gaussian attains the bound")
# a member of the common domain that is not differentiable everywhere: exp(-|x|)
N = 200000; Rk = 30.0; a = 0.0; b = 0.0
for m in range(N):
    x = -Rk + (m + 0.5) * 2 * Rk / N; ps = math.exp(-abs(x)); dps = -math.copysign(1.0, x) * ps
    a += ps * ps * 2 * Rk / N; b += 2 * x * ps * dps * 2 * Rk / N
ok(abs(a - 1.0) < 1e-7 and abs(b + 1.0) < 1e-7, "3 the identity for exp(-|x|), which has a corner")
# slowly decaying: x = tan(theta)
N = 200000; a = 0.0; b = 0.0
for m in range(N):
    th = -math.pi / 2 + (m + 0.5) * math.pi / N; x = math.tan(th); w = (1 + x * x) * math.pi / N
    ps = 1 / (1 + x * x); dps = -2 * x / (1 + x * x) ** 2
    a += ps * ps * w; b += 2 * x * ps * dps * w
ok(abs(a - math.pi / 2) < 1e-9 and abs(b + math.pi / 2) < 1e-9, "3 the identity for a slowly decaying function of the common domain")
half = lambda f: sum(f(1 + (m + 0.5) * 30.0 / 60000) for m in range(60000)) * 30.0 / 60000
lhs = half(lambda x: 2 * x * math.exp(-x) * (-math.exp(-x))); rhs = -half(lambda x: math.exp(-2 * x))
ok(abs(lhs + 1.5 * math.exp(-2)) < 1e-8 and abs(rhs + 0.5 * math.exp(-2)) < 1e-8 and abs(lhs - rhs) > 0.1, "3 control: on [1, oo) the identity fails by the boundary term")
# 4
sg = 0.9
def packet(x, t):
    z = 1 + 1j * t / sg ** 2; return cmath.exp(-x * x / (2 * sg ** 2 * z)) / cmath.sqrt(z)
n0 = quad(lambda x: abs(packet(x, 0.0)) ** 2, R=40.0, N=16000)
for t in (0.0, 0.5, 2.0, 6.0):
    nt = quad(lambda x: abs(packet(x, t)) ** 2, R=40.0, N=16000)
    ok(abs(nt - n0) < 1e-10, "4 the norm of the packet is constant")
    for x in (-1.3, 0.2, 2.1):
        h = 1e-4; lhs = 1j * (packet(x, t + h) - packet(x, t - h)) / (2 * h); rhs = -0.5 * (packet(x + h, t) - 2 * packet(x, t) + packet(x - h, t)) / h ** 2
        ok(abs(lhs - rhs) < 1e-6, "4 the packet satisfies the equation")
    dx = math.sqrt(quad(lambda x: x * x * abs(packet(x, t)) ** 2, R=40.0, N=16000) / nt)
    ok(abs(dx - sg * math.sqrt(1 + (t / sg ** 2) ** 2) / math.sqrt(2)) < 1e-9, "4 the spread of the packet")
    hh = 1e-4; dp = math.sqrt(quad(lambda x: abs((packet(x + hh, t) - packet(x - hh, t)) / (2 * hh)) ** 2, R=40.0, N=16000) / nt)
    ok(abs(dp - 1 / (sg * math.sqrt(2))) < 1e-6, "4 the momentum spread is constant")
    ok(dx * dp >= 0.5 - 1e-7 and (t == 0.0) == (abs(dx * dp - 0.5) < 1e-6), "4 the product: equality at t = 0 only")
print("checks:", cnt[0])
print("OK")
