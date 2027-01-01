#!/usr/bin/env python3
"""K08 to K12: the theory's sections 9.1-9.6 and 8.1.
Standard library only.  The continuum statements are proved by hand in the notes; this program tests their steps
in cases that can be computed: one-dimensional functions by quadrature, and finite-dimensional models.

 K08 (s.9.2, 9.3)
  1. Counting: r annihilations in the sector n give the squared coefficient n!/(n-r)!; divided by r! it is the
     number of groups, binom(n, r) (exact).  The codimension of the collision diagonal is d(r-1).
  2. The fibre step: for g on the line, |g(0)|^2 <= (1/2)(||g||^2 + ||g'||^2), which is the weighted inequality
     with the weight (1 + xi^2)^-1 whose integral is pi; equality for exp(-|x|); random combinations of
     Gaussians obey it; control: the bound with ||g||^2 alone fails.
  3. The radial criterion: the partial integrals of u^(c-1-2s) stay bounded exactly for 2s > c, and at the
     border they are log M; the theory's cases (d, p, s) = (1, 2, 1) in, (3, 2, 2) in, (3, 2, 1) out,
     (2, 2, 1) on the border.
  4. The comparison of weights: (1 + sum a_j)^s <= (n+1)^(s-1) (1 + sum a_j^s) and 1 + sum a_j^s <= (1 + sum a_j)^s
     for nonnegative a_j (exact rationals).
 K09 (s.9.4) and K10 (s.9.5) in a finite-dimensional model: a positive Hermitian form q on C^n
  5. With the form inner product <v, u>_q = q(v, u) + <v, u> and the inclusion j: R = j j^* is positive,
     self-adjoint, a contraction, injective; q(v, R f) + <v, R f> = <v, f>; H = R^-1 - 1 represents the form,
     q(v, u) = <v, H u>, and is nonnegative.
  6. The evolution exp(-i t H) is unitary; a solution has constant norm; the action in field form
     S = sum [ (i/2)(<psi, psi'> - <psi', psi>) - q[psi] ] dt has the response of the equation (difference
     quotient).
 K11 (s.9.6)
  7. With a bounded nonnegative Hermitian B: the two-sided bound of the form norms; the operator of the sum of
     the forms is H + B; exp(-it(H+B)) differs from exp(-itH) exp(-itB) when the two do not commute and
     equals it when they do.
  8. The commuting realization: k l <= n^2/4 for k + l = n; in a sector with fixed (k, l) the term is the
     scalar gamma k l and multiplies the evolution by a phase.  The extended-mode term gamma |f><f|:
     0 <= B <= gamma on one particle, and [h0, B] f = gamma (h0 f - <f, h0 f> f), not nought unless f is an
     eigenvector.
 K12 (s.8.1)
  9. Three generators on one finite model of two species on a line of sites: free, with a global term g N1 N2,
     and with a contact term.  For each, G(t) = exp(-i t H) G0 obeys G' = X G and G'' = X^2 G with X = -iH
     (difference quotients).  One particle of each species in packets of disjoint support: the cross energy is
     0, g and 0; with overlapping packets the contact energy is positive.
"""
import cmath, math, random, itertools
from fractions import Fraction as F
random.seed(81)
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

# 1
for n in range(0, 9):
    for r in range(0, n + 1):
        # r lowerings applied to the number state n: the squared coefficient, computed step by step
        coef2 = F(1); k_ = n
        for _ in range(r): coef2 *= k_; k_ -= 1                  # each lowering multiplies the square by the occupation it meets
        ok(coef2 == F(math.factorial(n), math.factorial(n - r)) and coef2 / math.factorial(r) == math.comb(n, r), "1 coefficient")
for d in (1, 2, 3):
    for r in (2, 3, 4):
        # the rank of the constraints x_1 = x_j on R^(d r), by elimination
        rows = []
        for j in range(1, r):
            for a in range(d):
                row = [F(0)] * (d * r); row[a] = F(1); row[j * d + a] = F(-1); rows.append(row)
        rank = 0; cols = d * r
        for c_ in range(cols):
            piv = next((i for i in range(rank, len(rows)) if rows[i][c_] != 0), None)
            if piv is None: continue
            rows[rank], rows[piv] = rows[piv], rows[rank]
            for i in range(len(rows)):
                if i != rank and rows[i][c_] != 0:
                    fct = rows[i][c_] / rows[rank][c_]; rows[i] = [x - fct * y for x, y in zip(rows[i], rows[rank])]
            rank += 1
        ok(rank == d * (r - 1), "1 codimension of the diagonal")
# 2
def quad(f, lo=-30.0, hi=30.0, n=60000):
    h = (hi - lo) / n; s = f(lo) + f(hi)
    for i in range(1, n): s += (4 if i % 2 else 2) * f(lo + i * h)
    return s * h / 3
g = lambda x: math.exp(-abs(x)); gp = lambda x: -math.copysign(1, x) * math.exp(-abs(x)) if x != 0 else 0.0
n2 = 2 * quad(lambda x: g(x) ** 2, lo=0.0, hi=30.0, n=30000); d2 = 2 * quad(lambda x: gp(x) ** 2, lo=1e-12, hi=30.0, n=30000)      # the kink at 0: integrate each half
ok(abs(g(0) ** 2 - 0.5 * (n2 + d2)) < 1e-6, "2 equality for exp(-|x|)")
for _ in range(40):
    comps = [(random.uniform(-2, 2), random.uniform(-3, 3), random.uniform(0.3, 2.5)) for _ in range(3)]
    f = lambda x: sum(a * math.exp(-((x - m) ** 2) / (2 * s * s)) for a, m, s in comps)
    fp = lambda x: sum(-a * (x - m) / (s * s) * math.exp(-((x - m) ** 2) / (2 * s * s)) for a, m, s in comps)
    n2 = quad(lambda x: f(x) ** 2, n=6000); d2 = quad(lambda x: fp(x) ** 2, n=6000)
    ok(f(0) ** 2 <= 0.5 * (n2 + d2) + 1e-9, "2 the fibre inequality")
sg = 0.1; fn = lambda x: math.exp(-x * x / (2 * sg * sg)); fnp = lambda x: -x / (sg * sg) * fn(x)
n2 = quad(lambda x: fn(x) ** 2, lo=-3.0, hi=3.0, n=6000); d2 = quad(lambda x: fnp(x) ** 2, lo=-3.0, hi=3.0, n=6000)
ok(fn(0) ** 2 <= 0.5 * (n2 + d2) and fn(0) ** 2 > 0.5 * n2, "2 control: for a narrow packet the bound fails without the derivative term")
# 3
for (d, p, s, kind) in ((1, 2, 1, "in"), (3, 2, 2, "in"), (3, 2, 1, "out"), (2, 2, 1, "border")):
    c = d * (p - 1); e = c - 1 - 2 * s
    part = lambda M: (M ** (e + 1) - 1) / (e + 1) if e != -1 else math.log(M)
    bounded = part(1e12) - part(1e6) < 1e-3
    ok(bounded == (2 * s > c), "3 criterion for (%d, %d, %d)" % (d, p, s))
    if kind == "border":
        Mq = 50.0; val = quad(lambda u_: u_ ** e, lo=1.0, hi=Mq, n=20000)
        ok(e == -1 and abs(val - math.log(Mq)) < 1e-6, "3 the border is a logarithm (by quadrature)")
# 4
for _ in range(200):
    n = random.randint(1, 5); s = random.randint(1, 4)
    a = [F(random.randint(0, 12), random.randint(1, 4)) for _ in range(n)]
    ok((1 + sum(a)) ** s <= F(n + 1) ** (s - 1) * (1 + sum(x ** s for x in a)), "4 upper comparison")
    ok(1 + sum(x ** s for x in a) <= (1 + sum(a)) ** s, "4 lower comparison")
# linear algebra helpers (complex, small)
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def mv(A, v): return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]
def dag(A): return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]
def ip(u, v): return sum(a.conjugate() * b for a, b in zip(u, v))
def eye(n): return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
def add(A, B, s=1): return [[x + s * y for x, y in zip(r, t)] for r, t in zip(A, B)]
def scal(c, A): return [[c * z for z in r] for r in A]
def rand_psd(n, shift=0.0):
    L = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    A = mm(dag(L), L); return [[A[i][j] + (shift if i == j else 0) for j in range(n)] for i in range(n)]
def inv(A):
    n = len(A); M = [row[:] + [1.0 + 0j if i == j else 0j for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]
def expm(A, t, terms=30):
    # scaling and squaring: exp(tA) = (exp(tA / 2^k))^(2^k)
    n = len(A); nrm = max(sum(abs(x) for x in row) for row in A) * abs(t)
    k = max(0, int(math.ceil(math.log2(nrm))) + 3) if nrm > 0 else 0
    tt = t / 2 ** k
    R = eye(n); T = eye(n)
    for q in range(1, terms):
        T = [[x * tt / q for x in row] for row in mm(T, A)]; R = add(R, T)
    for _ in range(k): R = mm(R, R)
    return R
def chol(A):
    n = len(A); Lm = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            sm = A[i][j] - sum(Lm[i][k] * Lm[j][k].conjugate() for k in range(j))
            Lm[i][j] = cmath.sqrt(sm.real) if i == j else sm / Lm[j][j]
    return Lm
def opnorm(B, it=400):
    v = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in B]
    for _ in range(it):
        w = mv(B, v); nw = math.sqrt(ip(w, w).real); v = [z / nw for z in w]
    return ip(v, mv(B, v)).real, v
def rv(n): return [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]
def dist(A, B): return max(abs(x - y) for r, t in zip(A, B) for x, y in zip(r, t))
# 5, 6
n = 4
for _ in range(6):
    Hq = rand_psd(n)                                   # the form q(v, u) = <v, Hq u>
    Af = add(Hq, eye(n))                               # the form inner product
    Lc = chol(Af); jm = inv(dag(Lc))                   # in an orthonormal basis of the form domain the inclusion is (L^dagger)^-1
    ok(dist(mm(dag(jm), mm(Af, jm)), eye(n)) < 1e-9, "5 the columns of j are orthonormal in the form inner product")
    R = mm(jm, dag(jm))                                # R = j j^*, computed from j
    v, f = rv(n), rv(n)
    ok(abs(ip(v, mv(Hq, mv(R, f))) + ip(v, mv(R, f)) - ip(v, f)) < 1e-9, "5 the identity of the form")
    ok(dist(R, dag(R)) < 1e-9 and ip(f, mv(R, f)).real > 0, "5 R self-adjoint and positive")
    ok(ip(mv(R, f), mv(R, f)).real <= ip(f, f).real + 1e-12, "5 R a contraction")
    Hop = add(inv(R), eye(n), -1)
    ok(dist(Hop, Hq) < 1e-8 and ip(f, mv(Hop, f)).real >= -1e-9, "5 H = R^-1 - 1 represents the form and is nonnegative")
    U = expm([[-1j * x for x in row] for row in Hq], 0.7)
    ok(dist(mm(dag(U), U), eye(n)) < 1e-9, "6 unitary")
    psi0 = rv(n); nt = [ip(mv(expm([[-1j * x for x in row] for row in Hq], t), psi0), mv(expm([[-1j * x for x in row] for row in Hq], t), psi0)).real for t in (0.0, 0.4, 1.3)]
    ok(max(nt) - min(nt) < 1e-9, "6 the norm is constant")
# 6: the action in field form, hbar = 1
T = 160; dt = 1.0 / T
Hq = rand_psd(3)
def hist():
    amp = [rv(3) for _ in range(3)]
    return [[sum(amp[k][i] * math.sin(math.pi * s / T) ** 2 * math.cos((k + 1) * math.pi * s / T) for k in range(3)) for i in range(3)] for s in range(T + 1)]
def der(c, s): a, b = min(s + 1, T), max(s - 1, 0); return [(c[a][i] - c[b][i]) / ((a - b) * dt) for i in range(3)]
def Sf(c): return sum((0.5j * (ip(c[s], der(c, s)) - ip(der(c, s), c[s]))).real - ip(c[s], mv(Hq, c[s])).real for s in range(T + 1)) * dt
def resp(c, v): return 2 * sum((1j * ip(v[s], der(c, s)) - ip(v[s], mv(Hq, c[s]))).real for s in range(T + 1)) * dt
for _ in range(3):
    c, v = hist(), hist(); eps = 1e-5
    dS = (Sf([[a + eps * b for a, b in zip(r1, r2)] for r1, r2 in zip(c, v)]) - Sf([[a - eps * b for a, b in zip(r1, r2)] for r1, r2 in zip(c, v)])) / (2 * eps)
    ok(abs(dS - resp(c, v)) < 1e-4 * (1 + abs(dS)), "6 the action in field form has the response of the equation")
    kin = sum((0.5j * (ip(c[s], der(c, s)) - ip(der(c, s), c[s]))).real for s in range(T + 1)) * dt
    ok(abs(kin) > 1e-3, "6 the kinetic term of the action is not nought on these histories")
    Swrong = lambda c_: sum((-0.5j * (ip(c_[s], der(c_, s)) - ip(der(c_, s), c_[s]))).real - ip(c_[s], mv(Hq, c_[s])).real for s in range(T + 1)) * dt
    dSw = (Swrong([[a + eps * b for a, b in zip(r1, r2)] for r1, r2 in zip(c, v)]) - Swrong([[a - eps * b for a, b in zip(r1, r2)] for r1, r2 in zip(c, v)])) / (2 * eps)
    ok(abs(dSw - resp(c, v)) > 1e-2, "6 control: with the sign of the kinetic term changed the variation is not the response")
# 7
for _ in range(6):
    Hq = rand_psd(n); B = rand_psd(n)
    psi = rv(n); x = ip(psi, psi).real; q = ip(psi, mv(Hq, psi)).real; b = ip(psi, mv(B, psi)).real
    bn, vtop = opnorm(B)
    ok(x + q <= x + q + b + 1e-12 and x + q + b <= (1 + bn) * (x + q) + 1e-9, "7 two-sided bound with the norm of B")
    small = scal(1e-6, Hq); xt = ip(vtop, vtop).real; qt = ip(vtop, mv(small, vtop)).real; bt = ip(vtop, mv(B, vtop)).real
    ok(xt + qt + bt > (1 + 0.99 * bn) * (xt + qt), "7 control: a smaller constant fails (small form, the top vector of B)")
    # the operator of the sum, through the old R: u = (Hq + B + 1)^-1 f satisfies u = R (f - B u)
    Lc = chol(add(Hq, eye(n))); jm = inv(dag(Lc)); Rold = mm(jm, dag(jm))
    f = rv(n); u = mv(inv(add(add(Hq, B), eye(n))), f)
    rhs = mv(Rold, [a_ - b_ for a_, b_ in zip(f, mv(B, u))])
    ok(max(abs(a_ - b_) for a_, b_ in zip(u, rhs)) < 1e-9, "7 u = R (f - B u) with the old R")
    rhs_wrong = mv(Rold, f)
    ok(max(abs(a_ - b_) for a_, b_ in zip(u, rhs_wrong)) > 1e-6, "7 control: without the term B u the identity fails")
    t = 0.6
    U = expm([[-1j * z for z in row] for row in add(Hq, B)], t)
    U1 = expm([[-1j * z for z in row] for row in Hq], t); U2 = expm([[-1j * z for z in row] for row in B], t)
    ok(dist(U, mm(U1, U2)) > 1e-3, "7 no factorization when the terms do not commute")
    Bc = mm(Hq, Hq)                                   # commutes with Hq
    Uc = expm([[-1j * z for z in row] for row in add(Hq, Bc)], 0.05)
    ok(dist(Uc, mm(expm([[-1j * z for z in row] for row in Hq], 0.05), expm([[-1j * z for z in row] for row in Bc], 0.05))) < 1e-8, "7 factorization when they commute")
# 8
for nn in range(0, 25):
    for k in range(nn + 1): ok(4 * k * (nn - k) <= nn * nn, "8 k l <= n^2/4")
gam, k_, l_, t, E = 0.8, 2, 3, 0.9, 1.7
okc(abs(cmath.exp(-1j * t * (E + gam * k_ * l_)) - cmath.exp(-1j * t * gam * k_ * l_) * cmath.exp(-1j * t * E)) < 1e-12, "8 the phase of the commuting term")
for _ in range(10):
    h0 = [[(random.uniform(0.5, 4) if i == j else 0) + 0j for j in range(n)] for i in range(n)]
    f = rv(n); nf = math.sqrt(ip(f, f).real); f = [z / nf for z in f]
    Bm = [[gam * f[i] * f[j].conjugate() for j in range(n)] for i in range(n)]
    w = rv(n); val = ip(w, mv(Bm, w)).real / ip(w, w).real
    ok(-1e-12 <= val <= gam + 1e-12, "8 0 <= B <= gamma")
    comm = [a - b for a, b in zip(mv(h0, mv(Bm, f)), mv(Bm, mv(h0, f)))]
    pred = [gam * (a - ip(f, mv(h0, f)) * b) for a, b in zip(mv(h0, f), f)]
    ok(max(abs(a - b) for a, b in zip(comm, pred)) < 1e-10 and max(abs(z) for z in comm) > 1e-6, "8 the commutator on f")
e0 = [1.0 + 0j, 0j, 0j, 0j]; h0 = [[(i + 1.0 if i == j else 0) + 0j for j in range(n)] for i in range(n)]
Bm = [[gam * e0[i] * e0[j].conjugate() for j in range(n)] for i in range(n)]
ok(max(abs(a - b) for a, b in zip(mv(h0, mv(Bm, e0)), mv(Bm, mv(h0, e0)))) < 1e-12, "8 control: an eigenvector gives a vanishing commutator")
# 9: two species, one particle each, on M sites: states (x, y); hopping free part
M = 6; idx = {(x, y): x * M + y for x in range(M) for y in range(M)}; dim = M * M
def Hfree():
    A = [[0j] * dim for _ in range(dim)]
    for (x, y), i in idx.items():
        A[i][i] += 2.0
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            xx, yy = x + dx, y + dy
            if 0 <= xx < M and 0 <= yy < M: A[i][idx[(xx, yy)]] += -0.5
    return A
g_, w_ = 0.9, 1.4
H0 = Hfree(); Hglob = [[H0[i][j] + (g_ if i == j else 0) for j in range(dim)] for i in range(dim)]   # N1 N2 = 1 in this sector
Hcont = [[H0[i][j] + (w_ if (i == j and i in [idx[(x, x)] for x in range(M)]) else 0) for j in range(dim)] for i in range(dim)]
def packet(sites): 
    v = [0j] * M
    for s in sites: v[s] = 1 / math.sqrt(len(sites))
    return v
def two(u, v): return [u[x] * v[y] for x in range(M) for y in range(M)]
def energy(Hx, psi): return ip(psi, mv(Hx, psi)).real
def one_energy(w):                                               # the one-particle hopping energy of a packet on the line of sites
    return sum((1.0 * abs(w[x]) ** 2) + sum(-0.5 * (w[x].conjugate() * w[y]).real for y in (x - 1, x + 1) if 0 <= y < M) for x in range(M))
ud, vd = packet([0, 1]), packet([4, 5]); uo, vo = packet([2, 3]), packet([3, 4])
for Hx, name, want in ((H0, "free", 0.0), (Hglob, "global", g_), (Hcont, "contact", 0.0)):
    cross = energy(Hx, two(ud, vd)) - (one_energy(ud) + one_energy(vd))
    ok(abs(cross - want) < 1e-12, "9 cross energy of disjoint packets, %s" % name)
ok(energy(Hcont, two(uo, vo)) - (one_energy(uo) + one_energy(vo)) > 1e-3, "9 overlapping packets have contact energy")
# the interaction is at coincidence: packets on single sites two apart have no contact energy, on the same site they have w
ok(abs(energy(Hcont, two(packet([1]), packet([3]))) - (one_energy(packet([1])) + one_energy(packet([3])))) < 1e-12, "9 no contact energy at the distance two")
ok(abs(energy(Hcont, two(packet([2]), packet([2]))) - (one_energy(packet([2])) + one_energy(packet([2]))) - w_) < 1e-12, "9 the contact energy on one site is w")
G0 = two(ud, vd)
for Hx in (H0, Hglob, Hcont):
    X = [[-1j * z for z in row] for row in Hx]
    Gt = lambda t: mv(expm(X, t, terms=60), G0)
    t = 0.3; h = 1e-3
    G1 = [(a - b) / (2 * h) for a, b in zip(Gt(t + h), Gt(t - h))]
    G2 = [(a - 2 * b + c) / h ** 2 for a, b, c in zip(Gt(t + h), Gt(t), Gt(t - h))]
    ok(max(abs(a - b) for a, b in zip(G1, mv(X, Gt(t)))) < 1e-5, "9 G' = X G")
    ok(max(abs(a - b) for a, b in zip(G2, mv(X, mv(X, Gt(t))))) < 1e-4, "9 G'' = X^2 G")
print("checks:", cnt[0])
print("OK")
