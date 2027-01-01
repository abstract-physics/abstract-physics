#!/usr/bin/env python3
"""K04, K05, K06, K07: the theory's sections 5, 6, 7 (with 14) and 8.2.
Standard library only.

 K04 (s.5)
  1. For random energies E(n, m) on a grid: the increments obey the closure of the two orders; conversely for
     increments that obey closure the sum along any monotone path gives the same energy (random paths, exact).
  2. The cross response r1 = e1 + g12 m, r2 = e2 + g21 n: closure exactly for g12 = g21 (both cases met);
     E = e1 n + e2 m + g n m; unbounded below along n = m for g < 0; bounded below for nonnegative constants.
  3. The phases: group law, norm kept, on random vectors of a truncated space; the equation i hbar c' = H c by
     central differences; the quadratic form X' + X^2 = -H^2/hbar^2 for X = -iH/hbar on the same vectors.
 K05 (s.6)
  4. For a Hermitian matrix H and discretized histories that vanish at both ends of the time interval: the
     response alpha_c(h) = 2 Re sum <h, F(c)> dt with F(c) = i hbar c' - H c; its derivative is symmetric
     (alpha is linear in c: alpha_u(v) = alpha_v(u)); the action S[c] = Re sum <c, F(c)> dt equals the radial
     integral of the response; the variation of S in a direction h is alpha_c(h) (difference quotient).
  5. A coupling g(l): the action changes by -g'(l) sum <c, N1 N2 c> dt dl at a fixed history.
 K06 (s.7, s.14)
  6. The two routes for C_j and D with matrices of the evolved lowering operators and with the sum over
     sectors; vanishing one-point functions and cross pairing; the connected function; zeros; the check values.
  7. The mixture formula from the operators for random diagonal mixtures; the two mixtures of the theory.
 K07 (s.8.2)
  8. For three modes: Delta_i r_j = Delta_j r_i for the increments of a random energy; the expansion by
     forward differences with multi-indices (exact); truncation for an energy of order two.
  9. binom(N, r) = (a^dagger)^r a^r / r! on a truncated mode, r = 0..4.
 10. Polarization of a Hermitian form (exact, Gaussian rationals).
"""
import cmath, math, random, itertools
from fractions import Fraction as F
random.seed(47)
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
G = 6
for _ in range(10):
    E = {(n, m): F(random.randint(-9, 9), random.randint(1, 3)) for n in range(G + 1) for m in range(G + 1)}
    r1 = lambda n, m: E[(n + 1, m)] - E[(n, m)]; r2 = lambda n, m: E[(n, m + 1)] - E[(n, m)]
    for n in range(G - 1):
        for m in range(G - 1):
            ok(r1(n, m) + r2(n + 1, m) == r2(n, m) + r1(n, m + 1), "1 closure from an energy")
    for _ in range(10):
        n, m = random.randint(0, G), random.randint(0, G)
        steps = [0] * n + [1] * m; random.shuffle(steps)
        a = b = 0; tot = E[(0, 0)]
        for s in steps:
            tot += r1(a, b) if s == 0 else r2(a, b)
            a, b = (a + 1, b) if s == 0 else (a, b + 1)
        ok(tot == E[(n, m)], "1 path independence")
# sufficiency: increments not taken from an energy. r2 and the first row of r1 are free; closure fixes the rest of r1
def path_sum(R1, R2, steps):
    a = b = 0; tot = F(0)
    for st_ in steps:
        tot += R1[(a, b)] if st_ == 0 else R2[(a, b)]
        a, b = (a + 1, b) if st_ == 0 else (a, b + 1)
    return tot
dependent = 0
for _ in range(20):
    R2 = {(n, m): F(random.randint(-9, 9), random.randint(1, 3)) for n in range(G + 2) for m in range(G + 1)}
    R1 = {(n, 0): F(random.randint(-9, 9), random.randint(1, 3)) for n in range(G + 1)}
    for m in range(G):
        for n in range(G + 1): R1[(n, m + 1)] = R1[(n, m)] + R2[(n + 1, m)] - R2[(n, m)]
    n, m = random.randint(2, G), random.randint(2, G)
    sums = set()
    for _ in range(12):
        steps = [0] * n + [1] * m; random.shuffle(steps); sums.add(path_sum(R1, R2, steps))
    ok(len(sums) == 1, "1 closure gives path independence")
    R1b = dict(R1); R1b[(0, 1)] += 1                         # control: one increment changed
    dependent += path_sum(R1b, R2, [0, 1] + [0] * (n - 1) + [1] * (m - 1)) != path_sum(R1b, R2, [1, 0] + [0] * (n - 1) + [1] * (m - 1))
ok(dependent == 20, "1 control: with one increment changed the sum depends on the path")
# 2
for _ in range(60):
    e1, e2, g12 = [F(random.randint(-5, 9), random.randint(1, 4)) for _ in range(3)]
    g21 = g12 if random.random() < 0.5 else g12 + F(random.randint(1, 5), 3)
    n, m = random.randint(0, 6), random.randint(0, 6)
    ok(((e1 + g12 * m) + (e2 + g21 * (n + 1)) == (e2 + g21 * n) + (e1 + g12 * (m + 1))) == (g12 == g21), "2 closure iff reciprocity")
for Mb in (10, 10 ** 4):
    n = 1
    while 5 * n - n * n >= -Mb: n += 1
    okc(5 * n - n * n < -Mb, "2 unbounded below")
ok(all(2 * n + 3 * m + 1 * n * m >= 0 for n in range(20) for m in range(20)), "2 bounded below")
# 3
K = 4; st = [(n, m) for n in range(K) for m in range(K)]
e1, e2, g, hb = 0.7, 1.1, 1.3, 0.9
En = [e1 * n + e2 * m + g * n * m for (n, m) in st]
c0 = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in st]
U = lambda t, c: [cmath.exp(-1j * En[i] * t / hb) * c[i] for i in range(len(c))]
ok(max(abs(x - y) for x, y in zip(U(0.4 + 0.9, c0), U(0.4, U(0.9, c0)))) < 1e-12, "3 group law")
ok(abs(sum(abs(x) ** 2 for x in U(0.77, c0)) - sum(abs(x) ** 2 for x in c0)) < 1e-12, "3 norm")
h = 1e-5; t = 0.6
d1 = [(x - y) / (2 * h) for x, y in zip(U(t + h, c0), U(t - h, c0))]
ok(max(abs(1j * hb * d1[i] - En[i] * U(t, c0)[i]) for i in range(len(st))) < 1e-6, "3 the equation")
d2 = [(x - 2 * y + z) / h ** 2 for x, y, z in zip(U(t + h, c0), U(t, c0), U(t - h, c0))]
ok(max(abs(d2[i] + (En[i] / hb) ** 2 * U(t, c0)[i]) for i in range(len(st))) < 1e-3, "3 the quadratic form K = -H^2/hbar^2")
# 4
d = 3; T = 200; dt = 1.0 / T
Hm = [[0j] * d for _ in range(d)]
for i in range(d):
    for j in range(i, d):
        z = complex(random.gauss(0, 1), random.gauss(0, 1) if i != j else 0)
        Hm[i][j] = z; Hm[j][i] = z.conjugate()
def hist():
    amp = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(d)] for _ in range(3)]
    return [[sum(amp[k][i] * math.sin((k + 1) * math.pi * s / T) ** 2 for k in range(3)) for i in range(d)] for s in range(T + 1)]
def Fc(c):
    out = []
    for s in range(T + 1):
        dc = [((c[min(s + 1, T)][i] - c[max(s - 1, 0)][i]) / ((min(s + 1, T) - max(s - 1, 0)) * dt)) for i in range(d)]
        out.append([1j * hb * dc[i] - sum(Hm[i][j] * c[s][j] for j in range(d)) for i in range(d)])
    return out
ip = lambda u, v: sum(a.conjugate() * b for a, b in zip(u, v))
def alpha(c, hh):
    Fv = Fc(c); return 2 * sum(ip(hh[s], Fv[s]) for s in range(T + 1)).real * dt
def S(c):
    Fv = Fc(c); return sum(ip(c[s], Fv[s]) for s in range(T + 1)).real * dt
for _ in range(4):
    u, v = hist(), hist()
    ok(abs(alpha(u, v) - alpha(v, u)) < 1e-9 * (1 + abs(alpha(u, v))), "4 symmetry of the response")
    rad = sum(alpha([[tau * x for x in row] for row in u], u) for tau in [(k + 0.5) / 50 for k in range(50)]) / 50
    ok(abs(rad - S(u)) < 1e-9 * (1 + abs(S(u))), "4 radial integral")
    eps = 1e-5
    dS = (S([[a + eps * b for a, b in zip(r1, r2)] for r1, r2 in zip(u, v)]) - S([[a - eps * b for a, b in zip(r1, r2)] for r1, r2 in zip(u, v)])) / (2 * eps)
    ok(abs(dS - alpha(u, v)) < 1e-6 * (1 + abs(dS)), "4 variation = response")
# 5  the action with the generator T + g(l) Q, computed for three values of l
Qm = [[0j] * d for _ in range(d)]
for i in range(d):
    for j in range(i, d):
        z = complex(random.gauss(0, 1), random.gauss(0, 1) if i != j else 0)
        Qm[i][j] = z; Qm[j][i] = z.conjugate()
gl = lambda l: 0.5 + 0.3 * l * l; gp = lambda l: 0.6 * l
Tm = [row[:] for row in Hm]
def S_at(l, c):
    global Hm
    keep = Hm; Hm = [[Tm[i][j] + gl(l) * Qm[i][j] for j in range(d)] for i in range(d)]
    val = S(c); Hm = keep; return val
for _ in range(4):
    c = hist(); l0 = 1.2; dl = 1e-4
    quadQ = sum(ip(c[s_], [sum(Qm[i][j] * c[s_][j] for j in range(d)) for i in range(d)]) for s_ in range(T + 1)).real * dt
    dSl = (S_at(l0 + dl, c) - S_at(l0 - dl, c)) / (2 * dl)
    ok(abs(dSl + gp(l0) * quadQ) < 1e-6 * (1 + abs(quadQ)), "5 the derivative of the action in the coupling parameter")
    ok(abs(dSl + gl(l0) * quadQ) > 1e-3 * abs(quadQ), "5 control: g in place of its derivative fails")
    # affine in the coupling: S(T + gQ) = S(T) - g * quad
    ok(abs(S_at(l0, c) - (S(c) - gl(l0) * quadQ)) < 1e-9 * (1 + abs(S(c))), "5 the action is affine in the coupling")
# 4 control: a generator that is not Hermitian has no symmetric response
keepH = Hm; Hm = [row[:] for row in keepH]; Hm[0][1] += 0.8
u, v = hist(), hist()
ok(abs(alpha(u, v) - alpha(v, u)) > 1e-3, "4 control: without symmetry of the generator the response is not symmetric")
Hm = keepH
# 4 fixed endpoints: histories with values at the ends; S[c] - S[c_ref] = alpha_{c_ref}(w) + S[w] for w nought at the ends
def hist_ends():
    w = hist(); e0 = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(d)]; e1_ = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(d)]
    return [[w[s_][i] + e0[i] * (1 - s_ / T) + e1_[i] * (s_ / T) for i in range(d)] for s_ in range(T + 1)]
for _ in range(4):
    cref = hist_ends(); w = hist(); c = [[a + b for a, b in zip(r1, r2)] for r1, r2 in zip(cref, w)]
    # the grid's sum by parts leaves terms of the order of the square of the step at the two ends
    err = abs((S(c) - S(cref)) - (alpha(cref, w) + S(w)))
    ok(err < 1e-3 * (1 + abs(S(c))), "4 fixed endpoints: the action from a reference history")
    rad = sum(alpha([[a + tau * b for a, b in zip(r1, r2)] for r1, r2 in zip(cref, w)], w) for tau in [(k + 0.5) / 50 for k in range(50)]) / 50
    ok(abs(rad - (alpha(cref, w) + S(w))) < 1e-9 * (1 + abs(S(c))), "4 fixed endpoints: the integral of the response along the segment")
    wb = hist_ends(); cb = [[a + b for a, b in zip(r1, r2)] for r1, r2 in zip(cref, wb)]
    errb = abs((S(cb) - S(cref)) - (alpha(cref, wb) + S(wb)))
    ok(errb > 100 * err and errb > 1e-2, "4 control: a difference that does not vanish at the ends leaves a boundary term")
# 6, 7
ix = {s: i for i, s in enumerate(st)}
def zeros(): return [[0j] * len(st) for _ in st]
def lower(mode):
    M = zeros()
    for (n, m), col in ix.items():
        o = (n, m)[mode]
        if o: M[ix[(n - 1, m) if mode == 0 else (n, m - 1)]][col] = math.sqrt(o)
    return M
dag = lambda M: [[M[j][i].conjugate() for j in range(len(M))] for i in range(len(M))]
mat = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(len(B)) if A[i][k] != 0) for j in range(len(B))] for i in range(len(A))]
A1, A2 = lower(0), lower(1); A1d, A2d = dag(A1), dag(A2)
def routes(e1, e2, g, th):
    E = [e1 * n + e2 * m + g * n * m for (n, m) in st]
    Um = [[cmath.exp(-1j * th * E[i]) if i == j else 0j for j in range(len(st))] for i in range(len(st))]
    heis = lambda A: mat(mat(dag(Um), A), Um); v = ix[(0, 0)]
    C1 = mat(heis(A1), A1d)[v][v]; C2 = mat(heis(A2), A2d)[v][v]
    D = mat(mat(mat(heis(A1), heis(A2)), A2d), A1d)[v][v]
    ss = lambda Bd: sum(abs(Bd[i][v]) ** 2 * cmath.exp(-1j * th * (E[i] - E[v])) for i in range(len(st)))
    one = [heis(A1)[v][v], heis(A2)[v][v], mat(heis(A1), A2d)[v][v]]
    Gm = mat(heis(A1), A1d)
    return (C1, C2, D), (ss(A1d), ss(A2d), ss(mat(A2d, A1d))), one, Gm
for _ in range(8):
    e1, e2, g, th = [random.uniform(0.2, 3) for _ in range(4)]
    (C1, C2, D), (S1, S2, SD), one, Gm = routes(e1, e2, g, th)
    ok(abs(C1 - S1) < 1e-12 and abs(C2 - S2) < 1e-12 and abs(D - SD) < 1e-12, "6 two routes")
    ok(all(abs(x) < 1e-12 for x in one), "6 vanishing")
    ok(abs((D - C1 * C2) - cmath.exp(-1j * th * (e1 + e2)) * (cmath.exp(-1j * g * th) - 1)) < 1e-12, "6 connected function")
    ok(abs(D - cmath.exp(-1j * th * (e1 + e2))) > 1e-6, "6 control")
    (C1, C2, D), _, _, _ = routes(e1, e2, g, 2 * math.pi / g); ok(abs(D - C1 * C2) < 1e-9, "6 zero at a full phase")
    p = {}
    for (n, m) in st:
        if n < K - 1: p[(n, m)] = random.random()
    tot = sum(p.values()); p = {k: v / tot for k, v in p.items()}
    (C1, C2, D), _, _, Gm = routes(e1, e2, g, th)
    ok(abs(sum(w * Gm[ix[s]][ix[s]] for s, w in p.items()) - sum(w * (s[0] + 1) * cmath.exp(-1j * th * (e1 + g * s[1])) for s, w in p.items())) < 1e-12, "7 mixture formula")
# all pairings and one-point functions that the connected function needs to vanish
def all_terms(e1, e2, g, th):
    E = [e1 * n + e2 * m + g * n * m for (n, m) in st]
    Um = [[cmath.exp(-1j * th * E[i]) if i == j else 0j for j in range(len(st))] for i in range(len(st))]
    heis = lambda A: mat(mat(dag(Um), A), Um); v = ix[(0, 0)]
    a1t, a2t = heis(A1), heis(A2)
    return [mat(a1t, a2t)[v][v], mat(A2d, A1d)[v][v], mat(a2t, A1d)[v][v], mat(a1t, A2d)[v][v],
            a1t[v][v], a2t[v][v], A1d[v][v], A2d[v][v],
            mat(mat(a1t, a2t), A2d)[v][v], mat(mat(a1t, a2t), A1d)[v][v], mat(mat(a1t, A2d), A1d)[v][v], mat(mat(a2t, A2d), A1d)[v][v]]
for _ in range(4):
    e1, e2, g, th = [random.uniform(0.2, 3) for _ in range(4)]
    ok(all(abs(x) < 1e-12 for x in all_terms(e1, e2, g, th)), "6 every other pairing, one-point and three-point term vanishes")
    (C1, C2, D), _, _, _ = routes(e1, e2, g, th)
    ok(abs(C1 - cmath.exp(-1j * th * e1)) < 1e-12 and abs(C2 - cmath.exp(-1j * th * e2)) < 1e-12 and abs(D - cmath.exp(-1j * th * (e1 + e2 + g))) < 1e-12, "6 closed values")
    (C1, C2, D), _, _, _ = routes(e1, e2, 0.0, th); ok(abs(D - C1 * C2) < 1e-12, "6 without coupling the connected function is nought")
    # the mixture by the spectral route: weights |<n+1,m|a1^dagger|n,m>|^2 = n+1 with the phase of E(n+1,m) - E(n,m)
    E = lambda n, m: e1 * n + e2 * m + g * n * m
    _, _, _, Gm = routes(e1, e2, g, th)
    for (n, m) in st:
        if n < K - 1:
            ok(abs(Gm[ix[(n, m)]][ix[(n, m)]] - (n + 1) * cmath.exp(-1j * th * (E(n + 1, m) - E(n, m)))) < 1e-12, "7 mixture: the spectral route for each state")
    # the theory's two mixtures: equal marginals, different two-point functions
    pa = {(0, 0): 0.5, (1, 1): 0.5}; pb = {(0, 1): 0.5, (1, 0): 0.5}
    for mode in (0, 1):
        for val in (0, 1):
            ok(sum(w for s_, w in pa.items() if s_[mode] == val) == sum(w for s_, w in pb.items() if s_[mode] == val), "7 equal marginals")
    Ga = sum(w * Gm[ix[s_]][ix[s_]] for s_, w in pa.items()); Gb = sum(w * Gm[ix[s_]][ix[s_]] for s_, w in pb.items())
    ok(abs((Ga - Gb) - cmath.exp(-1j * th * e1) * (cmath.exp(-1j * g * th) - 1) / 2) < 1e-12 and abs(Ga - Gb) > 1e-6, "7 the two mixtures differ")
(C1, C2, D), _, _, Gm = routes(2.0, 3.0, 1.0, math.pi)
okc(2.0 * 1 + 3.0 * 1 + 1.0 * 1 * 1 == 6.0, "6 check value E11 = 6")
ok(abs(C1 - 1) < 1e-12 and abs(C2 + 1) < 1e-12 and abs(D - 1) < 1e-12 and abs(D - C1 * C2 - 2) < 1e-12, "6 check values")
# 8
L = 3
for _ in range(4):
    E3 = {n: F(random.randint(-9, 9)) for n in itertools.product(range(L + 2), repeat=3)}
    def shift(n, i): t = list(n); t[i] += 1; return tuple(t)
    r = lambda i, n: E3[shift(n, i)] - E3[n]
    for n in itertools.product(range(L), repeat=3):
        for i in range(3):
            for j in range(3):
                ok(r(j, shift(n, i)) - r(j, n) == r(i, shift(n, j)) - r(i, n), "8 closure of differences")
    def D(nu):
        tot = F(0)
        for k in itertools.product(*[range(x + 1) for x in nu]):
            tot += (-1) ** sum(a - b for a, b in zip(nu, k)) * math.prod(math.comb(a, b) for a, b in zip(nu, k)) * E3[k]
        return tot
    for n in itertools.product(range(L + 1), repeat=3):
        ok(E3[n] == sum(math.prod(math.comb(a, b) for a, b in zip(n, nu)) * D(nu) for nu in itertools.product(*[range(x + 1) for x in n])), "8 expansion")
E2 = lambda n: 2 * n[0] + 3 * n[1] + n[2] + 5 * n[0] * n[1] - n[1] * n[2]
def D2(nu):
    return sum((-1) ** sum(a - b for a, b in zip(nu, k)) * math.prod(math.comb(a, b) for a, b in zip(nu, k)) * E2(k) for k in itertools.product(*[range(x + 1) for x in nu]))
ok(all(D2(nu) == 0 for nu in itertools.product(range(4), repeat=3) if sum(nu) > 2), "8 truncation above order two")
E3o = lambda n: E2(n) + 4 * n[0] * n[1] * n[2]
def D3(nu):
    return sum((-1) ** sum(a - b for a, b in zip(nu, k)) * math.prod(math.comb(a, b) for a, b in zip(nu, k)) * E3o(k) for k in itertools.product(*[range(x + 1) for x in nu]))
ok(D3((1, 1, 1)) == 4 and any(D3(nu) != 0 for nu in itertools.product(range(4), repeat=3) if sum(nu) > 2), "8 control: an energy of order three is not truncated")
# isolation: for E = sum c_nu prod binom(n_j, nu_j) the difference of order mu at nought is c_mu
for _ in range(4):
    cs = {nu: F(random.randint(-6, 6)) for nu in itertools.product(range(3), repeat=3)}
    Eb = lambda n: sum(c_ * math.prod(math.comb(a, b) for a, b in zip(n, nu)) for nu, c_ in cs.items())
    for mu in cs:
        val = sum((-1) ** sum(a - b for a, b in zip(mu, k)) * math.prod(math.comb(a, b) for a, b in zip(mu, k)) * Eb(k) for k in itertools.product(*[range(x + 1) for x in mu]))
        ok(val == cs[mu], "8 the difference of order mu isolates the coefficient c_mu")
# 9
Kc = 9
a = [[math.sqrt(j) if j == i + 1 else 0.0 for j in range(Kc)] for i in range(Kc)]
ad = [[a[j][i] for j in range(Kc)] for i in range(Kc)]
mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(Kc)) for j in range(Kc)] for i in range(Kc)]
for rr in range(5):
    M = [[float(i == j) for j in range(Kc)] for i in range(Kc)]
    for _ in range(rr): M = mm(M, a)
    for _ in range(rr): M = mm(ad, M)
    for n in range(Kc):
        ok(abs(M[n][n] / math.factorial(rr) - math.comb(n, rr)) < 1e-9, "9 binom(N, r)")
        ok(all(abs(M[n][k]) < 1e-9 for k in range(Kc) if k != n), "9 no off-diagonal entry")
# 10
cm = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]); ca = lambda x, y: (x[0] + y[0], x[1] + y[1])
cj = lambda x: (x[0], -x[1]); rc = lambda: (F(random.randint(-5, 5)), F(random.randint(-5, 5)))
for _ in range(20):
    W = [[None] * 2 for _ in range(2)]
    W[0][0] = (F(random.randint(-5, 5)), F(0)); W[1][1] = (F(random.randint(-5, 5)), F(0)); W[0][1] = rc(); W[1][0] = cj(W[0][1])
    form = lambda u, v: __import__('functools').reduce(ca, [cm(cj(u[i]), cm(W[i][j], v[j])) for i in range(2) for j in range(2)])
    Q = lambda v: form(v, v); u, v = [rc(), rc()], [rc(), rc()]
    add = lambda x, y, s: [ca(x[i], cm(s, y[i])) for i in range(2)]
    I = (F(0), F(1)); one = (F(1), F(0)); m1 = (F(-1), F(0)); mI = (F(0), F(-1))
    rhs = ca(ca(Q(add(u, v, one)), cm(m1, Q(add(u, v, m1)))), ca(cm(mI, Q(add(u, v, I))), cm(I, Q(add(u, v, mI)))))
    ok(rhs == cm((F(4), F(0)), form(u, v)), "10 polarization")
print("checks:", cnt[0])
print("OK")
