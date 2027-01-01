"""Q15: kernels of a closed scale direction as sums over balls, and carriers in motion on two and on three sublattices (ATG.09.T04, ATG.09.C06). Standard library only.
(1) kernels of a closed scale direction from positive weights of balls; (2) the constant 15/4; (3) the first harmonic of a ladder of radii;
(4) three sublattices, states with one spinor on each sublattice: search over all components of the field (six real numbers) at the zone centre,
60 random starts for each coupling, coordinate search with step halved from 2 to 0.001, against the least value of the reduced function;
(5) square lattice at finite density, outside premise MV: the coupling at which the state without order becomes unstable to a small field when
the carriers fill the lowest levels, two to a level; (6) all states of one carrier, with no restriction to one spinor on each sublattice: descent
of <T> - lambda |sum_X theta_X S_X|^2 on periodic cells of 9 places (three sublattices) and of 16 places (two), from random starts;
(7) the form of the fourth degree with the coefficients of the exact level: threshold 14.4 t, a control against 16 t.
In (1) the integral over the radii is cut at R = 2000; the part beyond, 4/(3 R) for the even kind, is added and printed."""
import cmath
import math
import random


def integ(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + (2 * i + 1) * h) for i in range(n // 2)) + 2 * sum(f(a + 2 * i * h) for i in range(1, n // 2)))


Fc = lambda v: math.exp(-v) * (1 + v + v * v / 2 + v ** 3 / 8) if v < 700 else 0.0
L = 1.0
wp = lambda R: (1 + 2 * sum(Fc(4 * math.pi * m * R / L) for m in range(1, 60))) / (math.pi * R ** 5)
wm = lambda R: 2 * sum(Fc(2 * math.pi * (2 * m + 1) * R / L) for m in range(60)) / (math.pi * R ** 5)
for r in (0.4, 1.1):
    ov = lambda R: math.pi / 12 * (4 * R + r) * (2 * R - r) ** 2
    G = [integ(lambda u: (lambda R: w(R) * ov(R) * R)(math.exp(u)), math.log(r / 2), math.log(2e3)) for w in (wp, wm)]
    tail = 4 / (3 * 2e3)
    x = math.pi * r / L
    print("(1) r = %.1f: even %.6f + tail %.6f = %.6f, coth(x)/r = %.6f; odd %.6f, 1/(r sinh x) = %.6f" % (r, G[0], tail, G[0] + tail, 1 / math.tanh(x) / r, G[1], 1 / math.sinh(x) / r))
print("(2) integral of the weight function: %.6f (15/4)" % integ(Fc, 0, 60, 6000))
xi = 2 * math.pi / math.log(2)
print("(3) relative first harmonic for radii 2^j: %.5f (in program Q14: 0.0194 with all harmonics)" % (16 / math.sqrt((1 + xi ** 2) * (4 + xi ** 2) * (16 + xi ** 2))))


def low(h):
    """lowest eigenvalue of diag(3 t - h_j . sigma / 2) - 3 t (all ones), t = 1, by the test function of E."""
    top = min(3 - math.sqrt(sum(c * c for c in v)) / 2 for v in h)
    def crit(E):
        d = 3 - E
        s, vec = 0.0, [0.0] * 3
        for v in h:
            q = d * d - sum(c * c for c in v) / 4
            s += d / q
            vec = [a + c / 2 / q for a, c in zip(vec, v)]
        return 3 * (s + math.sqrt(sum(c * c for c in vec))) - 1
    lo, hi = -60.0, top - 1e-12
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if crit(m) > 0 else (m, hi)
    return lo


random.seed(5)
for lam in (15.5, 15.95, 16.1, 17.0):
    best = (1e9, None)
    for tr in range(60):
        A = [random.gauss(0, 4) for _ in range(3)]
        B = [random.gauss(0, 4) for _ in range(3)]
        st = 2.0
        f = lambda p: (sum(c * c for c in p) / 4 / lam + low([[p[k] * math.cos(2 * math.pi * j / 3) + p[3 + k] * math.sin(2 * math.pi * j / 3) for k in range(3)] for j in range(3)]))
        p = A + B
        cur = f(p)
        while st > 1e-3:
            imp = False
            for k in range(6):
                for sg in (1, -1):
                    q = p[:]
                    q[k] += sg * st
                    v = f(q)
                    if v < cur - 1e-13:
                        p, cur, imp = q, v, True
            if not imp:
                st /= 2
        if cur < best[0] - 1e-9:
            best = (cur, p)
    r = min(-6 + 6 * (x / 200 - 1) ** 2 / ((x / 200) ** 2 + 2) - lam / 4 * (((x / 200) ** 2 - 1) / ((x / 200) ** 2 + 2)) ** 2 for x in range(200, 2400))
    print("(4) lambda = %.2f t: best energy of 60 searches %.6f, formula %.6f, without order -6" % (lam, best[0], r))
N = 1500
C = sorted(((-2 * (math.cos(2 * math.pi * (i + .5) / N) + math.cos(2 * math.pi * (j + .5) / N))) for i in range(N // 2) for j in range(N // 2)))
for m in (0.1, 0.02):
    k = int(m * len(C) / 2)
    print("(5) density %.2f: g_c n = %.3f t (limit 8)" % (m, m * 2 / (2 * sum(1 / abs(e) for e in C[:k]) / len(C))))


def descent(kind, Ls, lam, starts, steps, seed):
    """least value of <T> - lam |sum_X theta_X S_X|^2 over all states of one carrier on a periodic cell of Ls x Ls places, t = 1."""
    rnd = random.Random(seed)
    sites = [(i, j) for i in range(Ls) for j in range(Ls)]
    idx = {s: n for n, s in enumerate(sites)}
    if kind == "three":
        nb = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
        th = [cmath.exp(2j * math.pi * ((i - j) % 3) / 3) for (i, j) in sites]
    else:
        nb = [(1, 0), (-1, 0), (0, 1), (0, -1)]
        th = [(-1) ** ((i + j) % 2) + 0j for (i, j) in sites]
    nbr = [[idx[((i + a) % Ls, (j + b) % Ls)] for a, b in nb] for (i, j) in sites]
    n = len(sites)

    def mean(psi):
        m = [0j, 0j, 0j]
        for s in range(n):
            u, d = psi[2 * s], psi[2 * s + 1]
            c = u.conjugate() * d
            m[0] += th[s] * c.real
            m[1] += th[s] * c.imag
            m[2] += th[s] * (abs(u) ** 2 - abs(d) ** 2) / 2
        return m

    def energy(psi):
        kin = -sum((psi[2 * s].conjugate() * psi[2 * q] + psi[2 * s + 1].conjugate() * psi[2 * q + 1]).real for s in range(n) for q in nbr[s])
        return kin - lam * sum(abs(x) ** 2 for x in mean(psi))

    best = 1e9
    for _ in range(starts):
        psi = [complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for _ in range(2 * n)]
        for it in range(steps):
            nr = math.sqrt(sum(abs(x) ** 2 for x in psi))
            psi = [x / nr for x in psi]
            m = mean(psi)
            out = [0j] * (2 * n)
            for s in range(n):
                h = [2 * lam * (m[a].conjugate() * th[s]).real for a in range(3)]
                u, d = psi[2 * s], psi[2 * s + 1]
                out[2 * s] = -sum(psi[2 * q] for q in nbr[s]) - 0.5 * (h[2] * u + (h[0] - 1j * h[1]) * d)
                out[2 * s + 1] = -sum(psi[2 * q + 1] for q in nbr[s]) - 0.5 * ((h[0] + 1j * h[1]) * u - h[2] * d)
            psi = [x - 0.04 * y for x, y in zip(psi, out)]
        nr = math.sqrt(sum(abs(x) ** 2 for x in psi))
        best = min(best, energy([x / nr for x in psi]))
    return best


three = lambda lam: min(-6 + 6 * (r - 1) ** 2 / (r * r + 2) - lam / 4 * ((r * r - 1) / (r * r + 2)) ** 2 for r in [1 + x / 2000 for x in range(0, 16000)])
two = lambda lam: -4.0 if lam <= 8 else -lam / 4 - 16 / lam
for lam in (15.0, 15.9, 16.1, 17.0):
    print("(6) three sublattices, 9 places, all states, lambda = %.1f t: least energy %.6f, reduced function %.6f" % (lam, descent("three", 3, lam, 8, 2500, 1), three(lam)))
for lam in (7.5, 8.5, 10.0):
    print("(6) two sublattices, 16 places, all states, lambda = %.1f t: least energy %.6f, formula %.6f" % (lam, descent("two", 4, lam, 4, 2500, 3), two(lam)))
B = 9.0
for D in (0.1, 0.5, 2.0):
    level = 0.5 * (B - D / 2 - math.sqrt(B * B - B * D + 2.25 * D * D))
    series = -D * D / (2 * B) - D ** 3 / (4 * B * B) + D ** 4 / (8 * B ** 3)
    print("(7) field D = %.1f t with the pattern (-1, 1/2, 1/2): lowest level above -6 t: %.9f; series to the fourth degree: %.9f" % (D, level, series))
print("(7) form of the fourth degree, coefficients of the exact level (B = 9 t): threshold %.1f t with the field D = %.1f t; exact: 16 t with D = 4 t" % (8 * B / 5, (1 / (4 * B ** 2)) / (2 / (8 * B ** 3))))
