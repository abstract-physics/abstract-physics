"""Q07: formation and temperature of a coherent state.
Topical paper on arithmetic tensor geometry, chapter 13.  Standard library only; floating point.
Units with the action constant and the constant of Boltzmann equal to one unless stated.
"""
import cmath
import math
import random

random.seed(531)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


ratio = lambda x: math.tanh(x) / x if abs(x) > 1e-9 else 1.0
response = lambda b, c, xi: sum(ck * b / 4 * ratio(b * x / 2) for ck, x in zip(c, xi))


def lncosh(x):
    return abs(x) + math.log1p(math.exp(-2 * abs(x))) - math.log(2)


def free(V, b, c, xi, x):
    return x / V - sum(ck * 2 / b * lncosh(b * math.sqrt(e * e + x) / 2) for ck, e in zip(c, xi))


# ---- 1. ATG.06.T02: the condition against a direct search for the minimum
bad = 0
for _ in range(400):
    k = random.randint(1, 8)
    c = [random.random() for _ in range(k)]
    xi = [random.choice([0, random.random() * 3]) for _ in range(k)]
    V, b = 10 ** random.uniform(-1, 1), 10 ** random.uniform(-1, 1.3)
    if abs(V * response(b, c, xi) - 1) < 1e-2:
        continue
    f0 = free(V, b, c, xi, 0)
    found = any(free(V, b, c, xi, 10 ** (-7 + 0.1 * j)) < f0 - 1e-14 for j in range(110))
    bad += found != (V * response(b, c, xi) > 1)
ok("400 sets of levels: a state with order lies lower exactly where interaction times response exceeds one", bad == 0)


# ---- 2. the collective model with all levels at zero, by exact counting of its states
def lnexact(N, V, b):
    """Logarithm of the partition function of N levels with four states each and the energy
    -(V/N) (sum of pair raising) (sum of pair lowering); exact, by the total pseudo-spin."""
    lf = [math.lgamma(i + 1) for i in range(N + 2)]
    terms = []
    for M in range(N + 1):                                   # M levels empty or doubly occupied, the others single
        base = lf[N] - lf[M] - lf[N - M] + (N - M) * math.log(2)
        for down in range(M // 2 + 1):
            S = M / 2 - down
            mult = lf[M] - lf[down] - lf[M - down] + math.log((M - 2 * down + 1) / (M - down + 1))
            inner = [b * V / N * (S * (S + 1) - m * (m - 1)) for m in (S - i for i in range(int(2 * S) + 1))]
            top = max(inner)
            terms.append(base + mult + top + math.log(sum(math.exp(v - top) for v in inner)))
    top = max(terms)
    return top + math.log(sum(math.exp(v - top) for v in terms))


V = 1.0
for T in (0.15, 0.22, 0.30):
    b = 1 / T
    fmin = min(free(V, b, [1.0], [0.0], 1e-4 * j) for j in range(0, 4000)) - 2 * T * math.log(2)
    vals = [-T * lnexact(N, V, b) / N for N in (40, 80)]
    extr = 2 * vals[1] - vals[0]
    print("    T = %.2f V: exact free energy per level, 40 and 80 levels %.5f %.5f, extrapolated %.5f; formula %.5f" % (T, vals[0], vals[1], extr, fmin))
    ok("    they agree", abs(extr - fmin) < 4e-3)


def order(N, T):
    h = 1e-4
    return (lnexact(N, V + h, 1 / T) - lnexact(N, V - h, 1 / T)) / (2 * h) * T / N


a = [order(60, T) for T in (0.20, 0.24, 0.26, 0.30)]
b2 = [order(120, T) for T in (0.20, 0.24, 0.26, 0.30)]
print("    square of the order per level at T/V = 0.20 0.24 0.26 0.30: 60 levels %s; 120 levels %s" % (" ".join("%.4f" % x for x in a), " ".join("%.4f" % x for x in b2)))
ok("above T = V/4 it falls like one over the number of levels, below it stays", b2[3] / a[3] < 0.6 and b2[0] / a[0] > 0.9)

# ---- 3. levels of constant density nu from -W to W, so of density 2 nu in xi >= 0; weak attraction
#      V chi = V * integral of 2 nu tanh(b x/2)/(2 x) dx from 0 to W, lam = V nu
for lam in (0.2, 0.3, 0.4):
    n, W = 200000, 1.0
    lo, hi = 1.0, 1e5
    for _ in range(60):
        mid = math.sqrt(lo * hi)
        s, u = 0.0, math.log(1e-9)
        m = 4000
        for i in range(m):                                   # logarithmic grid in the level
            x = math.exp(u + (i + 0.5) * (0 - u) / m)
            s += math.tanh(mid * x / 2) * (0 - u) / m        # integral of tanh(b x/2)/x dx
        lo, hi = (mid, hi) if lam * s < 1 else (lo, mid)
    T = 1 / lo
    form = 2 * math.exp(0.5772156649) / math.pi * W * math.exp(-1 / lam)
    ok("    attraction times density %.1f: temperature %.6f, weak-attraction form %.6f" % (lam, T, form), abs(T / form - 1) < 0.02)

# ---- 4. ATG.06.C02: composites; the constant in three dimensions from the distribution of Bose
z = sum(k ** -1.5 for k in range(1, 200000)) + 2 / math.sqrt(200000)
integral, m = 0.0, 200000
for i in range(m):
    x = (i + 0.5) * 8 / m
    integral += 2 * x * x / math.expm1(x * x) * 8 / m       # integral of sqrt(e)/(exp e - 1), e = x^2
ok("the number of quanta at the point of condensation: 2.612", abs(integral / (math.sqrt(math.pi) / 2) - z) < 2e-3 and abs(z - 2.612) < 1e-3)
r3 = lambda g: 4 * math.pi / (3 * math.pi ** 2 * z) ** (2 / 3) * g ** (-5 / 3)
r2 = lambda g: 1 / (2 * g * g)
for g in (2, 4, 6):
    print("    label %d: temperature in units of the Fermi temperature of the carriers: layer at most %.4f, composites in three dimensions %.4f" % (g, r2(g), r3(g)))
ok("both go as g^-(1+2/d)", abs(r3(4) / r3(2) - 2 ** (-5 / 3)) < 1e-12 and abs(r2(4) / r2(2) - 2 ** -2) < 1e-12)

# ---- 5. ATG.06.T01: two attracting carriers on a ring, lowest state; field through the hopping
L, t = 10, 1.0
for U in (0.0, -2.0, -8.0):
    def apply(v, A):
        w = [[0j] * L for _ in range(L)]
        p = cmath.exp(1j * A)
        for x in range(L):
            for y in range(L):
                w[x][y] = -t * (p * v[(x - 1) % L][y] + v[(x + 1) % L][y] / p + p * v[x][(y - 1) % L] + v[x][(y + 1) % L] / p) + (U if x == y else 0) * v[x][y]
        return w

    def lowest(A):
        v, s = [[1 + 0.3 * (x == y) + 0j for y in range(L)] for x in range(L)], 6.0
        for _ in range(1500):
            w = apply(v, A)
            w = [[s * a - b for a, b in zip(r, q)] for r, q in zip(v, w)]
            nrm = math.sqrt(sum(abs(a) ** 2 for r in w for a in r))
            v = [[a / nrm for a in r] for r in w]
        w = apply(v, A)
        return sum((a.conjugate() * b).real for r, q in zip(v, w) for a, b in zip(r, q)), v
    A = 0.05
    e0, v0 = lowest(0.0)
    e1, _ = lowest(A)
    kin = -(e0 - (U * sum(abs(v0[x][x]) ** 2 for x in range(L))))
    lhs, rhs = 2 * (e1 - e0), 2 * (1 - math.cos(A)) * kin
    ok("    attraction %d: rise of the energy in the field %.6f, bound %.6f" % (abs(U), lhs, rhs), lhs <= rhs + 1e-9)

# ---- 6. ATG.06.T04: four carriers on a ring of four places, two of each spin; all levels
def eigen(M):
    """Eigenvalues and eigenvectors of a real symmetric matrix by rotations."""
    n = len(M)
    a, v = [r[:] for r in M], [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(60):
        off = sum(a[i][j] ** 2 for i in range(n) for j in range(i))
        if off < 1e-20:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-14:
                    continue
                th = (a[q][q] - a[p][p]) / (2 * a[p][q])
                tt = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                cc = 1 / math.sqrt(tt * tt + 1)
                ss = tt * cc
                for k in range(n):
                    a[k][p], a[k][q] = cc * a[k][p] - ss * a[k][q], ss * a[k][p] + cc * a[k][q]
                for k in range(n):
                    a[p][k], a[q][k] = cc * a[p][k] - ss * a[q][k], ss * a[p][k] + cc * a[q][k]
                for k in range(n):
                    v[k][p], v[k][q] = cc * v[k][p] - ss * v[k][q], ss * v[k][p] + cc * v[k][q]
    return [a[i][i] for i in range(n)], v


P, z = 4, 2
half = [m for m in range(2 ** P) if bin(m).count("1") == 2]


def steps(m):
    out = []
    for i in range(P):
        j = (i + 1) % P
        for x, y in ((i, j), (j, i)):
            if m >> x & 1 and not m >> y & 1:
                lo, hi = min(x, y), max(x, y)
                between = bin(m >> (lo + 1) & ((1 << (hi - lo - 1)) - 1)).count("1")
                out.append((m ^ (1 << x) ^ (1 << y), (-1) ** between))
    return out


conf = [(u, d) for u in half for d in half]
pos = {c: i for i, c in enumerate(conf)}
K = [[0.0] * len(conf) for _ in conf]
for (u, d), i in pos.items():
    for u2, sg in steps(u):
        K[pos[u2, d]][i] -= sg
    for d2, sg in steps(d):
        K[pos[u, d2]][i] -= sg
singles = [bin(u ^ d).count("1") for u, d in conf]
bad, shown = 0, []
for w in (1.0, 4.0, 16.0, 64.0, 256.0):
    ev, vec = eigen([[K[i][j] - (w * (4 - singles[i]) / 2 if i == j else 0) for j in range(len(conf))] for i in range(len(conf))])
    for T in (0.05, 0.3, 1.0, 5.0, 40.0):
        e0 = min(ev)
        wt = [math.exp(-(e - e0) / T) for e in ev]
        Z = sum(wt)
        p = sum(wt[k] * sum(vec[i][k] ** 2 * singles[i] for i in range(len(conf))) for k in range(len(ev))) / Z / P
        E = sum(wt[k] * ev[k] for k in range(len(ev))) / Z
        kap = -(E + w * (4 - p * P) / 2) / P
        th = math.exp(-w / (4 * T))
        bad += kap > 2 * z * math.sqrt(p) + z * p + 1e-9 or w * p / 4 > kap + T * math.log(1 + 2 * th) + 1e-9 or kap > 54 * z * z / w + T * th + 1e-9
        if T == 0.05:
            shown.append("%.0f: %.4f" % (w, kap * w))
print("    lowest temperature: attraction, and energy of motion times attraction (t = 1): " + "; ".join(shown))
ok("four carriers on four places, 25 pairs of attraction and temperature: the three inequalities hold", bad == 0)

# ---- 7. numbers for a layer
kB, e, hb, me = 1.380649e-23, 1.602176634e-19, 1.054571817e-34, 9.1093837e-31
T = 300.0
EF = 8 * kB * T
dens = EF * me / (math.pi * hb ** 2) * 1e-4
print("    for 300 K in a layer with the label two: E_F at least %.3f eV, carriers at least %.2e per cm^2 times the ratio of the inertia to that of the electron; attraction at least %.3f eV" % (EF / e, dens, 4 * kB * T / e))
print("%d checks passed" % N_OK)
