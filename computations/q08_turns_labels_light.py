"""Q08: turns and labels of the scale model and of light.
Topical paper on arithmetic tensor geometry, chapters 14 and 15.  Standard library only.
Exact arithmetic for the decomposition of the curl, for the count of the labels and of the motions (modulo a prime);
floating point for the integrals of the fields of Kedia et al. (2013) and for the linking numbers.
"""
import cmath
import math
from fractions import Fraction as Fr
from itertools import combinations_with_replacement

N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(A, B):
    n = len(A)
    out = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if A[i][k]:
                for l in range(n):
                    if B[k][l]:
                        out[i][l] += A[i][k] * B[k][l]
    return out


def spin(d):
    """Lz, L+, L- for dimension d with rational entries (L- lowers with entry one)."""
    j = Fr(d - 1, 2)
    z = [[j - i if i == k else Fr(0) for k in range(d)] for i in range(d)]
    dn = [[Fr(1) if i == k + 1 else Fr(0) for k in range(d)] for i in range(d)]
    up = [[Fr((i + 1) * (d - 1 - i)) if k == i + 1 else Fr(0) for k in range(d)] for i in range(d)]
    return z, up, dn


def kron(A, B):
    return [[a * b for a in r for b in s] for r in A for s in B]


def part1():
    for d in range(1, 6):
        j = Fr(d - 1, 2)
        Lz, Lp, Lm = spin(d)
        Sz, Sp, Sm = spin(3)
        t = [kron(Lz, Sz), kron(Lp, Sm), kron(Lm, Sp)]
        n = 3 * d
        C = [[2 * (t[0][a][b] + (t[1][a][b] + t[2][a][b]) / 2) + (2 if a == b else 0) for b in range(n)] for a in range(n)]
        sh = lambda c: [[C[a][b] - (c if a == b else 0) for b in range(n)] for a in range(n)]
        zero = all(v == 0 for r in mm(mm(C, sh(2 * j + 2)), sh(-2 * j)) for v in r)
        t1 = sum(C[a][a] for a in range(n))
        C2 = mm(C, C)
        t2 = sum(C2[a][a] for a in range(n))
        u, v = 2 * j + 2, -2 * j
        if j == 0:
            mu, mv = n, 0
        else:
            mu = (t2 - v * t1) / (u * (u - v))
            mv = (t2 - u * t1) / (v * (v - u))
        ok("curl on the closed space, place number %s: C (C - %s)(C + %s) = 0; the label %s has %s = n^2 - 1 parts, %s parts are stationary" % (j, u, 2 * j, u, mu * d, (n - mu - mv) * d), zero and mu * d == u * u - 1 and mv * d == (0 if j == 0 else v * v - 1) and n - mu - mv == (0 if j == 0 else d))


def ab(x, y, z, t=0.0):
    d = x * x + y * y + z * z - (t - 1j) ** 2
    return (x * x + y * y + z * z - t * t - 1 + 2j * z) / d, 2 * (x - 1j * y) / d, d


def field(x, y, z, p, q):
    a, b, d = ab(x, y, z)
    A = x * x + y * y + z * z - 1 + 2j * z
    ga = [2 * c / d - A * 2 * c / d ** 2 for c in (x, y, z)]
    ga[2] += 2j / d
    B = 2 * (x - 1j * y)
    gb = [-B * 2 * c / d ** 2 for c in (x, y, z)]
    gb[0] += 2 / d
    gb[1] += -2j / d
    f = p * q * a ** (p - 1) * b ** (q - 1)
    return [f * (ga[1] * gb[2] - ga[2] * gb[1]), f * (ga[2] * gb[0] - ga[0] * gb[2]), f * (ga[0] * gb[1] - ga[1] * gb[0])]


def part2(n=120):
    for p, q in ((1, 1), (2, 3), (2, 2), (3, 1), (1, 4)):
        E = P = L = K = 0.0
        for i in range(n):
            chi = math.pi * (i + .5) / n
            r = math.tan(chi / 2)
            w = r * r * (1 + r * r) / 2 * math.pi / n
            for k in range(n):
                th = math.pi * (k + .5) / n
                x, z = r * math.sin(th), r * math.cos(th)
                F = field(x, 0.0, z, p, q)
                e = [c.real for c in F]
                b = [c.imag for c in F]
                u = sum(c * c for c in e + b) / 2
                s = [e[1] * b[2] - e[2] * b[1], e[2] * b[0] - e[0] * b[2], e[0] * b[1] - e[1] * b[0]]
                g = w * math.sin(th)
                E += u * g
                P += s[2] * g
                L += x * s[1] * g
                K += r * r * u * g
        ok("labels (%d, %d): momentum, angular momentum and r^2 reading over energy %.4f, %.4f, %.4f in size" % (p, q, abs(P / E), abs(L / E), K / E), abs(abs(P / E) - p / (p + q)) < 1e-4 and abs(abs(L / E) - q / (p + q)) < 1e-4 and abs(K / E - 1) < 1e-4)


def core(p, q, ph, k, N):
    g = math.gcd(p, q)
    p1, q1 = p // g, q // g
    ra, rb = math.sqrt(p / (p + q)), math.sqrt(q / (p + q))
    pts = []
    for i in range(N):
        s = 2 * math.pi * i / N
        u = ra * cmath.exp(1j * q1 * s)
        v = rb * cmath.exp(1j * (-p1 * s + (ph + 2 * math.pi * k) / q))
        den = 1 - u.real                                      # u = (r^2 - 1 + 2iz)/(r^2 + 1), v = 2(x - iy)/(r^2 + 1)
        pts.append((v.real / den, -v.imag / den, u.imag / den))
    return pts


def link(A, B):
    n, m = len(A), len(B)
    s = 0.0
    for i in range(n):
        a, a2 = A[i], A[(i + 1) % n]
        da = [y - x for x, y in zip(a, a2)]
        ma = [(x + y) / 2 for x, y in zip(a, a2)]
        for k in range(m):
            b, b2 = B[k], B[(k + 1) % m]
            db = [y - x for x, y in zip(b, b2)]
            r = [x - (y + z) / 2 for x, y, z in zip(ma, b, b2)]
            c = (da[1] * db[2] - da[2] * db[1], da[2] * db[0] - da[0] * db[2], da[0] * db[1] - da[1] * db[0])
            s += (r[0] * c[0] + r[1] * c[1] + r[2] * c[2]) / (r[0] ** 2 + r[1] ** 2 + r[2] ** 2) ** 1.5
    return s / 4 / math.pi


def part3():
    for p, q in ((1, 1), (1, 2), (2, 1), (2, 3), (2, 2), (4, 2)):
        g = math.gcd(p, q)
        A, B = core(p, q, 0.4, 0, 420), core(p, q, 0.4 + math.pi, 0, 420)
        lk = abs(link(A, B))
        ok("labels (%d, %d): two cores of one field are linked %d times" % (p, q, round(lk)), abs(lk - p * q // g // g) < 0.02)



Q = (1 << 61) - 1
SP = [tuple(sum(1 for c in cb if c == i) for i in range(4)) for k in range(3) for cb in combinations_with_replacement(range(4), k)]
MON = [m + (e, c) for m in SP for e in range(2) for c in range(-2, 3)]        # exponents of t, x1, x2, x3, s; c of e^{cs}


def dmon(m, i):
    """Derivative of a monomial: list of (monomial, factor)."""
    if i < 4:
        return [(m[:i] + (m[i] - 1,) + m[i + 1:], m[i])] if m[i] else []
    out = [(m, m[5])] if m[5] else []
    if m[4]:
        out.append((m[:4] + (m[4] - 1, m[5]), m[4]))
    return out


def shift(m, c):
    return m[:5] + (m[5] + c,)


def equations(a, b):
    g = [(-1, 2 * a), (1, 2 * b), (1, 2 * b), (1, 2 * b), (1, 0)]              # g_ii = sign e^{c s}
    rows = {}
    for comp in range(5):
        for k, m in enumerate(MON):
            u = comp * len(MON) + k
            for i in range(5):
                for j in range(i, 5):
                    terms = []
                    if comp == j:
                        terms += [(shift(q, g[j][1]), f * g[j][0]) for q, f in dmon(m, i)]
                    if comp == i:
                        terms += [(shift(q, g[i][1]), f * g[i][0]) for q, f in dmon(m, j)]
                    if i == j and comp == 4 and g[i][1]:
                        terms.append((shift(m, g[i][1]), g[i][0] * g[i][1]))
                    for q, f in terms:
                        r = rows.setdefault((i, j, q), {})
                        r[u] = (r.get(u, 0) + f) % Q
    return rows


def rank(rows):
    piv = {}
    for r in rows.values():
        r = {k: v for k, v in r.items() if v}
        while r:
            c = min(r)
            if c not in piv:
                inv = pow(r[c], Q - 2, Q)
                piv[c] = {k: v * inv % Q for k, v in r.items()}
                break
            f = r[c]
            for k, v in piv[c].items():
                w = (r.get(k, 0) - f * v) % Q
                if w:
                    r[k] = w
                else:
                    r.pop(k, None)
    return len(piv)


def part3b():
    for p, q in ((1, 1), (2, 3), (2, 2), (3, 1)):
        good = True
        for ph, sel in ((0.0, lambda z: z.imag), (math.pi, lambda z: z.imag), (math.pi / 2, lambda z: z.real), (1.5 * math.pi, lambda z: z.real)):
            c = core(p, q, ph, 0, 3000)
            for i in range(0, 3000, 401):
                a, b = c[i], c[i + 1]
                v = [sel(z) for z in field(*[(x + y) / 2 for x, y in zip(a, b)], p, q)]
                d = [y - x for x, y in zip(a, b)]
                good &= abs(sum(x * y for x, y in zip(v, d))) > (1 - 1e-4) * math.sqrt(sum(x * x for x in d) * sum(x * x for x in v))
        ok("labels (%d, %d): the core curves are lines of the imaginary part at the phases 0 and a half circle, of the real part at the quarter circles" % (p, q), good)


def part4():
    occ = set()
    for k in range(0, 9):
        for i in range(k + 3):
            for l in range(k + 1):
                a, b = k + 1 - i - l, 1 - i + l
                occ.add((k + 2, a, b))
                occ.add((k + 2, a, -b))
    bad = 0
    for n in range(-1, 11):
        for a in range(-12, 13):
            for b in range(-12, 13):
                s = abs(a) + abs(b)
                bad += ((n, a, b) in occ) != (n >= 2 and (n + a + b) % 2 == 0 and s <= n and (s <= n - 2 or a * b != 0))
    ok("the triples of labels with n up to 10 (%d) are those of the condition of ATG.08.C01" % len(occ), bad == 0)


def part5():
    for a, b, want in ((1, 1, 15), (0, 0, 15), (0, 1, 11), (1, 0, 9), (1, 2, 8)):
        n = 5 * len(MON) - rank(equations(a, b))
        ok("block form with the factors e^(%d s) for the time and e^(%d s) for the places: %d independent motions" % (a, b, n), n == want)


part1()
part2()
part3()
part3b()
part4()
part5()
print("%d checks passed" % N_OK)
