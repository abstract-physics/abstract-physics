"""Q04: electromagnetism and rotation; loops; labels at the primes; returns of several cycles.
Topical paper on arithmetic tensor geometry, chapter 11.  Standard library only.
"""
import cmath
import math
import random
from fractions import Fraction as F

random.seed(511)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


# ---- 1. ATG.04.C01: dimension of the space of admitted evolutions, by exact linear algebra
# unknowns: real and imaginary parts of the entries of A, B, C, D at one wave vector (32 real numbers)
def var(m, i, j, im):
    v = [F(0)] * 32
    v[8 * m + 4 * im + 2 * i + j] = F(1)
    return v


def lin(*terms):
    return [sum((F(c) * v[k] for c, v in terms), F(0)) for k in range(32)]


def admitted(parity_e, parity_b, p=F(2), q=F(3)):
    c, s = F(3, 5), F(4, 5)
    R = [[c, -s], [s, c]]
    fl = [1, -1]
    par = [1, parity_e * parity_b, parity_e * parity_b, 1]
    eq = []
    for m in range(4):
        for i in range(2):
            for j in range(2):
                for im in (0, 1):
                    eq.append(lin(*[(R[k][j], var(m, i, k, im)) for k in range(2)],
                                  *[(-R[i][k], var(m, k, j, im)) for k in range(2)]))
                    # at -k: flip X flip; reflection and reality
                    eq.append(lin((fl[i] * fl[j] - par[m], var(m, i, j, im))))
                    eq.append(lin((fl[i] * fl[j] - (1 if im == 0 else -1), var(m, i, j, im))))
    for i in range(2):
        for j in range(2):
            for im, sg in ((0, 1), (1, -1)):
                eq.append(lin((1, var(0, i, j, im)), (sg, var(0, j, i, im))))
                eq.append(lin((1, var(3, i, j, im)), (sg, var(3, j, i, im))))
                eq.append(lin((p, var(1, i, j, im)), (q * sg, var(2, j, i, im))))
    turning = [lin((1, var(1, 0, 1, 1)), (-1, var(1, 1, 0, 1)))]
    d = 32 - rank(eq)
    return d, rank(eq + turning) - rank(eq)


d1, t1 = admitted(-1, 1)
d2, t2 = admitted(-1, -1)
print("    polar and axial: %d free real number(s), of which with a turning %d; both polar: %d and %d" % (d1, t1, d2, t2))
ok("one polar and one axial vector: exactly one real coefficient, and it belongs to the quarter turn", (d1, t1) == (1, 1))
ok("two polar vectors: no evolution with a turning", t2 == 0)

# ---- 2. ATG.04.T03: angular momentum of a static field, by quadrature with differentiated potentials
b2 = 1.7


def Apot(r, z):
    return r / (r * r + z * z + b2) ** 1.5


def pot(r, z):
    return 1 / math.sqrt(r * r + z * z + 1)


n, h, left, right = 300, 1e-4, 0.0, 0.0
for i in range(n):
    x = (i + 0.5) / n * math.pi / 2
    r, wr = math.tan(x), math.pi / 2 / n / math.cos(x) ** 2
    for j in range(n):
        y = (j + 0.5) / n * math.pi / 2
        z, wz = math.tan(y), math.pi / 2 / n / math.cos(y) ** 2
        if r * r + z * z > 1e7:
            continue
        k = min(h * (1 + math.hypot(r, z)), r / 2)
        Er = -(pot(r + k, z) - pot(r - k, z)) / (2 * k)
        Ez = -(pot(r, z + k) - pot(r, z - k)) / (2 * k)
        Br = -(Apot(r, z + k) - Apot(r, z - k)) / (2 * k)
        Bz = ((r + k) * Apot(r + k, z) - (r - k) * Apot(r - k, z)) / (2 * k * r)
        w = 2 * 2 * math.pi * r * wr * wz
        left += w * r * (Ez * Br - Er * Bz)
        right += w * 3 / (r * r + z * z + 1) ** 2.5 * r * Apot(r, z)
print("    field integral %.5f, charge times flux function %.5f" % (left, right))
ok("the angular momentum of the field is the integral of the charge times the flux function", abs(left / right - 1) < 2e-3)

# ---- 3. ATG.04.T02, C03: a ring of sites with random couplings of a given sum
N, theta = 12, 1.234
a = [random.uniform(-1, 1) for _ in range(N)]
a[-1] += theta - sum(a)
chi = [0.0]
for j in range(N):
    chi.append(chi[-1] + a[j] - theta / N)
worst = 0
for m in range(N):
    psi = [cmath.exp(1j * (2 * math.pi * m * j / N + chi[j])) for j in range(N)]
    lam = 2 * math.cos((2 * math.pi * m - theta) / N)
    for j in range(N):
        v = cmath.exp(-1j * a[j]) * psi[(j + 1) % N] + cmath.exp(1j * a[j - 1]) * psi[j - 1]
        worst = max(worst, abs(v - lam * psi[j]))
ok("the levels of the ring depend on the sum of the couplings only", worst < 1e-12)
lev = lambda th: sorted(round(2 * math.cos((2 * math.pi * m - th) / N), 10) for m in range(N))
ok("they return after one period of the flux and not at half a period", lev(theta) == lev(theta + 2 * math.pi) and lev(theta) != lev(theta + math.pi))


# ---- 4. ATG.04.T04, T05, C06: labels at the primes
def val(p, m):
    k = 0
    while m % p == 0:
        m, k = m // p, k + 1
    return k


PR = [p for p in range(2, 40) if all(p % q for q in range(2, p))]
bad = 0
for m in range(-39, 40):
    if m == 0:
        continue
    M = 2 * abs(m)
    kernel = sum(1 for j in range(M) if (j * m) % M == 0)
    loss = sum(val(p, m) * math.log(p) for p in PR)
    bad += kernel != abs(m) or abs(math.log(abs(m)) - loss) > 1e-12 or (loss == 0) != (m in (1, -1))
ok("labels from -39 to 39: phases not told apart, sum of the losses, and the two labels without loss", bad == 0)
bad = 0
for _ in range(400):
    ns = [random.choice([-1, 1]) * random.randint(1, 36) for _ in range(random.randint(1, 4))]
    M = 1
    for m in ns:
        M = M * abs(m) // math.gcd(M, abs(m))
    kernel = sum(1 for j in range(M) if all((j * m) % M == 0 for m in ns))
    local = all(any(m % p for m in ns) for p in PR)
    s = sum(min(val(p, m) for m in ns) * math.log(p) for p in PR)
    bad += (kernel == 1) != local or abs(math.log(kernel) - s) > 1e-12
ok("400 sets of labels: all phases told apart exactly when at every prime one label has no loss", bad == 0)
ok("labels 2 and 3 together, and the constituents 2 and -1 in the unit e/3, lose nothing; isolated bodies 3 and -3 lose log 3",
   math.gcd(2, 3) == 1 and math.gcd(2, 1) == 1 and math.gcd(3, 3) == 3)


# ---- 5. ATG.04.T06, C07: returns of several cycles
def solve(K, t):
    m = [[F(x) for x in r] + [F(y)] for r, y in zip(K, t)]
    k, det = len(m), F(1)
    for c in range(k):
        p = next((i for i in range(c, k) if m[i][c] != 0), None)
        if p is None:
            return None, 0
        if p != c:
            m[c], m[p], det = m[p], m[c], -det
        det *= m[c][c]
        m[c] = [x / m[c][c] for x in m[c]]
        for i in range(k):
            if i != c:
                m[i] = [x - m[i][c] * y for x, y in zip(m[i], m[c])]
    return [r[-1] for r in m], int(det)


def first_return(x):
    m = 1
    for v in x:
        m = m * v.denominator // math.gcd(m, v.denominator)
    return m


for K, t, want in (([[1]], [1], (1, 1, F(1))), ([[3]], [1], (3, 3, F(1, 3))),
                   ([[3, 2], [2, 3]], [1, 1], (5, 5, F(2, 5))), ([[3, 1], [1, 3]], [1, 1], (8, 4, F(1, 2)))):
    x, d = solve(K, t)
    s = sum(a * b for a, b in zip(x, t))
    ok("K = %s: determinant %d, first return %d, conductance %s" % (K, d, first_return(x), s), (d, first_return(x), s) == want)
cnt = 0
for _ in range(2000):
    r = random.randint(1, 4)
    K = [[0] * r for _ in range(r)]
    for i in range(r):
        for j in range(i, r):
            K[i][j] = K[j][i] = random.randint(-4, 4)
    t = [random.randint(-3, 3) for _ in range(r)]
    x, d = solve(K, t)
    if x is None:
        continue
    m, s = first_return(x), sum(a * b for a, b in zip(x, t))
    cnt += 1
    if d % m or m % s.denominator:
        raise SystemExit("FAILED return")
ok("%d random matrices: the first return divides the determinant, the denominator divides the first return" % cnt, cnt > 1500)
print("%d checks passed" % N_OK)
