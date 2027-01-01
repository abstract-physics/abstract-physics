"""Q03: cycles and recurrence, the level curve of the equality of two block sums, the two-channel model.
Topical paper on arithmetic tensor geometry, chapter 10.  Standard library only; floating point with stated tolerances.
"""
import math
import random

random.seed(503)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


CONSTRUCTED = [0]


def okc(name, cond):
    """An assertion that confirms a definition, an algebraic identity or a constructed case: asserted,
    printed with its mark, and counted apart from the checks."""
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1
    print("ok  " + name + "  [confirms a definition, an identity or a constructed case]")


# ------------------------------------------------------------------ the cycle of the bipartite graph on two pairs
verts = ["A", "B", "0", "inf"]
edges = [(u, d) for u in ("A", "B") for d in ("0", "inf")]
coef = {("A", "0"): 1, ("A", "inf"): -1, ("B", "0"): -1, ("B", "inf"): 1}       # (e_A - e_B) (x) (e_0 - e_inf)
boundary = {v: 0 for v in verts}
for (u, d), c in coef.items():
    boundary[d] += c
    boundary[u] -= c
ok("the chain (e_A - e_B) x (e_0 - e_inf) on the four edges of the bipartite graph has boundary zero, and 4 edges - 4 vertices + 1 = 1 independent cycle",
   all(v == 0 for v in boundary.values()) and len(edges) - len(verts) + 1 == 1)
for _ in range(20):
    AG = BG = random.uniform(-3, 3)                                # an instance of the first form: equal outcomes
    image = {d: coef[("A", d)] * AG + coef[("B", d)] * BG for d in ("0", "inf")}
    if any(abs(x) > 1e-15 for x in image.values()):
        raise SystemExit("FAILED cancellation in a common reading")
okc("with equal outcomes of the two actions the cycle cancels in the common reading (20 cases): a formal cycle that is not zero can have image zero", True)

# ------------------------------------------------------------------ the level curve
def level(D, u, v):
    return 2 ** ((u + v) / (u + D)) + 2 ** ((u - v) / (u + D)) - 1 - 2 ** (2 * D / (u + D))


def root(D, v):
    lo, hi = D, D
    while level(D, hi, v) <= 0:
        hi = 2 * hi + 1
    for _ in range(200):
        mid = (lo + hi) / 2
        if level(D, mid, v) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


u0 = root(1.0, 0.0)
y0 = math.sqrt((u0 * u0 - 1) * 1) / 2
ok("D = 1, v = 0: the root is u = %.8f and the height of the curve above the midpoint is %.8f" % (u0, y0),
   abs(u0 - 1.15791748) < 1e-8 and abs(y0 - 0.29187878) < 1e-8)
ok("that height is below 1/2, the radius of the only circle through both end points that the symmetry allows: the closed curve is not a circle", y0 < 0.5)
mono, ends, inside = True, True, True
for D in (0.5, 1.0, 3.0):
    for k in range(-20, 21):
        v = D * k / 20
        us = [D + D * j / 10 for j in range(0, 60)]
        vals = [level(D, u, v) for u in us]
        mono &= all(b > a for a, b in zip(vals, vals[1:]))
        if abs(k) == 20:
            ends &= abs(level(D, D, v)) < 1e-12 and abs(root(D, v) - D) < 1e-9
        else:
            inside &= level(D, D, v) < 0 and root(D, v) > D
ok("three distances D and 41 values of v each: the function increases strictly in u on u >= D, vanishes at u = D exactly at the two ends v = +-D, and has its root above D in between; for large u it is close to 2 (within 1e-6 at u = 1e9 for each of the three distances and v = 0.3 D; %.6f at D = 1)" % level(1.0, 1e9, 0.3),
   mono and ends and inside and all(abs(level(D_, 1e9 * D_, 0.3 * D_) - 2) < 1e-6 for D_ in (0.5, 1.0, 3.0)))
# the points of the curve satisfy the equality of the two block sums with their own width
worst = 0.0
for k in range(-19, 20):
    D = 1.0
    v = D * k / 20
    u = root(D, v)
    x = (D * D + u * v) / (2 * D)
    y = math.sqrt(max(0.0, (u * u - D * D) * (D * D - v * v))) / (2 * D)
    a, b = math.hypot(x, y), math.hypot(x - D, y)
    W = (a + b + D) / 2
    worst = max(worst, abs(2 ** (a / W) + 2 ** (b / W) - 1 - 2 ** (D / W)), abs(a + b - u), abs(a - b - v))
ok("39 points of the curve, from their coordinates: the distances reproduce u and v and satisfy 2^(a/W) + 2^(b/W) = 1 + 2^(D/W) with W = (a + b + D)/2 (largest deviation %.1e)" % worst, worst < 1e-9)

# ------------------------------------------------------------------ balances
J = 0.37
rate = [J - J, J - J, J - J]                                       # a steady circulation 1 -> 2 -> 3 -> 1
okc("a steady circulation of %.2f round three stores: every store is stationary while each edge carries %.2f in a time of 10" % (J, 10 * J),
   all(r == 0 for r in rate) and abs(10 * J - 3.7) < 1e-12)
okc("the example of a cycle between 600 K and 300 K: work 200 J per cycle, entropy given to the reservoirs -1 + 4/3 = 1/3 J/K",
   600 - 400 == 200 and abs(-600 / 600 + 400 / 300 - 1 / 3) < 1e-15)
for p, q in ((0.3, 0.2), (0.25, 0.25), (0.1, 0.6)):
    P = [[1 - p - q, p, q], [q, 1 - p - q, p], [p, q, 1 - p - q]]   # row: from, column: to
    pi = [1 / 3] * 3
    stat = [sum(pi[i] * P[i][j] for i in range(3)) for j in range(3)]
    cur = pi[0] * P[0][1] - pi[1] * P[1][0]
    rel = sum(pi[i] * P[i][j] * math.log(P[i][j] / P[j][i]) for i in range(3) for j in range(3) if i != j)
    if not (max(abs(a - b) for a, b in zip(stat, pi)) < 1e-15 and abs(cur - (p - q) / 3) < 1e-15
            and abs(rel - (p - q) * math.log(p / q)) < 1e-12 and rel >= -1e-15):
        raise SystemExit("FAILED ring")
ok("a ring of three states with rates p, q: the uniform law is stationary, the current of an edge is (p - q)/3, and the relative entropy of a step against its reverse is (p - q) log(p/q) >= 0, zero at p = q", True)


def simpson(f, a, b, m=4000):
    h = (b - a) / m
    return h / 3 * sum((1 if i in (0, m) else 4 if i % 2 else 2) * f(a + i * h) for i in range(m + 1))


worst = 0.0
for _ in range(20):
    X, Y, phi = random.uniform(0.5, 2), random.uniform(0.5, 2), random.uniform(-3, 3)
    val = simpson(lambda t: Y * math.cos(t - phi) * (-X * math.sin(t)), 0, 2 * math.pi)
    worst = max(worst, abs(val + math.pi * X * Y * math.sin(phi)))
ok("20 loops x = X cos t, y = Y cos(t - phi): the integral of y dx over a period is -pi X Y sin phi (largest deviation %.1e); both readings return while the integral need not vanish" % worst, worst < 1e-9)
ratio = math.sqrt(2)
best = min((abs(n * ratio - round(n * ratio)), n) for n in range(1, 2000))
ok("frequencies in the ratio sqrt 2: among the multiples n = 1 to 1999 none is a whole number of periods, and one comes within %.1e of it (n = %d), below 1/2000" % best, best[0] < 1 / 2000 and best[0] > 0)

# ------------------------------------------------------------------ the two-channel model
w = 1.3


def psi(t):
    return (math.cos(w * t), -1j * math.sin(w * t))


def entropy(p):
    return -sum(x * math.log(x) for x in (p, 1 - p) if x > 0)


h = 1e-6
worst = 0.0
for _ in range(30):
    t = random.uniform(0, 10)
    d = [(a - b) / (2 * h) for a, b in zip(psi(t + h), psi(t - h))]
    Xpsi = (-1j * w * psi(t)[1], -1j * w * psi(t)[0])
    worst = max(worst, abs(d[0] - Xpsi[0]), abs(d[1] - Xpsi[1]))
    norm = abs(psi(t)[0]) ** 2 + abs(psi(t)[1]) ** 2
    worst = max(worst, abs(norm - 1))
ok("the state cos(wt)|10> - i sin(wt)|01>: its derivative is the fixed element -i w sigma_x applied to it, and its norm is one (30 times, largest deviation %.1e)" % worst, worst < 1e-8)
T = math.pi / w
per_p = max(abs(math.cos(w * (t + T)) ** 2 - math.cos(w * t) ** 2) for t in (0.1 * k for k in range(60)))
per_S = max(abs(entropy(math.cos(w * (t + T / 2)) ** 2) - entropy(math.cos(w * t) ** 2)) for t in (0.1 * k for k in range(60)))
not_p = max(abs(math.cos(w * (t + T / 2)) ** 2 - math.cos(w * t) ** 2) for t in (0.1 * k for k in range(60)))
vec = max(abs(a + b) for t in (0.1 * k for k in range(60)) for a, b in zip(psi(t + T), psi(t)))
vec2 = max(abs(a - b) for t in (0.1 * k for k in range(60)) for a, b in zip(psi(t + 2 * T), psi(t)))
ok("periods: the occupation and the local energy repeat after pi/w and not after pi/(2w) (difference %.2f); the local entropy repeats after pi/(2w); the vector changes sign after pi/w and returns after 2 pi/w" % not_p,
   per_p < 1e-12 and per_S < 1e-12 and not_p > 0.5 and vec < 1e-12 and vec2 < 1e-12)
rows = [(th, math.cos(th) ** 2, entropy(math.cos(th) ** 2)) for th in (0, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi)]
ok("the table of the chapter: occupation 1, 1/2, 0, 1/2, 1 and entropy 0, log 2, 0, log 2, 0 at theta = 0, pi/4, pi/2, 3pi/4, pi",
   all(abs(a - b) < 1e-12 for a, b in zip([r[1] for r in rows], [1, 0.5, 0, 0.5, 1]))
   and all(abs(a - b) < 1e-12 for a, b in zip([r[2] for r in rows], [0, math.log(2), 0, math.log(2), 0])))
Estar = 2.0
cur = [(Estar * (math.cos(w * (t - h)) ** 2 - math.cos(w * (t + h)) ** 2) / (2 * h), Estar * w * math.sin(2 * w * t)) for t in (0.3, 1.1, 2.9)]
ok("the current from the first channel to the second is E w sin(2 w t): opposite at theta = pi/4 and 3 pi/4, where all tabulated readings agree",
   all(abs(a - b) < 1e-6 for a, b in cur) and Estar * w * math.sin(2 * (math.pi / 4)) == -Estar * w * math.sin(2 * (3 * math.pi / 4)))

# the loss at two of the two encodings, and the two protocols of the scale
loss2 = lambda lam: math.log(2 / (1 + 2 ** (-lam)))
lams = [0.1 * k for k in range(1, 80)]
loss_diag = lambda v, lam: math.log(len(v)) - math.log(sum(2 ** (-lam * x) for x in v))   # exponents of two of the diagonal entries
ok("the encoding diag(1, 2): its loss at two, log(2 / (1 + 2^-lambda)), increases strictly with the scale towards log 2 and has the slope log 2 / (1 + 2^lambda); the identity has loss zero",
   all(abs(loss_diag([0, 0], l)) < 1e-15 and abs(loss_diag([0, 1], l) - loss2(l)) < 1e-12 for l in (0.5, 1.0, 3.0)) and all(b > a for a, b in zip(map(loss2, lams), map(loss2, lams[1:]))) and loss2(40) < math.log(2) and math.log(2) - loss2(40) < 1e-11
   and all(abs((loss2(l + 1e-6) - loss2(l - 1e-6)) / 2e-6 - math.log(2) / (1 + 2 ** l)) < 1e-8 for l in (0.5, 1.0, 3.0)))
alpha = 0.4
scan = lambda t: math.exp(alpha * math.cos(2 * w * t))
ok("with the scale driven in time as exp(alpha cos 2wt) the loss repeats with the period pi/w; along a sweep that only increases it never repeats: a return driven in time is not a period of the scale",
   max(abs(loss2(scan(t + T)) - loss2(scan(t))) for t in (0.1 * k for k in range(60))) < 1e-12
   and len({round(loss2(l), 12) for l in lams}) == len(lams))

# a function of the scale that repeats under a dilation and does not decrease is constant
q = 1.7
f = lambda l: math.sin(2 * math.pi * math.log(l) / math.log(q))    # repeats under l -> q l, but is not monotone
g = lambda l: math.floor(math.log(l) / math.log(q))               # monotone, does not repeat
ok("controls for the obstruction: a function that repeats under the dilation by 1.7 without being monotone, and a monotone function that does not repeat; both hypotheses are needed",
   abs(f(q * 2.3) - f(2.3)) < 1e-12 and f(1.2) > f(1.5 * 1.2) and g(q * 2.3) == g(2.3) + 1 and all(g(b) >= g(a) for a, b in zip(lams, lams[1:])))

print("CHECKS PASSED: %d" % N_OK)
print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0])
