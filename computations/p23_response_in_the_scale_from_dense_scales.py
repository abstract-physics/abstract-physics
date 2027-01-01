"""P23: the response in the scale recovered from a dense set of scales.
The part of the theory on discrete and continuous descriptions, in the model of
Theorem 6 (U18) and in a random model with samples.  Standard library only; floating point with stated
tolerances.
"""
import math
import random

random.seed(20261223)
N_OK = 0
TOL = 1e-11


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def vp(k, p):
    v = 0
    while k % p == 0:
        k //= p
        v += 1
    return v


def loss(avec, lam):
    """log n - log sum_k exp(-lam a_k): the loss of one place (U18, statement 3)"""
    return math.log(len(avec)) - math.log(sum(math.exp(-lam * a) for a in avec))


# ------------------------------------------------------------ the model of Theorem 6: T_n, all primes up to n
for n in (6, 12, 30):
    places = [[vp(k, p) * math.log(p) for k in range(1, n + 1)] for p in primes_upto(n)]
    h = sum(sum(a) for a in places) / n
    ok("n = %d: the constant h is log(n!) / n" % n, abs(h - math.lgamma(n + 1) / n) < 1e-12)
    grid = [0.05 * 1.35 ** i for i in range(20)]
    good = True
    for i, a in enumerate(grid):
        for b in grid[i + 1:]:
            tot = 0.0
            for av in places:
                La, Lb = loss(av, a), loss(av, b)
                good &= (-TOL <= Lb - La <= (b - a) * La / a + TOL) and Lb / b <= La / a + TOL
                tot += abs(Lb - La)
            good &= sum(loss(av, a) for av in places) <= a * h + TOL and tot <= (b - a) * h + TOL
    ok("n = %d: at every place the loss does not decrease, its ratio to the scale does not increase, and the change between two scales is bounded as in the theory's (20); summed over the places the change is at most (b - a) h, 190 pairs" % n, good)

# ------------------------------------------------------------ a model with samples: 40 places, 5 samples each
P, Sm, n = 40, 5, 6
model = [[[random.choice((0.0, 0.0, random.random() * 3)) for _ in range(n)] for _ in range(Sm)] for _ in range(P)]
h = sum(sum(sum(av) / n for av in pl) / Sm for pl in model)


def vec(lam):
    return [loss(av, lam) for pl in model for av in pl]


def norm1(u, v):                     # the norm of the sum over places of the mean over samples
    return sum(abs(x - y) for x, y in zip(u, v)) / Sm


good = True
worst = 0.0
for trial in range(200):
    a = random.uniform(0.01, 6)
    b = a + random.uniform(0.0, 3)
    d = norm1(vec(a), vec(b))
    good &= d <= (b - a) * h + TOL and sum(vec(a)) / Sm <= a * h + TOL
    if b > a:                                       # the hypotheses sample by sample
        good &= all(0 <= x <= y + TOL and y / b <= x / a + TOL for x, y in zip(vec(a), vec(b)))
    if b > a:
        worst = max(worst, d / ((b - a) * h))
ok("with samples: at every sample the loss is non-negative, does not decrease and has a ratio to the scale that does not increase; the mean loss is at most a h and the mean absolute change between two scales at most (b - a) h, 200 random pairs", good)
ok("the bound is used to between a tenth and the whole of its value (largest ratio %.3f)" % worst, 0.1 < worst <= 1 + 1e-9)

# ------------------------------------------------------------ recovery from the dense set of scales 2^i 3^j
target = math.sqrt(5)
l2, l3, lt = math.log(2), math.log(3), math.log(target)
cands = []
for j in range(-3000, 3001):                       # for each power of three the nearest power of two
    i = round((lt - j * l3) / l2)
    cands.append(math.exp(i * l2 + j * l3))
Lt = vec(target)
seq_b = [max(c for c in cands if c <= target - d / 2) for d in (1e-1, 1e-2, 1e-3, 1e-4)]
seq_a = [min(c for c in cands if c >= target + d / 2) for d in (1e-1, 1e-2, 1e-3, 1e-4)]
ok("scales 2^i 3^j approach the square root of five from below and from above to within %.1e and %.1e" % (target - seq_b[-1], seq_a[-1] - target),
   0 < target - seq_b[-1] < 1e-3 and 0 < seq_a[-1] - target < 1e-3)
errs_b = [norm1(vec(s), Lt) for s in seq_b]
errs_a = [norm1(vec(s), Lt) for s in seq_a]
ok("the values at those scales approach the value at the square root of five, within h times the distance of the scales, on both sides",
   all(e <= h * abs(s - target) + TOL for e, s in zip(errs_b + errs_a, seq_b + seq_a)) and errs_b[-1] < errs_b[0] and errs_a[-1] < errs_a[0])
# the value at the square root of five built from samples alone: interpolation between the two nearest samples
sb, sa = seq_b[-1], seq_a[-1]
w = (target - sb) / (sa - sb)
built = [(1 - w) * x + w * y for x, y in zip(vec(sb), vec(sa))]
ok("the value at the square root of five built from the two nearest samples alone differs from the value there by %.1e in the mean norm, within h times the gap of the samples (%.1e)" % (norm1(built, Lt), h * (sa - sb)),
   norm1(built, Lt) <= h * (sa - sb) + TOL and norm1(built, Lt) < 1e-3 * norm1(vec(seq_b[0]), Lt))
# dilation of the scale by an element of the sample set: the family lam -> L(6 lam) has the constant 6 h
worst6 = 0.0
for trial in range(200):
    a = random.uniform(0.01, 1.0)
    b = a + random.uniform(0.001, 0.5)
    worst6 = max(worst6, norm1(vec(6 * a), vec(6 * b)) / (b - a))
ok("the family dilated by 6 = 2 * 3 changes by at most 6 h per unit of scale, and by more than h for some pair (largest rate %.2f h)" % (worst6 / h),
   h < worst6 <= 6 * h + TOL)
# two families that agree on the dense scales and are both bounded in this way agree everywhere; one that is not bounded need not
# control (the theory's): the additive map F(i log 2 + j log 3) = i on the dense group is not bounded in this way
i1, j1 = min(((abs(i * math.log(2) + j * math.log(3)), i, j) for i in range(1, 400) for j in range(-400, 0)), key=lambda t: t[0])[1:]
small = i1 * math.log(2) + j1 * math.log(3)
ok("control: the additive map reading the exponent of two changes by %d over a step of the logarithm of the scale of %.2e: density without the bound gives no extension" % (i1, abs(small)),
   abs(small) < 5e-3 and i1 >= 50)
sq = lambda lam: lam * lam
viol = sum(1 for _ in range(100) for a in [random.uniform(0.1, 3)] for b in [a + random.uniform(0.01, 2)]
           if sq(b) - sq(a) > (b - a) * sq(a) / a + TOL)
ok("control: the square of the scale, whose ratio to the scale increases, violates the bound on the change at every one of 100 random pairs", viol == 100)
# ------------------------------------------------------------ one integer: the bound is attained
for nn in (12, 360, 1001):
    ps = primes_upto(nn)
    L = lambda lam: [lam * vp(nn, p) * math.log(p) for p in ps]
    a, b = 0.7, 1.9
    ok("one integer %d: the losses add to the scale times its logarithm, and the change between two scales is exactly (b - a) log n" % nn,
       abs(sum(L(a)) - a * math.log(nn)) < 1e-12 and abs(sum(abs(x - y) for x, y in zip(L(a), L(b))) - (b - a) * math.log(nn)) < 1e-12)

# ------------------------------------------------------------ a change of the tensor is a separate term
T1 = [[vp(k, p) * math.log(p) for k in range(1, 7)] for p in (2, 3, 5)]
T2 = [[vp(k, p) * math.log(p) for k in (1, 2, 3, 4, 5, 12)] for p in (2, 3, 5)]
a, b = 0.8, 1.7
whole = sum(abs(loss(x, b) - loss(y, a)) for x, y in zip(T2, T1))
split = sum(abs(loss(x, b) - loss(y, b)) for x, y in zip(T2, T1)) + sum(abs(loss(y, b) - loss(y, a)) for y in T1)
h1 = sum(sum(y) for y in T1) / 6
b_near = a + 1e-6
fixed_near = sum(abs(loss(x, b_near) - loss(y, b_near)) for x, y in zip(T2, T1))
ok("a change of the tensor together with the scale: the term at fixed scale (%.3f) does not vanish as the two scales approach each other, while the bound (b - a) h on the term at fixed tensor does: it needs its own estimate" % fixed_near,
   fixed_near > 1e3 * (b_near - a) * h1 and sum(abs(loss(y, b) - loss(y, a)) for y in T1) <= (b - a) * h1 + TOL)

print("CHECKS PASSED: %d" % N_OK)
