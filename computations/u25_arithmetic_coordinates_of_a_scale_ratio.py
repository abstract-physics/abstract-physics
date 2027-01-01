"""U25: arithmetic coordinates of a scale ratio (the study of scale actions, sections 4, 4.1,
4.2).  Standard library only; exact arithmetic for the valuations, floating point for logarithms.
"""
import math
import random
from fractions import Fraction as Fr

random.seed(20261229)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def coords(r):                                              # n_p = v_p(a) - v_p(b) for r = a/b in lowest terms
    fa, fb = factor(r.numerator), factor(r.denominator)
    out = {p: fa.get(p, 0) - fb.get(p, 0) for p in set(fa) | set(fb)}
    return {p: e for p, e in out.items() if e != 0}


def from_coords(c):
    r = Fr(1)
    for p, e in c.items():
        r *= Fr(p) ** e
    return r


def merge(c1, c2):
    out = {p: c1.get(p, 0) + c2.get(p, 0) for p in set(c1) | set(c2)}
    return {p: e for p, e in out.items() if e != 0}


rnd = lambda: Fr(random.randint(1, 5000), random.randint(1, 5000))
good = True
for _ in range(400):
    r, t, k = rnd(), rnd(), random.randint(-4, 4)
    cr, ct = coords(r), coords(t)
    good &= from_coords(cr) == r                             # reconstruction
    good &= coords(r * t) == merge(cr, ct)                   # additivity
    good &= coords(r ** k) == {p: k * e for p, e in cr.items() if k != 0}
    good &= abs(math.log(r) - sum(e * math.log(p) for p, e in cr.items())) < 1e-10
    good &= (cr == ct) == (r == t)                           # the coordinates determine the ratio
ok("400 random positive rationals: the ratio is rebuilt from its prime exponents, the exponents add under multiplication and scale under powers (negative powers included), the logarithm is their weighted sum, and equal exponents mean equal ratios", good)

good = True
for _ in range(200):                                         # any finitely supported family of integers is the coordinates of one ratio
    c = {p: random.randint(-3, 3) for p in random.sample([2, 3, 5, 7, 11, 13, 17], 4)}
    c = {p: e for p, e in c.items() if e != 0}
    good &= coords(from_coords(c)) == c
ok("200 random finitely supported families of integer exponents: each is the family of exactly one ratio", good)

# valuations do not extend continuously
vals = [(n, Fr(2 ** n + 1, 2 ** n)) for n in (1, 5, 20, 60)]
ok("the ratios (2^n + 1)/2^n tend to one (differences 2^-n) while their exponent of two is -n (%s)" % ", ".join(str(coords(r).get(2, 0)) for _, r in vals),
   all(r - 1 == Fr(1, 2 ** n) and coords(r).get(2, 0) == -n for n, r in vals))

# density of the logarithms of positive rationals, with exponents that do not settle
target = 0.737
approx = [Fr(math.exp(target)).limit_denominator(d) for d in (10, 1000, 100000, 10 ** 7)]
errs = [abs(math.log(a) - target) for a in approx]
supports = [frozenset(coords(a)) for a in approx]
ok("rational approximations of exp(0.737) with denominators up to 10, 1000, 1e5, 1e7: the logarithms approach 0.737 (errors %.1e, %.1e, %.1e, %.1e) while the families of exponents do not converge (the four sets of primes are four different sets, and the largest prime grows: %s)" % (tuple(errs) + (", ".join(str(max(sp)) for sp in supports),)),
   errs[0] > errs[1] > errs[2] > errs[3] and errs[3] < 1e-12 and len(set(supports)) == 4
   and max(supports[3]) > max(supports[0]))

# three notions: a discrete subgroup, a dense image, integral weights
q = Fr(3, 2)
logs = [math.log(q ** m) for m in range(-6, 7)]             # logarithms of the actual powers
gaps = [logs[i + 1] - logs[i] for i in range(len(logs) - 1)]
targets = [-2.31, -0.4, 0.05, 0.737, 1.9, 3.3]              # density: several targets, each approached by rationals
dens = [abs(math.log(Fr(math.exp(x)).limit_denominator(10 ** 6)) - x) for x in targets]
nearest_power = [min(abs(l - x) for l in logs) for x in targets]
ok("the powers of the one ratio 3/2 (computed as rationals) have logarithms separated by log(3/2) = %.4f and stay at least %.3f from one of six targets, while positive rationals with denominators up to 1e6 come within %.1e of every one of the six" % (math.log(q), max(nearest_power), max(dens)),
   all(abs(g - math.log(q)) < 1e-12 for g in gaps) and max(dens) < 1e-9 and max(nearest_power) > 0.1)

# calibration.  An additive response on the positive rationals is fixed by its values a_p on the primes.
# The theorem says: it is monotone only if a_p = gamma log p.  Test: for responses whose prime values are
# NOT proportional to the logarithms a pair r < t with eta(r) > eta(t) is found; for proportional ones none.
PR = [2, 3, 5, 7]


def response(a):
    return lambda r: sum(e * a[p] for p, e in coords(r).items())


def violation(a):
    eta = response(a)
    grid = sorted({Fr(2) ** i * Fr(3) ** j * Fr(5) ** k * Fr(7) ** l
                   for i in range(-4, 5) for j in range(-3, 4) for k in range(-2, 3) for l in range(-2, 3)})
    vals = [eta(r) for r in grid]
    return any(vals[i] > vals[i + 1] + 1e-12 for i in range(len(vals) - 1))


found, total = 0, 0
for _ in range(30):
    gamma = random.uniform(0.2, 3.0)
    a = {p: gamma * math.log(p) for p in PR}
    pch = random.choice(PR)
    a[pch] *= 1 + random.choice([-1, 1]) * random.uniform(0.02, 0.5)   # one prime value off the logarithm
    total += 1
    found += violation(a)
none = 0
for _ in range(30):
    gamma = random.uniform(0.2, 3.0)
    none += violation({p: gamma * math.log(p) for p in PR})
r0, eps = 1.37, 2.9
g_cal = math.log(eps) / math.log(r0)
ok("calibration on the rational branch: of 30 additive responses with one prime value 2 to 50 per cent off gamma log p, %d are not monotone on a grid of ratios with primes 2, 3, 5, 7 (a pair r < t with a larger response at r is found); of 30 with all prime values gamma log p, %d; one measured pair (r0 = 1.37, response factor 2.9) then gives gamma = log 2.9 / log 1.37 = %.4f" % (found, none, g_cal),
   found == total and none == 0 and abs(r0 ** g_cal - eps) < 1e-12)
# on a cyclic subgroup additivity alone fixes the values and nothing else: an additive response that is not gamma log
wild = lambda cdict: sum(e * {2: 1.0, 3: 5.0}.get(p, 0.0) for p, e in cdict.items())   # additive on rationals, defined by prime exponents
good = True
for _ in range(300):
    r1, r2 = rnd(), rnd()
    good &= abs(wild(coords(r1 * r2)) - wild(coords(r1)) - wild(coords(r2))) < 1e-9
good &= wild(coords(Fr(3, 2))) > wild(coords(Fr(4, 3))) + 1 and Fr(4, 3) < Fr(3, 2) and wild(coords(Fr(4, 3))) < 0
good &= all(abs(wild(coords(Fr(2) ** n)) - n * wild(coords(Fr(2)))) < 1e-12 for n in range(-5, 6))
ratio1 = wild(coords(Fr(2))) / math.log(2)
ratio2 = wild(coords(Fr(3))) / math.log(3)
ok("control: on the rationals an additive response need not be a multiple of the logarithm (exponent of two plus five times the exponent of three, additive on 300 random pairs: ratios to log r of %.3f at 2 and %.3f at 3; not monotone, the value at 4/3 is negative); on the powers of one ratio it is fixed by composition; monotonicity or continuity is what selects gamma log r" % (ratio1, ratio2),
   good and abs(ratio1 - ratio2) > 1.0)

print("CHECKS PASSED: %d" % N_OK)
