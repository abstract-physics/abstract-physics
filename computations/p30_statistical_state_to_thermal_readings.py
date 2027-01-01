"""P30: the map of a statistical state on finitely many levels to its thermal readings (mean energy
and entropy), examined by the criterion for maps.  Standard library only; floating point.
"""
import math
import random

random.seed(20261227)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def gibbs(levels, beta):
    w = [math.exp(-beta * x) for x in levels]
    z = sum(w)
    return [x / z for x in w]


U = lambda w, levels: sum(a * b for a, b in zip(w, levels))
S = lambda w: -sum(x * math.log(x) for x in w if x > 0)

# ------------------------------------------------------------------ on the Gibbs family
good, least = True, 1e9
for _ in range(200):
    lv = [random.uniform(-2, 3) for _ in range(random.randint(2, 8))]
    betas = sorted(random.uniform(-3, 3) for _ in range(6))
    us = [U(gibbs(lv, b), lv) for b in betas]
    good &= all(us[i] > us[i + 1] for i in range(5))        # strictly decreasing
    b0 = random.uniform(-2, 2)
    w = gibbs(lv, b0)
    var = sum(p * x * x for p, x in zip(w, lv)) - U(w, lv) ** 2          # from the moments, not as a sum of squares
    e = 1e-5
    good &= abs((U(gibbs(lv, b0 + e), lv) - U(gibbs(lv, b0 - e), lv)) / (2 * e) + var) < 1e-7   # dU/dbeta = -Var
    good &= min(lv) < U(w, lv) < max(lv)                   # the range of the reading
    least = min(least, var)
    target = U(w, lv)                                      # the inverse: the parameter recovered from the mean energy
    lo, hi = -50.0, 50.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if U(gibbs(lv, mid), lv) > target:
            lo = mid
        else:
            hi = mid
    good &= abs((lo + hi) / 2 - b0) < 1e-8
ok("200 random families of 2 to 8 levels, parameters of either sign: the mean energy of the Gibbs weights decreases strictly along six increasing parameters, its rate is minus the variance (computed from the moments; least %.4f), it lies strictly between the least and the greatest level, and the parameter is recovered from it by bisection" % least,
   good and least > 0)
lvr = [-1.0, 0.3, 2.0]
ok("the range: as the parameter goes to plus and minus 60 the mean energy tends to the least and the greatest level (%.6f, %.6f)" % (U(gibbs(lvr, 60.0), lvr), U(gibbs(lvr, -60.0), lvr)),
   abs(U(gibbs(lvr, 60.0), lvr) + 1.0) < 1e-9 and abs(U(gibbs(lvr, -60.0), lvr) - 2.0) < 1e-9)
good = True
for _ in range(200):                                       # two different levels: every state is a Gibbs state
    e1, e2 = random.uniform(-2, 0), random.uniform(0.5, 3)
    p1 = random.uniform(0.01, 0.99)
    beta = math.log(p1 / (1 - p1)) / (e2 - e1)
    g = gibbs([e1, e2], beta)
    good &= abs(g[0] - p1) < 1e-12
ok("two different levels, 200 random states: each is the Gibbs state of the parameter log(p1/p2)/(E2 - E1), of either sign, so on two levels there is no state off the family and no loss", good)
ok("equal levels: the mean energy does not depend on the parameter, so the hypothesis of two different levels is needed",
   abs(U(gibbs([1.3] * 4, 0.2), [1.3] * 4) - U(gibbs([1.3] * 4, 2.5), [1.3] * 4)) < 1e-12)

# ------------------------------------------------------------------ off the Gibbs family
good, gaps = True, 0
for _ in range(300):
    n = random.randint(3, 7)
    lv = [random.uniform(-1, 2) for _ in range(n)]
    b0 = random.uniform(-1.5, 1.5)
    g = gibbs(lv, b0)
    # another set of weights with the same sum and the same mean energy: add a direction orthogonal to (1, E)
    d = [random.gauss(0, 1) for _ in range(n)]
    one = [1.0] * n
    def proj(v, a):
        c = sum(x * y for x, y in zip(v, a)) / sum(y * y for y in a)
        return [x - c * y for x, y in zip(v, a)]
    e1 = proj(lv, one)
    d = proj(proj(d, one), e1)
    scale = 0.5 * min(g) / max(abs(x) for x in d)
    q = [a + scale * b for a, b in zip(g, d)]
    good &= min(q) > 0 and abs(sum(q) - 1) < 1e-12 and abs(U(q, lv) - U(g, lv)) < 1e-12
    good &= S(q) < S(g)
    if S(g) - S(q) > 1e-4:
        gaps += 1
ok("300 random families of 3 to 7 levels: weights with the sum and the mean energy of a Gibbs state and not equal to it have a strictly smaller entropy (by more than 1e-4 in %d cases): the pair of readings tells the Gibbs state from the others" % gaps,
   good and gaps > 250)
lv = [0.0, 1.0, 2.0, 3.0]
p, q = [0.3, 0.1, 0.2, 0.4], [0.1, 0.3, 0.4, 0.2]
ok("the example of the note: two different sets of weights on four different levels with one mean energy (%.2f) and one entropy (%.4f)" % (U(p, lv), S(p)),
   p != q and abs(U(p, lv) - U(q, lv)) < 1e-12 and abs(S(p) - S(q)) < 1e-12 and abs(U(p, lv) - 1.7) < 1e-12
   and abs(p[1] ** 2 - p[0] * p[2]) > 0.01 and abs(q[1] ** 2 - q[0] * q[2]) > 0.01)      # neither is a Gibbs state
swap = lambda w: [w[1], w[0], w[2], w[3]]                  # a step that is one to one: the first two levels exchange their weights
ok("after the step that exchanges the weights of the first two levels (a driven step: it changes the mean energy) the two have different mean energies (%.1f and %.1f): for this step the pair of readings has no evolution of its own" % (U(swap(p), lv), U(swap(q), lv)),
   abs(U(swap(p), lv) - 1.9) < 1e-12 and abs(U(swap(q), lv) - 1.5) < 1e-12)
gb = gibbs(lv, 1.0)
relax = lambda w: [math.exp(-1) * a + (1 - math.exp(-1)) * b for a, b in zip(w, gb)]      # a step towards the Gibbs weights of parameter one
ok("after a step of relaxation towards the Gibbs weights of parameter one the two keep one mean energy (%.4f) and have different entropies (%.4f and %.4f): equal readings separate under a step of contact as well; and the identity step does induce an evolution, so the statement is about these steps, not all" % (U(relax(p), lv), S(relax(p)), S(relax(q))),
   abs(U(relax(p), lv) - U(relax(q), lv)) < 1e-12 and abs(S(relax(p)) - S(relax(q))) > 0.01)

# ------------------------------------------------------------------ evolution along the family: the thermal relation is carried
good = True
for _ in range(200):
    n = random.randint(2, 6)
    lv0 = [random.uniform(-1, 2) for _ in range(n)]
    dlv = [random.gauss(0, 1) for _ in range(n)]           # the levels move (an external parameter)
    b0, db = random.choice([-1, 1]) * random.uniform(0.3, 2), random.gauss(0, 1)    # and the parameter changes; either sign
    path = lambda t: (gibbs([a + t * b for a, b in zip(lv0, dlv)], b0 + t * db), [a + t * b for a, b in zip(lv0, dlv)])
    e = 1e-5
    (wp, lp), (wm, lm), (w0, l0) = path(e), path(-e), path(0.0)
    dU = (U(wp, lp) - U(wm, lm)) / (2 * e)
    dS = (S(wp) - S(wm)) / (2 * e)
    work = sum(a * b for a, b in zip(w0, dlv))
    good &= abs(dU - (work + dS / b0)) < 1e-6
ok("200 random paths within the Gibbs family, with moving levels and a changing parameter of either sign: the rate of the mean energy is the work term plus the rate of the entropy divided by the parameter — the thermal relation holds for the readings", good)
lv, b0 = [0.0, 1.0, 2.0], 0.8
g = gibbs(lv, b0)
d = [1.0, -2.0, 1.0]                                       # a change of the weights of sum nought; the levels fixed, so no work
e = 1e-6
rate = lambda w, d_: (S([a + e * b for a, b in zip(w, d_)]) - S([a - e * b for a, b in zip(w, d_)])) / (2 * e)
heat = lambda d_: sum(a * b for a, b in zip(lv, d_))
g2 = [0.5, 0.3, 0.2]                                       # not Gibbs weights for these levels
dirs = ([1.0, 0.0, -1.0], [1.0, -1.0, 0.0], [0.0, 1.0, -1.0])
r_non = [rate(g2, d_) / heat(d_) for d_ in dirs]
r_gib = [rate(g, d_) / heat(d_) for d_ in dirs]
ok("a change that leaves the mean energy fixed (levels 0, 1, 2; change (1, -2, 1)): at Gibbs weights the entropy is stationary; at weights that are not Gibbs weights it changes at a non-zero rate (%.3f); and the ratio of the rate of the entropy to the rate of heat along three other changes is one number at the Gibbs weights (0.8) and three numbers otherwise (%.3f, %.3f, %.3f)" % ((rate(g2, d),) + tuple(r_non)),
   abs(heat(d)) < 1e-12 and abs(rate(g, d)) < 1e-8 and abs(rate(g2, d)) > 0.05
   and all(abs(r - 0.8) < 1e-6 for r in r_gib) and max(r_non) - min(r_non) > 0.05)

print("CHECKS PASSED: %d" % N_OK)
