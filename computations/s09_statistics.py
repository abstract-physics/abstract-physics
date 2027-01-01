#!/usr/bin/env python3
"""S09: statistics across scale; SSGT V2, sections 19, 20, 21.

Exact rational arithmetic unless a line says otherwise.

1. 19.1: joint law mu(ds) nu_s(dxi) on finite sets: the mean is the mu-average of the fixed-scale
   means; with mu a point mass at f the mean is m(f) (graph evaluation); two joint laws of a pair
   of scales with the same single-scale laws and different pairing.
2. 19.2: the measure rho sqrt(h) ds: under s = psi(u) with h_u = h_s (ds/du)^2 the integral is
   unchanged (polynomial substitution s = u^2 on [0, 1], integrated exactly); the example
   h = (1 + s)^2, rho = 1, X = s: Z = 3/2 and the mean 5/9, against 1/2 for uniform ds.
   Planted failure: a second metric factor for a density already given relative to ds.
3. 19.3: Var(X) = within + between, for random finite laws; Var(Y) = sum C(s,u) mu(s) mu(u) for
   random scale fields; the example with correlation r: 0, 1/2, 1 for r = -1, 0, 1 from three
   joint laws with identical single-scale laws.
4. 19.4: lengths 1, 3: mean length 2, root of the mean square sqrt(5) (compared by squares).
5. 20.1: dY/dlambda = sum (d_lambda w)(m - Y) + sum w d_lambda m for weights and readouts
   polynomial in lambda (normalized weights), as polynomials.
6. 20.2: with positive rational weights W in place of exp(-V): O_eff, and the recovery of the
   weighted expectation after multiplying by Z and summing over X; an equiprobable sign has
   conditional mean 0 and conditional mean square 1; the first variation at p_* is
   (1 - ln Z) sum h1 Q (floating point, central differences).
7. 21: the two-scale model: the reduced second-order equation from the two first-order ones (as
   polynomial identities in the characteristic roots); Route I and Route II agree; a = 2, b = 1,
   t = ln 2 (decay factors 1/8 and 1/2 exactly): pairs (2, 0) and (0, 2) have mean 1 and
   variance 1 and give 1/8 and 1/2; the contrast is recovered from (m, m'); at b = 0 two pairs
   with the same mean give the same mean at all times. The closed form with cosh and sinh in
   floating point.
Standard library only.
"""
import itertools
import math
import random
from fractions import Fraction as F

random.seed(20261220)
ok = {}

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

rpos = lambda: F(random.randrange(1, 9), random.randrange(1, 5))
rq = lambda: F(random.randrange(-6, 7), random.randrange(1, 4))


def norm(v):
    t = sum(v)
    return [x / t for x in v]


# 1
one = True
for _ in range(200):
    nS, nX = random.randrange(2, 5), random.randrange(2, 5)
    mu = norm([rpos() for _ in range(nS)])
    nu = [norm([rpos() for _ in range(nX)]) for _ in range(nS)]
    X = [[rq() for _ in range(nX)] for _ in range(nS)]
    joint_mean = sum(mu[s] * nu[s][x] * X[s][x] for s in range(nS) for x in range(nX))
    m = [sum(nu[s][x] * X[s][x] for x in range(nX)) for s in range(nS)]
    one &= joint_mean == sum(mu[s] * m[s] for s in range(nS))
    one &= sum(mu[s] * nu[s][x] for s in range(nS) for x in range(nX)) == 1
    f = random.randrange(nS)
    delta = [F(int(s == f)) for s in range(nS)]
    one &= sum(delta[s] * nu[s][x] * X[s][x] for s in range(nS) for x in range(nX)) == m[f]
# two joint laws on {-1, 1}^2 with the same marginals (uniform) and different pairing
jA = {(1, 1): F(1, 2), (-1, -1): F(1, 2)}
jB = {(a, b): F(1, 4) for a in (1, -1) for b in (1, -1)}
marg = lambda j, i: {v: sum(p for k, p in j.items() if k[i] == v) for v in (1, -1)}
one &= all(marg(jA, i) == marg(jB, i) for i in (0, 1)) and jA != jB
ok[1] = one
print("1. joint law mu nu_s: mean = average of the fixed-scale means; a point mass gives graph evaluation; equal "
      "single-scale laws with different pairing: %s" % one)


# 2  polynomials in one variable as coefficient lists
def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def pcomp(p, q):                                # p(q(u))
    out, power = [F(0)], [F(1)]
    for c in p:
        out = [(out[i] if i < len(out) else 0) + c * (power[i] if i < len(power) else 0) for i in range(max(len(out), len(power)))]
        power = pmul(power, q)
    return out


pint01 = lambda p: sum(c / (k + 1) for k, c in enumerate(p))
pder = lambda p: [k * p[k] for k in range(1, len(p))] or [F(0)]
two = True
planted = False
sqrt_h = [F(1), F(1)]                            # sqrt(h) = 1 + s
Xs = [F(0), F(1)]                                # X = s
Z = pint01(sqrt_h)
mean = pint01(pmul(Xs, sqrt_h)) / Z
two &= Z == F(3, 2) and mean == F(5, 9) and pint01(Xs) == F(1, 2)
for _ in range(50):
    rho = [rpos(), rpos(), rpos()]
    Xr = [rq(), rq(), rq()]
    psi = [F(0), F(0), F(1)]                     # s = u^2 maps [0, 1] to [0, 1]
    lhs = pint01(pmul(pmul(rho, Xr), sqrt_h))
    sqrt_hu = pmul(pcomp(sqrt_h, psi), pder(psi))            # sqrt(h_u) = sqrt(h_s) ds/du
    rhs = pint01(pmul(pmul(pcomp(rho, psi), pcomp(Xr, psi)), sqrt_hu))
    two &= lhs == rhs
    # a density given relative to ds: only the Jacobian; a second metric factor changes the value
    dens = rho
    right = pint01(pmul(pmul(pcomp(dens, psi), pcomp(Xr, psi)), pder(psi)))
    wrong = pint01(pmul(pmul(pmul(pcomp(dens, psi), pcomp(Xr, psi)), pder(psi)), pcomp(sqrt_h, psi)))
    two &= right == pint01(pmul(dens, Xr))
    planted |= wrong != right
ok[2] = two and planted
print("2. Z = 3/2, mean 5/9 against 1/2; the integral with rho sqrt(h) ds is unchanged under s = u^2 (exact): %s; "
      "planted failure (second metric factor) reported: %s" % (two, planted))

# 3
three = True
for _ in range(200):
    nS, nX = random.randrange(2, 5), random.randrange(2, 5)
    mu = norm([rpos() for _ in range(nS)])
    nu = [norm([rpos() for _ in range(nX)]) for _ in range(nS)]
    X = [[rq() for _ in range(nX)] for _ in range(nS)]
    m = [sum(nu[s][x] * X[s][x] for x in range(nX)) for s in range(nS)]
    Xbar = sum(mu[s] * m[s] for s in range(nS))
    total = sum(mu[s] * nu[s][x] * (X[s][x] - Xbar) ** 2 for s in range(nS) for x in range(nX))
    within = sum(mu[s] * sum(nu[s][x] * (X[s][x] - m[s]) ** 2 for x in range(nX)) for s in range(nS))
    between = sum(mu[s] * (m[s] - Xbar) ** 2 for s in range(nS))
    three &= total == within + between
    # a random scale field: samples omega with probabilities P, X_s(omega)
    nO = random.randrange(2, 6)
    P = norm([rpos() for _ in range(nO)])
    Xf = [[rq() for _ in range(nO)] for _ in range(nS)]
    mf = [sum(P[o] * Xf[s][o] for o in range(nO)) for s in range(nS)]
    Y = [sum(mu[s] * Xf[s][o] for s in range(nS)) for o in range(nO)]
    EY = sum(P[o] * Y[o] for o in range(nO))
    varY = sum(P[o] * (Y[o] - EY) ** 2 for o in range(nO))
    C = [[sum(P[o] * (Xf[s][o] - mf[s]) * (Xf[u][o] - mf[u]) for o in range(nO)) for u in range(nS)] for s in range(nS)]
    three &= varY == sum(C[s][u] * mu[s] * mu[u] for s in range(nS) for u in range(nS))
vals = []
laws = {-1: {(1, -1): F(1, 2), (-1, 1): F(1, 2)}, 0: jB, 1: jA}
for r in (-1, 0, 1):
    j = laws[r]
    three &= marg(j, 0) == marg(jB, 0) and marg(j, 1) == marg(jB, 1)        # identical single-scale laws
    corr = sum(p * a * b for (a, b), p in j.items())
    varY = sum(p * (F(a + b, 2)) ** 2 for (a, b), p in j.items())
    three &= corr == r and varY == F(1 + r, 2)
    vals.append(varY)
three &= vals == [0, F(1, 2), 1]
ok[3] = three
print("3. Var(X) = within + between; Var(Y) = sum C mu mu (exact, 200 random laws each); correlation r: %s: %s"
      % ([str(v) for v in vals], three))

# 4
lengths = [F(1), F(3)]
mean_len = sum(lengths) / 2
mean_sq = sum(x * x for x in lengths) / 2
four = mean_len == 2 and mean_sq == 5 and mean_len ** 2 != mean_sq
ok[4] = four
print("4. lengths 1, 3: mean length 2; mean square 5 (root sqrt 5): %s" % four)

# 5  polynomials in lambda
padd = lambda p, q, c=1: [(p[i] if i < len(p) else 0) + c * (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]
strip = lambda p: (lambda q: q if q else [F(0)])([c for c in p][:max([i for i, c in enumerate(p) if c != 0], default=-1) + 1])
five = True
unnormalized_fails = False
for _ in range(100):
    nS = random.randrange(2, 5)
    base = norm([rpos() for _ in range(nS)])
    tilt = [rq() for _ in range(nS)]
    tilt = [x - sum(tilt) / nS for x in tilt]                                # sums to zero: weights stay normalized
    w = [[base[s], tilt[s]] for s in range(nS)]                              # w_lambda(s) = base + lambda tilt
    m = [[rq(), rq(), rq()] for _ in range(nS)]
    Y = [F(0)]
    for s in range(nS):
        Y = padd(Y, pmul(w[s], m[s]))
    rhs = [F(0)]
    for s in range(nS):
        rhs = padd(rhs, pmul(pder(w[s]), padd(m[s], Y, -1)))
        rhs = padd(rhs, pmul(w[s], pder(m[s])))
    five &= strip(pder(Y)) == strip(rhs)
    # the stated form needs normalized weights: with weights of total 1 + lambda it fails,
    # and the form without the subtraction of Y holds for any weights
    w2 = [[base[s], tilt[s] + F(1, nS)] for s in range(nS)]
    Y2, form2, plain2 = [F(0)], [F(0)], [F(0)]
    for s in range(nS):
        Y2 = padd(Y2, pmul(w2[s], m[s]))
    for s in range(nS):
        form2 = padd(padd(form2, pmul(pder(w2[s]), padd(m[s], Y2, -1))), pmul(w2[s], pder(m[s])))
        plain2 = padd(padd(plain2, pmul(pder(w2[s]), m[s])), pmul(w2[s], pder(m[s])))
    five &= strip(pder(Y2)) == strip(plain2)
    unnormalized_fails |= strip(pder(Y2)) != strip(form2)
ok[5] = five and unnormalized_fails
print("5. dY/dlambda = sum (dw)(m - Y) + sum w dm for normalized weights (as polynomials in lambda; for these the "
      "subtracted term is zero): %s; with weights not normalized the form fails: %s" % (five, unnormalized_fails))

# 6
six = True
for _ in range(100):
    nX, nY = random.randrange(2, 4), random.randrange(2, 5)
    px = norm([rpos() for _ in range(nX)])
    Q = [norm([rpos() for _ in range(nY)]) for _ in range(nX)]
    W = [[rpos() for _ in range(nY)] for _ in range(nX)]                     # W = exp(-V) > 0
    O = [[rq() for _ in range(nY)] for _ in range(nX)]
    Zx = [sum(W[x][y] * Q[x][y] for y in range(nY)) for x in range(nX)]
    Oeff = [sum(O[x][y] * W[x][y] * Q[x][y] for y in range(nY)) / Zx[x] for x in range(nX)]
    okc(sum(px[x] * Zx[x] * Oeff[x] for x in range(nX)) == sum(px[x] * Q[x][y] * W[x][y] * O[x][y] for x in range(nX) for y in range(nY)), "the effective reading returns the full sum (its definition)")
sign = {1: F(1, 2), -1: F(1, 2)}
six &= sum(p * v for v, p in sign.items()) == 0 and sum(p * v * v for v, p in sign.items()) == 1
# first variation at p_* (floating point)
for _ in range(50):
    n = 4
    Qf = [float(x) for x in norm([rpos() for _ in range(n)])]
    V = [random.uniform(-1, 1) for _ in range(n)]
    Zf = sum(math.exp(-V[i]) * Qf[i] for i in range(n))
    pst = [math.exp(-V[i]) / Zf for i in range(n)]
    Phi = lambda p_: sum(Qf[i] * (p_[i] * V[i] + p_[i] * math.log(p_[i])) for i in range(n))
    h1 = [random.uniform(-1, 1) for _ in range(n)]
    eps = 1e-5
    num = (Phi([pst[i] + eps * h1[i] for i in range(n)]) - Phi([pst[i] - eps * h1[i] for i in range(n)])) / (2 * eps)
    six &= abs(num - (1 - math.log(Zf)) * sum(h1[i] * Qf[i] for i in range(n))) < 1e-7
    c = sum(h1[i] * Qf[i] for i in range(n))
    h0 = [h1[i] - c for i in range(n)]                                       # sum h0 Q = 0
    num0 = (Phi([pst[i] + eps * h0[i] for i in range(n)]) - Phi([pst[i] - eps * h0[i] for i in range(n)])) / (2 * eps)
    six &= abs(num0) < 1e-7
ok[6] = six
print("6. O_eff recovers the weighted expectation (exact); the sign example; first variation at p_* = (1 - ln Z) "
      "sum h1 Q, zero for sum h1 Q = 0: %s" % six)

# 7
seven = True
for _ in range(100):
    a, b = F(random.randrange(2, 9)), F(random.randrange(1, 5), 3)
    if a <= abs(b):
        continue
    for lam in (-(a + b), -(a - b)):                                         # characteristic roots
        seven &= lam * lam + 2 * a * lam + (a * a - b * b) == 0
    # m' = -a m - b d, d' = -b m - a d  from x1' = -(a+b) x1, x2' = -(a-b) x2 (identities in x1, x2)
    x1, x2 = rq(), rq()
    m_, d_ = (x1 + x2) / 2, (x1 - x2) / 2
    dx1, dx2 = -(a + b) * x1, -(a - b) * x2
    seven &= (dx1 + dx2) / 2 == -a * m_ - b * d_ and (dx1 - dx2) / 2 == -b * m_ - a * d_
    mdot = -a * m_ - b * d_
    seven &= d_ == -(mdot + a * m_) / b and (m_ + d_, m_ - d_) == (x1, x2)   # reconstruction from (m, m')
    mddot = -a * mdot - b * (-b * m_ - a * d_)
    seven &= mddot + 2 * a * mdot + (a * a - b * b) * m_ == 0                # the reduced equation
a, b = F(2), F(1)
dec = (F(1, 2) ** 3, F(1, 2) ** 1)                                           # exp(-(a+b) ln 2), exp(-(a-b) ln 2)
res = {}
for pair in ((F(2), F(0)), (F(0), F(2))):
    mean0 = sum(pair) / 2
    var0 = sum((x - mean0) ** 2 for x in pair) / 2
    seven &= mean0 == 1 and var0 == 1
    res[pair] = (pair[0] * dec[0] + pair[1] * dec[1]) / 2
seven &= res[(F(2), F(0))] == F(1, 8) and res[(F(0), F(2))] == F(1, 2)
# b = 0: the same decay for both scales; two pairs with the same mean stay equal in the mean
decay = lambda rate, k: F(1, 2) ** (rate * k)                                # exp(-rate t) at t = k ln 2
for k in range(1, 5):
    for bb, same in ((0, True), (1, False)):                                 # a = 2
        d1_, d2_ = decay(2 + bb, k), decay(2 - bb, k)
        mA = (F(3) * d1_ + F(-1) * d2_) / 2                                  # pairs (3, -1) and (0, 2): the same mean
        mB = (F(0) * d1_ + F(2) * d2_) / 2
        seven &= (mA == mB) == same and (bb != 0 or mA == decay(2, k))
for _ in range(50):
    af, bf, t = random.uniform(1.5, 3), random.uniform(-1, 1), random.uniform(0, 2)
    m0, d0 = random.uniform(-1, 1), random.uniform(-1, 1)
    routeII = ((m0 + d0) * math.exp(-(af + bf) * t) + (m0 - d0) * math.exp(-(af - bf) * t)) / 2
    routeI = math.exp(-af * t) * (m0 * math.cosh(bf * t) - d0 * math.sinh(bf * t))
    seven &= abs(routeI - routeII) < 1e-12
ok[7] = seven
print("7. two-scale model: reduced equation, reconstruction of the contrast, Route I = Route II; pairs (2, 0) and "
      "(0, 2): mean 1, variance 1, results %s and %s; at b = 0 the means agree: %s"
      % (res[(F(2), F(0))], res[(F(0), F(2))], seven))
print("S09 " + ("OK" if all(ok.values()) else "FAILED " + str([k for k in ok if not ok[k]])))
raise SystemExit(0 if all(ok.values()) else 1)
