"""P29: effective parameters under two successive changes of scale against one direct change.  Standard library only; floating point.
"""
import itertools
import math
import random

random.seed(20261226)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ------------------------------------------------------------------ 1. the Gaussian model: the aggregation itself
# T_s f(x) = E f(e^{-s} x + sqrt(v_s) Z),  v_s = D (1 - e^{-2s});  W_0 = exp(-k x^2 / 2)
ZS = [-8 + 16 * i / 400 for i in range(401)]
ZW = [math.exp(-z * z / 2) / math.sqrt(2 * math.pi) * (16 / 400) * (1 if 0 < i < 400 else 0.5) for i, z in enumerate(ZS)]


def aggregate(f, D, s):
    v = D * (1 - math.exp(-2 * s))
    return lambda x: sum(w * f(math.exp(-s) * x + math.sqrt(v) * z) for z, w in zip(ZS, ZW))


def k_of(f):                                               # the coefficient of -x^2/2 in log f, from three points
    return -(math.log(f(1.0)) + math.log(f(-1.0)) - 2 * math.log(f(0.0)))


k_step = lambda D, s, k: k * math.exp(-2 * s) / (1 + k * D * (1 - math.exp(-2 * s)))
good = True
for _ in range(12):
    k0, D, s, u = random.uniform(0.3, 3), random.uniform(0.2, 2), random.uniform(0.1, 1), random.uniform(0.1, 1)
    W0 = lambda x: math.exp(-k0 * x * x / 2)
    one = aggregate(W0, D, s)
    good &= abs(k_of(one) - k_step(D, s, k0)) < 1e-9
    good &= abs(math.log(one(1.7) / one(0.0)) + k_step(D, s, k0) * 1.7 ** 2 / 2) < 1e-9       # the form is kept
    two = aggregate(one, D, u)                             # the second aggregation applied to the computed function
    direct = aggregate(W0, D, s + u)
    good &= abs(k_of(two) - k_of(direct)) < 1e-9
    good &= abs(k_of(two) - k_step(D, u, k_step(D, s, k0))) < 1e-9
    good &= abs(two(0.8) - direct(0.8)) < 1e-10            # the whole functions agree, with their factors
ok("the Gaussian model, 12 random cases, the aggregation done by quadrature: the weight keeps its form with the parameter k_s of the formula; aggregating over s and then over u gives the same function as aggregating once over s + u, and the same parameter as the formula applied twice", good)

step = lambda c, D, s, y: math.exp(2 * c * s) * y + D / c * (math.exp(2 * c * s) - 1)
good = True
for _ in range(300):
    c = random.choice([-1, 1]) * random.uniform(0.05, 2)
    D, s, u, y = random.uniform(0, 2), random.uniform(0, 1.5), random.uniform(0, 1.5), random.uniform(0.1, 3)
    good &= abs(step(c, D, u, step(c, D, s, y)) - step(c, D, s + u, y)) < 1e-9 * (1 + abs(step(c, D, s + u, y)))
    e = 1e-6                                               # the rate: y' = 2 c y + 2 D
    good &= abs((step(c, D, s + e, y) - step(c, D, s - e, y)) / (2 * e) - (2 * c * step(c, D, s, y) + 2 * D)) < 1e-5 * (1 + abs(step(c, D, s, y)))
    good &= abs(1 / step(1.0, D, s, 1 / y) - k_step(D, s, y)) < 1e-10
    good &= step(c, D, s, y) > 0                           # the parameter stays in its domain over forward intervals
ok("300 random drifts of either sign, diffusions and forward intervals: the change of y = 1/k over s and then u is the change over s + u (a law that any map of this form obeys, whatever its coefficients); the coefficients are tested by its rate 2 c y + 2 D and, for unit drift, by its inverse being the formula for k; the parameter stays positive", good)
ok("over a backward interval the algebraic map leaves the domain: unit drift and diffusion, s = -1, y = 0.5 give %.3f; backward intervals are not aggregations" % step(1.0, 1.0, -1.0, 0.5),
   step(1.0, 1.0, -1.0, 0.5) < 0)
ok("as the drift tends to nought the change tends to y + 2 D s (at c = 1e-7: difference %.1e)" % abs(step(1e-7, 0.7, 0.9, 1.3) - (1.3 + 2 * 0.7 * 0.9)),
   abs(step(1e-7, 0.7, 0.9, 1.3) - (1.3 + 2 * 0.7 * 0.9)) < 1e-6)
good, worst = True, 0.0
for _ in range(200):
    k0, s, u = random.uniform(0.2, 3), random.uniform(0.01, 0.6), random.uniform(0.01, 0.6)
    exact_two = k_step(0.0, u, k_step(0.0, s, k0))         # the exact change at D = 0 is k e^{-2s}
    trunc = lambda s_, k_: (1 - 2 * s_) * k_               # the change of first order in the interval
    good &= abs(trunc(1e-4, k0) - k_step(0.0, 1e-4, k0)) < 3e-8 * k0          # agrees to first order
    defect = trunc(u, trunc(s, k0)) - trunc(s + u, k0)
    good &= abs(defect - 4 * s * u * k0) < 1e-12 and abs(defect) > 1e-6
    good &= abs(exact_two - k_step(0.0, s + u, k0)) < 1e-13                    # the exact change has no defect
    worst = max(worst, abs(defect))
ok("control, 200 random cases: the change of first order in the interval, k -> (1 - 2 s) k, agrees with the exact change at D = 0 for a small interval and does not compose: two steps differ from the direct one by 4 s u k (up to %.2f), while the exact change has no defect" % worst,
   good and worst > 0.5)

# ------------------------------------------------------------------ 2. several parameters, generators that do not commute
N = 3


def mat(f):
    return [[f(i, j) for j in range(N)] for i in range(N)]


def mul(*ms):
    r = ms[0]
    for m in ms[1:]:
        r = [[sum(r[i][k] * m[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
    return r


def madd(a, b, cb=1.0):
    return [[a[i][j] + cb * b[i][j] for j in range(N)] for i in range(N)]


def tp(a):
    return [[a[j][i] for j in range(N)] for i in range(N)]


def inv(a):
    m = [row[:] + [1.0 if i == j else 0.0 for j in range(N)] for i, row in enumerate(a)]
    for col in range(N):
        piv = max(range(col, N), key=lambda r: abs(m[r][col]))
        m[col], m[piv] = m[piv], m[col]
        p = m[col][col]
        m[col] = [x / p for x in m[col]]
        for r in range(N):
            if r != col:
                f = m[r][col]
                m[r] = [x - f * y for x, y in zip(m[r], m[col])]
    return [row[N:] for row in m]


def dist(a, b):
    return max(abs(a[i][j] - b[i][j]) for i in range(N) for j in range(N))


def flow(K, C, D, s, steps=4000):                          # K' = -C^T K - K C - 2 K D K, by Runge-Kutta
    rhs = lambda K_: madd(madd(mul(tp(C), K_), mul(K_, C)), mul(K_, D, K_), 2.0)
    h = s / steps
    for _ in range(steps):
        k1 = rhs(K)
        k2 = rhs(madd(K, k1, -h / 2))
        k3 = rhs(madd(K, k2, -h / 2))
        k4 = rhs(madd(K, k3, -h))
        K = [[K[i][j] - h / 6 * (k1[i][j] + 2 * k2[i][j] + 2 * k3[i][j] + k4[i][j]) for j in range(N)] for i in range(N)]
    return K


def transport(C, D, s, steps=4000):                        # M' = -M C, Q' = 2 M D M^T, by Runge-Kutta
    M, Q = mat(lambda i, j: 1.0 if i == j else 0.0), mat(lambda i, j: 0.0)
    h = s / steps
    f = lambda M_: ([[-x for x in row] for row in mul(M_, C)], [[2 * x for x in row] for row in mul(M_, D, tp(M_))])
    for _ in range(steps):
        a1, b1 = f(M)
        a2, b2 = f(madd(M, a1, h / 2))
        a3, b3 = f(madd(M, a2, h / 2))
        a4, b4 = f(madd(M, a3, h))
        M = [[M[i][j] + h / 6 * (a1[i][j] + 2 * a2[i][j] + 2 * a3[i][j] + a4[i][j]) for j in range(N)] for i in range(N)]
        Q = [[Q[i][j] + h / 6 * (b1[i][j] + 2 * b2[i][j] + 2 * b3[i][j] + b4[i][j]) for j in range(N)] for i in range(N)]
    return M, Q


good, comm = True, 0.0
for _ in range(4):
    C = mat(lambda i, j: random.gauss(0, 0.6))
    B = mat(lambda i, j: random.gauss(0, 0.6))
    D = mul(B, tp(B))
    A = mat(lambda i, j: random.gauss(0, 0.6))
    K0 = madd(mul(A, tp(A)), mat(lambda i, j: 0.5 if i == j else 0.0))
    s, u = random.uniform(0.2, 0.6), random.uniform(0.2, 0.6)
    comm = max(comm, dist(mul(C, D), mul(D, C)))
    Ks = flow(K0, C, D, s)
    good &= dist(flow(Ks, C, D, u), flow(K0, C, D, s + u)) < 1e-8          # two changes against the direct one
    Ms, Qs = transport(C, D, s)
    Mu, Qu = transport(C, D, u)
    Msu, Qsu = transport(C, D, s + u)
    good &= dist(Msu, mul(Ms, Mu)) < 1e-8 and dist(Qsu, madd(Qs, mul(Ms, Qu, tp(Ms)))) < 1e-8
    form = lambda K_, M_, Q_: mul(tp(M_), inv(madd(inv(K_), Q_)), M_)      # K_s = M^T (K^{-1} + Q)^{-1} M
    good &= dist(form(K0, Ms, Qs), Ks) < 1e-8
    good &= dist(form(form(K0, Ms, Qs), Mu, Qu), form(K0, Msu, Qsu)) < 1e-8
    # the wrong rule for the noise (no transport of the second part) fails
    good &= dist(Qsu, madd(Qs, Qu)) > 1e-3
ok("three parameters with drift and diffusion matrices that do not commute (largest commutator entry %.2f), 4 random cases: the closed form of the note agrees with the matrix rate equation integrated numerically, and composes with the noise Q_s + M_s Q_u M_s^T and not with Q_s + Q_u (that integrating over s and then u equals integrating over s + u holds for any equation without explicit scale and is no test)" % comm,
   good and comm > 0.1)

# ------------------------------------------------------------------ 3. a change of scale by whole factors
def effective(K, b):                                       # sum over the b - 1 inner variables between two kept ones
    w = {}
    for outer in ((1, 1), (1, -1)):
        tot = 0.0
        for inner in itertools.product((1, -1), repeat=b - 1):
            chain = (outer[0],) + inner + (outer[1],)
            tot += math.exp(K * sum(chain[i] * chain[i + 1] for i in range(b)))
        w[outer] = tot
    return 0.5 * math.log(w[(1, 1)] / w[(1, -1)])           # weight of the form A exp(K' s s')


good = True
for _ in range(60):
    K = random.uniform(0.1, 1.5)
    for b in (2, 3, 4, 6):
        good &= abs(math.tanh(effective(K, b)) - math.tanh(K) ** b) < 1e-12
    good &= abs(effective(effective(K, 2), 3) - effective(K, 6)) < 1e-10
    good &= abs(effective(effective(K, 3), 2) - effective(K, 6)) < 1e-10
    good &= abs((math.cosh(2 * K) - 1) / (math.cosh(2 * K) + 1) - math.tanh(K) ** 2) < 1e-13
    good &= abs(math.exp(2 * effective(K, 2)) - math.cosh(2 * K)) < 1e-11
ok("a chain of two-valued variables, 60 random couplings, the inner variables summed by enumeration: keeping every b-th variable gives tanh K' = tanh^b K for b = 2, 3, 4, 6; a change by 2 then by 3, or by 3 then by 2, is the direct change by 6; exp(2K') = cosh 2K for b = 2", good)
rule = lambda K, b: K / b                                  # a rule that composes and is not the change of this chain
ok("control: the rule K -> K / b composes (two changes by 2 are the change by 4) and is wrong for the chain (K = 1: the chain gives %.4f, the rule 0.2500): composition is necessary and not sufficient" % effective(effective(1.0, 2), 2),
   abs(rule(rule(1.0, 2), 2) - rule(1.0, 4)) < 1e-15 and abs(effective(1.0, 4) - rule(1.0, 4)) > 0.05)
good = True
for _ in range(60):                                        # the same through the powers of the matrix of weights
    K, b = random.uniform(0.1, 1.5), random.randint(2, 7)
    T = [[math.exp(K), math.exp(-K)], [math.exp(-K), math.exp(K)]]
    P = [[1.0, 0.0], [0.0, 1.0]]
    for _ in range(b):
        P = [[sum(P[i][k] * T[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    good &= abs((P[0][0] - P[0][1]) / (P[0][0] + P[0][1]) - math.tanh(K) ** b) < 1e-12
    good &= abs(P[0][0] - ((2 * math.cosh(K)) ** b + (2 * math.sinh(K)) ** b) / 2) < 1e-9 * P[0][0]
ok("60 random couplings and factors from 2 to 7: the b-th power of the matrix of weights has the entries ((2 cosh K)^b +- (2 sinh K)^b)/2, and its parameter is tanh^b K", good)
good = True
for _ in range(100):
    t, l = random.uniform(0.05, 0.95), random.uniform(-1, 2)
    e = 1e-6
    f = lambda l_: t ** math.exp(l_)
    good &= abs((f(l + e) - f(l - e)) / (2 * e) - f(l) * math.log(f(l))) < 1e-8
ok("the continuation to any positive factor e^l: the rate of t^(e^l) in l is t_l log t_l, at 100 random points", good)

# ------------------------------------------------------------------ 4. the field model with a coupling spread over unobserved scales
import cmath
ph = lambda x: cmath.exp(-1j * x)
good, least_mod = True, 1.0
for _ in range(200):
    g0, d1, d2, th = random.uniform(-2, 2), random.uniform(0.1, 1.5), random.uniform(0.1, 1.5), random.uniform(0.2, 3)
    inner = lambda g: (ph((g + d2) * th) + ph((g - d2) * th)) / 2          # the average over the spread d2
    two_stage = (inner(g0 + d1) + inner(g0 - d1)) / 2                       # then over the spread d1
    direct = sum(ph((g0 + a * d1 + b * d2) * th) for a in (1, -1) for b in (1, -1)) / 4
    good &= abs(two_stage - direct) < 1e-14
    good &= abs(two_stage - math.cos(d1 * th) * math.cos(d2 * th) * ph(g0 * th)) < 1e-14
    least_mod = min(least_mod, abs(two_stage))
ok("the phase of a coupling averaged over two independent spreads, 200 random cases: averaging in two stages is the direct average over the four couplings, with the product of the two cosine factors; its modulus is below one (least %.3f), which the phase of no single real coupling has: the parameter does not close" % least_mod,
   good and least_mod < 0.5)

print("CHECKS PASSED: %d" % N_OK)
