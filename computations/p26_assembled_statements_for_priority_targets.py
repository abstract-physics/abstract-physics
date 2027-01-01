"""P26: assembled statements for five priority targets (Legendre correspondence; weights of general
effects; weighted aggregates and an action; propagation of an error).  Standard library only; floating point.
"""
import cmath
import math
import random

random.seed(20261223)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ---------------------------------------------------------------- II.04.T01: a regular map to momenta that is not quadratic
L = lambda q, v: math.cosh(v) + q * v - q ** 4 / 4
Lv = lambda q, v: math.sinh(v) + q
Lq = lambda q, v: v - q ** 3
phi = lambda q, p: math.asinh(p - q)                       # the inverse of v -> Lv(q, v)
H = lambda q, p: p * phi(q, p) - L(q, phi(q, p))
h = 1e-5
good = True
for _ in range(200):
    q, p = random.uniform(-2, 2), random.uniform(-3, 3)
    v = phi(q, p)
    good &= abs(Lv(q, v) - p) < 1e-12
    good &= abs((H(q, p + h) - H(q, p - h)) / (2 * h) - v) < 1e-7
    good &= abs((H(q + h, p) - H(q - h, p)) / (2 * h) + Lq(q, v)) < 1e-7
    good &= abs(L(q, v) - (p * v - H(q, p))) < 1e-12
ok("a regular map to momenta that is not quadratic (L = cosh v + q v - q^4/4): the rate is the derivative of H in the momentum, the derivative of H in the position is minus that of L, and L is recovered from H, at 200 random points", good)


def lagrange_step(q, v, dt):                               # d/dt Lv = Lq  =>  cosh(v) v' + v = v - q^3
    acc = lambda q_, v_: (Lq(q_, v_) - v_) / math.cosh(v_)
    k1q, k1v = v, acc(q, v)
    k2q, k2v = v + dt / 2 * k1v, acc(q + dt / 2 * k1q, v + dt / 2 * k1v)
    k3q, k3v = v + dt / 2 * k2v, acc(q + dt / 2 * k2q, v + dt / 2 * k2v)
    k4q, k4v = v + dt * k3v, acc(q + dt * k3q, v + dt * k3v)
    return q + dt / 6 * (k1q + 2 * k2q + 2 * k3q + k4q), v + dt / 6 * (k1v + 2 * k2v + 2 * k3v + k4v)


def hamilton_step(q, p, dt):
    d = 1e-5                                                # the right-hand sides from differences of H itself
    fq = lambda q_, p_: (H(q_, p_ + d) - H(q_, p_ - d)) / (2 * d)
    fp = lambda q_, p_: -(H(q_ + d, p_) - H(q_ - d, p_)) / (2 * d)
    k1q, k1p = fq(q, p), fp(q, p)
    k2q, k2p = fq(q + dt / 2 * k1q, p + dt / 2 * k1p), fp(q + dt / 2 * k1q, p + dt / 2 * k1p)
    k3q, k3p = fq(q + dt / 2 * k2q, p + dt / 2 * k2p), fp(q + dt / 2 * k2q, p + dt / 2 * k2p)
    k4q, k4p = fq(q + dt * k3q, p + dt * k3p), fp(q + dt * k3q, p + dt * k3p)
    return q + dt / 6 * (k1q + 2 * k2q + 2 * k3q + k4q), p + dt / 6 * (k1p + 2 * k2p + 2 * k3p + k4p)


q1, v1 = 0.7, 0.4
q2, p2 = q1, Lv(q1, v1)
E0 = H(q2, p2)
for _ in range(4000):
    q1, v1 = lagrange_step(q1, v1, 1e-3)
    q2, p2 = hamilton_step(q2, p2, 1e-3)
ok("the motion by the equation of Lagrange and by the equations of Hamilton (right-hand sides by differences of H), integrated separately over a time of four, end at the same place and rate (differences %.1e, %.1e), with H kept to %.1e" % (abs(q1 - q2), abs(v1 - phi(q2, p2)), abs(H(q2, p2) - E0)),
   abs(q1 - q2) < 1e-6 and abs(v1 - phi(q2, p2)) < 1e-6 and abs(H(q2, p2) - E0) < 1e-6 and abs(q1 - 0.7) > 0.1)
ok("illustration, not regular: for L = cos v two different rates (0.5 and pi - 0.5) have one momentum, so no function of the momentum gives the rate",
   abs(-math.sin(0.5) - (-math.sin(math.pi - 0.5))) < 1e-12)


# ---------------------------------------------------------------- III.03.T01: weights of general effects
def cmm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def cdag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def ctrace(A):
    return sum(A[i][i] for i in range(len(A)))


def crand(n):
    return [[complex(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(n)] for _ in range(n)]


def inv_sqrt_psd(S, iters=60):
    """inverse square root of a positive definite matrix by the Newton-Schulz iteration (coupled form)"""
    n = len(S)
    c = max(sum(abs(x) for x in r) for r in S)
    Y = [[x / c for x in r] for r in S]
    Z = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    I3 = [[3.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for _ in range(iters):
        T = cmm(Z, Y)
        T = [[(I3[i][j] - T[i][j]) / 2 for j in range(n)] for i in range(n)]
        Y, Z = cmm(Y, T), cmm(T, Z)
    return [[x / math.sqrt(c) for x in r] for r in Z]


good, least = True, 1.0
for _ in range(50):
    n = 3
    G = crand(n)
    rho = cmm(G, cdag(G))
    rho = [[x / ctrace(rho).real for x in r] for r in rho]
    Bs = [crand(n) for _ in range(4)]
    S = [[sum(cmm(cdag(B), B)[i][j] for B in Bs) for j in range(n)] for i in range(n)]
    R = inv_sqrt_psd(S)
    Bs = [cmm(B, R) for B in Bs]                           # a complete family: sum of B^dagger B is one
    tot = [[sum(cmm(cdag(B), B)[i][j] for B in Bs) for j in range(n)] for i in range(n)]
    good &= all(abs(tot[i][j] - (1 if i == j else 0)) < 1e-9 for i in range(n) for j in range(n))
    ws = [ctrace(cmm(rho, cmm(cdag(B), B))) for B in Bs]
    good &= all(abs(w.imag) < 1e-9 and w.real > -1e-12 for w in ws) and abs(sum(ws) - 1) < 1e-9
    least = min(least, min(w.real for w in ws))
    # the effects are not projections
    E1 = cmm(cdag(Bs[0]), Bs[0])
    good &= max(abs(cmm(E1, E1)[i][j] - E1[i][j]) for i in range(n) for j in range(n)) > 1e-3
ok("for 50 random states and complete families of four general effects (not projections): every weight is real and non-negative (least %.3f) and the weights add to one" % least, good)
rho_bad = [[1.0 + 0j, 0j], [0j, -0.2 + 0j]]                # not a state: a negative eigenvalue
E = [[0j, 0j], [0j, 1.0 + 0j]]
ok("illustration: for a matrix that is not positive the weight of an effect can be negative", ctrace(cmm(rho_bad, E)).real < 0)

# ---------------------------------------------------------------- IV.04.T01: a weighted aggregate and an action
good, worst = True, 0.0
for _ in range(200):
    m = random.randint(2, 7)
    w = [random.uniform(0.1, 3) for _ in range(m)]
    x = [random.uniform(-5, 5) for _ in range(m)]
    a, b = random.uniform(-3, 3), random.uniform(-3, 3)
    mean = lambda ys: sum(wi * yi for wi, yi in zip(w, ys)) / sum(w)
    good &= abs(mean([a * xi + b for xi in x]) - (a * mean(x) + b)) < 1e-10
    worst = max(worst, abs(mean([xi * xi for xi in x]) - mean(x) ** 2))
ok("the weighted mean of a finite family commutes with every action of first degree (200 random families), and not with squaring (largest difference %.1f)" % worst, good and worst > 1)

# ---------------------------------------------------------------- IV.07.T01, IV.08.T01: propagation of an error
def rot(th):
    return lambda z: z * cmath.exp(1j * th)


f = rot(0.3)                                               # keeps distances
g = lambda z: (z + 0.001 * z / abs(z)) * cmath.exp(1j * 0.3)             # within 0.001 of f at every point, always outward
z1 = z2 = 1.0 + 0.5j
errs = []
for N in range(1, 501):
    z1, z2 = f(z1), g(z2)
    errs.append(abs(z1 - z2))
ok("an exact step that keeps distances and an approximate step within 0.001 of it: after N steps the two differ by at most N times 0.001, for N up to 500, and the bound is reached (at 500: %.4f)" % errs[-1],
   all(e <= (k + 1) * 0.001 + 1e-12 for k, e in enumerate(errs)) and errs[-1] > 0.499)
f2 = lambda z: 2 * z                                       # doubles distances
g2 = lambda z: 2 * z + 0.001
z1 = z2 = 1.0 + 0j
for N in range(20):
    z1, z2 = f2(z1), g2(z2)
bound = 0.001 * (2 ** 20 - 1) / (2 - 1)
ok("a step that doubles distances: the difference after 20 steps (%.3f) is far above 20 times 0.001 and equals the bound eps (K^N - 1)/(K - 1) = %.3f" % (abs(z1 - z2), bound),
   abs(abs(z1 - z2) - bound) < 1e-6 and bound > 100)
# a map between two descriptions: counting steps read into the line by n -> n / 10, against a shift by 0.101
nn, yy, worst_i = 0, 0.0, 0.0
okk = True
for N in range(1, 201):
    nn, yy = nn + 1, yy + 0.101
    okk &= abs(nn / 10 - yy) <= N * 0.001 + 1e-12
ok("a discrete description read into a continuous one, the steps intertwined up to 0.001: after N steps the two differ by at most N times 0.001, for N up to 200 (at 200: %.3f)" % abs(nn / 10 - yy),
   okk and abs(abs(nn / 10 - yy) - 0.2) < 1e-9)
K, e1, e2 = 3.0, 0.1, 0.2
fa, ga = (lambda x: x + 1), (lambda x: x + 1 + e1)
fb, gb = (lambda x: K * math.sin(x)), (lambda x: K * math.sin(x) - e2)
worst = max(abs(fb(fa(x)) - gb(ga(x))) for x in [k * 0.01 for k in range(-700, 700)])
ok("two steps: the composites differ by at most K e1 + e2 = %.2f, and by nearly as much somewhere (largest %.3f)" % (K * e1 + e2, worst),
   worst <= K * e1 + e2 + 1e-12 and worst > 0.9 * (K * e1 + e2))

print("CHECKS PASSED: %d" % N_OK)
