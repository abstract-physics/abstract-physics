"""P27: further statements for priority targets (the multiplier form; the Legendre correspondence as
one statement; continuity with the flux through the boundary; finitely many levels; the rate of the
entropy; sums over sectors and ordered weights; a normalized state; expectations in a shared basis).
Standard library only; floating point.
"""
import cmath
import math
import random

random.seed(20261224)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ------------------------------------------------------------------ small complex matrices
def mm(*ms):
    r = ms[0]
    for m in ms[1:]:
        r = [[sum(r[i][k] * m[k][j] for k in range(len(m))) for j in range(len(m[0]))] for i in range(len(r))]
    return r


def dag(m):
    return [[m[j][i].conjugate() for j in range(len(m))] for i in range(len(m[0]))]


def tr(m):
    return sum(m[i][i] for i in range(len(m)))


def add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a))] for i in range(len(a))]


def rnd_matrix(n):
    return [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]


def rnd_unitary(n):
    cols = []
    for _ in range(n):
        v = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]
        for c in cols:
            ip = sum(c[i].conjugate() * v[i] for i in range(n))
            v = [v[i] - ip * c[i] for i in range(n)]
        nv = math.sqrt(sum(abs(x) ** 2 for x in v))
        cols.append([x / nv for x in v])
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def projections(u):
    n = len(u)
    return [[[u[i][k] * u[j][k].conjugate() for j in range(n)] for i in range(n)] for k in range(n)]


def rnd_state(n):
    b = rnd_matrix(n)
    w = mm(b, dag(b))
    t = tr(w).real
    return [[x / t for x in row] for row in w]


def diag(v):
    return [[v[i] if i == j else 0j for j in range(len(v))] for i in range(len(v))]


# ------------------------------------------------------------------ I.05.T01: the multiplier form
# F : R^3 -> R^2, S(x, y) = y . F(x).  Stationary pairs: F(x) = 0 and DF(x)^T y = 0.
def F(x):
    return [x[0] ** 2 + x[1] - 1 + 0.3 * math.sin(x[2]), x[0] * x[1] + x[2] ** 3 - 0.5]


def DF(x):
    return [[2 * x[0], 1.0, 0.3 * math.cos(x[2])], [x[1], x[0], 3 * x[2] ** 2]]


def solve_F(x):
    for _ in range(60):                                   # Gauss-Newton with the pseudo-inverse of DF
        f, d = F(x), DF(x)
        g = [[sum(d[i][k] * d[j][k] for k in range(3)) for j in range(2)] for i in range(2)]
        det = g[0][0] * g[1][1] - g[0][1] * g[1][0]
        lam = [(g[1][1] * f[0] - g[0][1] * f[1]) / det, (-g[1][0] * f[0] + g[0][0] * f[1]) / det]
        x = [x[k] - (d[0][k] * lam[0] + d[1][k] * lam[1]) for k in range(3)]
    return x


S_act = lambda x, y: y[0] * F(x)[0] + y[1] * F(x)[1]      # the action S(x, y) = y . F(x)


def grad_x(x, y, e=1e-6):                                 # by differences of the action itself
    out = []
    for k in range(3):
        xp, xm = list(x), list(x)
        xp[k] += e
        xm[k] -= e
        out.append((S_act(xp, y) - S_act(xm, y)) / (2 * e))
    return out


good, smallest, found = True, 1e9, 0
while found < 50:
    try:
        x = solve_F([random.uniform(-1, 1) for _ in range(3)])
    except (OverflowError, ZeroDivisionError):
        continue
    f, d = F(x), DF(x)
    if not max(abs(f[0]), abs(f[1])) < 1e-10:              # the iteration did not settle from this start
        continue
    found += 1
    for i in range(2):                                     # the matrix DF against differences of F
        unit = [1.0 if j == i else 0.0 for j in range(2)]
        g_ = grad_x(x, unit)
        good &= max(abs(g_[k] - d[i][k]) for k in range(3)) < 1e-7
    good &= max(abs(c) for c in grad_x(x, [0.0, 0.0])) < 1e-12        # the multiplier zero is stationary
    g = [[sum(d[i][k] * d[j][k] for k in range(3)) for j in range(2)] for i in range(2)]
    det = g[0][0] * g[1][1] - g[0][1] * g[1][0]           # DF onto R^2  <=>  det(DF DF^T) != 0
    smallest = min(smallest, abs(det))
    y = [random.gauss(0, 1), random.gauss(0, 1)]           # a non-zero multiplier is not stationary
    gy = grad_x(x, y)
    good &= math.sqrt(sum(c * c for c in gy)) > 1e-6 * math.hypot(*y)
ok("the multiplier form for a map of three variables to two: at 50 solutions of F = 0 the matrix of the first variation agrees with differences of F, the pair with multiplier zero is stationary, the first variation is onto (least determinant %.3f) and a random non-zero multiplier is not stationary (all by differences of the action)" % smallest,
   good and smallest > 1e-6)
# not onto: F(x) = x^2 at x = 0; one-sided differences of S = y x^2 in x at 0, for several y
hh = 1e-6
good = True
for y in (1.0, -2.5, 7.0):
    S2 = lambda x_: y * x_ ** 2
    good &= abs((S2(hh) - S2(0.0)) / hh) < 1e-5 and abs((S2(0.0) - S2(-hh)) / hh) < 1e-5
    S1 = lambda x_: y * (x_ - 1)                           # F = x - 1 at its solution 1: the derivative is y
    good &= abs((S1(1 + hh) - S1(1.0)) / hh - y) < 1e-6
ok("where the first variation is not onto (F = x^2 at 0) every multiplier is stationary (one-sided differences of y x^2 at 0 for three values of y), while for F = x - 1 at 1 the derivative is y", good)

# ------------------------------------------------------------------ II.04.T01: one statement in the pair (q, p)
L = lambda q, v: v ** 4 / 4 + v ** 2 / 2 + q * q * v - math.cos(q)
Lv = lambda q, v: v ** 3 + v + q * q
Lq = lambda q, v: 2 * q * v + math.sin(q)


def phi(q, p):                                            # the inverse of v -> Lv(q, v), by Newton
    v = 0.0
    for _ in range(80):
        v -= (Lv(q, v) - p) / (3 * v * v + 1)
    return v


H = lambda q, p: p * phi(q, p) - L(q, phi(q, p))
good = True
for _ in range(200):
    q, p = random.uniform(-2, 2), random.uniform(-3, 3)
    dq, dp = random.uniform(-1, 1), random.uniform(-1, 1)
    e = 1e-5
    directional = (H(q + e * dq, p + e * dp) - H(q - e * dq, p - e * dp)) / (2 * e)
    good &= abs(directional - (-Lq(q, phi(q, p)) * dq + phi(q, p) * dp)) < 1e-6
ok("a map to momenta of third degree in the rate, inverted numerically: the derivative of H along 200 random directions of the pair (position, momentum) is -L_q dq + phi dp", good)

# ------------------------------------------------------------------ II.06.T01: continuity with the flux through the boundary
n = 12
rho = [random.uniform(0.5, 2.0) for _ in range(n)]


def fluxes(r):                                            # J[i] enters cell i from the left; J[n] leaves the last cell
    J = [0.7] + [0.9 * (r[i - 1] - r[i]) + 0.2 * r[i - 1] for i in range(1, n)] + [0.4 * r[n - 1]]
    return J


def step(r, dt):
    def rate(r_):
        J = fluxes(r_)
        return [J[i] - J[i + 1] for i in range(n)]
    k1 = rate(r)
    k2 = rate([r[i] + dt / 2 * k1[i] for i in range(n)])
    k3 = rate([r[i] + dt / 2 * k2[i] for i in range(n)])
    k4 = rate([r[i] + dt * k3[i] for i in range(n)])
    return [r[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(n)]


good, dt = True, 1e-4
for s in range(300):
    J = fluxes(rho)
    new = step(step(rho, dt / 2), dt / 2)
    mid = step(rho, dt / 2)
    Jm = fluxes(mid)
    good &= abs((sum(new) - sum(rho)) / dt - (Jm[0] - Jm[n])) < 1e-6
    for m_ in (3, 7):                                     # the first m cells: flux through their two ends
        good &= abs((sum(new[:m_]) - sum(rho[:m_])) / dt - (Jm[0] - Jm[m_])) < 1e-6
    rho = new
ok("a chain of 12 cells with exchange between neighbours, an inflow and an outflow: the content of the whole chain and of its first 3 and 7 cells changes at the rate of the flux through the two ends, over 300 steps", good)

E = lambda x, t: math.sin(x) * math.exp(-t) + x * t * t + 0.1 * x ** 3 * t
dens = lambda x, t: math.cos(x) * math.exp(-t) + t * t + 0.3 * x * x * t           # dE/dx
cur = lambda x, t: math.sin(x) * math.exp(-t) - 2 * x * t - 0.1 * x ** 3            # -dE/dt


def content(a, b, t, m=2000):                             # Simpson
    h_ = (b - a) / m
    return h_ / 3 * sum((1 if i in (0, m) else 4 if i % 2 else 2) * dens(a + i * h_, t) for i in range(m + 1))


good = True
for _ in range(40):
    a, b, t = random.uniform(-2, 0), random.uniform(0.5, 3), random.uniform(0, 2)
    e = 1e-4
    for x_ in (a, b):                                      # the density and the current against differences of the field
        good &= abs((E(x_ + e, t) - E(x_ - e, t)) / (2 * e) - dens(x_, t)) < 1e-6
        good &= abs(-(E(x_, t + e) - E(x_, t - e)) / (2 * e) - cur(x_, t)) < 1e-6
    good &= abs(content(a, b, t) - (E(b, t) - E(a, t))) < 1e-8
    good &= abs((content(a, b, t + e) - content(a, b, t - e)) / (2 * e) - (cur(a, t) - cur(b, t))) < 1e-6
ok("an interval of the line with density the derivative of a field along the line and current minus its rate: the content changes at the rate J(a) - J(b), at 40 random intervals and instants", good)
ok("control: with the current of the left end doubled the same equality fails",
   abs((content(-1, 2, 1 + 1e-4) - content(-1, 2, 1 - 1e-4)) / 2e-4 - (2 * cur(-1, 1) - cur(2, 1))) > 1e-2)

# ------------------------------------------------------------------ II.08.T01: finitely many levels
good, least_var = True, 1e9
for _ in range(100):
    lv = [random.uniform(-2, 3) for _ in range(random.randint(2, 9))]
    beta = random.uniform(0.1, 3)
    M = lambda k, b: sum(x ** k * math.exp(-b * x) for x in lv)
    U = lambda b: M(1, b) / M(0, b)
    var = M(2, beta) / M(0, beta) - U(beta) ** 2
    e = 1e-5
    good &= M(0, beta) > 0
    good &= abs((math.log(M(0, beta + e)) - math.log(M(0, beta - e))) / (2 * e) + U(beta)) < 1e-7
    good &= abs((U(beta + e) - U(beta - e)) / (2 * e) + var) < 1e-6
    good &= abs(var - sum(math.exp(-beta * x) * (x - U(beta)) ** 2 for x in lv) / M(0, beta)) < 1e-10
    for k in (0, 1, 2, 3):
        good &= abs((M(k, beta + e) - M(k, beta - e)) / (2 * e) + M(k + 1, beta)) < 1e-5 * (1 + abs(M(k + 1, beta)))
    least_var = min(least_var, var)
ok("100 random families of 2 to 9 levels: the partition sum is positive, the derivative of its logarithm is minus the mean energy, the derivative of the mean energy is minus the variance, the variance is the weighted mean square deviation (least value %.4f), and each moment has minus the next as derivative" % least_var,
   good and least_var > 0)
lv = [1.7] * 4
Mk = lambda k: sum(x ** k * math.exp(-0.8 * x) for x in lv)
ok("equal levels: the variance, computed from the moments, vanishes (to rounding)",
   abs(Mk(2) / Mk(0) - (Mk(1) / Mk(0)) ** 2) < 1e-12)

# ------------------------------------------------------------------ II.09.T01: the rate of the entropy
S = lambda w: -sum(x * math.log(x) for x in w)
good = True
for _ in range(100):
    lv = [random.uniform(-1, 2) for _ in range(random.randint(2, 7))]
    beta = random.uniform(0.2, 2.5)
    z = sum(math.exp(-beta * x) for x in lv)
    w = [math.exp(-beta * x) / z for x in lv]
    d = [random.gauss(0, 1) for _ in lv]                  # any change of the weights that keeps their sum
    m_ = sum(d) / len(d)
    d = [x - m_ for x in d]
    e = 1e-6
    rate = (S([w[i] + e * d[i] for i in range(len(w))]) - S([w[i] - e * d[i] for i in range(len(w))])) / (2 * e)
    good &= abs(rate - beta * sum(lv[i] * d[i] for i in range(len(w)))) < 1e-5
ok("100 random families of levels at Gibbs weights with a random change of the weights of sum nought (not along the Gibbs family): the rate of the entropy is beta times the rate of heat", good)
w = [0.5, 0.3, 0.2]
lv = [0.0, 1.0, 2.0]                                      # these weights are not Gibbs weights for these levels
ratios = []
for d in ([1.0, -1.0, 0.0], [0.0, 1.0, -1.0], [1.0, 0.0, -1.0]):
    rate = (S([w[i] + 1e-6 * d[i] for i in range(3)]) - S([w[i] - 1e-6 * d[i] for i in range(3)])) / 2e-6
    ratios.append(rate / sum(lv[i] * d[i] for i in range(3)))
ok("control: for weights that are not Gibbs weights the ratio of the rate of the entropy to the rate of heat depends on the change (%.3f, %.3f, %.3f along three changes of sum nought), so no one beta serves all changes" % tuple(ratios),
   max(ratios) - min(ratios) > 0.05)
wg = [math.exp(-0.7 * x) for x in lv]
wg = [x / sum(wg) for x in wg]
ratios = []
for d in ([1.0, -1.0, 0.0], [0.0, 1.0, -1.0], [1.0, 0.0, -1.0]):
    rate = (S([wg[i] + 1e-6 * d[i] for i in range(3)]) - S([wg[i] - 1e-6 * d[i] for i in range(3)])) / 2e-6
    ratios.append(rate / sum(lv[i] * d[i] for i in range(3)))
ok("for Gibbs weights with beta = 0.7 the same three ratios are all 0.7", all(abs(r - 0.7) < 1e-6 for r in ratios))
# levels that move: the rate of the mean energy is the work term plus the rate of the entropy over beta
good = True
for _ in range(100):
    m_ = random.randint(2, 6)
    lv0 = [random.uniform(-1, 2) for _ in range(m_)]
    dlv = [random.gauss(0, 1) for _ in range(m_)]
    beta = random.uniform(0.3, 2.0)
    z = sum(math.exp(-beta * x) for x in lv0)
    w0 = [math.exp(-beta * x) / z for x in lv0]
    d = [random.gauss(0, 1) for _ in range(m_)]
    d = [x - sum(d) / m_ for x in d]
    e = 1e-6
    U_ = lambda s_: sum((w0[i] + s_ * d[i]) * (lv0[i] + s_ * dlv[i]) for i in range(m_))
    S_ = lambda s_: S([w0[i] + s_ * d[i] for i in range(m_)])
    dU, dS = (U_(e) - U_(-e)) / (2 * e), (S_(e) - S_(-e)) / (2 * e)
    good &= abs(dU - (sum(w0[i] * dlv[i] for i in range(m_)) + dS / beta)) < 1e-5
ok("100 random families of moving levels at Gibbs weights: the rate of the mean energy is the mean rate of the levels plus the rate of the entropy divided by beta", good)

# ------------------------------------------------------------------ III.10.T01, IV.04.T01: sectors and ordered weights
good = True
for _ in range(60):
    n_ = random.randint(2, 5)
    rho_, A, B, u = rnd_state(n_), rnd_matrix(n_), rnd_matrix(n_), rnd_unitary(n_)
    P = projections(u)
    en = [random.uniform(-2, 2) for _ in range(n_)]
    t = random.uniform(0, 3)
    Ham = [[sum(en[k] * P[k][i][j] for k in range(n_)) for j in range(n_)] for i in range(n_)]
    term, U_t = [[(1.0 if i == j else 0.0) + 0j for j in range(n_)] for i in range(n_)], None
    U_t = [row[:] for row in term]
    for order in range(1, 60):                             # exp(-i t H) by its series, independently of the projections
        term = [[x * (-1j * t) / order for x in row] for row in mm(term, Ham)]
        U_t = add(U_t, term)
    direct = tr(mm(rho_, A, U_t, B))
    spectral = sum(cmath.exp(-1j * t * en[k]) * tr(mm(rho_, A, P[k], B)) for k in range(n_))
    good &= abs(direct - spectral) < 1e-8
ok("60 random states, insertions and generators with random levels: the value of two insertions with the evolution exp(-itH) between them, computed by the series, is the sum over the sectors with the phases of the levels", good)
good = True
for _ in range(60):
    n_ = random.randint(2, 5)
    rho_ = rnd_state(n_)
    P, Q = projections(rnd_unitary(n_)), projections(rnd_unitary(n_))
    good &= abs(tr(mm(rho_, Q[0], P[0])) - tr(mm(rho_, P[0], Q[0])).conjugate()) < 1e-12
    u = rnd_unitary(n_)                                    # a state that commutes with P1 = the first projections of u
    Pu = projections(u)
    cutn = random.randint(1, n_ - 1)
    P1 = [[sum(Pu[k][i][j] for k in range(cutn)) for j in range(n_)] for i in range(n_)]
    pw = [random.random() for _ in range(n_)]
    rho_c = mm(u, diag([complex(x / sum(pw)) for x in pw]), dag(u))
    wq = tr(mm(rho_c, P1, Q[0]))                           # Q[0] does not commute with P1
    good &= abs(wq.imag) < 1e-12 and wq.real > -1e-12
ok("60 random cases: the ordered weight with the factors in the other order is the complex conjugate; and for a state that commutes with the first projection the ordered weight is real and not negative though the two projections do not commute", good)
good, largest_im, least_re = True, 0.0, 1e9
for _ in range(60):
    n_ = random.randint(2, 5)
    rho_, A, B = rnd_state(n_), rnd_matrix(n_), rnd_matrix(n_)
    P, Q = projections(rnd_unitary(n_)), projections(rnd_unitary(n_))
    good &= abs(tr(mm(rho_, A, B)) - sum(tr(mm(rho_, A, Pk, B)) for Pk in P)) < 1e-10
    three = sum(tr(mm(rho_, A, Pk, B, Ql, A)) for Pk in P for Ql in Q)       # two complete families, three insertions
    good &= abs(tr(mm(rho_, A, B, A)) - three) < 1e-9
    for i in range(n_):
        good &= abs(sum(tr(mm(rho_, P[i], Q[j])) for j in range(n_)) - tr(mm(rho_, P[i]))) < 1e-10
        good &= abs(sum(tr(mm(rho_, P[j], Q[i])) for j in range(n_)) - tr(mm(rho_, Q[i]))) < 1e-10
    largest_im = max(largest_im, max(abs(tr(mm(rho_, P[i], Q[j])).imag) for i in range(n_) for j in range(n_)))
    least_re = min(least_re, min(tr(mm(rho_, P[i], Q[j])).real for i in range(n_) for j in range(n_)))
ok("60 random states with random insertions and two random complete families of projections: the value of two (and of three) insertions is the sum over the sectors placed between them, and the ordered weights have the right sums over either label", good)
ok("the same ordered weights are not real and some have negative real part (largest imaginary part %.3f, least real part %.3f): they are not relative frequencies" % (largest_im, least_re),
   largest_im > 0.05 and least_re < -1e-3)
good = True
for _ in range(60):
    n_ = random.randint(2, 5)
    rho_, u = rnd_state(n_), rnd_unitary(n_)
    P = projections(u)                                     # two coarser families built on one basis commute
    cut1, cut2 = random.randint(1, n_ - 1), random.randint(1, n_ - 1)
    idx = list(range(n_))
    random.shuffle(idx)
    P1 = [[sum(P[k][i][j] for k in range(cut1)) for j in range(n_)] for i in range(n_)]
    Q1 = [[sum(P[k][i][j] for k in idx[:cut2]) for j in range(n_)] for i in range(n_)]
    w_ = tr(mm(rho_, P1, Q1))
    good &= abs(w_.imag) < 1e-10 and w_.real > -1e-10
ok("60 random states with two projections that commute: the ordered weight is real and not negative", good)
half = 0.5
ex = tr(mm([[half, -0.5j], [0.5j, half]], [[1, 0], [0, 0]], [[half, half], [half, half]]))
ok("the example of the note: the ordered weight is 1/4 + i/4", abs(ex - complex(0.25, 0.25)) < 1e-15)

# ------------------------------------------------------------------ III.08.T01, IV.03.T01
good = True
for _ in range(60):
    n_ = random.randint(2, 5)
    b = rnd_matrix(n_)
    W = mm(dag(b), b)
    t = tr(W)
    st = [[x / t.real for x in row] for row in W]
    v = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n_)]
    quad = sum(v[i].conjugate() * st[i][j] * v[j] for i in range(n_) for j in range(n_))
    good &= abs(t.imag) < 1e-10 and abs(tr(st) - 1) < 1e-12 and quad.real > -1e-12 and abs(quad.imag) < 1e-10
ok("60 random positive matrices divided by their trace: trace one and a quadratic form that is not negative", good)
good, gap = True, 0.0
for _ in range(60):
    n_ = random.randint(2, 5)
    u = rnd_unitary(n_)
    p_ = [random.random() for _ in range(n_)]
    a_ = [random.uniform(-2, 2) for _ in range(n_)]
    rho_ = mm(u, diag([complex(x) for x in p_]), dag(u))
    A = mm(u, diag([complex(x) for x in a_]), dag(u))
    good &= abs(tr(mm(rho_, A)) - sum(p_[i] * a_[i] for i in range(n_))) < 1e-10
    good &= abs(tr(mm(rho_, A, A, A)) - sum(p_[i] * a_[i] ** 3 for i in range(n_))) < 1e-9
    u2 = rnd_unitary(n_)                                   # a quantity diagonal in another basis
    A2 = mm(u2, diag([complex(x) for x in a_]), dag(u2))
    in_basis = mm(dag(u), A2, u)                           # its matrix in the basis of the state
    good &= abs(tr(mm(rho_, A2)) - sum(p_[i] * in_basis[i][i] for i in range(n_))) < 1e-10
    gap = max(gap, abs(tr(mm(rho_, A2, A2)) - sum(p_[i] * in_basis[i][i] ** 2 for i in range(n_))))
ok("60 random states and quantities diagonal in one basis: the trace expectation of the quantity and of its cube is the sum of weights times values; for a quantity diagonal in another basis the expectation is still the sum of weights times diagonal entries, but for its square it is not (largest difference %.3f)" % gap,
   good and gap > 0.1)
rho2, A2 = [[1, 0], [0, 0]], [[0, 1], [1, 0]]
ok("the example of the note: state diag(1, 0) and the quantity with entries off the diagonal: expectation 0, expectation of the square 1, sum of weights times squared diagonal entries 0",
   tr(mm(rho2, A2)) == 0 and tr(mm(rho2, A2, A2)) == 1 and sum(rho2[i][i] * A2[i][i] ** 2 for i in range(2)) == 0)

print("CHECKS PASSED: %d" % N_OK)
