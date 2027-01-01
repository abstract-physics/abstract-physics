"""P24: a statistical account calibrated on one source and compared on another.  Standard library only; floating point with stated tolerances.
"""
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


# Assertions that confirm a definition, an algebraic identity or a constructed case. They are asserted,
# counted apart from the checks, and their number is printed at the end.
import atexit
CONSTRUCTED = [0]


def okc(a, b):
    cond, name = (a, b) if isinstance(b, str) else (b, a)
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1
    print("ok  " + name + "  [confirms a definition, an identity or a constructed case]")


atexit.register(lambda: print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0]))


def add(u, v, c=1.0):
    return tuple(a + c * b for a, b in zip(u, v))


def norm(u):
    return math.sqrt(sum(a * a for a in u))


# ---------------------------------------------------------------- the rate of a slow body and its entropy part
def log_Z(beta, E0, N, c2=1.0):
    """log of the integral of exp(-beta H) over the momenta, H = E0 N + N c^2 p^2 / (2 E0); Simpson on the radius"""
    a = beta * N * c2 / (2 * E0)
    pmax, m = 12 / math.sqrt(a), 4000
    h = pmax / m
    tot = 0.0
    for k in range(m + 1):
        pk = k * h
        wgt = 1 if k in (0, m) else (4 if k % 2 else 2)
        tot += wgt * 4 * math.pi * pk * pk * math.exp(-a * pk * pk)
    return -beta * E0 * N + math.log(tot * h / 3)


def parts(beta, E0, N, dN=1e-4, db=1e-4):
    energy = lambda n_: -(log_Z(beta + db, E0, n_) - log_Z(beta - db, E0, n_)) / (2 * db)
    entropy = lambda n_: log_Z(beta, E0, n_) + beta * energy(n_)
    rate = (log_Z(beta, E0, N + dN) - log_Z(beta, E0, N - dN)) / (2 * dN) / beta
    dE = (energy(N + dN) - energy(N - dN)) / (2 * dN)
    TdS = (entropy(N + dN) - entropy(N - dN)) / (2 * dN) / beta
    return rate, dE, TdS


rate, dE, TdS = parts(1.0, 50.0, 1.0)
ok("a slow body in a canonical state (beta = 1, E0 = 50, N = 1): the rate is %.3f = -(dE/dN) + T dS/dN with dE/dN = %.3f and T dS/dN = %.3f" % (rate, dE, TdS),
   abs(rate - (-51.5)) < 1e-3 and abs(dE - 50.0) < 1e-3 and abs(TdS - (-1.5)) < 1e-3)
okc("the rate is -(dE/dN) + T dS/dN: the identity of the three definitions", abs(rate - (-dE + TdS)) < 1e-3)
ok("the entropy part is -3 / (2 beta N), a fraction %.3f of the rate: the isothermal entropic expression alone does not give the rate" % (TdS / rate),
   all(abs(parts(b_, e_, n_)[2] + 3 / (2 * b_ * n_)) < 2e-3 for b_, e_, n_ in ((1.0, 50.0, 1.0), (2.0, 30.0, 1.2), (0.5, 80.0, 0.9))))

# ---------------------------------------------------------------- calibration on the first source: one round body
KAPPA = 0.8
calib_r = [2.0, 3.0, 5.0, 8.0]


def fit_power(rs, gs):
    """least squares for log g = log k - p log r"""
    xs, ys = [math.log(r) for r in rs], [math.log(g) for g in gs]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return math.exp(my - slope * mx), -slope


k_fit, p_fit = fit_power(calib_r, [KAPPA / r ** 2 for r in calib_r])
ok("calibration on one round body at first order: a power law fitted to four readings has the exponent %.6f and the constant %.6f" % (p_fit, k_fit),
   abs(p_fit - 2) < 1e-9 and abs(k_fit - KAPPA) < 1e-9)
k_ex, p_ex = fit_power(calib_r, [KAPPA / math.sqrt(r ** 4 - KAPPA ** 2) for r in calib_r])
ok("the same fit to the readings of the exact exterior gives the exponent %.4f and the constant %.4f: the kernel calibrated is then not the first-order one" % (p_ex, k_ex),
   p_ex > 2.001 and k_ex > KAPPA * 1.001)


def kernel(x, y, k, power=3.0):
    """the calibrated contribution at x of a part of strength k at y (proportional to the strength: an assumption)"""
    d = add(x, y, -1.0)
    r = norm(d)
    return tuple(k * c / r ** power for c in d)


# ---------------------------------------------------------------- second source (a): a uniform ball
R, Ktot = 1.0, 2.5 * k_fit


def ball_rule(x, n=28, power=3.0):
    tot = (0.0, 0.0, 0.0)
    rho = Ktot / (4.0 / 3.0 * math.pi * R ** 3)
    for i in range(n):
        r = (i + 0.5) * R / n
        for j in range(n):
            th = (j + 0.5) * math.pi / n
            for l in range(2 * n):
                ph = (l + 0.5) * math.pi / n
                y = (r * math.sin(th) * math.cos(ph), r * math.sin(th) * math.sin(ph), r * math.cos(th))
                dv = r * r * math.sin(th) * (R / n) * (math.pi / n) * (math.pi / n)
                tot = add(tot, kernel(x, y, rho * dv, power))
    return tot


def ball_geometric(r):
    """the first-order field equation with round symmetry: the enclosed source over r^2"""
    return Ktot * r / R ** 3 if r < R else Ktot / r ** 2


errs = [abs(ball_rule((0.0, 0.0, r))[2] - ball_geometric(r)) / ball_geometric(r) for r in (1.6, 2.5, 4.0)]
ok("second source, a uniform ball, outside: the sum of calibrated contributions agrees with the first-order field equation (largest relative difference %.1e, the error of the quadrature)" % max(errs), max(errs) < 2e-3)
g_in = ball_rule((0.0, 0.0, 0.35), n=40)
ok("inside the ball as well (relative difference %.1e)" % (abs(g_in[2] - ball_geometric(0.35)) / ball_geometric(0.35)),
   abs(g_in[2] - ball_geometric(0.35)) / ball_geometric(0.35) < 3e-2)
bad = abs(ball_rule((0.0, 0.0, 1.6), power=3.1)[2] - ball_geometric(1.6)) / ball_geometric(1.6)
ok("control: with a kernel of another power (r^-2.1) the sum disagrees with the field equation (relative difference %.2f): the agreement rests on the calibrated kernel being the fundamental solution" % bad, bad > 0.03)

# ---------------------------------------------------------------- second source (b): two bodies, not round
Y1, Y2 = (1.5, 0.0, 0.0), (-1.5, 0.0, 0.0)
K1, K2 = k_fit, 0.6 * k_fit


def two_rule(x):
    return add(kernel(x, Y1, K1), kernel(x, Y2, K2))


def num_div(F, x, h=1e-4):
    return sum((F(tuple(x[j] + (h if j == i else 0.0) for j in range(3)))[i]
                - F(tuple(x[j] - (h if j == i else 0.0) for j in range(3)))[i]) / (2 * h) for i in range(3))


def num_curl(F, x, h=1e-4):
    def d(i, j):                                        # derivative of component i along j
        xp = tuple(x[k] + (h if k == j else 0.0) for k in range(3))
        xm = tuple(x[k] - (h if k == j else 0.0) for k in range(3))
        return (F(xp)[i] - F(xm)[i]) / (2 * h)
    return (d(2, 1) - d(1, 2), d(0, 2) - d(2, 0), d(1, 0) - d(0, 1))


pts = [(0.4, 0.9, 0.3), (-0.7, 1.4, 0.0), (2.6, 0.5, -0.8), (0.0, -2.0, 1.0)]
ok("two bodies: the sum of calibrated contributions has no divergence and no curl (all three components) away from the bodies",
   all(abs(num_div(two_rule, x)) < 1e-6 and norm(num_curl(two_rule, x)) < 1e-6 for x in pts))
nq, flux, Rs = 60, 0.0, 4.0
for j in range(nq):
    th = (j + 0.5) * math.pi / nq
    for l in range(2 * nq):
        ph = (l + 0.5) * math.pi / nq
        nvec = (math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th))
        F = two_rule(tuple(Rs * c for c in nvec))
        flux += sum(a * b for a, b in zip(F, nvec)) * Rs * Rs * math.sin(th) * (math.pi / nq) ** 2
ok("and the flux through a sphere around both is that of the two sources together (relative difference %.1e): with the condition far away it is the solution of the first-order equation" % abs(flux / (4 * math.pi * (K1 + K2)) - 1),
   abs(flux / (4 * math.pi * (K1 + K2)) - 1) < 1e-3)

# ---------------------------------------------------------------- the two probes: one account drives, the other predicts
GAMMA = 1.0                                             # the common constant from the gradient to the acceleration (first order)
r1, r2, t, s2 = 1.8, 1.3, 0.2, 0.01                     # places on a line through the centre of the ball, window, variance of a velocity


def acc_geo(x):                                         # the geometric account: the field equation with round symmetry
    return -GAMMA * math.copysign(ball_geometric(abs(x)), x)


def acc_rule(x):                                        # the rule of superposition: quadrature of calibrated contributions
    return -GAMMA * ball_rule((0.0, 0.0, x), n=36)[2]


def run(v1, v2, steps=40):
    pos, vel = [r1, r2], [v1, v2]
    dt = t / steps
    for _ in range(steps):
        vel = [v + 0.5 * dt * acc_geo(q) for v, q in zip(vel, pos)]
        pos = [q + dt * v for q, v in zip(pos, vel)]
        vel = [v + 0.5 * dt * acc_geo(q) for v, q in zip(vel, pos)]
    return pos[0] - pos[1]


sg, m = math.sqrt(s2), 30                               # quadrature over the two velocities: no sampling noise
grid = [(-6 * sg + 12 * sg * k / (2 * m), math.exp(-0.5 * (-6 + 12 * k / (2 * m)) ** 2)) for k in range(2 * m + 1)]
wsum = sum(w for _, w in grid)
mean = sum(w1 * w2 * run(v1, v2) for v1, w1 in grid for v2, w2 in grid) / wsum ** 2
var = sum(w1 * w2 * (run(v1, v2) - mean) ** 2 for v1, w1 in grid for v2, w2 in grid) / wsum ** 2
a1, a2 = acc_rule(r1), acc_rule(r2)
h_ = 1e-2
da1 = (acc_rule(r1 + h_) - acc_rule(r1 - h_)) / (2 * h_)
da2 = (acc_rule(r2 + h_) - acc_rule(r2 - h_)) / (2 * h_)
dda1 = (acc_rule(r1 + h_) - 2 * a1 + acc_rule(r1 - h_)) / h_ ** 2
dda2 = (acc_rule(r2 + h_) - 2 * a2 + acc_rule(r2 - h_)) / h_ ** 2
shift_lead = (a1 - a2) * t ** 2 / 2
shift_pred = shift_lead + ((a1 * da1 + dda1 * s2) - (a2 * da2 + dda2 * s2)) * t ** 4 / 24      # with the next term in the window
shift_seen = mean - (r1 - r2)
ok("probes moved by the field of the geometric account, shift of the mean separation predicted by the rule of superposition: %.6f against %.6f seen (relative difference %.1e)" % (shift_pred, shift_seen, abs(shift_pred / shift_seen - 1)),
   abs(shift_pred / shift_seen - 1) < 5e-3)
ok("controls: the coefficient 1/2.2 in place of 1/2 misses the shift seen, and so does the leading term alone (by %.1e)" % abs(shift_lead / shift_seen - 1),
   abs(shift_pred * 2 / 2.2 / shift_seen - 1) > 5e-2 and abs(shift_lead / shift_seen - 1) > 5e-3)
var0 = 2 * s2 * t ** 2
tidal_pred = s2 * ((t + da1 * t ** 3 / 6) ** 2 + (t + da2 * t ** 3 / 6) ** 2) / var0 - 1
tidal_seen = var / var0 - 1
ok("the variance of the separation is twice the variance of a velocity times the square of the time, with a tidal correction %.3e predicted against %.3e seen" % (tidal_pred, tidal_seen),
   abs(tidal_seen - tidal_pred) < 0.1 * abs(tidal_pred) and abs(tidal_pred) > 1e-4)
ok("control: the correction is resolved (leaving it out, or reversing its sign, misses what is seen)",
   abs(tidal_seen) > 0.5 * abs(tidal_pred) and abs(tidal_seen + tidal_pred) > abs(tidal_pred))

# ---------------------------------------------------------------- beyond first order: the exact exterior of the model of S15
def exact_grad(kappa, r):
    return kappa / math.sqrt(r ** 4 - kappa ** 2)


Kd, rr = 1.0, 1.2                                      # a round source of strength 1 read at r = 1.2
table = [(n_, n_ * exact_grad(Kd / n_, rr)) for n_ in (1, 2, 4, 100)]
ok("the rule depends on how the source is divided: as n equal calibrated parts at one place it predicts "
   + ", ".join("%.3f (n = %d)" % (g, n_) for n_, g in table) + ", against the exact %.3f; many small parts give the first-order kernel %.3f" % (exact_grad(Kd, rr), Kd / rr ** 2),
   all(table[i][1] > table[i + 1][1] for i in range(3)) and abs(table[-1][1] - Kd / rr ** 2) < 1e-3 and abs(table[0][1] - exact_grad(Kd, rr)) < 1e-12)
rows = [(r, exact_grad(Kd, r) / (Kd / r ** 2)) for r in (1.2, 2.0, 3.0, 5.0, 10.0)]
ok("the rule with the first-order kernel (no dependence on the division) falls short of the exact gradient by the factor sqrt(r^4 / (r^4 - K^2)): "
   + ", ".join("%.4f at r = %g" % (q, r) for r, q in rows),
   all(q > 1 for r, q in rows) and all(abs(q - 1 - Kd ** 2 / (2 * r ** 4)) < Kd ** 4 / r ** 8 for r, q in rows[1:]))
okc("the factor is sqrt(r^4 / (r^4 - K^2)): the closed form of the exact gradient over K / r^2", all(abs(q ** 2 - r ** 4 / (r ** 4 - Kd ** 2)) < 1e-12 for r, q in rows))
coef = []
for r in (3.0, 5.0, 8.0):
    hh = 1e-3
    d_exact = (exact_grad(Kd, r + hh) - exact_grad(Kd, r - hh)) / (2 * hh)
    d_kern = (Kd / (r + hh) ** 2 - Kd / (r - hh) ** 2) / (2 * hh)
    coef.append((d_exact / d_kern - 1) * r ** 4 / Kd ** 2)
ok("for two close probes on one radius the shift of their separation differs between the two by the relative amount c K^2 / r^4 with c = %.3f, %.3f, %.3f (tending to 3/2)" % tuple(coef),
   abs(coef[-1] - 1.5) < 0.01 and coef[0] > coef[1] > coef[2])


# two separate bodies beyond first order: the added first-order kernels as a flux
def flux_rule(kap):
    def G(x):
        F = add(kernel(x, Y1, kap), kernel(x, Y2, kap))
        n2 = sum(c * c for c in F)
        return tuple(c / math.sqrt(1 - n2) for c in F)
    return G


def grad_rule(kap):
    def Hf(x):
        g = add(kernel(x, Y1, kap), kernel(x, Y2, kap))
        n2 = sum(c * c for c in g)
        return tuple(c / math.sqrt(1 + n2) for c in g)
    return Hf


def one_body_grad(kap):
    def G(x):
        F = kernel(x, Y1, kap)
        n2 = sum(c * c for c in F)
        return tuple(c / math.sqrt(1 - n2) for c in F)
    return G


def one_body_flux(kap):
    def Hf(x):
        g = kernel(x, Y1, kap)
        n2 = sum(c * c for c in g)
        return tuple(c / math.sqrt(1 + n2) for c in g)
    return Hf


P0s = [(0.5, 0.9, 0.0), (0.2, -0.6, 0.7)]
c_two = [norm(num_curl(flux_rule(0.2), x)) for x in P0s]
c_one = [norm(num_curl(one_body_grad(0.2), x)) for x in P0s]
ok("two separate bodies, contributions added as a flux: the gradient that belongs to it has a curl (%.2e, %.2e at two places; for one body %.0e), so it is the gradient of no function" % (c_two[0], c_two[1], max(c_one)),
   min(c_two) > 1e-5 and max(c_one) < 1e-8)
d_two = [num_div(grad_rule(0.2), x) for x in P0s]
d_one = [num_div(one_body_flux(0.2), x) for x in P0s]
ok("two separate bodies, contributions added as a gradient: the flux that belongs to them has a divergence away from the bodies (%.2e, %.2e); for one body the same construction also has one (%.1e): the first-order kernel is not the exact gradient of one body" % (d_two[0], d_two[1], d_one[0]),
   min(abs(x) for x in d_two) > 1e-5 and abs(d_one[0]) > 1e-7)
ratios = [norm(num_curl(flux_rule(kap), P0s[0])) / norm(num_curl(flux_rule(kap / 2), P0s[0])) for kap in (0.2, 0.1, 0.05)]
ok("the curl is of third order in the strength (ratios %.2f, %.2f, %.2f for a doubled strength, tending to 8)" % tuple(ratios),
   abs(ratios[-1] - 8) < 0.05 and abs(ratios[0] - 8) < 0.5)

print("CHECKS PASSED: %d" % N_OK)
