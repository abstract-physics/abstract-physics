"""U30: the free channel and one factorized action (the study of energy spectra, sections 9
(multiplication operators; the free channel; the singular example) and 10).  Standard library only.
"""
import cmath
import math
import random
from fractions import Fraction as Fr

random.seed(20261234)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def simpson(f, a, b, n=4000):
    h = (b - a) / n
    return (f(a) + f(b) + 4 * sum(f(a + (2 * i + 1) * h) for i in range(n // 2)) + 2 * sum(f(a + 2 * i * h) for i in range(1, n // 2))) * h / 3


th, sech = math.tanh, lambda x: 1 / math.cosh(x)

# ------------------------------------------------------------------ multiplication operators on a finite measure space (exact)
good = True
for _ in range(100):
    pts = range(random.randint(3, 8))
    mu = [Fr(random.choice([0, 0, 1, 2, 3])) for _ in pts]   # weights, some of them nought
    h = [random.choice([-1, 0, 2]) for _ in pts]
    for a in (-1, 0, 2, 5):
        level = sum(mu[i] for i in pts if h[i] == a)
        # an eigenfunction for a: f with h f = a f wherever mu > 0, not vanishing almost everywhere
        exists = any(mu[i] > 0 and h[i] == a for i in pts)
        good &= exists == (level > 0)
        # and every solution vanishes off the level set, almost everywhere
        f = [random.randint(1, 5) if h[i] == a else 0 for i in pts]
        good &= all((h[i] - a) * f[i] == 0 for i in pts)
ok("100 random finite measure spaces with a function h (the statement is immediate there; kept as a check of the wording): a value a has a solution of h f = a f that is not nought almost everywhere exactly when its level set has positive measure", good)

# ------------------------------------------------------------------ the free channel: the density of the measure in energy
def sphere_area(D):
    return 2 * math.pi ** (D / 2) / math.gamma(D / 2)


good, out = True, []
for D in (1, 2, 3, 4):
    a, E0 = 0.7, -0.3
    # psi-hat(k) = (1 + k_1) exp(-|k|^2/2): not radial.  Its sphere mean of |psi-hat|^2 is (1 + rho^2/D) exp(-rho^2) |S|
    dens = lambda E: 0.0 if E <= E0 else (math.sqrt((E - E0) / a) ** (D - 2) / (2 * a)) * sphere_area(D) * (1 + ((E - E0) / a) / D) * math.exp(-(E - E0) / a)
    # total mass from the density in energy (substituting E = E0 + a rho^2 to avoid the endpoint singularity for D = 1)
    total_E = simpson(lambda rho: dens(E0 + a * rho * rho) * 2 * a * rho if rho > 0 else (sphere_area(1) if D == 1 else 0.0), 0.0, 12.0)
    # total mass in wave number: integral of |psi-hat|^2 d^D k = pi^(D/2) (1 + 1/2)
    total_k = math.pi ** (D / 2) * 1.5
    good &= abs(total_E - total_k) < 1e-6 * total_k
    # the mass of a window [E0, E1] against the ball of radius sqrt((E1 - E0)/a)
    E1 = E0 + a * 1.3 ** 2
    win_E = simpson(lambda rho: dens(E0 + a * rho * rho) * 2 * a * rho if rho > 0 else (sphere_area(1) if D == 1 else 0.0), 0.0, 1.3)
    win_k = simpson(lambda rho: sphere_area(D) * rho ** (D - 1) * (1 + rho * rho / D) * math.exp(-rho * rho), 0.0, 1.3)
    good &= abs(win_E - win_k) < 1e-8
    # nothing lies below E0: the symbol E0 + a |k|^2 is at least E0 at random wave vectors
    good &= all(E0 + a * sum(random.gauss(0, 3) ** 2 for _ in range(D)) >= E0 for _ in range(200))
    out.append(total_E)
ok("the free channel in dimensions 1 to 4 with a transform that is not radial: the density rho^(D-2)/(2a) times the sphere integral, integrated over the energies, gives the squared norm (%.6f, %.6f, %.6f, %.6f against pi^(D/2) 3/2), and the mass of a window of energies is the mass of the ball of wave numbers; nothing lies below E0" % tuple(out), good)
# the sphere mean used above, checked by direct integration in D = 2 and D = 3
m2 = simpson(lambda t: (1 + 1.1 * math.cos(t)) ** 2, 0, 2 * math.pi) / (2 * math.pi)
m3 = simpson(lambda u: (1 + 1.1 * u) ** 2, -1, 1) / 2
ok("the mean of (1 + k_1)^2 over the sphere of radius 1.1 is 1 + rho^2/D, by direct integration in dimensions two and three (%.6f, %.6f)" % (m2, m3),
   abs(m2 - (1 + 1.21 / 2)) < 1e-9 and abs(m3 - (1 + 1.21 / 3)) < 1e-9)

# ------------------------------------------------------------------ the singular example: the Cantor measure (exact)
good = True
for n in range(1, 12):
    intervals = [(Fr(0), Fr(1))]
    for _ in range(n):
        intervals = [piece for (a, b) in intervals for piece in ((a, a + (b - a) / 3), (b - (b - a) / 3, b))]
    good &= len(intervals) == 2 ** n and sum(b - a for a, b in intervals) == Fr(2, 3) ** n
    good &= all(b - a == Fr(1, 3 ** n) for a, b in intervals)
    # the mass of each interval, by the construction: the mass of an interval is halved between its two outer thirds
    masses = [Fr(1)]
    for _ in range(n):
        masses = [mpiece for mm_ in masses for mpiece in (mm_ / 2, mm_ / 2)]
    good &= len(masses) == len(intervals) and all(mm_ == Fr(1, 2 ** n) for mm_ in masses) and sum(masses) == 1
ok("the Cantor measure, levels 1 to 11: 2^n intervals each of mass 2^-n (so no atom) and of total length (2/3)^n (so the measure sits on a set of length nought)", good)

# ------------------------------------------------------------------ the factorized action (section 10)
# psi = exp(-x^2/2) (x + 2): derivatives in closed form
def gauss_poly(x):
    g = math.exp(-x * x / 2)
    p0 = (x + 2) * g
    p1 = (1 - x * (x + 2)) * g
    p2 = (-(2 * x + 2) - x * (1 - x * (x + 2))) * g
    p3 = (-2 - (1 - x * (x + 2)) + x * (2 * x + 2) - x * (-(2 * x + 2) - x * (1 - x * (x + 2)))) * g
    return p0, p1, p2, p3


good = True
for _ in range(200):
    x = random.uniform(-4, 4)
    t = th(x)
    t1 = 1 - t * t                                           # tanh' ; tanh'' = -2 t t1
    good &= abs((th(x + 1e-5) - th(x - 1e-5)) / 2e-5 - t1) < 1e-8      # X' + X^2 = 1
    p0, p1, p2, p3 = gauss_poly(x)
    good &= abs((gauss_poly(x + 1e-5)[0] - gauss_poly(x - 1e-5)[0]) / 2e-5 - p1) < 1e-7      # the closed forms themselves
    good &= abs((gauss_poly(x + 1e-5)[2] - gauss_poly(x - 1e-5)[2]) / 2e-5 - p3) < 1e-6
    A0 = p1 + t * p0                                         # A psi
    A1 = p2 + t1 * p0 + t * p1                               # (A psi)'
    A2 = p3 + (-2 * t * t1) * p0 + 2 * t1 * p1 + t * p2      # (A psi)''
    Hm = -p2 + (1 - 2 * t1) * p0                             # H_- psi
    Hm1 = -p3 + (4 * t * t1) * p0 + (1 - 2 * t1) * p1        # (H_- psi)'
    good &= abs((-A1 + t * A0) - Hm) < 1e-10                 # A* A = H_-
    good &= abs((Hm1 + t * Hm) - (-A2 + A0)) < 1e-10         # A H_- = H_+ A : the intertwining
    # in the other order, on the same psi: A A* psi = -psi'' + psi
    As0 = -p1 + t * p0
    As1 = -p2 + t1 * p0 + t * p1
    good &= abs((As1 + t * As0) - (-p2 + p0)) < 1e-10
ok("200 random points with a test function in closed form: tanh' = 1 - tanh^2; A*A psi = -psi'' + (1 - 2 sech^2) psi; A A* psi = -psi'' + psi; and A (A*A) psi = (A A*) A psi", good)
good = True
for _ in range(200):
    x = random.uniform(-5, 5)
    s0 = sech(x)
    s1 = -th(x) * s0                                         # sech' = -tanh sech
    s2 = s0 - 2 * s0 ** 3                                    # sech'' = sech - 2 sech^3
    good &= abs((sech(x + 1e-5) - sech(x - 1e-5)) / 2e-5 - s1) < 1e-8
    good &= abs(s1 + th(x) * s0) < 1e-14                     # A sech = 0
    good &= abs(-s2 + (1 - 2 * s0 * s0) * s0) < 1e-12        # H_- sech = 0
    good &= abs(-math.sinh(x) + th(x) * math.cosh(x)) < 1e-9 * math.cosh(x)      # A* cosh = 0
norm2 = simpson(lambda x: sech(x) ** 2, -30, 30, 20000)
grow = [simpson(lambda x: math.cosh(x) ** 2, -R, R, 4000) for R in (2, 4, 8)]
ok("the kernels: A sech = 0 and H_- sech = 0 at 200 points; the integral of sech^2 is %.10f, so the bound state is sech/sqrt(2); A* cosh = 0, and the integral of cosh^2 over [-R, R] is %.1f, %.1f, %.1f for R = 2, 4, 8: no square-integrable solution" % ((norm2,) + tuple(grow)),
   good and abs(norm2 - 2) < 1e-9 and grow[2] > 100 * grow[1] > 100 * grow[0])
# the continuous part: for every real k, (tanh x - i k) e^{ikx} = A* e^{ikx} solves H_- psi = (1 + k^2) psi and is bounded, not square-integrable
good = True
for _ in range(200):
    x, k = random.uniform(-4, 4), random.uniform(-3, 3)
    t = th(x)
    t1 = 1 - t * t
    e = cmath.exp(1j * k * x)
    f0 = (t - 1j * k) * e
    f2 = (-2 * t * t1) * e + 2 * t1 * (1j * k) * e + (t - 1j * k) * (-(k * k)) * e
    good &= abs(-f2 + (1 - 2 * t1) * f0 - (1 + k * k) * f0) < 1e-10
    good &= abs(f0) <= math.sqrt(1 + k * k) + 1e-12
    # orthogonal to the bound state in the limit: integral of sech (tanh - ik) e^{ikx} vanishes
re_part = simpson(lambda x: sech(x) * (th(x) * math.cos(1.3 * x) + 1.3 * math.sin(1.3 * x)), -40, 40, 40000)
im_part = simpson(lambda x: sech(x) * (th(x) * math.sin(1.3 * x) - 1.3 * math.cos(1.3 * x)), -40, 40, 40000)
ok("the continuous part: for 200 random (x, k) the bounded function (tanh x - ik) e^{ikx} = A* e^{ikx} solves H_- f = (1 + k^2) f, every energy from one upward; its product with the bound state integrates to nought (real part %.1e, which vanishes by parity; imaginary part %.1e, the test, at k = 1.3)" % (re_part, im_part),
   good and abs(re_part) < 1e-8 and abs(im_part) < 1e-8)

# ------------------------------------------------------------------ the converse, and the scale reading
good = True
for _ in range(40):
    x0 = random.uniform(-0.95, 0.95)
    X, x, hstep = x0, 0.0, 1e-3
    f = lambda y: 1 - y * y
    for _ in range(3000):                                    # Runge-Kutta for X' = 1 - X^2
        k1 = f(X); k2 = f(X + hstep * k1 / 2); k3 = f(X + hstep * k2 / 2); k4 = f(X + hstep * k3)
        X += hstep * (k1 + 2 * k2 + 2 * k3 + k4) / 6
        x += hstep
    good &= abs(X - th(x + math.atanh(x0))) < 1e-9
    good &= abs((1 + X) / (1 - X) - (1 + x0) / (1 - x0) * math.exp(2 * x)) < 1e-6 * (1 + X) / (1 - X)
ok("the converse: 40 solutions of X' = 1 - X^2 started between -1 and 1 (by integration) are translates of the hyperbolic tangent, and (1 + X)/(1 - X) = C e^{2x}", good)
good = True
for _ in range(100):
    r = random.uniform(0.05, 20)
    good &= abs(sech(math.log(r)) - 2 / (r + 1 / r)) < 1e-12
ok("the scale reading: with x = log r the bound state is 2/(r + 1/r), twice the inverse of the trace of the reciprocal block diag(r, 1/r), at 100 random ratios", good)
def residual(Xf, Kc, x, h=1e-5):                             # X' + X^2 - K with the derivative by differences
    return (Xf(x + h) - Xf(x - h)) / (2 * h) + Xf(x) ** 2 - Kc


pts = [random.uniform(-2, 2) for _ in range(50)]
r4 = max(abs(residual(lambda x: 2 * th(2 * x), 4.0, x)) for x in pts)
r4bad = min(abs(residual(lambda x: 2 * th(x), 4.0, x)) for x in pts)
r1const = max(abs(residual(lambda x: 1.0, 1.0, x)) for x in pts)
rcoth = max(abs(residual(lambda x: 1 / th(x + 3.0), 1.0, x)) for x in pts)
ok("controls on the model conditions, with the derivative by differences at 50 points: 2 tanh(2x) solves X' + X^2 = 4 (largest residual %.1e) and 2 tanh(x) does not (least residual %.2f); the constant 1 and the translate coth(x + 3), of modulus above one there, also solve X' + X^2 = 1 (%.1e, %.1e): the solutions outside (-1, 1) are excluded by the condition, not by the equation" % (r4, r4bad, r1const, rcoth),
   r4 < 1e-7 and r4bad > 0.1 and r1const < 1e-9 and rcoth < 1e-7)

print("CHECKS PASSED: %d" % N_OK)
