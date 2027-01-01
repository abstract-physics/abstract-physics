#!/usr/bin/env python3
"""Y17: EE sections 15-17 (relative coupling), and the parts of the program of
22.2 that belong to them, with the standard library in place of NumPy and SciPy.

 1. 15.1: ratios are kept by a change of unit and compose; an additive coordinate of the
    ratio is C log r (tested on rationals: f(q) = q f(1)).
 2. 15.2: Z_L[J] = Z[J] and the composition of two aggregations with a source (exact).
 3. 15.3: K = W_qq = <S_qq> - Var(S_q): the algebra from the theory's Z_q, Z_qq (exact; this
    part is the identity of the Lean theorem), and W_q, W_qq by differences of W(q) for an action
    not polynomial in q with S_qq depending on the point; S = S_0 + qJ + K_0 q^2/2 gives K = K_0 - Var(J); the derivative
    of g_K^2 with respect to Var(J).
 4. 15.4: the equation for dg_K/ds against central differences, for a family depending on
    the source and on s through all its terms.
 5. 15.5 (exact): J_(k-1) = E[J_k | F], K_(k-1) = E[K_k | F] - Var(J_k | F) under the tilted law
    against the definition of S_(k-1) as an exact power series to order q^2 at every level (and
    once in floating point by second differences); under the reference law they fail; Kbar_(k-1) = Kbar_k - V_k; Var(J_k) = V_k + Var(J_(k-1));
    Kbar_k - Var(J_k) is the same for every k and equals W_qq from Z; g_0/g_n as a product and in closed form, >= 1.
    The last block of the theory's program, with exact fractions.
 6. 16.2, 16.3: the group-factor arithmetic 11/12; run(g, r); composition; the table for SU(3);
    dg/d ln r = -(11 C_A/(48 pi^2)) g^3 by differences; the coefficients for SU(2), SU(3).
 7. 17.1, 17.3: x_t solves dx/dt = 1 - x^2; E'(t) = -D(t); E(t_1) - E(t_2) = int D; the table
    of four rows (E_b, D_b, g_b, Xi - 2) by Simpson's rule.
 8. 17.2: the two forms of g_2/g_1 and the integral form with Xi.
 9. 17.4 (exact): equal E, unequal D; 17.5: equality of the curves under a pushforward with a
    common visible flow (finite sets).
Standard library only.
"""
import math
import random
from fractions import Fraction as F

random.seed(20270105)
rq = lambda: F(random.randrange(-4, 5), random.randrange(1, 4))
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


def simpson(fn, lo, hi, n=4000):
    h = (hi - lo) / n
    return h / 3 * (fn(lo) + fn(hi) + sum((4 if k % 2 else 2) * fn(lo + k * h) for k in range(1, n)))


# 1
one = True
for _ in range(100):
    m1, m2, m3, cu = (F(random.randrange(1, 50), random.randrange(1, 9)) for _ in range(4))
    okc(m2 / m1 == (cu * m2) / (cu * m1) and (m3 / m1) == (m3 / m2) * (m2 / m1), "a ratio does not see a common unit, and ratios compose")
fadd = lambda x: F(7, 3) * x                                   # an additive function on the rationals
okc(all(fadd(F(p, q)) == F(p, q) * fadd(1) for p in range(-5, 6) for q in range(1, 6)), "an additive function of the form c x is c x")
okc(abs(math.log(2.5 * 3.2) - (math.log(2.5) + math.log(3.2))) < 1e-14, "the logarithm of a product")
ok[1] = one
print("1. 15.1: ratios under a change of unit and under composition; the additive coordinate: %s" % one)

# 2
two = True
for _ in range(60):
    n3 = 8
    nu = [F(random.randrange(1, 6)) for _ in range(n3)]
    nu = [x / sum(nu) for x in nu]
    w = [F(random.randrange(1, 9), random.randrange(1, 4)) for _ in range(n3)]      # e^(-S + J O) at a fixed J
    lab2 = [k // 2 for k in range(n3)]
    lab1 = [k // 4 for k in range(n3)]
    cond = lambda lab, vals: {c: sum(nu[k] * vals[k] for k in range(n3) if lab[k] == c) / sum(nu[k] for k in range(n3) if lab[k] == c) for c in set(lab)}
    e2 = cond(lab2, w)
    two &= sum(e2[c] * sum(nu[k] for k in range(n3) if lab2[k] == c) for c in e2) == sum(nu[k] * w[k] for k in range(n3))
    e1_direct = cond(lab1, w)
    e1_two = cond(lab1, [e2[lab2[k]] for k in range(n3)])
    two &= e1_direct == e1_two
ok[2] = two
print("2. 15.2: Z_L[J] = Z[J]; aggregation in two steps equals aggregation in one (exact): %s" % two)

# 3
three = True
for _ in range(100):
    n = 5
    wts = [F(random.randrange(1, 9), random.randrange(1, 4)) for _ in range(n)]     # nu e^(-S) at q = 0
    Sq = [rq() for _ in range(n)]
    Sqq = [rq() for _ in range(n)]
    Z = sum(wts)
    Zq = -sum(w * a for w, a in zip(wts, Sq))
    Zqq = sum(w * (a * a - b) for w, a, b in zip(wts, Sq, Sqq))
    m1 = sum(w * a for w, a in zip(wts, Sq)) / Z
    var = sum(w * a * a for w, a in zip(wts, Sq)) / Z - m1 * m1
    three &= Zq * Zq / Z ** 2 - Zqq / Z == sum(w * b for w, b in zip(wts, Sqq)) / Z - var
for _ in range(20):
    n = 5
    w0 = [random.uniform(0.2, 1) for _ in range(n)]
    Jv = [random.uniform(-1, 1) for _ in range(n)]
    K0 = random.uniform(2.5, 4)
    Wf = lambda q: -math.log(sum(w * math.exp(-(q * j + 0.5 * K0 * q * q)) for w, j in zip(w0, Jv)))
    h = 1e-3
    d2 = (Wf(h) - 2 * Wf(0) + Wf(-h)) / h ** 2
    Zs = sum(w0)
    mj = sum(w * j for w, j in zip(w0, Jv)) / Zs
    vj = sum(w * j * j for w, j in zip(w0, Jv)) / Zs - mj * mj
    three &= abs(d2 - (K0 - vj)) < 1e-5 and abs(d2 - K0) > 1e-3 and K0 - vj > 0
    g2 = lambda v: 1 / (K0 - v)
    three &= abs((g2(vj + 1e-6) - g2(vj - 1e-6)) / 2e-6 - (K0 - vj) ** -2) < 1e-6
# a general action, not polynomial in q, with S_qq depending on the point: W_q and W_qq by differences of W = -log Z
for _ in range(20):
    n = 6
    nu_ = [random.uniform(0.2, 1) for _ in range(n)]
    a_, b_, c_ = ([random.uniform(-1, 1) for _ in range(n)] for _ in range(3))
    c_ = [3 + v for v in c_]
    Sg = lambda q, x: a_[x] + b_[x] * math.sin(q) + c_[x] * (math.cosh(q) - 1) + 0.3 * b_[x] * q ** 3
    Wg = lambda q: -math.log(sum(nu_[x] * math.exp(-Sg(q, x)) for x in range(n)))
    h = 1e-3
    wt = [nu_[x] * math.exp(-a_[x]) for x in range(n)]
    Zs = sum(wt)
    mb = sum(w * v for w, v in zip(wt, b_)) / Zs
    vb = sum(w * v * v for w, v in zip(wt, b_)) / Zs - mb * mb
    mc = sum(w * v for w, v in zip(wt, c_)) / Zs
    three &= abs((Wg(h) - Wg(-h)) / (2 * h) - mb) < 1e-5                       # W_q = <S_q>; the other sign of Z_q fails here
    three &= abs((Wg(h) - 2 * Wg(0) + Wg(-h)) / h ** 2 - (mc - vb)) < 1e-5 and vb > 1e-3
    three &= abs((Wg(h) - Wg(-h)) / (2 * h) + mb) > 1e-4 or abs(mb) < 1e-4
ok[3] = three
print("3. 15.3: K = <S_qq> - Var(S_q) exactly from Z, Z_q, Z_qq and by second differences of W; "
      "K = K_0 - Var(J); the derivative of g_K^2: %s" % three)

# 4
four = True
worst4 = 0.0
for _ in range(20):
    n = 6
    nu = [random.uniform(0.2, 1) for _ in range(n)]
    co = [[random.uniform(-0.6, 0.6) for _ in range(n)] for _ in range(6)]   # S = a + q b + q^2 c/2 + s (d + q e + q^2 f/2)
    co[2] = [3.0 + abs(v) for v in co[2]]
    def Kof(s):
        wt = [nu[x] * math.exp(-(co[0][x] + s * co[3][x])) for x in range(n)]
        Zs = sum(wt)
        Sq = [co[1][x] + s * co[4][x] for x in range(n)]
        Sqq = [co[2][x] + s * co[5][x] for x in range(n)]
        m = sum(w * a for w, a in zip(wt, Sq)) / Zs
        return sum(w * b for w, b in zip(wt, Sqq)) / Zs - (sum(w * a * a for w, a in zip(wt, Sq)) / Zs - m * m)
    s0, h = 0.3, 1e-5
    gK = lambda s: Kof(s) ** -0.5
    lhs = (gK(s0 + h) - gK(s0 - h)) / (2 * h)
    wt = [nu[x] * math.exp(-(co[0][x] + s0 * co[3][x])) for x in range(n)]
    Zs = sum(wt)
    av = lambda f: sum(w * v for w, v in zip(wt, f)) / Zs
    Sq = [co[1][x] + s0 * co[4][x] for x in range(n)]
    Sqq = [co[2][x] + s0 * co[5][x] for x in range(n)]
    Ss, Sqs, Sqqs = co[3], co[4], co[5]
    cov = lambda f, g_: av([a * b for a, b in zip(f, g_)]) - av(f) * av(g_)
    k3 = av([(a - av(Sq)) ** 2 * (b - av(Ss)) for a, b in zip(Sq, Ss)])
    rhs = -gK(s0) ** 3 / 2 * (av(Sqqs) - cov(Sqq, Ss) - 2 * cov(Sq, Sqs) + k3)
    worst4 = max(worst4, abs(lhs - rhs))
    four &= abs(lhs - rhs) < 1e-7
    wrong = -gK(s0) ** 3 / 2 * (av(Sqqs) - cov(Sqq, Ss) - 2 * cov(Sq, Sqs) - k3)
    four &= abs(lhs - wrong) > 1e-6 or abs(k3) < 1e-6
ok[4] = four
print("4. 15.4: the cumulant equation for dg_K/ds against central differences (largest deviation %.1e; with the "
      "other sign of the third cumulant it fails): %s" % (worst4, four))

# 5
five = True
controls = []
for _ in range(60):
    n = 8
    nu = [F(random.randrange(1, 6)) for _ in range(n)]
    nu = [x / sum(nu) for x in nu]
    e0 = [F(random.randrange(1, 9), random.randrange(1, 4)) for _ in range(n)]      # e^(-S_3(0, X)) as rational weights
    Jn = [rq() for _ in range(n)]
    Kn = [F(random.randrange(20, 40)) + rq() for _ in range(n)]
    labs = [list(range(n)), [k // 2 for k in range(n)], [k // 4 for k in range(n)], [0] * n]   # F_3 > F_2 > F_1 > F_0
    mu = [nu[k] * e0[k] for k in range(n)]
    Zm = sum(mu)
    mu = [x / Zm for x in mu]
    Jk, Kk = [Jn], [Kn]
    Vs = []
    for lev in (1, 2, 3):
        lab = labs[lev]
        Jnew, Knew = [F(0)] * n, [F(0)] * n
        V = F(0)
        for c in set(lab):
            idx = [k for k in range(n) if lab[k] == c]
            wsum = sum(mu[k] for k in idx)
            mj = sum(mu[k] * Jk[-1][k] for k in idx) / wsum
            vj = sum(mu[k] * (Jk[-1][k] - mj) ** 2 for k in idx) / wsum
            mk = sum(mu[k] * Kk[-1][k] for k in idx) / wsum
            V += wsum * vj
            for k in idx:
                Jnew[k], Knew[k] = mj, mk - vj
        Jk.append(Jnew)
        Kk.append(Knew)
        Vs.append(V)
    avg = lambda f: sum(mu[k] * f[k] for k in range(n))
    varf = lambda f: avg([v * v for v in f]) - avg(f) ** 2
    Kbar = [avg(Kk[i]) for i in range(4)]
    five &= all(Kbar[i + 1] == Kbar[i] - Vs[i] for i in range(3)) and Kbar[3] == Kbar[0] - sum(Vs)
    five &= all(varf(Jk[i]) == Vs[i] + varf(Jk[i + 1]) for i in range(3))
    inv = [Kbar[i] - varf(Jk[i]) for i in range(4)]
    five &= len(set(inv)) == 1 and varf(Jk[3]) == 0
    # the definition S_(k-1) = -log E_nu[e^(-S_k) | F_(k-1)] as an exact power series to order q^2, at every level,
    # with the reference law only: e^(-S) = e0 (1 - q J + q^2 (J^2 - K)/2)
    e_d, J_d, K_d = list(e0), list(Jn), list(Kn)
    for lev in (1, 2, 3):
        lab = labs[lev]
        e_n, J_n, K_n = [F(0)] * n, [F(0)] * n, [F(0)] * n
        for c in set(lab):
            idx = [k for k in range(n) if lab[k] == c]
            nsum = sum(nu[k] for k in idx)
            A0 = sum(nu[k] * e_d[k] for k in idx) / nsum
            A1 = sum(nu[k] * e_d[k] * J_d[k] for k in idx) / nsum
            A2 = sum(nu[k] * e_d[k] * (J_d[k] ** 2 - K_d[k]) for k in idx) / nsum
            for k in idx:
                e_n[k], J_n[k], K_n[k] = A0, A1 / A0, (A1 / A0) ** 2 - A2 / A0
        e_d, J_d, K_d = e_n, J_n, K_n
        five &= J_d == Jk[lev] and K_d == Kk[lev]                           # the recursion under mu equals the definition
    Z0 = sum(nu[k] * e0[k] for k in range(n))
    Z1 = sum(nu[k] * e0[k] * Jn[k] for k in range(n))
    Z2 = sum(nu[k] * e0[k] * (Jn[k] ** 2 - Kn[k]) for k in range(n))
    five &= inv[0] == (Z1 / Z0) ** 2 - Z2 / Z0 and Kbar[3] == inv[0]         # the invariant is W_qq, from Z directly
    # control: conditional means under the reference law in place of the tilted law do not give the definition
    cj = {}
    for c in set(labs[1]):
        idx = [k for k in range(n) if labs[1][k] == c]
        cj[c] = sum(nu[k] * Jn[k] for k in idx) / sum(nu[k] for k in idx)
    controls.append(any(cj[labs[1][k]] != Jk[1][k] for k in range(n)))
    if all(k > 0 for k in Kbar):
        ratio2 = Kbar[0] / Kbar[3]                                         # (g_coarse/g_fine)^2
        prod = F(1)
        for i in range(3):
            prod *= 1 / (1 - Vs[i] / Kbar[i])
        five &= ratio2 == prod == 1 / (1 - sum(Vs) / Kbar[0]) and ratio2 >= 1
five &= sum(controls) >= 50
# against the definition: S_(k-1)(q) = -log E_nu[e^(-S_k(q)) | F_(k-1)], by second differences (one level, floats)
nu_f = [0.1, 0.25, 0.3, 0.35]
e0_f = [1.3, 0.6, 2.0, 0.9]
Jf, Kf = [0.7, -0.4, 1.1, 0.2], [3.0, 3.5, 4.0, 2.8]
lab = [0, 0, 1, 1]
for c in (0, 1):
    idx = [k for k in range(4) if lab[k] == c]
    Sm = lambda q: -math.log(sum(nu_f[k] * e0_f[k] * math.exp(-(q * Jf[k] + 0.5 * Kf[k] * q * q)) for k in idx) / sum(nu_f[k] for k in idx))
    h = 1e-3
    d1 = (Sm(h) - Sm(-h)) / (2 * h)
    d2 = (Sm(h) - 2 * Sm(0) + Sm(-h)) / h ** 2
    wsum = sum(nu_f[k] * e0_f[k] for k in idx)
    mj = sum(nu_f[k] * e0_f[k] * Jf[k] for k in idx) / wsum
    vj = sum(nu_f[k] * e0_f[k] * (Jf[k] - mj) ** 2 for k in idx) / wsum
    mk = sum(nu_f[k] * e0_f[k] * Kf[k] for k in idx) / wsum
    five &= abs(d1 - mj) < 1e-6 and abs(d2 - (mk - vj)) < 1e-5
# the last block of the theory's program (22.2), with exact fractions
p = [F(1, 10), F(2, 10), F(3, 10), F(4, 10)]
j = [F(1), F(2), F(4), F(8)]
k = [F(10), F(11), F(20), F(30)]
def var(w, x):
    return sum(a * b * b for a, b in zip(w, x)) - sum(a * b for a, b in zip(w, x)) ** 2
J, K, weights = [], [], []
for sl in (slice(0, 2), slice(2, 4)):
    w = [x / sum(p[sl]) for x in p[sl]]
    J.append(sum(a * b for a, b in zip(w, j[sl])))
    K.append(sum(a * b for a, b in zip(w, k[sl])) - var(w, j[sl]))
    weights.append(sum(p[sl]))
five &= sum(a * b for a, b in zip(weights, K)) - var(weights, J) == sum(a * b for a, b in zip(p, k)) - var(p, j)
ok[5] = five
print("5. 15.5: the layer formulas against the definition; Kbar_(k-1) = Kbar_k - V_k; the variance of J by "
      "layers; the invariant Kbar_k - Var(J_k); the ratio of couplings as a product, at least one (exact); the "
      "block of the theory's program with fractions: %s" % five)

# 6
six = (F(2) - F(4, 12)) / 2 + F(1, 12) == F(11, 12)                          # the first line of the theory's program
def run(g, r):
    return 1 / math.sqrt(g ** (-2) + 11 / (8 * math.pi ** 2) * math.log(r))
six &= abs(run(run(.5, 2), 5) - run(.5, 10)) < 1e-14
table = {1: 0.5000, 2: 0.4941, 4: 0.4883, 10: 0.4811, 100: 0.4642, 1000: 0.4489}
six &= all(round(run(.5, r), 4) == v for r, v in table.items())
for CA, g in ((2, 0.4), (3, 0.5), (5, 0.3)):
    c = 11 * CA / (24 * math.pi ** 2)
    T = lambda L: g / math.sqrt(1 + c * g * g * L)
    six &= abs((T(1e-6) - T(-1e-6)) / 2e-6 + 11 * CA / (48 * math.pi ** 2) * g ** 3) < 1e-9
    six &= abs(1 / T(0.7) ** 2 - (1 / g ** 2 + c * 0.7)) < 1e-12
six &= abs(11 * 2 / (48 * math.pi ** 2) - 11 / (24 * math.pi ** 2)) < 1e-15 and abs(11 * 3 / (48 * math.pi ** 2) - 11 / (16 * math.pi ** 2)) < 1e-15
six &= abs(11 * 3 / (24 * math.pi ** 2) - 11 / (8 * math.pi ** 2)) < 1e-15
ok[6] = six
print("6. 16.2, 16.3: 11/12; composition of the one-loop map; the table for SU(3) (six values); "
      "dg/d ln r = -(11 C_A/(48 pi^2)) g^3; the coefficients: %s" % six)

# 7
def I(f, b=2.0):
    return simpson(lambda a: math.sin(a) ** 2 * math.exp(b * math.cos(a)) * f(math.cos(a)), 0, math.pi, 4000)
Zb = I(lambda x: 1)
def ED(t):
    h = math.tanh(t)
    y = lambda x: (x + h) / (1 + x * h)
    return I(lambda x: 1 - y(x)) / Zb, I(lambda x: 1 - y(x) ** 2) / Zb
seven = True
for x0 in (-0.9, 0.0, 0.6):
    xt = lambda t: (x0 + math.tanh(t)) / (1 + x0 * math.tanh(t))
    for t in (0.2, 1.0):
        seven &= abs((xt(t + 1e-6) - xt(t - 1e-6)) / 2e-6 - (1 - xt(t) ** 2)) < 1e-8
        seven &= abs(math.atanh(xt(t)) - (t + math.atanh(x0))) < 1e-10
tab = {0.25: (0.417850, 0.539863, 0.161603, -1.6770), 0.5: (0.297472, 0.423527, 0.272705, -1.2881),
       1.0: (0.138057, 0.225694, 0.371561, -0.3652), 2.0: (0.023554, 0.043963, 0.306947, 1.7329)}
for t, (e_, d_, g_, x_) in tab.items():
    E, D = ED(t)
    seven &= (round(E, 6), round(D, 6), round(t * math.sqrt(E), 6), round(t * D / E - 2, 4)) == (e_, d_, g_, x_)
    h = 1e-5
    seven &= abs((ED(t + h)[0] - ED(t - h)[0]) / (2 * h) + D) < 1e-8
seven &= abs(ED(.25)[0] - ED(1)[0] - simpson(lambda t: ED(t)[1], .25, 1, 200)) < 1e-10
gs = [t * math.sqrt(ED(t)[0]) for t in (0.25, 0.5, 1.0, 2.0)]
seven &= gs[0] < gs[1] < gs[2] > gs[3] and ED(0.25)[0] > ED(0.5)[0] > ED(1.0)[0] > ED(2.0)[0]
ok[7] = seven
print("7. 17.1, 17.3: the solution of dx/dt = 1 - x^2; E' = -D; the table of four rows reproduced to the digits "
      "printed; the energy decreases while the derived coupling rises and then falls: %s" % seven)

# 8
eight = True
for t1, r in ((1.0, 1.5), (1.0, 2.0), (0.7, 1.5), (1.8, 2.0)):
    t2 = t1 / r ** 2
    g1, g2 = t1 * math.sqrt(ED(t1)[0]), t2 * math.sqrt(ED(t2)[0])
    form1 = r ** -2 * math.sqrt(ED(t2)[0] / ED(t1)[0])
    form2 = r ** -2 * math.sqrt(1 + simpson(lambda u: ED(u)[1], t2, t1, 200) / ED(t1)[0])
    Xi = lambda t: t * ED(t)[1] / ED(t)[0]
    form3 = math.exp(simpson(lambda rho: (Xi(t1 / rho ** 2) - 2) / rho, 1.0, r, 200))
    eight &= abs(g2 / g1 - form1) < 1e-12 and abs(form1 - form2) < 1e-8 and abs(form1 - form3) < 1e-7
ok[8] = eight
print("8. 17.2: the ratio g_2/g_1 in its three forms: %s" % eight)

# 9
nine = True
EA, DA = F(1) - 0, F(1) - 0
EB = F(1, 2) * (1 - F(1, 2)) + F(1, 2) * (1 + F(1, 2))
DB = F(1, 2) * (1 - F(1, 4)) + F(1, 2) * (1 - F(1, 4))
nine &= EA == EB == 1 and DA == 1 and DB == F(3, 4)
for t in (F(1, 2), F(2), F(3)):
    okc(t * t * EA == t * t * EB and t * DA / EA - 2 == t - 2 and t * DB / EB - 2 == 3 * t / 4 - 2, "the values above, multiplied through")
    nine &= t * DA / EA != t * DB / EB
for _ in range(50):
    nU, nH = 4, 9
    Phi = [h % nU for h in range(nH)]
    nuH = [F(random.randrange(1, 6)) for _ in range(nH)]
    nuH = [x / sum(nuH) for x in nuH]
    muW = [sum(nuH[h] for h in range(nH) if Phi[h] == u) for u in range(nU)]
    Pt = [random.randrange(nU) for _ in range(nU)]                           # a visible flow at one time: a map of U
    En = [rq() for _ in range(nU)]
    nine &= sum(En[Pt[Phi[h]]] * nuH[h] for h in range(nH)) == sum(En[Pt[u]] * muW[u] for u in range(nU))
ok[9] = nine
print("9. 17.4, 17.5: equal coupling with unequal slopes (exact); equality of the energies under a pushforward "
      "with a common visible flow (exact): %s" % nine)
print("Y17 " + ("OK" if all(ok.values()) else "FAILED " + str([k for k in ok if not ok[k]])))
raise SystemExit(0 if all(ok.values()) else 1)
