#!/usr/bin/env python3
"""C06: aggregation, the variational identity, the finite rule and the flow;
scale study §6, §8, §9, §10. Finite probability spaces. Exact rational arithmetic where no
logarithm enters; otherwise floating point with the tolerance 1e-10 unless stated.

1. §6: nested partitions F1 > F2 > F3 of 24 points, reference weights nu, weight W: the tower
   A32 A21 W1 = A31 W1; E[O W2] = E[O W1] = E[O W3] for O measurable for F3; the transported
   readout O_j = E[O W | F_j] / W_j keeps the weighted mean; (O1 O2)_j != (O1)_j (O2)_j.
   Total variance = mean conditional variance + variance of the conditional mean (exact).
2. §8.1: relative entropy is additive over independent products (the property that selects
   c ln r); planted failure: the chi-square cost is not additive.
3. §8.2: A[P] + ln Z = D(P || P*) for random P; A[P] >= -ln Z; equality at P*; the first
   variation at P* vanishes for normalized directions and the second is sum h^2 / p*
   (central differences, error ratios); a stationary law other than P* does not exist:
   at a random P the first variation is not zero in some normalized direction.
4. §9: S2(X) = -ln T21(e^{-S1})(X) equals the minimum over conditional laws (the minimizer is
   the stated one; random competitors are not below); composition R32 R21 = R31 for
   Q31 = sum Q21 Q32; a kernel with zero displacement gives the identity.
5. §10.1: T_h = exp(h L) for a rate matrix L (own series): (S_h - S)/h -> -e^S L e^{-S},
   error of first order in h (ratio 2 when h is halved).
6. §10.2: g = M(s, G), dg/ds = d_s M + DM[B]; for x' = y, y' = 0 the readout g = x does not
   close (two states with equal g and different dg/ds); a change of readout g~ = f(s, g)
   gives beta~ = d_s f + D_g f beta (exact on polynomials).
Standard library only.
"""
import math
import random
from fractions import Fraction as F

random.seed(20261219)
TOL = 1e-10
ok = {}
rf = lambda: F(random.randrange(1, 10), random.randrange(1, 5))

# 1
n = 24
nu = [rf() for _ in range(n)]
tot = sum(nu)
nu = [x / tot for x in nu]
W = [rf() for _ in range(n)]
c2 = lambda i: i // 2          # 12 cells
c3 = lambda i: i // 6          # 4 cells, coarser


def cond(f, cell):             # E_nu[f | cell], as a function on points
    num, den = {}, {}
    for i in range(n):
        num[cell(i)] = num.get(cell(i), 0) + nu[i] * f[i]
        den[cell(i)] = den.get(cell(i), 0) + nu[i]
    return [num[cell(i)] / den[cell(i)] for i in range(n)]


E = lambda f: sum(nu[i] * f[i] for i in range(n))
W1 = W[:]
W2, W3 = cond(W1, c2), cond(W1, c3)
one = cond(W2, c3) == W3
O = [F(c3(i) * c3(i) - 2) for i in range(n)]                    # measurable for F3
mul = lambda f, g: [a * b for a, b in zip(f, g)]
one &= E(mul(O, W2)) == E(mul(O, W1)) == E(mul(O, W3)) and E(W2) == E(W1) == E(W3)
O1, O2 = [rf() for _ in range(n)], [rf() for _ in range(n)]
tr = lambda Of, cell, Wj: [a / b for a, b in zip(cond(mul(Of, W), cell), Wj)]
for cell, Wj in ((c2, W2), (c3, W3)):
    one &= E(mul(tr(O1, cell, Wj), Wj)) / E(Wj) == E(mul(O1, W)) / E(W)
prod_differs = tr(mul(O1, O2), c2, W2) != mul(tr(O1, c2, W2), tr(O2, c2, W2))
f_ = [rf() for _ in range(n)]
mu = E(f_)
m = cond(f_, c3)
var = E([(x - mu) ** 2 for x in f_])
one &= var == E([(x - y) ** 2 for x, y in zip(f_, m)]) + E([(y - mu) ** 2 for y in m])
ok[1] = one and prod_differs
print("1. tower, measurable readouts, transported readout, variance decomposition (exact): %s; "
      "product of readouts is not the product of the transported ones: %s" % (one, prod_differs))


def rlaw(k):
    v = [random.uniform(0.1, 1) for _ in range(k)]
    s = sum(v)
    return [x / s for x in v]


KL = lambda p, q: sum(a * math.log(a / b) for a, b in zip(p, q) if a > 0)
chi = lambda p, q: sum((a - b) ** 2 / b for a, b in zip(p, q))
two, planted = True, True
for _ in range(200):
    p1, q1, p2, q2 = rlaw(4), rlaw(4), rlaw(3), rlaw(3)
    pp = [a * b for a in p1 for b in p2]
    qq = [a * b for a in q1 for b in q2]
    two &= abs(KL(pp, qq) - KL(p1, q1) - KL(p2, q2)) < TOL and KL(p1, q1) >= 0
    planted &= abs(chi(pp, qq) - chi(p1, q1) - chi(p2, q2)) < 1e-6
ok[2] = two and not planted
print("2. relative entropy additive over independent products, non-negative: %s; planted failure "
      "(chi-square additive): %s" % (two, planted))

# 3
three = True
ratios1 = []
for _ in range(100):
    k = 6
    q = rlaw(k)
    V = [random.uniform(-2, 2) for _ in range(k)]
    Z = sum(a * math.exp(-v) for a, v in zip(q, V))
    ps = [a * math.exp(-v) / Z for a, v in zip(q, V)]
    A = lambda p: sum(a * (v + math.log(a / b)) for a, v, b in zip(p, V, q))
    p = rlaw(k)
    three &= abs(A(p) + math.log(Z) - KL(p, ps)) < TOL and A(p) >= -math.log(Z) - TOL
    three &= abs(A(ps) + math.log(Z)) < TOL
    h = [random.uniform(-1, 1) for _ in range(k)]
    hm = sum(h) / k
    h = [(x - hm) * min(ps) for x in h]                         # normalized direction, scaled to keep p > 0
    e = 1e-2
    d1 = (A([a + e * b for a, b in zip(ps, h)]) - A([a - e * b for a, b in zip(ps, h)])) / (2 * e)
    three &= abs(d1) < 1e-3 * max(abs(x) for x in h)           # zero up to the third-order term
    d1b = (A([a + e / 2 * b for a, b in zip(ps, h)]) - A([a - e / 2 * b for a, b in zip(ps, h)])) / e
    three &= abs(d1b) < abs(d1) / 3 + 1e-13                    # and it falls as e^2
    exact2 = sum(b * b / a for a, b in zip(ps, h))
    errs = []
    for e in (0.2, 0.1):
        d2 = (A([a + e * b for a, b in zip(ps, h)]) - 2 * A(ps) + A([a - e * b for a, b in zip(ps, h)])) / (e * e)
        errs.append(abs(d2 - exact2))
    if errs[1] > 1e-9:
        ratios1.append(errs[0] / errs[1])
    e = 1e-3
    dP = (A([a + e * b for a, b in zip(p, h)]) - A([a - e * b for a, b in zip(p, h)])) / (2 * e)
    formula = sum((v + math.log(a / b) + 1) * hh for a, v, b, hh in zip(p, V, q, h))
    three &= abs(dP - formula) < 1e-6 * (1 + abs(formula))
    grad = [v + math.log(x / b) + 1 for x, v, b in zip(p, V, q)]
    three &= max(grad) - min(grad) > 1e-3                      # not constant at a law other than P*
    gstar = [v + math.log(x / b) + 1 for x, v, b in zip(ps, V, q)]
    three &= max(gstar) - min(gstar) < 1e-12                   # constant (= 1 - ln Z) at P*
three &= len(ratios1) > 20 and all(3.3 < r < 4.7 for r in ratios1)
ok[3] = three
print("3. A[P] + ln Z = D(P||P*), minimum -ln Z at P*; first variation (V + ln p + 1, h) and "
      "second variation sum h^2/p* (ratios %.2f to %.2f): %s" % (min(ratios1), max(ratios1), three))

# 4
def rkernel(rows, cols):
    return [rlaw(cols) for _ in range(rows)]


four = True
for _ in range(100):
    nY, nX, nZ = 6, 4, 3
    Q21, Q32 = rkernel(nX, nY), rkernel(nZ, nX)                 # Q21[x][y], Q32[z][x]
    S1 = [random.uniform(-2, 2) for _ in range(nY)]
    R = lambda T, S: [-math.log(sum(t * math.exp(-s) for t, s in zip(row, S))) for row in T]
    S2 = R(Q21, S1)
    for x in range(nX):
        q = Q21[x]
        Z = sum(a * math.exp(-s) for a, s in zip(q, S1))
        ps = [a * math.exp(-s) / Z for a, s in zip(q, S1)]
        A = lambda p: sum(a * (s + math.log(a / b)) for a, s, b in zip(p, S1, q))
        four &= abs(A(ps) - S2[x]) < TOL and all(A(rlaw(nY)) >= S2[x] - TOL for _ in range(5))
    Q31 = [[sum(Q32[z][x] * Q21[x][y] for x in range(nX)) for y in range(nY)] for z in range(nZ)]
    four &= max(abs(a - b) for a, b in zip(R(Q32, S2), R(Q31, S1))) < TOL
    four &= all(abs(sum(r) - 1) < 1e-12 for r in Q31)
    Id = [[float(i == j) for j in range(nY)] for i in range(nY)]
    four &= max(abs(a - b) for a, b in zip(R(Id, S1), S1)) < TOL
ok[4] = four
print("4. S2 = -ln T21 e^{-S1} is the minimum over conditional laws; R32 R21 = R31; "
      "zero displacement is the identity: %s" % four)

# 5
def mm(A, B):
    k = len(A)
    return [[sum(A[i][l] * B[l][j] for l in range(k)) for j in range(k)] for i in range(k)]


def expm(A, terms=40):
    k = len(A)
    out = [[float(i == j) for j in range(k)] for i in range(k)]
    term = [r[:] for r in out]
    for t in range(1, terms):
        term = [[x / t for x in r] for r in mm(term, A)]
        out = [[a + b for a, b in zip(r, s)] for r, s in zip(out, term)]
    return out


five = True
ratios = []
for _ in range(30):
    k = 4
    L = [[random.uniform(0.1, 1) for _ in range(k)] for _ in range(k)]
    for i in range(k):
        L[i][i] = -(sum(L[i]) - L[i][i])                        # rate matrix: rows sum to zero
    S = [random.uniform(-1, 1) for _ in range(k)]
    Wv = [math.exp(-s) for s in S]
    target = [-math.exp(S[i]) * sum(L[i][j] * Wv[j] for j in range(k)) for i in range(k)]
    errs = []
    for h in (1e-2, 5e-3):
        T = expm([[h * x for x in r] for r in L])
        Sh = [-math.log(sum(T[i][j] * Wv[j] for j in range(k))) for i in range(k)]
        errs.append(max(abs((Sh[i] - S[i]) / h - target[i]) for i in range(k)))
    ratios.append(errs[0] / errs[1])
five &= all(1.8 < r < 2.2 for r in ratios)
ok[5] = five
print("5. (S_h - S)/h -> -e^S L e^{-S} (error ratios %.2f to %.2f when h is halved): %s"
      % (min(ratios), max(ratios), five))

# 6
six = True
for _ in range(100):
    # G = (x, y), B[G] = (y, 0); readout M(s, G) = a(s) x + b y^2 with a(s) = a0 + a1 s
    a0, a1, b, x, y, s = (rf() for _ in range(6))
    dg = a1 * x + (a0 + a1 * s) * y + 2 * b * y * 0           # d_s M + DM[B]
    # the same along the exact solution x(s') = x + (s' - s) y, y constant: g(s') is a polynomial
    g = lambda sp: (a0 + a1 * sp) * (x + (sp - s) * y) + b * y * y
    e = F(1, 3)
    six &= (g(s + e) - g(s - e)) / (2 * e) == dg                # exact: g is quadratic in s'
    # beta^(mu) = mu dg/dmu with mu = mu0 e^{-s}: g as a function of ln(mu) is g(s0 - L), a polynomial in L
    gmu = lambda L: g(s - L)                                    # L = ln(mu/mu_s)
    six &= (gmu(e) - gmu(-e)) / (2 * e) == -dg
    # change of readout g~ = f(s, g) = c s + g^2: beta~ = d_s f + D_g f beta
    c = rf()
    gt = lambda sp: c * sp + g(sp) ** 2                         # quartic in s'
    dgt = (8 * (gt(s + e) - gt(s - e)) - (gt(s + 2 * e) - gt(s - 2 * e))) / (12 * e)
    six &= dgt == c + 2 * g(s) * dg
# x' = y, y' = 0: the flow B(x, y) = (y, 0); a readout closes if states with equal g have equal dg/ds
flowB = lambda st: (st[1], F(0))
def rate(M, st):                                                # DM[B] by exact differences (M polynomial of degree <= 2)
    e_ = F(1, 3)
    bx, by = flowB(st)
    return (M((st[0] + e_ * bx, st[1] + e_ * by)) - M((st[0] - e_ * bx, st[1] - e_ * by))) / (2 * e_)
st1, st2 = (F(1), F(2)), (F(1), F(5))                           # equal x, different y
gx, gy = (lambda st: st[0]), (lambda st: st[1])
closed = rate(gx, st1) == rate(gx, st2)                          # g = x: equal g, are the rates equal?
closes_y = all(rate(gy, a) == rate(gy, b) for a in (st1, st2, (F(3), F(2))) for b in (st1, st2, (F(3), F(2))) if gy(a) == gy(b))
st1 = (st1[0], rate(gx, st1)); st2 = (st2[0], rate(gx, st2))    # for the printed line: (g, dg/ds)
ok[6] = six and not closed and st1[0] == st2[0] and closes_y
print("6. dg/ds = d_s M + DM[B]; change of readout; x' = y, y' = 0 with g = x: equal g, "
      "dg/ds = %s and %s (not closed): %s" % (st1[1], st2[1], six))
print("C06 " + ("OK" if all(ok.values()) else "FAILED " + str([k for k in ok if not ok[k]])))
raise SystemExit(0 if all(ok.values()) else 1)
