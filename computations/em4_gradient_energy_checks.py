#!/usr/bin/env python3
"""the gradient term of MS (12) added to the functional EM (7).  Pure Python.

The electromagnetic distortion (EM (16)) is the antisymmetric tensor D = skw(grad a), with axial
vector Y/2, Y = curl a.  With the gradient term of MS (12) the stored energy density is
    H ||D||^2 + (eta/2) ||Curl D||^2 ,    (Curl D)_ij = eps_jkl d_k D_il  (row-wise, MS (9)).

H1  In space, for an arbitrary generator a(x): ||D||^2 = |Y|^2 / 2 and ||Curl D||^2 = |grad Y|^2 / 4,
    so the stored energy density is (H/2)|Y|^2 + (eta/8)|grad Y|^2.
H2  The Euler-Lagrange expression of
        L = (rho_s/2)|d_t a|^2 - (H/2)|Y|^2 - (eta/8)|grad Y|^2          (psi = 0, no sources),
    formed from L as a function of the values of d_t a, grad a, grad grad a at a point, equals
        -[ rho_s d_t^2 a + curl( H Y - (eta/4) Laplace Y ) ]
    for an arbitrary generator in space and time: the stiffness H is replaced by H - (eta/4) Laplace.
    With eta/2 in place of eta/4 it does not.
H4  Energy.  With the density u = (rho_s/2)|X|^2 + (H/2)|Y|^2 + (eta/8)|grad Y|^2 and the flux
    P = -X x (H Y - (eta/4) Laplace Y) - (eta/4)(d_t Y_l) grad Y_l, for an arbitrary generator
    d_t u + div P = X . [rho_s d_t X + curl(H Y - (eta/4) Laplace Y)]: on solutions without
    sources the energy is conserved.  Without the last term of the flux the identity fails.
H5  Momentum.  With g = -rho_s X x Y and the stress of the field plus
    -(eta/4)[Y_j Laplace Y_i - Y_l d_i d_j Y_l + delta_ij |grad Y|^2/2], for an arbitrary generator
    d_t g_i - d_j T_ij = -(F x Y)_i - rho_s X_i div X, F the field-equation expression: on
    solutions the momentum of the field changes only by the force on the sources.  The added
    stress is not symmetric.
H3  A transverse plane wave a = A cos(k.x - w t) satisfies that equation when
    rho_s w^2 = H |k|^2 + (eta/4)|k|^4, and not when rho_s w^2 = H |k|^2.
"""
import math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
R3 = range(3)
def eps(i, j, k): return ((i - j) * (j - k) * (k - i)) / 2
rs, H, eta = 1.4, 2.2, 0.9
# a generator as sums of sines, exact derivatives of any order.  X = (t, x, y, z)
class Field:
    def __init__(self, terms): self.terms = terms
    def d(self, X, idx=()):
        s = 0.0
        for amp, k, ph in self.terms:
            c = amp
            for m in idx: c *= k[m]
            s += c * math.sin(sum(k[m] * X[m] for m in range(4)) + ph + 0.5 * math.pi * len(idx))
        return s
a = [Field([(0.5, [0.7, 1.0, 0.4, -0.3], 0.2), (0.3, [-0.4, 0.2, 0.9, 0.6], 1.1)]),
     Field([(0.4, [0.5, -0.6, 0.3, 1.0], 0.7), (0.2, [0.9, 0.8, -0.5, 0.2], 0.4)]),
     Field([(0.6, [-0.3, 0.5, 1.1, 0.4], 1.5), (0.25, [0.6, -0.9, 0.2, 0.7], 0.9)])]
def Y(X, extra=()):            # Y_l = eps_lmn d_m a_n, with further derivatives 'extra' (space indices 1..3)
    return [sum(eps(l, m, n) * a[n].d(X, (m + 1,) + tuple(extra)) for m in R3 for n in R3) for l in R3]
X0 = [0.3, 0.4, -0.3, 0.6]
# ---- H1
def D(X, extra=()):            # D_il = (d_l a_i - d_i a_l)/2
    return [[0.5 * (a[i].d(X, (l + 1,) + tuple(extra)) - a[l].d(X, (i + 1,) + tuple(extra))) for l in R3] for i in R3]
Dv = D(X0); dD = [D(X0, (k + 1,)) for k in R3]                         # dD[k][i][l] = d_k D_il
curlD = [[sum(eps(j, k, l) * dD[k][i][l] for k in R3 for l in R3) for j in R3] for i in R3]
Yv = Y(X0); gY = [Y(X0, (i + 1,)) for i in R3]                         # gY[i][l] = d_i Y_l
nD = sum(Dv[i][l] ** 2 for i in R3 for l in R3); nC = sum(curlD[i][j] ** 2 for i in R3 for j in R3)
nY = sum(v * v for v in Yv); nG = sum(gY[i][l] ** 2 for i in R3 for l in R3)
report('H1 ||D||^2 = |Y|^2/2 and ||Curl D||^2 = |grad Y|^2/4 for an arbitrary generator', max(abs(nD - nY / 2) / nD, abs(nC - nG / 4) / nC), 1e-12, abs(nC - nG / 2) / nC)
# ---- H2
def Lag(at, da, dda):          # at[i]; da[m][n] = d_m a_n; dda[i][m][n] = d_i d_m a_n
    Yl = [sum(eps(l, m, n) * da[m][n] for m in R3 for n in R3) for l in R3]
    gYl = [[sum(eps(l, m, n) * dda[i][m][n] for m in R3 for n in R3) for l in R3] for i in R3]
    return 0.5 * rs * sum(v * v for v in at) - 0.5 * H * sum(v * v for v in Yl) - eta / 8 * sum(gYl[i][l] ** 2 for i in R3 for l in R3)
def jets(X):
    return ([a[i].d(X, (0,)) for i in R3], [[a[n].d(X, (m + 1,)) for n in R3] for m in R3],
            [[[a[n].d(X, (i + 1, m + 1)) for n in R3] for m in R3] for i in R3])
def dL(X, slot, comp, idx=None):       # derivative of L in one slot, in the direction of component 'comp' of a
    at, da, dda = jets(X); e = 1e-3
    def L(s):
        if slot == 't': return Lag([at[i] + (s if i == comp else 0.0) for i in R3], da, dda)
        if slot == 'd': return Lag(at, [[da[m][n] + (s if (m, n) == (idx, comp) else 0.0) for n in R3] for m in R3], dda)
        return Lag(at, da, [[[dda[i][m][n] + (s if (i, m, n) == (idx[0], idx[1], comp) else 0.0) for n in R3] for m in R3] for i in R3])
    return (L(e) - L(-e)) / (2 * e)        # L is quadratic: the central difference is exact up to rounding
ho = 5e-3
def sh(X, m, d): Z = list(X); Z[m] += d; return Z
def d1(f, X, m): return (-f(sh(X, m, 2 * ho)) + 8 * f(sh(X, m, ho)) - 8 * f(sh(X, m, -ho)) + f(sh(X, m, -2 * ho))) / (12 * ho)
def EL(X, comp):
    e = -d1(lambda Z: dL(Z, 't', comp), X, 0)
    for m in R3:
        e -= d1(lambda Z, m=m: dL(Z, 'd', comp, m), X, m + 1)
        for i in R3:
            e += d1(lambda Z, i=i, m=m: d1(lambda W: dL(W, 'dd', comp, (i, m)), Z, m + 1), X, i + 1)
    return e
def predicted(X, coef):
    lapY = lambda Z, extra=(): [sum(Y(Z, (i + 1, i + 1) + tuple(extra))[l] for i in R3) for l in R3]
    out = []
    for c in R3:
        curl = sum(eps(c, m, n) * (H * Y(X, (m + 1,))[n] - coef * lapY(X, (m + 1,))[n]) for m in R3 for n in R3)
        out.append(-(rs * a[c].d(X, (0, 0)) + curl))
    return out
el = [EL(X0, c) for c in R3]; pr = predicted(X0, eta / 4); bad = predicted(X0, eta / 2)
nrm = math.sqrt(sum(v * v for v in pr))
report('H2 Euler-Lagrange expression = -[rho_s a_tt + curl(H Y - (eta/4) Laplace Y)], arbitrary generator in space and time',
       math.sqrt(sum((el[c] - pr[c]) ** 2 for c in R3)) / nrm, 1e-6, math.sqrt(sum((el[c] - bad[c]) ** 2 for c in R3)) / nrm)
# ---- H3: a transverse plane wave
kv = [0.8, -0.5, 1.1]; k2 = sum(v * v for v in kv); Av = [1.0, 0.5, (-0.8 * 1.0 + 0.5 * 0.5) / 1.1]      # k.A = 0
def residual(w):
    global a
    keep = a
    a = [Field([(Av[i], [-w] + kv, 0.5 * math.pi)]) for i in R3]         # cos(k.x - w t)
    r = predicted(X0, eta / 4); sc = rs * w * w * math.sqrt(sum(a[i].d(X0) ** 2 for i in R3)); a = keep
    return math.sqrt(sum(v * v for v in r)) / sc
w_true = math.sqrt((H * k2 + eta / 4 * k2 * k2) / rs); w_plain = math.sqrt(H * k2 / rs)
report('H3 a transverse plane wave solves the equation when rho_s w^2 = H k^2 + (eta/4) k^4, not when rho_s w^2 = H k^2', residual(w_true), 1e-12, residual(w_plain))
# ---- H4: the balance of energy with the gradient term, for an arbitrary generator (psi = 0)
# u = (rho_s/2)|X|^2 + (H/2)|Y|^2 + (eta/8)|grad Y|^2,   Z = H Y - (eta/4) Laplace Y,
# P = -X x Z - (eta/4) (d_t Y_l) grad Y_l :   d_t u + div P = X . [ rho_s d_t X + curl Z ]
def Xv(P_, extra=()): return [a[i].d(P_, (0,) + tuple(extra)) for i in R3]
def Zv(P_, extra=()):
    Yl = Y(P_, extra); lap = [sum(Y(P_, (i + 1, i + 1) + tuple(extra))[l] for i in R3) for l in R3]
    return [H * Yl[l] - eta / 4 * lap[l] for l in R3]
def u4(P_):
    X_, Y_ = Xv(P_), Y(P_); g = [Y(P_, (i + 1,)) for i in R3]
    return 0.5 * rs * sum(v * v for v in X_) + 0.5 * H * sum(v * v for v in Y_) + eta / 8 * sum(g[i][l] ** 2 for i in R3 for l in R3)
def P4(i, coef):
    def f(P_):
        X_, Z_ = Xv(P_), Zv(P_); Yt = Y(P_, (0,)); gi = Y(P_, (i + 1,))
        return -sum(eps(i, m, n) * X_[m] * Z_[n] for m in R3 for n in R3) - coef * sum(Yt[l] * gi[l] for l in R3)
    return f
def bal(coef): return d1(u4, X0, 0) + sum(d1(P4(i, coef), X0, i + 1) for i in R3)
Xq = Xv(X0); curlZ = [sum(eps(c, m, n) * Zv(X0, (m + 1,))[n] for m in R3 for n in R3) for c in R3]
work = sum(Xq[c] * (rs * a[c].d(X0, (0, 0)) + curlZ[c]) for c in R3)
sc4 = abs(work) + abs(d1(u4, X0, 0))
report('H4 energy with the gradient term: d_t u + div P = X.[field equation], P = -X x (H Y - (eta/4) Laplace Y) - (eta/4)(d_t Y_l) grad Y_l', abs(bal(eta / 4) - work) / sc4, 1e-7, abs(bal(0.0) - work) / sc4)
# ---- H5: the balance of momentum with the gradient term, for an arbitrary generator (psi = 0)
# g = -rho_s X x Y;  T_ij = rho_s (X_i X_j - delta |X|^2/2) + H (Y_i Y_j - delta |Y|^2/2)
#                          - (eta/4) [ Y_j Laplace Y_i - Y_l d_i d_j Y_l + delta_ij |grad Y|^2 / 2 ] :
# d_t g_i - d_j T_ij = -(F x Y)_i - rho_s X_i div X,   F = rho_s d_t X + curl(H Y - (eta/4) Laplace Y)
def g5(i):
    def f(P_):
        X_, Y_ = Xv(P_), Y(P_); return -rs * sum(eps(i, m, n) * X_[m] * Y_[n] for m in R3 for n in R3)
    return f
def T5(i, j, coef):
    def f(P_):
        X_, Y_ = Xv(P_), Y(P_); x2 = sum(v * v for v in X_); y2 = sum(v * v for v in Y_)
        t = rs * (X_[i] * X_[j] - (0.5 * x2 if i == j else 0.0)) + H * (Y_[i] * Y_[j] - (0.5 * y2 if i == j else 0.0))
        lapYi = sum(Y(P_, (k + 1, k + 1))[i] for k in R3); ddY = Y(P_, (i + 1, j + 1)); gY = [Y(P_, (k + 1,)) for k in R3]
        g2 = sum(gY[k][l] ** 2 for k in R3 for l in R3)
        return t - coef * (Y_[j] * lapYi - sum(Y_[l] * ddY[l] for l in R3) + (0.5 * g2 if i == j else 0.0))
    return f
Yq = Y(X0); Fq = [rs * a[c].d(X0, (0, 0)) + curlZ[c] for c in R3]; divX = sum(a[i].d(X0, (0, i + 1)) for i in R3)
num = den = bad = 0.0
for i in R3:
    rhs = -sum(eps(i, m, n) * Fq[m] * Yq[n] for m in R3 for n in R3) - rs * Xq[i] * divX
    lhs = d1(g5(i), X0, 0) - sum(d1(T5(i, j, eta / 4), X0, j + 1) for j in R3)
    lhb = d1(g5(i), X0, 0) - sum(d1(T5(i, j, 0.0), X0, j + 1) for j in R3)
    num += (lhs - rhs) ** 2; bad += (lhb - rhs) ** 2; den += rhs ** 2 + d1(g5(i), X0, 0) ** 2
report('H5 momentum with the gradient term: d_t g - div T = -(F x Y) - rho_s X div X, with the added stress -(eta/4)[Y_j Lap Y_i - Y_l d_i d_j Y_l + delta |grad Y|^2/2]', math.sqrt(num / den), 1e-7, math.sqrt(bad / den))
print('# SDGT-EM: the gradient term of MS (12) added to EM (7), numerical checks (generated)\n')
print('| check | deviation | tolerance | wrong variant deviates by | result |'); print('|---|---|---|---|---|')
for nme, dev, tol, ctl, ok in results: print('| %s | %.1e | %.0e | %.1e | %s |' % (nme, dev, tol, ctl, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
