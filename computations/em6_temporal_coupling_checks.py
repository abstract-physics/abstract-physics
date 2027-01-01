#!/usr/bin/env python3
"""the generator functional with coefficients that depend on place and
time through the temporal factor.  Pure Python.

The two statements checked are the theory's own: the field equations ML (14) and the energy
relation ML (61), which states them for coefficients depending on space and time.
They are checked here numerically in space and time, with psi = 0 and without sources, for one
generator, one pair of coefficients and one point.

    L = (A(x,t)/2) |d_t a|^2 - (B(x,t)/2) |curl a|^2            (psi = 0, no sources)
(A = rho_s, B = H: EM (7).  A = rho_s/J_t, B = J_t H: LS (49).)

M1  The Euler-Lagrange expression, formed numerically from L, equals
        -[ d_t (A X) + curl (B Y) ],   X = d_t a,  Y = curl a,
    for one generator without symmetry and one pair A, B depending on place and time, at one point.
M2  Energy.  With u = (A|X|^2 + B|Y|^2)/2 and the flux S = -B X x Y:
        d_t u + div S = X . [ d_t (A X) + curl (B Y) ] - (1/2)(d_t A)|X|^2 + (1/2)(d_t B)|Y|^2,
    for one generator at one point: on solutions the energy of the field changes only where the
    coefficients change in time, and is conserved for coefficients that depend on place only.
    With the sign of the last two terms reversed the identity fails.
"""
import math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
R3 = range(3)
def eps(i, j, k): return ((i - j) * (j - k) * (k - i)) / 2
class Field:
    def __init__(self, c0, terms): self.c0 = c0; self.terms = terms
    def d(self, X, idx=()):
        s = self.c0 if not idx else 0.0
        for amp, k, ph in self.terms:
            c = amp
            for m in idx: c *= k[m]
            s += c * math.sin(sum(k[m] * X[m] for m in range(4)) + ph + 0.5 * math.pi * len(idx))
        return s
a = [Field(0.0, [(0.5, [0.7, 1.0, 0.4, -0.3], 0.2), (0.3, [-0.4, 0.2, 0.9, 0.6], 1.1)]),
     Field(0.0, [(0.4, [0.5, -0.6, 0.3, 1.0], 0.7), (0.2, [0.9, 0.8, -0.5, 0.2], 0.4)]),
     Field(0.0, [(0.6, [-0.3, 0.5, 1.1, 0.4], 1.5), (0.25, [0.6, -0.9, 0.2, 0.7], 0.9)])]
Af = Field(1.4, [(0.3, [0.5, 0.8, -0.2, 0.3], 0.6)]); Bf = Field(2.2, [(0.4, [-0.6, 0.3, 0.7, 0.5], 1.2)])
def Xv(P, extra=()): return [a[i].d(P, (0,) + tuple(extra)) for i in R3]
def Yv(P, extra=()): return [sum(eps(l, m, n) * a[n].d(P, (m + 1,) + tuple(extra)) for m in R3 for n in R3) for l in R3]
P0 = [0.3, 0.4, -0.3, 0.6]
def Lag(P, at, da):
    Y = [sum(eps(l, m, n) * da[m][n] for m in R3 for n in R3) for l in R3]
    return 0.5 * Af.d(P) * sum(v * v for v in at) - 0.5 * Bf.d(P) * sum(v * v for v in Y)
def jets(P): return [a[i].d(P, (0,)) for i in R3], [[a[n].d(P, (m + 1,)) for n in R3] for m in R3]
def dL(P, slot, comp, m=None):
    at, da = jets(P); e = 1e-3
    def L(s):
        if slot == 't': return Lag(P, [at[i] + (s if i == comp else 0.0) for i in R3], da)
        return Lag(P, at, [[da[q][n] + (s if (q, n) == (m, comp) else 0.0) for n in R3] for q in R3])
    return (L(e) - L(-e)) / (2 * e)
ho = 5e-3
def sh(P, m, d): Z = list(P); Z[m] += d; return Z
def d1(f, P, m): return (-f(sh(P, m, 2 * ho)) + 8 * f(sh(P, m, ho)) - 8 * f(sh(P, m, -ho)) + f(sh(P, m, -2 * ho))) / (12 * ho)
EL = [-d1(lambda Z, c=c: dL(Z, 't', c), P0, 0) - sum(d1(lambda Z, c=c, m=m: dL(Z, 'd', c, m), P0, m + 1) for m in R3) for c in R3]
def field_eq(P):          # d_t (A X) + curl (B Y), exactly
    X, Y = Xv(P), Yv(P); out = []
    for c in R3:
        t = Af.d(P, (0,)) * X[c] + Af.d(P) * a[c].d(P, (0, 0))
        t += sum(eps(c, m, n) * (Bf.d(P, (m + 1,)) * Y[n] + Bf.d(P) * Yv(P, (m + 1,))[n]) for m in R3 for n in R3)
        out.append(t)
    return out
fe = field_eq(P0); nrm = math.sqrt(sum(v * v for v in fe))
report('M1 Euler-Lagrange expression = -[d_t(A X) + curl(B Y)], coefficients depending on place and time', math.sqrt(sum((EL[c] + fe[c]) ** 2 for c in R3)) / nrm, 1e-7,
       math.sqrt(sum((EL[c] - fe[c]) ** 2 for c in R3)) / nrm)
def u(P): X, Y = Xv(P), Yv(P); return 0.5 * (Af.d(P) * sum(v * v for v in X) + Bf.d(P) * sum(v * v for v in Y))
def S(i):
    def f(P):
        X, Y = Xv(P), Yv(P); return -Bf.d(P) * sum(eps(i, m, n) * X[m] * Y[n] for m in R3 for n in R3)
    return f
lhs = d1(u, P0, 0) + sum(d1(S(i), P0, i + 1) for i in R3)
X, Y = Xv(P0), Yv(P0); x2, y2 = sum(v * v for v in X), sum(v * v for v in Y)
work = sum(X[c] * fe[c] for c in R3)
rhs = work - 0.5 * Af.d(P0, (0,)) * x2 + 0.5 * Bf.d(P0, (0,)) * y2
bad = work + 0.5 * Af.d(P0, (0,)) * x2 - 0.5 * Bf.d(P0, (0,)) * y2
sc = abs(work) + abs(0.5 * Af.d(P0, (0,)) * x2) + abs(0.5 * Bf.d(P0, (0,)) * y2)
report('M2 d_t u + div S = X.[field equation] - (1/2) A_t |X|^2 + (1/2) B_t |Y|^2, one generator, one point', abs(lhs - rhs) / sc, 1e-8, abs(lhs - bad) / sc)
print('# SDGT-EM: coefficients depending on place and time, numerical checks (generated)\n')
print('| check | deviation | tolerance | wrong variant deviates by | result |'); print('|---|---|---|---|---|')
for nme, dev, tol, ctl, ok in results: print('| %s | %.1e | %.0e | %.1e | %s |' % (nme, dev, tol, ctl, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
