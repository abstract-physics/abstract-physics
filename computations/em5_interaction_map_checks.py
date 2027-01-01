#!/usr/bin/env python3
"""EM (18)-(22) worked on an explicit interaction energy in all nine
components of the distortion.  Pure Python.  The example is added here; the theory
gives no explicit W_int ("A reference value and explicit Q_int are still required for numerical
prediction; the general symbol Q does not determine a nonzero electric coupling or its magnitude.").

Example:  W_int(rho, D) = w0(D) + rho * Phi0(D) + rho^2 * w2(D), with
    Phi0(D) = Phi_ref + c1 tr D + c2 ||D_s||^2 + c3 ||D_a||^2 + c4 det(1 + D)
(isotropic; the last term makes it non-quadratic), w0 = 0.3 ||D||^2, w2 = 0.2 tr D.
Q_int = - dW_int/dD (EM (18)) is formed by finite differences.

K1  EM (21): d Phi0 / dD = - d Q_int / d rho at rho = 0, all nine components, at a random D.
K2  EM (22): the integral of -(dQ_int/d rho)|_0 : dD between two states along two different
    curved paths equals Phi0(D1) - Phi0(D0) for both.
K3  A coupling that comes from no energy: add to -(dQ/d rho) the term omega * (-D_21, +D_12) in
    the components (12), (21).  Its integral round a closed loop in that plane is 2 * omega * area
    and not zero: for such a Q the relation (22) defines no potential (the theory: "If Q is
    known without an integrable energy, the identity cannot be presumed").
"""
import math, random
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))
R3 = range(3)
Phi_ref, c1, c2, c3, c4 = 0.7, 1.3, -0.8, 0.5, 0.9
def tr(D): return D[0][0] + D[1][1] + D[2][2]
def det(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
def Phi0(D):
    t = tr(D)
    Ds = [[0.5 * (D[i][j] + D[j][i]) - (t / 3 if i == j else 0.0) for j in R3] for i in R3]
    Da = [[0.5 * (D[i][j] - D[j][i]) for j in R3] for i in R3]
    n = lambda M: sum(M[i][j] ** 2 for i in R3 for j in R3)
    return Phi_ref + c1 * t + c2 * n(Ds) + c3 * n(Da) + c4 * det([[(1.0 if i == j else 0.0) + D[i][j] for j in R3] for i in R3])
def W(rho, D): return 0.3 * sum(D[i][j] ** 2 for i in R3 for j in R3) + rho * Phi0(D) + rho * rho * 0.2 * tr(D)
e = 1e-4
def bump(D, i, j, s): M = [row[:] for row in D]; M[i][j] += s; return M
def Q(rho, D): return [[-(W(rho, bump(D, i, j, e)) - W(rho, bump(D, i, j, -e))) / (2 * e) for j in R3] for i in R3]
def minus_dQdrho(D):
    Qp, Qm = Q(e, D), Q(-e, D); return [[-(Qp[i][j] - Qm[i][j]) / (2 * e) for j in R3] for i in R3]
def gradPhi(D): return [[(Phi0(bump(D, i, j, e)) - Phi0(bump(D, i, j, -e))) / (2 * e) for j in R3] for i in R3]
random.seed(5)
D = [[random.uniform(-0.3, 0.3) for _ in R3] for _ in R3]
G, gP = minus_dQdrho(D), gradPhi(D)
nrm = math.sqrt(sum(gP[i][j] ** 2 for i in R3 for j in R3))
report('K1 EM (21): dPhi0/dD = -dQ_int/drho at rho = 0, nine components', math.sqrt(sum((G[i][j] - gP[i][j]) ** 2 for i in R3 for j in R3)) / nrm, 1e-6,
       math.sqrt(sum((G[i][j] + gP[i][j]) ** 2 for i in R3 for j in R3)) / nrm)
# K2: two curved paths from D0 to D1
D0 = [[random.uniform(-0.2, 0.2) for _ in R3] for _ in R3]; D1 = [[random.uniform(-0.2, 0.2) for _ in R3] for _ in R3]
B1 = [[random.uniform(-0.3, 0.3) for _ in R3] for _ in R3]; B2 = [[random.uniform(-0.3, 0.3) for _ in R3] for _ in R3]
def path(B): return lambda t: [[D0[i][j] + t * (D1[i][j] - D0[i][j]) + math.sin(math.pi * t) * B[i][j] for j in R3] for i in R3]
def line_integral(field, pth, n=200):          # Simpson's rule in t
    def f(t):
        h = 1e-5; Dp, Dm = pth(t + h), pth(t - h); F = field(pth(t))
        return sum(F[i][j] * (Dp[i][j] - Dm[i][j]) / (2 * h) for i in R3 for j in R3)
    s = f(0.0) + f(1.0) + sum((4 if k % 2 else 2) * f(k / n) for k in range(1, n))
    return s / (3 * n)
dPhi = Phi0(D1) - Phi0(D0)
I1, I2 = line_integral(minus_dQdrho, path(B1)), line_integral(minus_dQdrho, path(B2))   # the rate formed from Q_int
report('K2 EM (22): the integral along two different paths equals Phi0(D1) - Phi0(D0)', max(abs(I1 - dPhi), abs(I2 - dPhi)) / abs(dPhi), 1e-6, abs(I1 + dPhi) / abs(dPhi))
# K3: a rate that comes from no energy
omega = 0.6
def nonexact(Dm):
    F = minus_dQdrho(Dm); F[0][1] += -omega * Dm[1][0]; F[1][0] += omega * Dm[0][1]; return F
rad = 0.2
def loop(t):
    M = [row[:] for row in D0]; M[0][1] += rad * math.cos(2 * math.pi * t); M[1][0] += rad * math.sin(2 * math.pi * t); return M
Lex, Lno = line_integral(minus_dQdrho, loop, 400), line_integral(nonexact, loop, 400)
pred = 2 * omega * math.pi * rad * rad
report('K3 round a closed loop: the rate from an energy integrates to zero; a rate from no energy to 2 omega area', max(abs(Lex), abs(Lno - pred)) / pred, 1e-5, abs(Lno) / pred)
print('# SDGT-EM: the interaction map on an explicit example, numerical checks (generated)\n')
print('| check | deviation | tolerance | wrong variant deviates by | result |'); print('|---|---|---|---|---|')
for nme, dev, tol, ctl, ok in results: print('| %s | %.1e | %.0e | %.1e | %s |' % (nme, dev, tol, ctl, 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
