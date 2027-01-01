#!/usr/bin/env python3
"""P11: cross-branch relations.  Standard library only.
 1. (IV.2) A statistical law obtained by counting, compared with the variational one.  A system that can hold
    k = 0..5 quanta exchanges them with a reservoir of M two-level units; n quanta in all; every joint
    configuration counted once.  The weights are C(M, n-k) (exact integers).  Their ratios are
    (n-k)/(M-n+k+1) exactly; the gap to the Gibbs ratio n/(M-n) is (kM+n)/((M-n)(M-n+k+1)) exactly; the
    distance in total variation from the Gibbs weights at beta = log((M-n)/n) falls as 1/M.
 2. (IV.4) Two accounts of the force on bodies with energy N(x) eps(p), eps = sqrt(p^2 + 1).  Geometric: the
    mean of -eps grad N over the bodies.  Statistical: (1/beta) grad log z, z the weighted number of momentum
    states.  For the canonical preparation they agree at every N (difference quotient of log z against the
    mean), so also for the relative force on two probes in any N(x).  For a beam (all bodies one momentum),
    calibrated to agree at N_A: at another N_B the two means differ, by -beta Var(eps) (N_B - N_A) to first
    order; and the variance of the force is nought for the beam and Var(eps)|grad N|^2 for the canonical account.
 3. (IV.5) Two static sectors with one form of equation.  The integral I(d) of grad phi_1 . grad phi_2 for two
    unit sources of Gaussian shape at the distance d is positive, close to 1/(4 pi d), and falls with d; so the
    sector with energy (K/2)|grad|^2 - source lowers its energy when like sources approach (they attract) and the
    sector with energy -(rho/2)|grad|^2 + source raises it (they repel).
 4. (IV.5) One background, two readings.  In sigma = s/(4 pi K r) a ray of a medium with index exp(lam sigma)
    and a slow body with the force g m grad sigma are both turned toward the centre; the angles are lam D and
    g m D/(mi v^2) with the same D = 2 s/(4 pi K b); their ratio is lam mi v^2/(g m).
"""
import math
from fractions import Fraction as Fr
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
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

# 1
tvs = []
for M in (50, 500, 5000):
    n = 3 * M // 10; w = [math.comb(M, n - k) for k in range(6)]
    for k in range(5):
        ok(Fr(w[k + 1], w[k]) == Fr(n - k, M - n + k + 1), "1 the ratio of the weights (exact)")
        ok(Fr(n, M - n) - Fr(n - k, M - n + k + 1) == Fr(k * M + n, (M - n) * (M - n + k + 1)), "1 the gap to the Gibbs ratio (exact)")
    beta = math.log((M - n) / n); gw = [math.exp(-beta * k) for k in range(6)]
    p = [x / sum(w) for x in w]; q = [x / sum(gw) for x in gw]; tvs.append(sum(abs(a - b) for a, b in zip(p, q)) / 2)
ok(tvs[0] > tvs[1] > tvs[2] and abs(tvs[1] / tvs[2] - 10) < 1.0 and tvs[2] < 2e-3, "1 the distance from the Gibbs weights falls as 1/M")
ok(tvs[0] > 0.01, "1 for a small reservoir the counted weights are not the Gibbs weights")
# 2
beta = 2.0; eps = lambda p: math.sqrt(p * p + 1)
def moments(N, P=60.0, n=60000):
    h = P / n; z = e1 = e2 = 0.0
    for i in range(n):
        p = (i + 0.5) * h; e = eps(p); wgt = math.exp(-beta * N * (e - 1)) * p * p * h; z += wgt; e1 += wgt * e; e2 += wgt * e * e
    return math.log(z) - beta * N, e1 / z, e2 / z - (e1 / z) ** 2
for N in (0.6, 0.9, 1.3):
    d = 1e-4; lp, m, v = moments(N); l1 = moments(N + d)[0]; l0 = moments(N - d)[0]
    ok(abs((l1 - l0) / (2 * d) + beta * m) < 1e-6, "2 canonical: the force by counting is the mean of the force")
    ok(v > 1e-3, "2 the canonical account has a variance")
Nf = lambda x: 1 - 0.4 / math.sqrt(x[0] ** 2 + x[1] ** 2 + x[2] ** 2); gN = lambda x: [0.4 * c / (x[0] ** 2 + x[1] ** 2 + x[2] ** 2) ** 1.5 for c in x]
x1, x2 = [3.0, 0.0, 0.0], [3.5, 0.5, 0.0]
rel_geo = [-(moments(Nf(x2))[1]) * gN(x2)[i] + moments(Nf(x1))[1] * gN(x1)[i] for i in range(3)]
def stat_force(x):
    d = 1e-4; out = []
    for i in range(3):
        xp = x[:]; xm = x[:]; xp[i] += d; xm[i] -= d; out.append((moments(Nf(xp))[0] - moments(Nf(xm))[0]) / (2 * d) / beta)
    return out
s1, s2 = stat_force(x1), stat_force(x2)
ok(max(abs(s2[i] - s1[i] - rel_geo[i]) for i in range(3)) < 1e-6 and abs(rel_geo[0]) > 1e-3, "2 canonical: the relative force on two probes agrees in the two accounts")
NA, NB = 0.9, 0.89; mA, vA = moments(NA)[1:]; mB = moments(NB)[1]
beam = mA                                   # the beam's energy factor, calibrated to the canonical mean at N_A
ok(abs(mB - beam) > 1e-3, "2 a beam calibrated at one background differs from the counted mean at another")
ok(abs((mB - beam) / (-beta * vA * (NB - NA)) - 1) < 0.03, "2 the difference is -beta Var (N_B - N_A) to first order")
def ent(N):
    lp, m, v = moments(N); return lp + beta * N * m          # ln z + beta N <eps>, up to the same constant
for N in (0.7, 1.1):
    d = 1e-4; ok(abs((ent(N + d) - ent(N - d)) / (2 * d) + beta ** 2 * N * moments(N)[2]) < 1e-5, "2 the entropic expression: dS/dN = -beta^2 N Var, a different number from the force")
    ok(abs(-beta * N * moments(N)[2] + moments(N)[1]) > 0.1, "2 T dS/dN and the force coefficient -<eps> do differ")
for N in (0.7, 1.1):
    d = 2e-3; l2 = (moments(N + d)[0] - 2 * moments(N)[0] + moments(N - d)[0]) / d ** 2
    ok(abs(l2 / beta ** 2 - moments(N)[2]) < 1e-4, "2 the variance of the force in the counting account is the canonical variance")
# 3
wsm = 0.5
def dphi(r): return ((2 / math.sqrt(math.pi)) * (r / (math.sqrt(2) * wsm)) * math.exp(-r * r / (2 * wsm * wsm)) - math.erf(r / (math.sqrt(2) * wsm))) / (4 * math.pi * r * r)
def inter(d, R=40.0, n=260):
    h = R / n; tot = 0.0
    for i in range(n):
        rho = (i + 0.5) * h
        for j in range(-n, n):
            z = (j + 0.5) * h; r1 = math.hypot(rho, z - d / 2); r2 = math.hypot(rho, z + d / 2)
            tot += dphi(r1) * dphi(r2) * (rho * rho + (z - d / 2) * (z + d / 2)) / (r1 * r2) * 2 * math.pi * rho * h * h
    return tot + (1 + math.pi / 4) / (8 * math.pi * R)       # the part outside the cylinder, where both fields are 1/(4 pi r^2)
I2, I3, I6 = inter(2.0), inter(3.0), inter(6.0)
ok(I2 > I3 > I6 > 0, "3 the integral is positive and falls with the distance")
for d_, I_ in ((2.0, I2), (3.0, I3), (6.0, I6)):
    ok(abs(I_ / (math.erf(d_ / (2 * wsm)) / (4 * math.pi * d_)) - 1) < 3e-3, "3 the integral against its closed form erf(d/2w)/(4 pi d)")
phi_ = lambda r: math.erf(r / (math.sqrt(2) * wsm)) / (4 * math.pi * r); rho_g = lambda r: math.exp(-r * r / (2 * wsm * wsm)) / ((2 * math.pi) ** 1.5 * wsm ** 3)
def source_term(d, R=5.0, n=160):          # the integral of rho_1 phi_2: by the field equation it equals the integral of the gradients
    h = R / n; tot = 0.0
    for i in range(n):
        rho = (i + 0.5) * h
        for j in range(-n, n):
            z = (j + 0.5) * h; tot += rho_g(math.hypot(rho, z)) * phi_(math.hypot(rho, z - d)) * 2 * math.pi * rho * h * h
    return tot
for d_, I_ in ((2.0, I2), (3.0, I3)):
    ok(abs(source_term(d_) / I_ - 1) < 5e-3, "3 the field satisfies its equation: the source term equals the gradient integral")
S_self = 1 / (4 * math.pi ** 1.5 * wsm * 2) * 2                                       # = 1/(4 pi^{3/2} w)
ok(abs(inter(1e-6) / S_self - 1) < 5e-3, "3 the self term against its closed form")
K_, rho_ = 1.3, 1.1
def energies(I_):       # two unit sources: the fields are phi/K and phi/rho_s; each energy from its gradient term and its source term
    grad = 2 * S_self + 2 * I_; src = 2 * S_self + 2 * I_
    scalar = K_ / 2 * grad / K_ ** 2 - src / K_                 # (K/2)|grad sigma|^2 - rho_m sigma
    electric = rho_ / 2 * grad / rho_ ** 2                        # the theory's field energy (rho_s/2)|X|^2
    return scalar, electric
(s2, e2), (s3, e3) = energies(I2), energies(I3)
ok(s2 < s3 < 0 and e2 > e3 > 0, "3 like sources: the scalar sector lowers its energy as they approach, the electric raises it")
ok(abs((s3 - s2) - (I2 - I3) / K_) < 1e-12 and abs((e2 - e3) - (I2 - I3) / rho_) < 1e-12, "3 the changes are the interaction terms with opposite signs")
# 4
s_, lam_, g_, m_, mi_, v_, b_ = 1.0, 0.02, 0.9, 1.0, 2.0, 0.6, 5.0
sig_grad = lambda x, y: (lambda r3: (-s_ * x / (4 * math.pi * K_ * r3), -s_ * y / (4 * math.pi * K_ * r3)))((x * x + y * y) ** 1.5)
D = 2 * s_ / (4 * math.pi * K_ * b_)
def ray():
    x, y = -400.0, b_; tx, ty = 1.0, 0.0; h = 0.05
    for _ in range(16000):
        def f(x, y, tx, ty):
            gx, gy = sig_grad(x, y); gx *= lam_; gy *= lam_; dot = gx * tx + gy * ty        # d t/dl = grad_perp log n
            return tx, ty, gx - dot * tx, gy - dot * ty
        k1 = f(x, y, tx, ty); k2 = f(x + h / 2 * k1[0], y + h / 2 * k1[1], tx + h / 2 * k1[2], ty + h / 2 * k1[3])
        x += h * k2[0]; y += h * k2[1]; tx += h * k2[2]; ty += h * k2[3]
    return math.atan2(-ty, tx)
def body():
    x, y = -400.0, b_; vx, vy = v_, 0.0; h = 0.05 / v_
    for _ in range(16000):
        def f(x, y, vx, vy):
            gx, gy = sig_grad(x, y); return vx, vy, g_ * m_ / mi_ * gx, g_ * m_ / mi_ * gy
        k1 = f(x, y, vx, vy); k2 = f(x + h / 2 * k1[0], y + h / 2 * k1[1], vx + h / 2 * k1[2], vy + h / 2 * k1[3])
        x += h * k2[0]; y += h * k2[1]; vx += h * k2[2]; vy += h * k2[3]
    return math.atan2(-vy, vx)
aL, aM = ray(), body()
ok(aL > 0 and aM > 0, "4 both are turned toward the centre")
ok(abs(aL / (lam_ * D) - 1) < 0.005 and abs(aM / (g_ * m_ / (mi_ * v_ ** 2) * D) - 1) < 0.006, "4 the two angles")
# one static pair reads both: N = exp(-kap sigma), a = exp((lam - kap) sigma) with kap = g m / mi (the bound set to one)
kap = g_ * m_ / mi_; sg = 0.3
okc(abs(math.exp((lam_ - kap) * sg) / math.exp(-kap * sg) - math.exp(lam_ * sg)) < 1e-14, "4 the index of the ray in the pair is exp(lam sigma)")
hN = 1e-6; okc(abs(-(math.log(math.exp(-kap * (sg + hN))) - math.log(math.exp(-kap * (sg - hN)))) / (2 * hN) - kap) < 1e-8, "4 the rate of a slow body in the pair is kap grad sigma")
print("checks:", cnt[0])
print("OK")
