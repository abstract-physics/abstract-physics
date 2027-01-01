#!/usr/bin/env python3
"""P04: processes from exchange rules.  Standard library only.
The model (added here): n levels E_i, probabilities p_i, exchange with a reservoir at inverse temperature
beta by rates W[i][j] (from j to i) with detailed balance W[i][j] exp(-beta E_j) = W[j][i] exp(-beta E_i).
 1. The Gibbs weights are stationary; for random p the entropy production sigma = dS/dt - beta dQ/dt equals
    (1/2) sum J_ij log(W_ij p_j / (W_ji p_i)) and is >= 0, and it is nought at the Gibbs weights; control: with
    rates that are not in detailed balance at beta the same expression takes negative values.
 2. Relaxation: along the solution the relative entropy to the Gibbs weights decreases and the state converges.
 3. Two reservoirs at beta1, beta2: sigma = dS/dt - beta1 dQ1/dt - beta2 dQ2/dt >= 0; in the stationary state
    dQ1 + dQ2 = 0 and (beta2 - beta1) dQ1 >= 0 (heat goes from the hotter to the colder); at beta1 = beta2 the
    stationary state is the Gibbs state and no heat flows.
 4. A two-level system between two reservoirs: the stationary current against the closed formula; the thermal
    conductance dQ1/dT1 at equal temperatures against Delta^2 b1 b2 exp(-beta Delta) beta^2 / (a1+a2+b1+b2), positive.
 5. Levels that change in time: over a driven process the change of the energy is the heat taken up plus the
    work done on the system (the two defined by which factor changes), step by step.
 6. Low temperature: the entropy of the Gibbs state tends to log(g0), g0 the multiplicity of the lowest level;
    an occupied level stays occupied at every finite time (p_i(t) >= p_i(0) exp(-lambda_i t)), so no finite
    time of exchange with reservoirs of positive temperature empties the excited levels; the bound is sharp for a state on one level
    (a smaller escape rate is violated) and holds as well with no upward rates (temperature plays no part).
 7. Detailed balance derived (exact rationals): a joint step of system and reservoir by a symmetric doubly
    stochastic kernel that conserves the total energy, the reservoir in its Gibbs weights and uncorrelated before
    the step.  The reduced kernel of the system is in detailed balance at the reservoir's beta; in one step the
    entropy of the system minus beta times the heat taken up does not decrease (floating point), while the
    entropy of the system alone does fall in some cases; control: a kernel that is not symmetric breaks the balance.
 8. Two finite systems in contact by such a step, without a reservoir: a product of Gibbs weights at beta_A,
    beta_B is unchanged when beta_A = beta_B; otherwise energy goes to the colder system.
"""
import math, random
random.seed(404)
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

def gibbs(E, b):
    w = [math.exp(-b * e) for e in E]; z = sum(w); return [x / z for x in w]
def rates(E, b, n):
    """symmetric positive k_ij times exp(-beta (E_i - E_j)/2): detailed balance"""
    W = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            k = random.uniform(0.2, 2.0)
            W[i][j] = k * math.exp(-b * (E[i] - E[j]) / 2); W[j][i] = k * math.exp(-b * (E[j] - E[i]) / 2)
    return W
def flow(W, p, n): return [sum(W[i][j] * p[j] - W[j][i] * p[i] for j in range(n) if j != i) for i in range(n)]
def rp(n):
    x = [random.uniform(0.05, 1) for _ in range(n)]; s = sum(x); return [y / s for y in x]
def sigma(W, E, p, b, n):
    d = flow(W, p, n)
    return -sum(d[i] * math.log(p[i]) for i in range(n)) - b * sum(d[i] * E[i] for i in range(n))
neg = 0
for n in (2, 3, 4, 5):
    for _ in range(8):
        E = sorted(random.uniform(0, 3) for _ in range(n)); b = random.uniform(0.3, 2.5); W = rates(E, b, n); g = gibbs(E, b)
        ok(max(abs(x) for x in flow(W, g, n)) < 1e-12, "1 the Gibbs weights are stationary")
        p = rp(n); s = sigma(W, E, p, b, n)
        half = 0.5 * sum((W[i][j] * p[j] - W[j][i] * p[i]) * math.log(W[i][j] * p[j] / (W[j][i] * p[i])) for i in range(n) for j in range(n) if i != j)
        ok(abs(s - half) < 1e-10 * (1 + abs(s)), "1 the two forms of the entropy production")
        ok(s >= -1e-12, "1 entropy production nonnegative")
        ok(abs(sigma(W, E, g, b, n)) < 1e-10, "1 nought at the Gibbs weights")
        Wb = rates(E, b + 1.5, n)                                          # detailed balance at another temperature
        neg += sigma(Wb, E, gibbs(E, b + 1.3), b, n) < -1e-9             # a state slightly hotter than that reservoir gives up heat
ok(neg == 32, "1 control: with rates balanced at another temperature the expression is negative for a suitable state")
# 2
for n in (3, 4):
    E = sorted(random.uniform(0, 3) for _ in range(n)); b = 1.3; W = rates(E, b, n); g = gibbs(E, b); p = rp(n)
    D = lambda q: sum(q[i] * math.log(q[i] / g[i]) for i in range(n))
    dt = 2e-3; prev = D(p)
    for step in range(20000):
        d = flow(W, p, n); p = [p[i] + dt * d[i] for i in range(n)]
        if step % 500 == 499:
            cur = D(p); ok(cur <= prev + 1e-12, "2 the relative entropy decreases"); prev = cur
    ok(max(abs(p[i] - g[i]) for i in range(n)) < 1e-6, "2 convergence to the Gibbs weights")
# 3
def stationary(W, n):
    A = [[(W[i][j] if i != j else -sum(W[k][i] for k in range(n) if k != i)) for j in range(n)] for i in range(n)]
    A[n - 1] = [1.0] * n; rhs = [0.0] * (n - 1) + [1.0]
    M = [A[i][:] + [rhs[i]] for i in range(n)]
    for c in range(n):
        pv = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[pv] = M[pv], M[c]
        f = M[c][c]; M[c] = [x / f for x in M[c]]
        for r in range(n):
            if r != c:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]
for n in (2, 3, 4):
    for _ in range(8):
        E = sorted(random.uniform(0, 3) for _ in range(n)); b1, b2 = random.uniform(0.3, 2.5), random.uniform(0.3, 2.5)
        W1, W2 = rates(E, b1, n), rates(E, b2, n); Wt = [[W1[i][j] + W2[i][j] for j in range(n)] for i in range(n)]
        p = rp(n); d1, d2 = flow(W1, p, n), flow(W2, p, n)
        sig = -sum((d1[i] + d2[i]) * math.log(p[i]) for i in range(n)) - b1 * sum(d1[i] * E[i] for i in range(n)) - b2 * sum(d2[i] * E[i] for i in range(n))
        ok(sig >= -1e-12, "3 entropy production with two reservoirs")
        ps = stationary(Wt, n); q1 = sum(flow(W1, ps, n)[i] * E[i] for i in range(n)); q2 = sum(flow(W2, ps, n)[i] * E[i] for i in range(n))
        ok(abs(q1 + q2) < 1e-10, "3 stationary: the two heats balance")
        ok((b2 - b1) * q1 >= -1e-12, "3 heat goes from the hotter to the colder reservoir")
        ok(abs(q1) > 1e-9 or abs(b1 - b2) < 1e-6, "3 a flow whenever the temperatures differ")
        W2e = rates(E, b1, n); Wte = [[W1[i][j] + W2e[i][j] for j in range(n)] for i in range(n)]; pe = stationary(Wte, n)
        ok(max(abs(pe[i] - gibbs(E, b1)[i]) for i in range(n)) < 1e-10 and abs(sum(flow(W1, pe, n)[i] * E[i] for i in range(n))) < 1e-10, "3 equal temperatures: the Gibbs state and no flow")
# control: with one temperature used for both heats the expression is negative in a definite case
E_ = [0.0, 1.0]; W1_, W2_ = rates(E_, 0.5, 2), rates(E_, 2.0, 2); low = 0.0
for k in range(1, 200):
    p_ = [k / 200.0, 1 - k / 200.0]; e1, e2 = flow(W1_, p_, 2), flow(W2_, p_, 2)
    low = min(low, -sum((e1[i] + e2[i]) * math.log(p_[i]) for i in range(2)) - 0.5 * sum((e1[i] + e2[i]) * E_[i] for i in range(2)))
    ok(-sum((e1[i] + e2[i]) * math.log(p_[i]) for i in range(2)) - 0.5 * sum(e1[i] * E_[i] for i in range(2)) - 2.0 * sum(e2[i] * E_[i] for i in range(2)) >= -1e-12, "3 the right expression on the same states")
ok(low < -1e-3, "3 control: one temperature for both heats gives a negative value")
# 4
for _ in range(10):
    D_, bb1, bb2, k1, k2 = random.uniform(0.5, 2), random.uniform(0.3, 2), random.uniform(0.3, 2), random.uniform(0.3, 2), random.uniform(0.3, 2)
    cur = lambda x1, x2: (lambda a1, a2: D_ * (a1 * (1 - (a1 + a2) / (a1 + a2 + k1 + k2)) - k1 * (a1 + a2) / (a1 + a2 + k1 + k2)))(k1 * math.exp(-x1 * D_), k2 * math.exp(-x2 * D_))
    a1, a2 = k1 * math.exp(-bb1 * D_), k2 * math.exp(-bb2 * D_)
    ok(abs(cur(bb1, bb2) - D_ * k1 * k2 * (math.exp(-bb1 * D_) - math.exp(-bb2 * D_)) / (a1 + a2 + k1 + k2)) < 1e-12, "4 the two-level current")
    T = 1 / bb1; h = 1e-6
    G = (cur(1 / (T + h), bb1) - cur(1 / (T - h), bb1)) / (2 * h)
    a = k1 * math.exp(-bb1 * D_) + k2 * math.exp(-bb1 * D_)
    ok(abs(G - D_ ** 2 * k1 * k2 * math.exp(-bb1 * D_) * bb1 ** 2 / (a + k1 + k2)) < 1e-5 * (1 + G) and G > 0, "4 the thermal conductance")
# 5
n = 3; E0 = [0.0, 1.0, 2.5]; b = 1.1; p = rp(n); dt = 1e-3
Et = lambda t: [E0[i] * (1 + 0.5 * math.sin(t + i)) for i in range(n)]
U0 = sum(p[i] * Et(0)[i] for i in range(n)); Q = 0.0; Wk = 0.0; t = 0.0
for step in range(3000):
    E = Et(t); En = Et(t + dt)
    Wk += sum(p[i] * (En[i] - E[i]) for i in range(n))                    # the levels change at fixed probabilities
    Wr = rates(En, b, n); d = flow(Wr, p, n); pn = [p[i] + dt * d[i] for i in range(n)]
    if step % 300 == 0: ok(sigma(Wr, En, p, b, n) >= -1e-12, "5 entropy production nonnegative at the levels of the moment")
    Q += sum((pn[i] - p[i]) * En[i] for i in range(n))                    # the probabilities change at fixed levels
    p = pn; t += dt
okc(abs(sum(p[i] * Et(t)[i] for i in range(n)) - U0 - Q - Wk) < 1e-10, "5 the change of the energy is heat plus work (the two sums telescope)")
ok(abs(Q) > 1e-3 and abs(Wk) > 1e-3, "5 both terms are present")
# 6
for (E, g0) in (([0.0, 1.0, 2.0], 1), ([0.0, 0.0, 1.5, 2.0], 2), ([0.0, 0.0, 0.0, 3.0], 3)):
    Sg = lambda bb: -sum(q * math.log(q) for q in gibbs(E, bb) if q > 0)
    ok(abs(Sg(60.0) - math.log(g0)) < 1e-9, "6 the limiting entropy is log g0")
    ok(Sg(1.0) > Sg(3.0) > Sg(9.0) - 1e-12, "6 the entropy decreases with beta")
n = 3; E = [0.0, 1.0, 2.0]; W = rates(E, 2.0, n); p0 = rp(n); p = p0[:]; dt = 1e-3; lam = [sum(W[k][i] for k in range(n) if k != i) for i in range(n)]
for step in range(1, 8001):
    d = flow(W, p, n); p = [p[i] + dt * d[i] for i in range(n)]
    if step % 1000 == 0:
        ok(all(p[i] >= p0[i] * math.exp(-lam[i] * step * dt) * (1 - 1e-2) for i in range(n)), "6 an occupied level stays occupied")
ok(min(p) > 0, "6 no excited level is empty after a finite time")
# sharpness: from a state on one level the bound holds with lambda and fails with 0.9 lambda; and no upward rates
for W_, name in ((rates(E, 2.0, n), "positive temperature"), ([[0.0, 1.0, 0.7], [0.0, 0.0, 0.5], [0.0, 0.0, 0.0]], "no upward rates")):
    lam_ = [sum(W_[k][i] for k in range(n) if k != i) for i in range(n)]
    p = [0.0, 0.0, 1.0]; dt = 1e-4; held = True; broken = False
    for step in range(1, 5001):
        d = flow(W_, p, n); p = [p[i] + dt * d[i] for i in range(n)]
        if step % 500 == 0:
            held = held and p[2] >= math.exp(-lam_[2] * step * dt) * (1 - 1e-3)
            broken = broken or p[2] < math.exp(-0.9 * lam_[2] * step * dt)
    ok(held, "6 the bound from a state on one level, " + name)
    ok(broken, "6 control: a smaller escape rate is violated, " + name)
    ok(p[2] > 0, "6 the level is not empty after a finite time, " + name)
# 7
from fractions import Fraction as F
def joint_kernel(ES, ER, symmetric=True):
    """convex combination of permutations inside the shells of equal total energy (involutions if symmetric)"""
    X = [(i, r) for i in range(len(ES)) for r in range(len(ER))]; N = len(X)
    T = [[F(0)] * N for _ in range(N)]; ws = [F(random.randint(1, 5)) for _ in range(4)]; tot = sum(ws)
    for w in ws:
        perm = list(range(N)); shells = {}
        for a, (i, r) in enumerate(X): shells.setdefault(ES[i] + ER[r], []).append(a)
        for sh in shells.values():
            sh = sh[:]; random.shuffle(sh)
            if symmetric:
                for k in range(0, len(sh) - 1, 2):
                    if random.random() < 0.8: perm[sh[k]], perm[sh[k + 1]] = sh[k + 1], sh[k]
            else:
                for k in range(len(sh)): perm[sh[k]] = sh[(k + 1) % len(sh)]
        for a in range(N): T[perm[a]][a] += w / tot
    return X, T
fell = 0; unbalanced = 0
for trial in range(60):
    nS, nR = random.choice((2, 3)), random.choice((3, 4)); ES = [F(random.randint(0, 2)) for _ in range(nS)]; ER = [F(k) for k in range(nR)]
    x = F(random.randint(1, 9), 10)                       # x = exp(-beta): the weights are rational
    qR = [x ** int(e) for e in ER]; ZR = sum(qR); qR = [v / ZR for v in qR]
    for sym in (True, False):
        X, T = joint_kernel(ES, ER, sym); N = len(X)
        ok(all(sum(T[a][b] for a in range(N)) == 1 for b in range(N)) and all(sum(T[a][b] for b in range(N)) == 1 for a in range(N)), "7 the joint kernel is doubly stochastic (exact)")
        M = [[sum(T[X.index((i, s))][X.index((j, r))] * qR[r] for r in range(nR) for s in range(nR)) for j in range(nS)] for i in range(nS)]
        bal = all(M[i][j] * x ** int(ES[j]) == M[j][i] * x ** int(ES[i]) for i in range(nS) for j in range(nS))
        if sym:
            ok(bal, "7 the reduced kernel is in detailed balance (exact)")
            ok(all(sum(M[i][j] for i in range(nS)) == 1 for j in range(nS)), "7 the reduced kernel is stochastic (exact)")
            w = [F(random.randint(1, 9)) for _ in range(nS)]; pS = [v / sum(w) for v in w]
            pn = [sum(M[i][j] * pS[j] for j in range(nS)) for i in range(nS)]
            ent = lambda q: -sum(float(v) * math.log(float(v)) for v in q if v > 0)
            beta = -math.log(float(x)); Q = float(sum((pn[i] - pS[i]) * ES[i] for i in range(nS)))
            ok(ent(pn) - ent(pS) - beta * Q >= -1e-12, "7 one step: the entropy minus beta times the heat does not decrease")
            if ent(pn) < ent(pS) - 1e-9: fell += 1
        elif not bal: unbalanced += 1
ok(fell > 0, "7 the entropy of the system alone does fall in some cases")
ok(unbalanced > 0, "7 control: a kernel that is not symmetric breaks the balance")
# 8
moved = 0; differ = 0
for trial in range(60):
    EA = [F(0), F(1), F(2)]; EB = [F(0), F(1), F(3)]
    X, T = joint_kernel(EA, EB, True); N = len(X)
    xa = F(random.randint(1, 9), 10); xb = xa if trial % 4 == 0 else F(random.randint(1, 9), 10)
    P = [xa ** int(EA[i]) * xb ** int(EB[r]) for (i, r) in X]; Z = sum(P); P = [v / Z for v in P]
    Pn = [sum(T[a][b] * P[b] for b in range(N)) for a in range(N)]
    dUA = sum((Pn[a] - P[a]) * EA[X[a][0]] for a in range(N)); dUB = sum((Pn[a] - P[a]) * EB[X[a][1]] for a in range(N))
    ok(dUA + dUB == 0, "8 the total energy is kept (exact)")
    if xa == xb: ok(Pn == P, "8 equal temperatures: the product of Gibbs weights is unchanged (exact)")
    else:
        differ += 1
        ok((xa - xb) * dUA <= 0, "8 energy goes to the colder system (exact)")        # larger x = hotter
        if Pn != P: moved += 1
ok(moved > differ // 2, "8 different temperatures: the product state changes in most cases")
print("checks:", cnt[0])
print("OK")
