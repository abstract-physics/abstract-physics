#!/usr/bin/env python3
"""P17: work in a step, and how low a temperature can be reached.  Standard library only.
 1. A system in Gibbs weights at beta for levels E; a doubly stochastic step (a mixture of permutations) and
    new levels E2.  The work, the mean energy after minus the mean energy before, is at least the difference
    of the free energies; equality for an unchanged state and shifted levels; control: from a state that is
    not of Gibbs form work can be taken out with the levels unchanged.
 2. Levels unchanged, every permutation of four states: the work is never negative, and it is nought only for
    the permutations that leave the weights unchanged.
 3. A system of two levels with a reservoir of three, both in Gibbs weights: under every permutation of the
    six joint states the weight of the upper level of the system is at least three times the least joint
    weight, hence never nought; the best permutation gives the sum of the three least joint weights; the bound
    by the spread of the levels of the reservoir; the least reachable weight falls as that spread grows.
    For random doubly stochastic steps every joint weight stays at least the least one before.
 4. The entropy of the Gibbs weights rises with the temperature, from the logarithm of the multiplicity of the
    lowest level to the logarithm of the number of levels.  A step at constant entropy between two sets of
    levels with the same multiplicity ends at a positive temperature (for scaled levels the temperature scales
    with them); if the multiplicity of the lowest level is larger at the end, there is a positive starting
    temperature from which the step ends at the limit of zero temperature.
 5. A system of two levels in any weights, a reservoir of three levels in Gibbs weights, a doubly stochastic
    joint step, the levels of the system changed in the step: with Q the energy lost by the reservoir and W the
    change of the whole mean energy, the entropy of the system rises by at least beta Q, and W is at least the
    change of U - T S of the system.
"""
import math, random, itertools
random.seed(417)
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
    w = [math.exp(-b * e) for e in E]; Z = sum(w); return [x / Z for x in w], Z
def mix(d, k=4):
    c = [random.random() for _ in range(k)]; t = sum(c); c = [x / t for x in c]
    w = [[0.0] * d for _ in range(d)]
    for x in c:
        s = list(range(d)); random.shuffle(s)
        for a in range(d): w[a][s[a]] += x
    return w
beta = 1.3; T = 1 / beta
for _ in range(60):
    d = 4; E = [random.uniform(0, 3) for _ in range(d)]; E2 = [random.uniform(-1, 4) for _ in range(d)]
    p, Z = gibbs(E, beta); _, Z2 = gibbs(E2, beta); w = mix(d)
    q = [sum(p[a] * w[a][b] for a in range(d)) for b in range(d)]
    W = sum(q[b] * E2[b] for b in range(d)) - sum(p[a] * E[a] for a in range(d))
    ok(W >= -T * math.log(Z2) + T * math.log(Z) - 1e-12, "1 the work is at least the difference of the free energies")
E = [0.0, 0.4, 1.1, 2.0]; p, Z = gibbs(E, beta); E2 = [e + 0.7 for e in E]; _, Z2 = gibbs(E2, beta)
W = sum(p[a] * (E2[a] - E[a]) for a in range(4))
ok(abs(W - (-T * math.log(Z2) + T * math.log(Z))) < 1e-12, "1 equality for an unchanged state and shifted levels")
for d_ in (1e-2, 1e-3):
    E2 = [e * (1 + d_) for e in E]; _, Z2 = gibbs(E2, beta); W = sum(p[a] * (E2[a] - E[a]) for a in range(4))
    gap = W - (-T * math.log(Z2) + T * math.log(Z))
    ok(0 <= gap < 2 * d_ * d_, "1 near equality: an unchanged state and levels changed a little")
inv = p[::-1]; srt = sorted(inv, reverse=True)
ok(sum(srt[a] * E[a] for a in range(4)) - sum(inv[a] * E[a] for a in range(4)) < -0.1, "1 control: from inverted weights work is taken out")
zero = 0
for s in itertools.permutations(range(4)):
    q = [0.0] * 4
    for a in range(4): q[s[a]] += p[a]
    W = sum((q[a] - p[a]) * E[a] for a in range(4))
    ok(W >= -1e-14, "2 no work is taken out at one temperature")
    if abs(W) < 1e-14: zero += 1; ok(s == (0, 1, 2, 3), "2 the work is nought only for the unchanged state")
ok(zero == 1, "2 exactly one permutation gives no work")
def least_upper(a_, delta=1.0):
    ES = [0.0, delta]; ER = [0.0, a_, 2 * a_]; pS, ZS = gibbs(ES, beta); pR, ZR = gibbs(ER, beta)
    joint = [pS[i] * pR[r] for i in range(2) for r in range(3)]; m = min(joint); best = 1.0
    for s in itertools.permutations(range(6)):
        up = sum(joint[a] for a in range(6) if s[a] >= 3); best = min(best, up)
        ok(up >= 3 * m - 1e-15 and up > 0, "3 the upper level keeps a weight")
    ok(abs(best - sum(sorted(joint)[:3])) < 1e-15, "3 the best permutation gives the three least joint weights")
    ok(best >= pS[1] * math.exp(-beta * 2 * a_) - 1e-15, "3 the bound by the spread of the reservoir")
    return best, pS[1]
b1, up0 = least_upper(1.0); b2, _ = least_upper(2.0); b4, _ = least_upper(4.0)
ok(b1 < up0, "3 the reservoir does lower the weight of the upper level")
ok(b4 < b2 < b1 and b4 > 0, "3 for equally spaced levels beyond the gap of the system the least reachable weight falls as the spread grows and is never nought")
for a_ in (0.1, 0.25, 0.5):
    ok(abs(least_upper(a_)[0] - up0) < 1e-15, "3 while the spread is at most the gap of the system no permutation lowers the weight")
def best_of(ER):
    pS_, _ = gibbs([0.0, 1.0], beta); pR_, _ = gibbs(ER, beta); return sum(sorted(pS_[i] * pR_[r] for i in range(2) for r in range(3))[:3])
ok(best_of([0.0, 2.0, 2.0]) < best_of([0.0, 0.0, 2.1]), "3 the spread alone does not decide: the middle level matters")
for s in itertools.permutations(range(6)):
    okc(abs(sum(1 / 6 for a in range(6) if s[a] >= 3) - 3 * (1 / 6)) < 1e-15, "3 equality: with equal joint weights the upper level keeps exactly three times the least weight")
pS, _ = gibbs([0.0, 1.0], beta); pR, _ = gibbs([0.0, 0.5, 1.7], beta); joint = [pS[i] * pR[r] for i in range(2) for r in range(3)]
for _ in range(40):
    w = mix(6); q = [sum(joint[a] * w[a][b] for a in range(6)) for b in range(6)]
    ok(min(q) >= min(joint) - 1e-15, "3 every joint weight stays at least the least one")
def S(E, T_):
    p, _ = gibbs([e - min(E) for e in E], 1 / T_); return -sum(x * math.log(x) for x in p if x > 0)
E = [0.0, 0.0, 0.6, 1.5, 1.5, 2.2]; prev = -1.0
for T_ in (0.01, 0.03, 0.1, 0.3, 1.0, 3.0, 10.0, 300.0):
    s = S(E, T_); ok(s > prev, "4 the entropy rises with the temperature"); prev = s
ok(abs(S(E, 0.01) - math.log(2)) < 1e-9, "4 at low temperature: the logarithm of the multiplicity of the lowest level")
ok(abs(S(E, 1e6) - math.log(6)) < 1e-9, "4 at high temperature: the logarithm of the number of levels")
def T_at(E, s0):
    lo, hi = 1e-6, 1e6
    if S(E, lo) >= s0: return 0.0
    assert S(E, hi) >= s0, "no end state: the entropy asked for is above the largest of this set of levels"
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if S(E, mid) < s0: lo = mid
        else: hi = mid
    return hi
base = [0.0, 1.0, 1.7, 3.0]
for lam in (0.5, 0.1, 0.01):
    T1 = 0.8; T2 = T_at([lam * e for e in base], S(base, T1))
    ok(abs(T2 - lam * T1) < 1e-6 * T1, "4 scaled levels: the temperature scales with them and stays positive")
for _ in range(20):
    E1 = sorted(random.uniform(0, 2) for _ in range(4)); E2 = sorted(random.uniform(0, 2) for _ in range(4))
    ok(T_at(E2, S(E1, random.uniform(0.05, 2.0))) > 0, "4 equal multiplicities: the step at constant entropy ends at a positive temperature")
Ea = [0.0, 1.0, 2.0]; Eb = [0.0, 0.0, 2.0]; T1 = T_at(Ea, math.log(2))
ok(T1 > 0 and abs(S(Ea, T1) - math.log(2)) < 1e-9, "4 a positive starting temperature with the entropy of the doubled lowest level")
ok(T_at(Eb, S(Ea, T1) - 1e-12) == 0.0, "4 with a larger multiplicity at the end the step ends at the limit of zero temperature")
ok(T_at(Eb, S(Ea, 2 * T1)) > 0, "4 from a higher starting temperature it does not")
ok(S([0.0, 1.0, 2.0], 50.0) > math.log(2) > S([0.0, 1.0], 1e6) - 1e-9, "4 control: with fewer levels at the end there may be no end state at all")
ent = lambda p_: -sum(x * math.log(x) for x in p_ if x > 0)
for _ in range(60):
    x = random.uniform(0.05, 0.95); pS = [x, 1 - x]; ES = [0.0, random.uniform(0.3, 2)]; ES2 = [random.uniform(-0.5, 0.5), random.uniform(0.5, 2.5)]
    ER = [0.0, random.uniform(0.2, 1), random.uniform(1, 2)]; pR, _ = gibbs(ER, beta)
    joint = [pS[i] * pR[r] for i in range(2) for r in range(3)]; w = mix(6)
    q = [sum(joint[a] * w[a][b] for a in range(6)) for b in range(6)]
    qS = [sum(q[3 * i + r] for r in range(3)) for i in range(2)]; qR = [sum(q[3 * i + r] for i in range(2)) for r in range(3)]
    Q = sum((pR[r] - qR[r]) * ER[r] for r in range(3))
    dU = sum(qS[i] * ES2[i] - pS[i] * ES[i] for i in range(2)); W = dU - Q; dS = ent(qS) - ent(pS)
    ok(dS >= beta * Q - 1e-12, "5 the entropy of the system rises by at least beta Q")
    ok(W >= dU - T * dS - 1e-12, "5 the work is at least the change of U - T S")
bs = 1.1 * beta; pS, _ = gibbs([0.0, 1.0], bs); pR, _ = gibbs([0.0, 1.0, 2.0], beta); joint = [pS[i] * pR[r] for i in range(2) for r in range(3)]
eps_ = 0.05; q = joint[:]; q[1] = (1 - eps_) * joint[1] + eps_ * joint[3]; q[3] = (1 - eps_) * joint[3] + eps_ * joint[1]
qS = [sum(q[3 * i + r] for r in range(3)) for i in range(2)]; qR = [sum(q[3 * i + r] for i in range(2)) for r in range(3)]
Q = sum((pR[r] - qR[r]) * [0.0, 1.0, 2.0][r] for r in range(3)); dS = ent(qS) - ent(pS)
ok(Q > 0 and beta * Q <= dS < 1.3 * beta * Q, "5 the factor beta cannot be raised: a case with the rise of entropy below 1.3 beta Q")
for _ in range(60):
    # exchange of quanta: reservoir states (energy, number) in the weights exp(-beta (e - mu n)); any joint step
    mu = random.uniform(-1, 0.4); x = random.uniform(0.05, 0.95); pS = [x, 1 - x]; ES = [0.0, random.uniform(0.3, 2)]; NS = [0, 1]
    ER = [0.0, random.uniform(0.2, 1), random.uniform(1, 2)]; NR = [0, 1, 2]
    wR = [math.exp(-beta * (ER[r] - mu * NR[r])) for r in range(3)]; ZR = sum(wR); pR = [v / ZR for v in wR]
    joint = [pS[i] * pR[r] for i in range(2) for r in range(3)]; w = mix(6)
    q = [sum(joint[a] * w[a][b] for a in range(6)) for b in range(6)]
    qS = [sum(q[3 * i + r] for r in range(3)) for i in range(2)]; qR = [sum(q[3 * i + r] for i in range(2)) for r in range(3)]
    dER = sum((qR[r] - pR[r]) * ER[r] for r in range(3)); dNR = sum((qR[r] - pR[r]) * NR[r] for r in range(3))
    ok(ent(qS) - ent(pS) + beta * dER - beta * mu * dNR >= -1e-12, "5 with exchange of quanta: the rise of entropy is at least beta (Q - mu times the quanta given up by the reservoir)")
print("checks:", cnt[0])
print("OK")
