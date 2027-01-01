#!/usr/bin/env python3
"""P13: exchange of quanta and the chemical potential.  Standard library only.
 1. One mode with x = beta (eps - mu): the partial sums of exp(-x n) converge to 1/(1 - exp(-x)) for x > 0 and
    grow without bound for x <= 0; the mean occupation is 1/(exp(x) - 1); with occupations 0, 1 only it is
    1/(exp(x) + 1) for every x; for several modes all sums converge exactly when mu is below the lowest level.
 2. For a finite system with states (E_i, N_i) the derivative in mu of the logarithm of the sum over states is
    beta times the mean number; its second derivative is beta^2 times the variance of the number.
 3. Exact rationals: a joint step of system and reservoir, symmetric, keeping the total energy and the total
    number, the reservoir in its weights x^eps y^n (x = exp(-beta), y = exp(beta mu)).  The kernel of the system
    is in detailed balance for the weights x^E y^N; control: a kernel that keeps the energy and not the number
    is not, for y different from one.
 4. Two systems exchanging quanta by such a step, each in its weights at one beta and potentials mu_A, mu_B: the
    product state is unchanged when mu_A = mu_B; otherwise quanta go to the system of lower potential.
"""
import math, random
from fractions import Fraction as F
random.seed(413)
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

for x in (0.2, 1.0, 3.0):
    s = sum(math.exp(-x * n) for n in range(4000)); ok(abs(s - 1 / (1 - math.exp(-x))) < 1e-9 * s, "1 the sum for x > 0")
    m = sum(n * math.exp(-x * n) for n in range(4000)) / s; ok(abs(m - 1 / (math.exp(x) - 1)) < 1e-9 * (1 + m), "1 the mean occupation")
for x in (0.0, -0.3):
    part = lambda n_: sum(math.exp(-x * n) for n in range(n_))
    ok(part(200) >= 200 and part(400) >= 2 * part(200) - 1e-9, "1 no convergence for x <= 0")
for x in (-2.0, 0.0, 1.5):
    okc(abs(math.exp(-x) / (1 + math.exp(-x)) - 1 / (math.exp(x) + 1)) < 1e-14, "1 occupations 0 and 1 only: every x is allowed")
levels = [0.7, 1.1, 2.0]; beta = 1.3
for mu in (0.2, 0.69, 0.71, 1.5):
    okc(all(beta * (e - mu) > 0 for e in levels) == (mu < min(levels)), "1 all modes converge exactly when mu is below the lowest level")
st = [(random.uniform(0, 2), float(random.randint(0, 3))) for _ in range(6)]
lnX = lambda mu: math.log(sum(math.exp(-beta * (E - mu * N)) for E, N in st))
for mu in (-0.5, 0.3):
    w = [math.exp(-beta * (E - mu * N)) for E, N in st]; Z = sum(w); mN = sum(wi * N for wi, (E, N) in zip(w, st)) / Z; vN = sum(wi * N * N for wi, (E, N) in zip(w, st)) / Z - mN ** 2
    h = 1e-4; ok(abs((lnX(mu + h) - lnX(mu - h)) / (2 * h) - beta * mN) < 1e-7, "2 the derivative of the logarithm in mu is beta times the mean number")
    ok(abs((lnX(mu + h) - 2 * lnX(mu) + lnX(mu - h)) / h ** 2 - beta ** 2 * vN) < 1e-5 and vN > 1e-3, "2 the second derivative is beta^2 times the variance")
def kernel(labels, keys):
    Nn = len(labels); T = [[F(0)] * Nn for _ in range(Nn)]; ws = [F(random.randint(1, 5)) for _ in range(4)]; tot = sum(ws)
    for wgt in ws:
        perm = list(range(Nn)); sh = {}
        for a, lab in enumerate(labels): sh.setdefault(tuple(k(lab) for k in keys), []).append(a)
        for cls in sh.values():
            cls = cls[:]; random.shuffle(cls)
            for k in range(0, len(cls) - 1, 2):
                if random.random() < 0.85: perm[cls[k]], perm[cls[k + 1]] = cls[k + 1], cls[k]
        for a in range(Nn): T[perm[a]][a] += wgt / tot
    return T
S = [(0, 0), (1, 1), (2, 2), (1, 0), (2, 1)]; R = [(0, 0), (1, 1), (2, 2), (3, 3), (1, 0), (2, 1)]      # (energy, number)
unb = 0
for trial in range(40):
    x = F(random.randint(1, 9), 10); y = F(random.randint(2, 19), 10)
    X = [(i, r) for i in range(len(S)) for r in range(len(R))]
    labs = [(S[i][0] + R[r][0], S[i][1] + R[r][1]) for i, r in X]
    qR = [x ** e * y ** n for e, n in R]
    for both in (True, False):
        T = kernel(labs, (lambda l: l[0], lambda l: l[1]) if both else (lambda l: l[0],))
        M = [[sum(T[X.index((i, s))][X.index((j, r))] * qR[r] for r in range(len(R)) for s in range(len(R))) for j in range(len(S))] for i in range(len(S))]
        bal = all(M[i][j] * x ** S[j][0] * y ** S[j][1] == M[j][i] * x ** S[i][0] * y ** S[i][1] for i in range(len(S)) for j in range(len(S)))
        if both: ok(bal, "3 the kernel of the system is in detailed balance for the weights with a potential (exact)")
        elif not bal and y != 1: unb += 1
ok(unb > 10, "3 control: a step that does not keep the number breaks the balance")
moved = 0; diff = 0
for trial in range(60):
    A = [(0, 0), (1, 1), (2, 2)]; B = [(0, 0), (1, 1), (3, 2)]
    X = [(i, r) for i in range(3) for r in range(3)]; labs = [(A[i][0] + B[r][0], A[i][1] + B[r][1]) for i, r in X]
    T = kernel(labs, (lambda l: l[0], lambda l: l[1])); x = F(random.randint(1, 9), 10)
    ya = F(random.randint(2, 19), 10); yb = ya if trial % 4 == 0 else F(random.randint(2, 19), 10)
    P = [x ** (A[i][0] + B[r][0]) * ya ** A[i][1] * yb ** B[r][1] for i, r in X]; Z = sum(P); P = [v / Z for v in P]
    Pn = [sum(T[a][b] * P[b] for b in range(9)) for a in range(9)]
    dNA = sum((Pn[a] - P[a]) * A[X[a][0]][1] for a in range(9)); dNB = sum((Pn[a] - P[a]) * B[X[a][1]][1] for a in range(9))
    ok(dNA + dNB == 0, "4 the total number is kept (exact)")
    if ya == yb: ok(Pn == P, "4 equal potentials: the product state is unchanged (exact)")
    else:
        diff += 1; ok((ya - yb) * dNA <= 0, "4 quanta go to the system of lower potential (exact)")
        if dNA != 0: moved += 1
ok(moved > 0, "4 with different potentials quanta do move in some cases")
print("checks:", cnt[0])
print("OK")
