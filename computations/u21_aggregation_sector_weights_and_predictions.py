"""U21: quantum statistical aggregation, sector weights, and the paired predictions.

Checks for sections 12, 13 and 14 of the integrated study
(Theorems 13 and 14, Example 15, the joint check, the complete calculation) and for the
result R7.  Standard library only; floating point with stated tolerances.
"""
import cmath
import itertools
import math
import random

random.seed(20261223)
N_OK = 0
TOL = 1e-8


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def add(A, B, c=1):
    return [[A[i][j] + c * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def sc(c, A):
    return [[c * x for x in r] for r in A]


def dag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def eye(n):
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def zeros(n):
    return [[0j] * n for _ in range(n)]


def com(A, B):
    return add(mm(A, B), mm(B, A), -1)


def maxabs(A):
    return max(abs(x) for r in A for x in r)


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A)) for l in range(len(B))] for i in range(len(A)) for k in range(len(B))]


def spin(n):
    d = n + 1
    s = n / 2.0
    Jm = [[math.sqrt((j + 1) * (n - j)) + 0j if i == j + 1 else 0j for j in range(d)] for i in range(d)]
    Jp = dag(Jm)
    J3 = [[s - j + 0j if i == j else 0j for j in range(d)] for i in range(d)]
    return [sc(0.5, add(Jp, Jm)), sc(-0.5j, add(Jp, Jm, -1)), J3]


def expm(A, terms=50):
    d = len(A)
    k = max(0, int(math.ceil(math.log2(maxabs(A) * d + 1))) + 2)
    B = sc(1.0 / 2 ** k, A)
    S, T = eye(d), eye(d)
    for i in range(1, terms):
        T = sc(1.0 / i, mm(T, B))
        S = add(S, T)
    for _ in range(k):
        S = mm(S, S)
    return S


def system(labels):
    """labels: list of n_i = 2 s_i.  Returns the list of single-factor generators [J_i^x, J_i^y, J_i^z] on the product."""
    dims = [n + 1 for n in labels]
    out = []
    for i, n in enumerate(labels):
        Js = spin(n)
        comp = []
        for G in Js:
            M = [[1.0 + 0j]]
            for j in range(len(labels)):
                M = kron(M, G if j == i else eye(dims[j]))
            comp.append(M)
        out.append(comp)
    return out


def block(gens, B):
    D = len(gens[0][0])
    return [reduce_sum([gens[i][a] for i in B], D) for a in range(3)]


def reduce_sum(mats, D):
    S = zeros(D)
    for M in mats:
        S = add(S, M)
    return S


def casimir(JB):
    return add(add(mm(JB[0], JB[0]), mm(JB[1], JB[1])), mm(JB[2], JB[2]))


def mean(rho, A):
    return trace(mm(rho, A))


def rand_unitary(D):
    A = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(D)] for _ in range(D)]
    Hm = sc(0.5, add(A, dag(A)))
    return expm(sc(-1j * 0.7, Hm))


def rand_state(D, pure=False):
    V = rand_unitary(D)
    if pure:
        w = [1.0] + [0.0] * (D - 1)
    else:
        w = [random.random() + 0.05 for _ in range(D)]
        tot = sum(w)
        w = [x / tot for x in w]
    Dg = [[w[i] + 0j if i == j else 0j for j in range(D)] for i in range(D)]
    Ds = [[math.sqrt(w[i]) + 0j if i == j else 0j for j in range(D)] for i in range(D)]
    return mm(mm(V, Dg), dag(V)), mm(mm(V, Ds), dag(V))


# ================================================================= Theorem 13
for labels in ([1, 1], [1, 2], [2, 2], [1, 1, 1], [1, 2, 1], [1, 1, 1, 1], [3, 1]):
    gens = system(labels)
    D = len(gens[0][0])
    N = len(labels)
    JB = block(gens, range(N))
    ok("T13 the block generators obey the bracket, labels %s" % labels,
       maxabs(add(com(JB[0], JB[1]), sc(1j, JB[2]), -1)) < TOL and maxabs(add(com(JB[1], JB[2]), sc(1j, JB[0]), -1)) < TOL)
    ok("T13 generators of distinct factors commute, labels %s" % labels,
       all(maxabs(com(gens[i][a], gens[j][b])) < TOL for i in range(N) for j in range(i + 1, N) for a in range(3) for b in range(3)))
    for trial in range(2):
        rho, _ = rand_state(D, pure=(trial == 0))
        C = mean(rho, casimir(JB)).real
        dots = sum(2 * sum(mean(rho, mm(gens[i][a], gens[j][a])).real for a in range(3)) for i in range(N) for j in range(i + 1, N))
        ok("T13 the second moment of a block with its correlations, labels %s trial %d" % (labels, trial),
           abs(C - (sum((n / 2.0) * (n / 2.0 + 1) for n in labels) + dots)) < 1e-7)
        if N >= 2:
            B_, D_ = [0], list(range(1, N))
            JBb, JDd = block(gens, B_), block(gens, D_)
            cross = 2 * sum(mean(rho, mm(JBb[a], JDd[a])).real for a in range(3))
            ok("T13 the recursion for disjoint blocks, labels %s trial %d" % (labels, trial),
               abs(C - (mean(rho, casimir(JBb)).real + mean(rho, casimir(JDd)).real + cross)) < 1e-7)
    # keeping only C_B loses the correlations: two states with the same C for each block and different C for the union
    if labels == [1, 1]:
        up = [[1.0 + 0j, 0j], [0j, 0j]]
        dn = [[0j, 0j], [0j, 1.0 + 0j]]
        r1 = kron(up, up)
        r2 = kron(up, dn)
        c1 = [mean(r, casimir(block(gens, [i]))).real for r in (r1, r2) for i in (0, 1)]
        ok("T13 control: equal block values and different values for the union", max(c1) - min(c1) < TOL
           and abs(mean(r1, casimir(JB)).real - mean(r2, casimir(JB)).real) > 0.5)
for N in range(1, 7):
    gens = system([1] * N)
    D = 2 ** N
    JB = block(gens, range(N))
    Cas = casimir(JB)
    unpol = sc(1.0 / D, eye(D))
    ok("T13 N spins one half, unpolarized and uncorrelated: 3N/4, N=%d" % N, abs(mean(unpol, Cas).real - 3 * N / 4) < TOL)
    aligned = [[1.0 + 0j if i == 0 and j == 0 else 0j for j in range(D)] for i in range(D)]
    ok("T13 N spins one half, aligned: N(N+2)/4, N=%d" % N, abs(mean(aligned, Cas).real - N * (N + 2) / 4) < TOL)
    ok("T13 the two values over N squared, N=%d" % N,
       abs(3 * N / 4 / N ** 2 - 0.75 / N) < 1e-12 and abs(N * (N + 2) / 4 / N ** 2 - (0.25 + 0.5 / N)) < 1e-12)


# ================================================================= Theorem 14
def sector_projectors(Cas, candidates):
    """Lagrange polynomials in the quadratic invariant: one on the chosen sector, nought on the others"""
    D = len(Cas)
    out = {}
    for j in candidates:
        P = eye(D)
        for l in candidates:
            if l != j:
                P = mm(P, sc(1.0 / (j * (j + 1) - l * (l + 1)), add(Cas, sc(l * (l + 1), eye(D)), -1)))
        out[j] = P
    return out


cases = {(1, 1): [0, 1], (1, 1, 1): [0.5, 1.5], (2, 1): [0.5, 1.5], (2, 2): [0, 1, 2], (1, 1, 1, 1): [0, 1, 2], (3, 1): [1, 2]}
for labels, cand in cases.items():
    gens = system(list(labels))
    D = len(gens[0][0])
    JB = block(gens, range(len(labels)))
    Cas = casimir(JB)
    Pj = sector_projectors(Cas, cand)
    ok("T14 the interpolation polynomials are projections adding to one, labels %s" % (labels,),
       all(maxabs(add(mm(P, P), P, -1)) < 1e-7 for P in Pj.values()) and maxabs(add(reduce_sum(list(Pj.values()), D), eye(D), -1)) < 1e-7)
    ok("T14 their ranks are (2j+1) times the multiplicity and add to the dimension, labels %s" % (labels,),
       abs(sum(trace(P).real for P in Pj.values()) - D) < 1e-7 and all(abs(trace(P).real / (2 * j + 1) - round(trace(P).real / (2 * j + 1))) < 1e-7 for j, P in Pj.items()))
    ok("T14 the invariant is j(j+1) on each sector, labels %s" % (labels,),
       all(maxabs(add(mm(Cas, P), sc(j * (j + 1), P), -1)) < 1e-7 for j, P in Pj.items()))
    for trial in range(2):
        rho, _ = rand_state(D, pure=(trial == 1))
        p = {j: mean(rho, P).real for j, P in Pj.items()}
        C = mean(rho, Cas).real
        ok("T14 weights add to one and C is their mean of j(j+1), labels %s trial %d" % (labels, trial),
           abs(sum(p.values()) - 1) < 1e-7 and abs(C - sum(pj * j * (j + 1) for j, pj in p.items())) < 1e-7)
        if D <= 9:
            h = 1e-3
            g = lambda th: sum(trace(mm(rho, expm(sc(-1j * th, JB[a])))) for a in range(3)).real / 3
            ok("T14 -3 g''(0) = C by differences, labels %s trial %d" % (labels, trial), abs(-3 * (g(h) + g(-h) - 2 * g(0)) / h ** 2 - C) < 1e-3)
        # common rotations keep the weights
        if D <= 9:
            w = [random.uniform(-1, 1) for _ in range(3)]
            U = expm(add(add(sc(-1j * w[0], JB[0]), sc(-1j * w[1], JB[1])), sc(-1j * w[2], JB[2])))
            rho2 = mm(mm(U, rho), dag(U))
            ok("T14 a common rotation keeps every weight, labels %s trial %d" % (labels, trial),
               all(abs(mean(rho2, P).real - p[j]) < 1e-7 for j, P in Pj.items()))
            # the rate of a weight under rho' = -i [H, rho]
            Hm = add(gens[0][2], sc(0.3, gens[0][0]))                          # acts on the first factor only: a relative rotation
            drho = sc(-1j, com(Hm, rho))
            ok("T14 the rate of each weight is i <[H, projector]>, labels %s trial %d" % (labels, trial),
               all(abs(mean(drho, P) - 1j * mean(rho, com(Hm, P))) < 1e-8 for P in Pj.values()))
            # and it agrees with the difference quotient of the weight along the evolution
            hh = 1e-5
            Up, Um = expm(sc(-1j * hh, Hm)), expm(sc(1j * hh, Hm))
            ok("T14 the rate against the difference quotient of the weights, labels %s trial %d" % (labels, trial),
               all(abs((mean(mm(mm(Up, rho), dag(Up)), P).real - mean(mm(mm(Um, rho), dag(Um)), P).real) / (2 * hh) - mean(drho, P).real) < 1e-5
                   for P in Pj.values()))
            ok("T14 a rotation of one factor moves the weights (the rates are not nought), labels %s trial %d" % (labels, trial),
               max(abs(mean(drho, P).real) for P in Pj.values()) > 1e-3)
            Hc = add(JB[2], sc(0.3, JB[0]))                                  # the same generator applied to every factor
            ok("T14 control: for a common generator every rate vanishes, labels %s trial %d" % (labels, trial),
               max(abs(mean(sc(-1j, com(Hc, rho)), P)) for P in Pj.values()) < 1e-8)
    ok("T14 projectors commute with the block generators, labels %s" % (labels,),
       all(maxabs(com(P, JB[a])) < 1e-7 for P in Pj.values() for a in range(3)))
# a single C generally fails with three candidates: two weight vectors with the same C
pA_C = sum(v * j * (j + 1) for j, v in {0: 0.75, 1: 0.0, 2: 0.25}.items())
pB_C = sum(v * j * (j + 1) for j, v in {0: 0.25, 1: 0.75, 2: 0.0}.items())
ok("T14 control: with three candidates two different sets of weights have the same C", abs(pA_C - pB_C) < 1e-12 and abs(pA_C - 1.5) < 1e-12)
# an independent construction for three spins one half: the fully symmetric projector is the sector 3/2
gens = system([1, 1, 1])
Cas = casimir(block(gens, range(3)))
Pj = sector_projectors(Cas, [0.5, 1.5])
sym = zeros(8)
for perm in itertools.permutations(range(3)):
    Pm = zeros(8)
    for idx in range(8):
        bits = [(idx >> (2 - k)) & 1 for k in range(3)]
        nb = [bits[perm[k]] for k in range(3)]
        Pm[sum(nb[k] << (2 - k) for k in range(3))][idx] = 1.0 + 0j
    sym = add(sym, sc(1 / 6.0, Pm))
ok("T14 for three spins one half the sector 3/2 is the symmetric subspace (independent construction)", maxabs(add(Pj[1.5], sym, -1)) < 1e-7)


# ================================================================= R7
def chord2_state(sq, U):
    D_ = add(sq, mm(U, sq), -1)
    return trace(mm(dag(D_), D_)).real


def char(n, th):
    s = n / 2.0
    return sum(math.cos((s - k) * th) for k in range(n + 1))


def rot_about(axis, th, JB):
    return expm(add(add(sc(-1j * th * axis[0], JB[0]), sc(-1j * th * axis[1], JB[1])), sc(-1j * th * axis[2], JB[2])))


PHI = (1 + math.sqrt(5)) / 2
ICO = []
for a_, b_ in ((1, PHI), (-1, PHI)):
    for cyc in range(3):
        v = [0.0, a_, b_]
        v = v[-cyc:] + v[:-cyc] if cyc else v
        nrm = math.sqrt(sum(x * x for x in v))
        ICO.append([x / nrm for x in v])                                      # six axes of the icosahedron
AXES3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]


def averaged(rho, sq, th, JB, axes):
    """average over the axes of 1 - B^2/2 = Re Tr(rho U); the squared chord is the same for the two senses of an axis"""
    return sum(1 - chord2_state(sq, rot_about(ax, th, JB)) / 2 for ax in axes) / len(axes)


for labels, cand in (((1, 1), [0, 1]), ((1, 1, 1), [0.5, 1.5]), ((2, 1), [0.5, 1.5]), ((2, 2), [0, 1, 2])):
    gens = system(list(labels))
    D = len(gens[0][0])
    JB = block(gens, range(len(labels)))
    Pj = sector_projectors(casimir(JB), cand)
    for trial in range(2):
        rho, sq = rand_state(D, pure=(trial == 1))
        p = {j: mean(rho, P).real for j, P in Pj.items()}
        U = rot_about([0.2, -0.5, 0.84], 1.3, JB)
        ok("R7 the squared chord of a state: 2 - 2 Re Tr(rho U), labels %s trial %d" % (labels, trial),
           abs(chord2_state(sq, U) - (2 - 2 * trace(mm(rho, U)).real)) < 1e-7)
        for th in (0.7, 1.9, math.pi):
            lhs = averaged(rho, sq, th, JB, ICO)
            rhs = sum(p[j] / (2 * j + 1) * char(int(round(2 * j)), th) for j in cand)
            ok("R7 the average over conjugations is the sum of weights times normalized characters, labels %s trial %d th=%.2f" % (labels, trial, th),
               abs(lhs - rhs) < 1e-6)
        # recovery of the weights by the finite Fourier sum of R3 applied to the averaged side (d omitted)
        Nmax = int(round(2 * max(cand)))
        M = 2 * Nmax + 1
        beta = []
        for k in range(Nmax + 3):
            if k <= Nmax:
                acc = sum(averaged(rho, sq, 2 * (2 * math.pi * r / M), JB, ICO) * cmath.exp(-1j * k * 2 * math.pi * r / M) for r in range(M))
                beta.append((acc / M).real)
            else:
                beta.append(0.0)
        rec = {j: (2 * j + 1) * (beta[int(round(2 * j))] - beta[int(round(2 * j)) + 2]) for j in cand}
        ok("R7 the weights recovered from finitely many angles, labels %s trial %d" % (labels, trial),
           all(abs(rec[j] - p[j]) < 1e-6 for j in cand))
# the squared chord does not distinguish the two senses of an axis, at any angle
gens = system([2, 1])
JB = block(gens, range(2))
rho, sq = rand_state(6)
ok("R7 the squared chord is the same for the two senses of an axis at every angle",
   all(abs(chord2_state(sq, rot_about(ax, th, JB)) - chord2_state(sq, rot_about([-x for x in ax], th, JB))) < 1e-9
       for ax in ICO for th in (0.7, 1.9, math.pi)))
# three orthogonal axes are exact for total labels up to 3/2 at every angle, and not beyond; six axes up to 5/2
Pj = sector_projectors(casimir(JB), [0.5, 1.5])
p_ = {j: mean(rho, P).real for j, P in Pj.items()}
ok("R7 three orthogonal axes give the average exactly for total labels up to 3/2, at every angle",
   all(abs(averaged(rho, sq, th, JB, AXES3) - sum(p_[j] / (2 * j + 1) * char(int(round(2 * j)), th) for j in p_)) < 1e-6 for th in (0.7, 1.9, math.pi)))
gens = system([2, 2])
JB = block(gens, range(2))
rho, sq = rand_state(9)
Pj = sector_projectors(casimir(JB), [0, 1, 2])
p_ = {j: mean(rho, P).real for j, P in Pj.items()}
ok("R7 control: for a total label two, three axes are not enough while six are",
   abs(averaged(rho, sq, 1.9, JB, AXES3) - sum(p_[j] / (2 * j + 1) * char(int(round(2 * j)), 1.9) for j in p_)) > 1e-4
   and abs(averaged(rho, sq, 1.9, JB, ICO) - sum(p_[j] / (2 * j + 1) * char(int(round(2 * j)), 1.9) for j in p_)) < 1e-6)
# six axes are exact up to the total label 5/2 and not beyond
for labels, cand, exact in (((2, 2, 1), [0.5, 1.5, 2.5], True), ((3, 3), [0, 1, 2, 3], False)):
    gens_ = system(list(labels))
    JB_ = block(gens_, range(len(labels)))
    rho_, sq_ = rand_state(len(gens_[0][0]), pure=True)
    Pj_ = sector_projectors(casimir(JB_), cand)
    pp = {j: mean(rho_, P).real for j, P in Pj_.items()}
    err = abs(averaged(rho_, sq_, 1.9, JB_, ICO) - sum(pp[j] / (2 * j + 1) * char(int(round(2 * j)), 1.9) for j in pp))
    ok("R7 six axes of the icosahedron: %s for total labels up to %s" % ("exact" if exact else "control, not exact", max(cand)),
       (err < 1e-6) if exact else (err > 1e-5))
# one axis fails: the singlet and the weight-nought triplet are both fixed about the third axis
gens = system([1, 1])
JB = block(gens, range(2))
S_ = [0, 1 / math.sqrt(2), -1 / math.sqrt(2), 0]
T0 = [0, 1 / math.sqrt(2), 1 / math.sqrt(2), 0]
proj = lambda v: [[v[i] * v[j] + 0j for j in range(4)] for i in range(4)]
ok("R7 one axis fails: both states have no chord for rotations about the third axis",
   all(chord2_state(proj(v), rot_about([0, 0, 1], th, JB)) < 1e-9 for v in (S_, T0) for th in (0.4, 2.0, math.pi)))
# two spins one half at the angle pi with three orthogonal axes: p_1 = 3 <B^2> / 8
Pj = sector_projectors(casimir(JB), [0, 1])
for trial in range(12):
    rho, sq = rand_state(4, pure=(trial % 2 == 0))
    Bm = sum(chord2_state(sq, rot_about(ax, math.pi, JB)) for ax in AXES3) / 3
    ok("R7 two spins one half: p_1 = 3 <B^2> / 8 from three orthogonal axes at the angle pi, trial %d" % trial,
       abs(mean(rho, Pj[1]).real - 3 * Bm / 8) < 1e-7)
ok("R7 the singlet character is one and the normalized triplet character minus one third at the angle pi",
   abs(char(0, math.pi) - 1) < 1e-12 and abs(char(2, math.pi) / 3 + 1 / 3) < 1e-12)
Rsum = [[0.0] * 3 for _ in range(3)]
for a in range(3):
    for i in range(3):
        Rsum[i][i] += 1.0 if i == a else -1.0
ok("R7 the three half turns about orthogonal axes add to minus the identity on vectors", Rsum == [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]])

# ================================================================= Example 15
up = [1.0 + 0j, 0j]
dn = [0j, 1.0 + 0j]
ket = lambda a, b: [a[i] * b[j] for i in range(2) for j in range(2)]
for delta_pair in ((0.0, 0.0), (0.9, 0.2), (math.pi / 2, 0.0), (math.pi, 0.0), (2.3, -0.4)):
    th1, th2 = delta_pair
    de = th1 - th2
    U1 = expm(sc(-1j * th1, gens[0][2]))
    U2 = expm(sc(-1j * th2, gens[1][2]))
    psi = [sum(mm(U1, U2)[i][j] * complex(S_[j]) for j in range(4)) for i in range(4)]
    target = [math.cos(de / 2) * S_[i] - 1j * math.sin(de / 2) * T0[i] for i in range(4)]
    ok("E15 the rotated singlet, delta=%.2f" % de, max(abs(a - b) for a, b in zip(psi, target)) < 1e-9)
    rho = [[psi[i] * psi[j].conjugate() for j in range(4)] for i in range(4)]
    p1 = mean(rho, Pj[1]).real
    C = mean(rho, casimir(JB)).real
    ok("E15 p_1 = sin^2(delta/2) and C = 2 p_1 = 1 - cos delta, delta=%.2f" % de,
       abs(p1 - math.sin(de / 2) ** 2) < 1e-9 and abs(C - 2 * p1) < 1e-9 and abs(C - (1 - math.cos(de))) < 1e-9)
    red1 = [[sum(rho[2 * i + k][2 * j + k] for k in range(2)) for j in range(2)] for i in range(2)]
    red2 = [[sum(rho[2 * k + i][2 * k + j] for k in range(2)) for j in range(2)] for i in range(2)]
    ok("E15 each reduced state stays one half of the identity, delta=%.2f" % de,
       maxabs(add(red1, sc(0.5, eye(2)), -1)) < 1e-9 and maxabs(add(red2, sc(0.5, eye(2)), -1)) < 1e-9)
    Bm = sum(chord2_state(rho, rot_about(ax, math.pi, JB)) for ax in AXES3) / 3
    ok("E15 the three-axis mean squared chord is (8/3) sin^2(delta/2), delta=%.2f" % de, abs(Bm - 8 / 3 * math.sin(de / 2) ** 2) < 1e-9)
    # a common rotation of both (a passive change) leaves C unchanged
    Uc = rot_about([0.3, 0.5, -0.2], 1.0, JB)
    ok("E15 an active common rotation leaves C unchanged, delta=%.2f" % de, abs(mean(mm(mm(Uc, rho), dag(Uc)), casimir(JB)).real - C) < 1e-9)
    # a passive change of basis with transformed observables leaves every reading unchanged, here the weight of the label one
    Vb = rand_unitary(4)
    ok("E15 a passive change of basis with transformed observables leaves the weight unchanged, delta=%.2f" % de,
       abs(mean(mm(mm(Vb, rho), dag(Vb)), mm(mm(Vb, Pj[1]), dag(Vb))).real - p1) < 1e-9)
    # an active rotation of one factor only, the observable kept, does change it
    U1x = expm(sc(-0.9j, gens[0][2]))
    ok("E15 an active rotation of one factor relative to the common apparatus changes the weight, delta=%.2f" % de,
       abs(mean(mm(mm(U1x, rho), dag(U1x)), Pj[1]).real - math.sin((de + 0.9) / 2) ** 2) < 1e-9)
ok("E15 total ladder operators annihilate the singlet",
   max(abs(sum(add(JB[0], sc(1j, JB[1]))[i][j] * S_[j] for j in range(4))) for i in range(4)) < 1e-12)
ok("E15 C at delta = 0, pi/2, pi is 0, 1, 2", [round(1 - math.cos(x), 12) for x in (0, math.pi / 2, math.pi)] == [0.0, 1.0, 2.0])
# the two couplings
for lam in (0.3, math.log(2), 1.0):
    dW = lambda t: -t * math.sinh(2 * lam)
    dR = lambda t: -math.atan(math.tanh(lam) * math.tanh(t))
    h = 1e-3
    for nm, f, val in (("velocity gradient", dW, math.sinh(2 * lam) ** 2), ("polar rotation", dR, math.tanh(lam) ** 2)):
        Cf = lambda t: 1 - math.cos(f(t))
        ok("E15 second derivative of C at t = 0 for the %s coupling, lam=%.2f" % (nm, lam), abs((Cf(h) + Cf(-h) - 2 * Cf(0)) / h ** 2 - val) < 1e-4)
ok("E15 at lambda = log 2 the two predictions are 225/64 and 9/25",
   abs(math.sinh(2 * math.log(2)) ** 2 - 225 / 64) < 1e-12 and abs(math.tanh(math.log(2)) ** 2 - 9 / 25) < 1e-12)


# ================================================================= section 14
def vp(k, p):
    v = 0
    while k % p == 0:
        k //= p
        v += 1
    return v


def Dn(n, u):
    if n == 0:
        return 0.0
    tot = 0.0
    for p in [q for q in range(2, n + 1) if all(q % r for r in range(2, int(q ** 0.5) + 1))]:
        tot += math.log(n) - math.log(sum(p ** (-u * vp(k, p)) for k in range(1, n + 1)))
    return tot


for trial in range(10):
    js = [0, 0.5, 1, 1.5, 2, 2.5]
    w = [random.random() for _ in js]
    w = [x / sum(w) for x in w]
    Af = lambda u: sum(pj * Dn(int(round(2 * j)), u) for pj, j in zip(w, js))
    a_, b_ = sorted(random.uniform(0, 4) for _ in range(2))
    bound = (b_ - a_) * sum(pj * math.lgamma(2 * j + 1) / (2 * j) for pj, j in zip(w, js) if j > 0)
    ok("s14 the bound on increments of the statistic, term by term, trial %d" % trial, -1e-12 <= Af(b_) - Af(a_) <= bound + 1e-12)
    small = 1e-6
    slope = sum(pj * math.lgamma(2 * j + 1) / (2 * j) for pj, j in zip(w, js) if j > 0)
    ok("s14 the bound is attained to first order at small parameter (it is the initial slope), trial %d" % trial,
       abs((Af(small) - Af(0.0)) / (small * slope) - 1) < 1e-4)
    # the chain rule with a calibrated u(lambda) and weights depending on lambda
    wl = lambda l: [x * math.exp(0.3 * i * l) for i, x in enumerate(w)]
    pn = lambda l: [x / sum(wl(l)) for x in wl(l)]
    uf = lambda l: 0.5 + 0.8 * l
    Al = lambda l: sum(pj * Dn(int(round(2 * j)), uf(l)) for pj, j in zip(pn(l), js))
    l0, h = 0.6, 1e-5
    dA = (Al(l0 + h) - Al(l0 - h)) / (2 * h)
    dp = [(a - b) / (2 * h) for a, b in zip(pn(l0 + h), pn(l0 - h))]
    dd = [(Dn(int(round(2 * j)), uf(l0) + h) - Dn(int(round(2 * j)), uf(l0) - h)) / (2 * h) for j in js]
    rhs = sum(a * Dn(int(round(2 * j)), uf(l0)) for a, j in zip(dp, js)) + 0.8 * sum(a * b for a, b in zip(pn(l0), dd))
    ok("s14 the chain rule separates the two effects, trial %d" % trial, abs(dA - rhs) < 1e-6)
for de in (0.4, 1.3, math.pi):
    for u in (0.5, 2.0):
        C = 1 - math.cos(de)
        A = math.sin(de / 2) ** 2 * Dn(2, u)
        ok("s14 for Example 15 the statistic is (C/2) log[2/(1+2^-u)], delta=%.1f u=%.1f" % (de, u), abs(A - C / 2 * math.log(2 / (1 + 2 ** (-u)))) < 1e-12)
# arithmetic monotonicity at fixed lambda gives no monotonicity in the physical scale: weights may fall while u rises
ok("s14 the statistic can fall along the physical scale although each term rises with u",
   0.9 * Dn(2, 1.0) > 0.1 * Dn(2, 3.0))
# the complete calculation
for lam, nm, rate2 in ((math.log(2), "W", 225 / 64), (math.log(2), "R", 9 / 25)):
    f = (lambda t: -t * math.sinh(2 * lam)) if nm == "W" else (lambda t: -math.atan(math.tanh(lam) * math.tanh(t)))
    def Mf(t, f=f):
        """the three-axis mean squared chord at the angle pi, computed from the rotated singlet"""
        U1_ = expm(sc(-1j * f(t), gens[0][2]))
        psi_ = [sum(U1_[i][j] * complex(S_[j]) for j in range(4)) for i in range(4)]
        rho_ = [[psi_[i] * psi_[j].conjugate() for j in range(4)] for i in range(4)]
        return sum(chord2_state(rho_, rot_about(ax, math.pi, JB)) for ax in AXES3) / 3
    h = 1e-3
    d2M = (Mf(h) + Mf(-h) - 2 * Mf(0)) / h ** 2
    ok("complete calculation: second derivative of the mean squared chord is 4/3 of that of C, coupling %s" % nm, abs(d2M - 4 / 3 * rate2) < 1e-4)
    u = 1.7
    Af_ = lambda t: 3 * Mf(t) / 8 * math.log(2 / (1 + 2 ** (-u)))
    d2A = (Af_(h) + Af_(-h) - 2 * Af_(0)) / h ** 2
    ok("complete calculation: second derivative of the statistic is D_2(u)/2 times that of C, coupling %s" % nm, abs(d2A - Dn(2, u) / 2 * rate2) < 1e-4)
ok("complete calculation: 75/16 and 12/25 with ratio 625/64",
   abs(4 / 3 * 225 / 64 - 75 / 16) < 1e-12 and abs(4 / 3 * 9 / 25 - 12 / 25) < 1e-12 and abs((75 / 16) / (12 / 25) - 625 / 64) < 1e-12)
# direct sum against a probability average
for q1, q2, pr, l in ((1, 1, 0.5, 1.0), (2, 3, 0.2, 0.5), (4, 1, 1.0, 2.0), (3, 3, 0.0, 1.0)):
    ok("s14 the value of a direct sum of two shared-label blocks is not their probability average, q=(%d,%d) p=%.1f" % (q1, q2, pr),
       l * math.log(q1 + q2) > pr * l * math.log(q1) + (1 - pr) * l * math.log(q2) + 1e-9)

print("CHECKS PASSED: %d" % N_OK)
