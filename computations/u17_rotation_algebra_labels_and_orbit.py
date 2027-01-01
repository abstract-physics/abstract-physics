"""U17: the rotation algebra, its discrete labels, its continuous responses,
and the rotation orbit as a placement.

Checks for the study of abstract rotation (sections 2, 4, 5) and for
the results R2 and R3 of its audit.  Standard library only.
Exact rational arithmetic where the statement is rational; floating point with a
stated tolerance otherwise.  Every check prints one line; the last line is the count.
"""
import cmath
import math
import random
from fractions import Fraction as Fr

random.seed(20261223)
N_OK = 0
TOL = 1e-9


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ---------------------------------------------------------------- matrices
def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def add(A, B, c=1):
    return [[A[i][j] + c * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def sc(c, A):
    return [[c * x for x in r] for r in A]


def tr(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def dag(A):
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def eye(n, one=1):
    return [[one if i == j else 0 * one for j in range(n)] for i in range(n)]


def com(A, B):
    return add(mm(A, B), mm(B, A), -1)


def maxabs(A):
    return max(abs(x) for r in A for x in r)


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def rnd_q(n, m=None):
    m = n if m is None else m
    return [[Fr(random.randint(-6, 6), random.randint(1, 5)) for _ in range(m)] for _ in range(n)]


def skew_of(w):
    return [[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]]


# =============================================================== section 2
# Generation relations, exact, for a frame with a formal derivative given by the
# product rule: DF = X F, so D(F^T F) = F^T (X^T + X) F and D^2 F = (DX + X^2) F.
for trial in range(20):
    F, X, DX = rnd_q(3), rnd_q(3), rnd_q(3)
    DF = mm(X, F)
    lhs = add(mm(tr(DF), F), mm(tr(F), DF))
    ok("s2 metric rate %d" % trial, lhs == mm(tr(F), mm(add(tr(X), X), F)))
    D2F = add(mm(DX, F), mm(X, DF))
    ok("s2 second derivative %d" % trial, D2F == mm(add(DX, mm(X, X)), F))

# Proposition 2: with S = 0, K = DW + W^2 has skew part DW and symmetric part W^2;
# W v = omega x v gives W^2 = omega omega^T - |omega|^2 I, with eigenvalues 0, -|w|^2, -|w|^2.
for trial in range(20):
    w = [Fr(random.randint(-7, 7), random.randint(1, 4)) for _ in range(3)]
    dw = [Fr(random.randint(-7, 7), random.randint(1, 4)) for _ in range(3)]
    W, DW = skew_of(w), skew_of(dw)
    W2 = mm(W, W)
    n2 = sum(x * x for x in w)
    ok("P2 square of the skew part %d" % trial,
       W2 == [[w[i] * w[j] - (n2 if i == j else 0) for j in range(3)] for i in range(3)])
    K = add(DW, W2)
    ok("P2 skew part of the source %d" % trial, sc(Fr(1, 2), add(K, tr(K), -1)) == DW)
    ok("P2 symmetric part of the source %d" % trial, sc(Fr(1, 2), add(K, tr(K))) == W2)
    ok("P2 eigenvalue nought on the axis %d" % trial, [sum(W2[i][j] * w[j] for j in range(3)) for i in range(3)] == [0, 0, 0])
    v = [w[1], -w[0], 0] if (w[0], w[1]) != (0, 0) else [1, 0, 0]
    ok("P2 eigenvalue minus the square across the axis %d" % trial,
       [sum(W2[i][j] * v[j] for j in range(3)) for i in range(3)] == [-n2 * x for x in v])
    ok("P2 trace %d" % trial, trace(W2) == -2 * n2)
# a scalar source allows only rest: omega omega^T - |omega|^2 I = k I forces omega = 0
for trial in range(10):
    w = [Fr(random.randint(1, 7)), Fr(random.randint(-7, 7)), Fr(random.randint(-7, 7))]
    W2 = mm(skew_of(w), skew_of(w))
    ok("P2 a nonzero turning has no scalar square %d" % trial, not all(W2[i][j] == (W2[0][0] if i == j else 0) for i in range(3) for j in range(3)))

# polar decomposition: X = DF F^-1 with F = R U; skew part W = DR R^T + R skew(DU U^-1) R^T
def rot(axis, ang):
    n = math.sqrt(sum(a * a for a in axis))
    a = [x / n for x in axis]
    K_ = skew_of(a)
    return add(add(eye(3, 1.0), sc(math.sin(ang), K_)), sc(1 - math.cos(ang), mm(K_, K_)))


def inv3(M):
    a, b, c, d, e, f, g, h, i = [x for r in M for x in r]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    return [[(e * i - f * h) / det, (c * h - b * i) / det, (b * f - c * e) / det],
            [(f * g - d * i) / det, (a * i - c * g) / det, (c * d - a * f) / det],
            [(d * h - e * g) / det, (b * g - a * h) / det, (a * e - b * d) / det]]


for trial in range(10):
    ax = [random.uniform(-1, 1) for _ in range(3)]
    dax = [random.uniform(-1, 1) for _ in range(3)]
    U0 = [[random.uniform(-.3, .3) for _ in range(3)] for _ in range(3)]
    U0 = add(add(U0, tr(U0)), sc(3.0, eye(3, 1.0)))            # symmetric positive
    U1 = [[random.uniform(-.5, .5) for _ in range(3)] for _ in range(3)]
    U1 = add(U1, tr(U1))                                       # symmetric rate
    R = lambda t: mm(rot(ax, 0.7 + t), rot(dax, 0.4 * t))
    U = lambda t: add(U0, sc(t, U1))
    Ff = lambda t: mm(R(t), U(t))
    h = 1e-5
    dF = sc(1 / (2 * h), add(Ff(h), Ff(-h), -1))
    dR = sc(1 / (2 * h), add(R(h), R(-h), -1))
    Xf = mm(dF, inv3(Ff(0)))
    Wf = sc(0.5, add(Xf, tr(Xf), -1))
    A = mm(U1, inv3(U0))
    rhs = add(mm(dR, tr(R(0))), mm(R(0), mm(sc(0.5, add(A, tr(A), -1)), tr(R(0)))))
    ok("s2 the two rotation rates under the polar decomposition %d" % trial, maxabs(add(Wf, rhs, -1)) < 1e-6)
    gap = mm(R(0), mm(sc(0.5, add(A, tr(A), -1)), tr(R(0))))
    comm = com(U0, U1)
    ok("s2 generic stretch and rate do not commute and the two rates differ %d" % trial,
       maxabs(gap) > 1e-6 and maxabs(comm) > 1e-6)
    # the commuting case: a rate that is a polynomial in the stretch gives no gap
    U1c = add(mm(U0, U0), sc(-2.0, U0))
    Ac = mm(U1c, inv3(U0))
    gapc = mm(R(0), mm(sc(0.5, add(Ac, tr(Ac), -1)), tr(R(0))))
    ok("s2 commuting stretch and rate: the two rates agree %d" % trial, maxabs(com(U0, U1c)) < 1e-9 and maxabs(gapc) < 1e-9)
    # the closed form of the gap: (1/2) U^-1 [U, DU] U^-1
    Ui = inv3(U0)
    ok("s2 the gap is (1/2) U^-1 [U, DU] U^-1 %d" % trial,
       maxabs(add(sc(0.5, add(A, tr(A), -1)), sc(0.5, mm(Ui, mm(comm, Ui))), -1)) < 1e-9)

# =============================================================== section 4
# W_i v = e_i x v: [W1, W2] = W3 and cyclic, over the rationals.
Wm = [skew_of([1, 0, 0]), skew_of([0, 1, 0]), skew_of([0, 0, 1])]
for i in range(3):
    j, k = (i + 1) % 3, (i + 2) % 3
    ok("s4 bracket of the turnings %d" % i, com(Wm[i], Wm[j]) == Wm[k])
for trial in range(10):
    a = [Fr(random.randint(-5, 5)) for _ in range(3)]
    b = [Fr(random.randint(-5, 5)) for _ in range(3)]
    cr = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    ok("s4 bracket of two turnings is the turning of the cross product %d" % trial,
       com(skew_of(a), skew_of(b)) == skew_of(cr))


# The ladder on the lattice of monomials (integer matrices): E b_k = k b_{k-1},
# F b_k = (n-k) b_{k+1}, H b_k = (n-2k) b_k.  J3 = H/2, J+ = E, J- = F.
def ladder_int(n):
    d = n + 1
    E = [[Fr(j) if i == j - 1 else Fr(0) for j in range(d)] for i in range(d)]
    Fm = [[Fr(n - j) if i == j + 1 else Fr(0) for j in range(d)] for i in range(d)]
    H = [[Fr(n - 2 * j) if i == j else Fr(0) for j in range(d)] for i in range(d)]
    return E, Fm, H


for n in range(0, 13):
    E, Fm, H = ladder_int(n)
    d = n + 1
    ok("T4 [H,E] = 2E, n=%d" % n, com(H, E) == sc(2, E))
    ok("T4 [H,F] = -2F, n=%d" % n, com(H, Fm) == sc(-2, Fm))
    ok("T4 [E,F] = H, n=%d" % n, com(E, Fm) == H)
    J3 = sc(Fr(1, 2), H)
    cas = add(mm(Fm, E), mm(J3, add(J3, eye(d, Fr(1)))))
    s = Fr(n, 2)
    ok("T4 quadratic invariant s(s+1), n=%d" % n, cas == sc(s * (s + 1), eye(d, Fr(1))))
    ok("T4 the weights add to nought, n=%d" % n, trace(H) == 0)
    # ladder relations of the theory on v_k = F^k v_0: J+ v_k = k(2s-k+1) v_{k-1}
    v = [[Fr(1)] + [Fr(0)] * n]
    v = tr(v)
    good = True
    for k in range(0, n + 1):
        Jp = mm(E, v)
        if k == 0:
            good &= all(x[0] == 0 for x in Jp)
        else:
            good &= Jp == sc(k * (n - k + 1), vprev)
        good &= mm(J3, v) == sc(s - k, v)
        vprev, v = v, mm(Fm, v)
    good &= all(x[0] == 0 for x in v)                       # v_{n+1} = 0
    ok("T4 ladder: weights, raising coefficients, termination, n=%d" % n, good)
    # sum of the squares of the weights
    ok("T4 sum of squared weights d s(s+1)/3, n=%d" % n,
       sum((s - k) ** 2 for k in range(d)) == d * s * (s + 1) / 3)


def rank_c(rows, tol=1e-9):
    M = [r[:] for r in rows]
    rk, col, ncol = 0, 0, len(M[0])
    while rk < len(M) and col < ncol:
        piv = max(range(rk, len(M)), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < tol:
            col += 1
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][col]
        M[rk] = [x / pv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and abs(M[r][col]) > tol:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
        col += 1
    return rk


# the orthonormal form: lowering coefficients sqrt((k+1)(n-k)); norm identity and brackets
def spin(n):
    d = n + 1
    s = n / 2.0
    Jm = [[math.sqrt((j + 1) * (n - j)) if i == j + 1 else 0.0 for j in range(d)] for i in range(d)]
    Jp = tr(Jm)
    J3 = [[s - j if i == j else 0.0 for j in range(d)] for i in range(d)]
    J1 = sc(0.5, add(Jp, Jm))
    J2 = sc(-0.5j, add(Jp, Jm, -1))
    return [[complex(x) for x in r] for r in J1], J2, [[complex(x) for x in r] for r in J3]


for n in range(0, 11):
    J1, J2, J3 = spin(n)
    d = n + 1
    s = n / 2.0
    ok("Q self-adjoint, n=%d" % n, all(maxabs(add(J, dag(J), -1)) < TOL for J in (J1, J2, J3)))
    ok("Q [J1,J2] = i J3 and cyclic, n=%d" % n,
       maxabs(add(com(J1, J2), sc(1j, J3), -1)) < TOL and maxabs(add(com(J2, J3), sc(1j, J1), -1)) < TOL
       and maxabs(add(com(J3, J1), sc(1j, J2), -1)) < TOL)
    cas = add(add(mm(J1, J1), mm(J2, J2)), mm(J3, J3))
    ok("Q sum of squares s(s+1), n=%d" % n, maxabs(add(cas, sc(s * (s + 1), eye(d, 1.0 + 0j)), -1)) < TOL)
    Jmn = add(J1, sc(-1j, J2))
    v = [[1.0 + 0j]] + [[0j] for _ in range(n)]
    good = True
    for k in range(d):
        nv = sum(abs(x[0]) ** 2 for x in v)
        v2 = mm(Jmn, v)
        nv2 = sum(abs(x[0]) ** 2 for x in v2)
        good &= abs(nv2 - (k + 1) * (2 * s - k) * nv) < 1e-7 * (1 + nv)
        v = v2
    ok("Q norm identity: the squared norms of the lowered vectors, n=%d" % n, good)
    # irreducibility: only scalars commute with J3 and J+ (J3 has distinct weights, the ladder joins them)
    # irreducibility: the matrices commuting with J3 and with the raising and lowering operators are the
    # scalars only (the space of solutions of the linear equations has dimension one)
    Jp = add(J1, sc(1j, J2))
    rows = []
    for G in (J3, Jp, add(J1, sc(-1j, J2))):
        for i in range(d):
            for j in range(d):
                row = [0j] * (d * d)
                for m in range(d):
                    row[m * d + j] += G[i][m]          # (G X)_{ij}
                    row[i * d + m] -= G[m][j]          # (X G)_{ij}
                rows.append(row)
    ok("Q irreducible: the commutant has dimension one, n=%d" % n, d * d - rank_c(rows) == 1)



# =============================================================== section 5
def expm(A, terms=60):
    d = len(A)
    nrm = maxabs(A) * d
    k = max(0, int(math.ceil(math.log2(nrm + 1))) + 2)
    B = sc(1.0 / 2 ** k, A)
    S = eye(d, 1.0 + 0j)
    T = eye(d, 1.0 + 0j)
    for i in range(1, terms):
        T = sc(1.0 / i, mm(T, B))
        S = add(S, T)
    for _ in range(k):
        S = mm(S, S)
    return S


def f_s(n, th):
    s = n / 2.0
    return sum(cmath.exp(-1j * (s - k) * th) for k in range(n + 1)) / (n + 1)


for n in range(0, 11):
    J1, J2, J3 = spin(n)
    d = n + 1
    s = n / 2.0
    for th in (0.37, 1.9, 4.4):
        U = expm(sc(-1j * th, J3))
        ok("T5 trace response about the third axis, n=%d th=%.2f" % (n, th), abs(trace(U) / d - f_s(n, th)) < 1e-8)
        ok("T5 unitary, n=%d th=%.2f" % (n, th), maxabs(add(mm(dag(U), U), eye(d, 1.0 + 0j), -1)) < 1e-8)
    # exactly: -f''(0) is the mean of the squared weights
    ok("T5 -3 f''(0) = s(s+1) exactly, n=%d" % n,
       3 * sum((Fr(n, 2) - k) ** 2 for k in range(d)) / d == Fr(n, 2) * (Fr(n, 2) + 1))
    h = 1e-4
    f2 = (f_s(n, h) + f_s(n, -h) - 2 * f_s(n, 0)) / h ** 2
    ok("T5 -3 f''(0) = s(s+1) by differences, n=%d" % n, abs(-3 * f2.real - s * (s + 1)) < 1e-5 * (1 + s ** 4))
    ok("T5 inversion of the measured second derivative gives the label, n=%d" % n,
       abs((math.sqrt(1 - 12 * f2.real) - 1) / 2 - s) < 1e-4 * (1 + s ** 3))
    U = expm(sc(-2j * math.pi, J3))
    ok("T5 full turn (-1)^n, n=%d" % n, maxabs(add(U, sc((-1) ** n, eye(d, 1.0 + 0j)), -1)) < 1e-7)
    U = expm(sc(-4j * math.pi, J3))
    ok("T5 two full turns, n=%d" % n, maxabs(add(U, eye(d, 1.0 + 0j), -1)) < 1e-6)
ok("T5 the two named responses", abs(f_s(1, 0.9) - math.cos(0.45)) < TOL and abs(f_s(2, 0.9) - (1 + 2 * math.cos(0.9)) / 3) < TOL)
# a mixture gives only a weighted mean of s(s+1)
w1, w2 = 0.3, 0.7
mixed = w1 * (0.5 * 1.5) + w2 * (1 * 2)
h = 1e-3
g = lambda t: w1 * f_s(1, t) + w2 * f_s(2, t)
ok("T5 a mixture of sectors gives the weighted mean", abs(-3 * ((g(h) + g(-h) - 2 * g(0)) / h ** 2).real - mixed) < 1e-5)
# the response depends on the angle only, for any axis
for n in (1, 2, 3, 4):
    J1, J2, J3 = spin(n)
    for trial in range(3):
        ax = [random.uniform(-1, 1) for _ in range(3)]
        nn = math.sqrt(sum(a * a for a in ax))
        ax = [a / nn for a in ax]
        th = random.uniform(0.2, 5.5)
        G = add(add(sc(ax[0], J1), sc(ax[1], J2)), sc(ax[2], J3))
        U = expm(sc(-1j * th, G))
        ok("T5 the trace depends on the angle only, n=%d trial %d" % (n, trial), abs(trace(U) / (n + 1) - f_s(n, th)) < 1e-8)


# quaternions: q v q^-1 is the rotation through theta about u; kernel {+1, -1}; map to SU(2)
def qmul(p, q):
    a, b, c, d = p
    e, f, g, h_ = q
    return (a * e - b * f - c * g - d * h_, a * f + b * e + c * h_ - d * g, a * g - b * h_ + c * e + d * f, a * h_ + b * g - c * f + d * e)


def qrot(q, v):
    qc = (q[0], -q[1], -q[2], -q[3])
    r = qmul(qmul(q, (0.0,) + tuple(v)), qc)
    return r[1:]


def su2(q):
    z, w = complex(q[0], q[1]), complex(q[2], q[3])
    return [[z, w], [-w.conjugate(), z.conjugate()]]


for trial in range(12):
    ax = [random.uniform(-1, 1) for _ in range(3)]
    nn = math.sqrt(sum(a * a for a in ax))
    u = [a / nn for a in ax]
    th = random.uniform(0.1, 6.0)
    q = (math.cos(th / 2),) + tuple(math.sin(th / 2) * a for a in u)
    v = [random.uniform(-1, 1) for _ in range(3)]
    Rv = [sum(rot(u, th)[i][j] * v[j] for j in range(3)) for i in range(3)]
    ok("T5 quaternion conjugation is the rotation %d" % trial, max(abs(a - b) for a, b in zip(qrot(q, v), Rv)) < 1e-9)
    mq = tuple(-x for x in q)
    ok("T5 q and -q give the same rotation %d" % trial, max(abs(a - b) for a, b in zip(qrot(q, v), qrot(mq, v))) < 1e-12)
    p = (math.cos(0.4), math.sin(0.4) * 0.6, 0.0, math.sin(0.4) * 0.8)
    A, B, AB = su2(p), su2(q), su2(qmul(p, q))
    ok("T5 the map to two-by-two matrices is multiplicative %d" % trial, maxabs(add(mm(A, B), AB, -1)) < 1e-12)
    ok("T5 image unitary of determinant one %d" % trial,
       maxabs(add(mm(dag(B), B), eye(2, 1.0 + 0j), -1)) < 1e-12 and abs(B[0][0] * B[1][1] - B[0][1] * B[1][0] - 1) < 1e-12)

# the kernel is no larger: a unit quaternion that is not real moves some vector
for trial in range(8):
    th = random.uniform(0.3, 6.0)
    ax = [random.uniform(-1, 1) for _ in range(3)]
    nn = math.sqrt(sum(a * a for a in ax))
    q = (math.cos(th / 2),) + tuple(math.sin(th / 2) * a / nn for a in ax)
    moved = max(max(abs(a - b) for a, b in zip(qrot(q, e), e)) for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1]))
    ok("T5 a quaternion other than +1, -1 moves a vector %d" % trial, (moved > 1e-9) == (abs(abs(q[0]) - 1) > 1e-12))


# the same path in both: the turning of the generators under U is the rotation of the frame, and it
# multiplies in the same order under concatenation
def induced_rotation(U, Js):
    d_ = len(U)
    c = d_ * (d_ - 1) * (d_ + 1) / 12.0                    # Tr(J_i J_j) = c delta_ij
    return [[(trace(mm(mm(dag(U), Js[i]), mm(U, Js[j]))).real) / c for j in range(3)] for i in range(3)]


for n in (1, 2, 3, 5):
    Js = spin(n)
    for trial in range(3):
        wa = [random.uniform(-1, 1) for _ in range(3)]
        wb = [random.uniform(-1, 1) for _ in range(3)]
        na, nb = math.sqrt(sum(x * x for x in wa)), math.sqrt(sum(x * x for x in wb))
        Ua = expm(add(add(sc(-1j * wa[0], Js[0]), sc(-1j * wa[1], Js[1])), sc(-1j * wa[2], Js[2])))
        Ub = expm(add(add(sc(-1j * wb[0], Js[0]), sc(-1j * wb[1], Js[1])), sc(-1j * wb[2], Js[2])))
        Ra, Rb = rot(wa, na), rot(wb, nb)
        ok("T5 the path of the inner action carries the rotation of the frame, n=%d trial %d" % (n, trial),
           maxabs(add(induced_rotation(Ua, Js), Ra, -1)) < 1e-7)
        ok("T5 concatenation multiplies in the same order in both, n=%d trial %d" % (n, trial),
           maxabs(add(induced_rotation(mm(Ua, Ub), Js), mm(Ra, Rb), -1)) < 1e-7)

# rigid body: relative velocity W (x - c) for x = c + R xi
for trial in range(5):
    w = [random.uniform(-1, 1) for _ in range(3)]
    xi = [random.uniform(-1, 1) for _ in range(3)]
    R0 = rot([0.3, -0.5, 0.8], 0.9)
    nw = math.sqrt(sum(a * a for a in w))
    h = 1e-6
    Rp = mm(rot(w, nw * h), R0)
    Rm = mm(rot(w, -nw * h), R0)
    vel = [sum((Rp[i][j] - Rm[i][j]) * xi[j] for j in range(3)) / (2 * h) for i in range(3)]
    rel = [sum(R0[i][j] * xi[j] for j in range(3)) for i in range(3)]
    Wrel = [sum(skew_of(w)[i][j] * rel[j] for j in range(3)) for i in range(3)]
    ok("s5 rigid body: relative velocity %d" % trial, max(abs(a - b) for a, b in zip(vel, Wrel)) < 1e-6)

# =============================================================== R2 of the audit
# The algebra of d x d complex matrices as a real Hilbert space with <A,B> = Re Tr(A^dagger B)/d.
def hs(A, B):
    return trace(mm(dag(A), B)).real / len(A)


def chord2(A, B):
    D = add(A, B, -1)
    return hs(D, D)


for n in range(1, 11):
    J1, J2, J3 = spin(n)
    d = n + 1
    s = n / 2.0
    I = eye(d, 1.0 + 0j)
    for th in (0.21, 1.3, 2.9, 5.0):
        U = expm(sc(-1j * th, J3))
        b2 = chord2(I, U)
        ok("R2 chord: 2 - 2 Re Tr U / d, n=%d th=%.2f" % (n, th), abs(b2 - (2 - 2 * trace(U).real / d)) < 1e-9)
        ok("R2 chord: (4/d) sum sin^2(m th/2), n=%d th=%.2f" % (n, th),
           abs(b2 - 4.0 / d * sum(math.sin((s - k) * th / 2) ** 2 for k in range(d))) < 1e-9)
        ok("R2 chord: 2 - 2 Re f_s, n=%d th=%.2f" % (n, th), abs(b2 - (2 - 2 * f_s(n, th).real)) < 1e-9)
    th = 1e-4
    b2 = 4.0 / d * sum(math.sin((s - k) * th / 2) ** 2 for k in range(d))
    lim = b2 / th ** 2
    ok("R2 small-angle limit s(s+1)/3, n=%d" % n, abs(lim - s * (s + 1) / 3) < 1e-6 * (1 + s ** 4))
    ok("R2 the label from the measured limit, n=%d" % n, abs((math.sqrt(1 + 12 * lim) - 1) / 2 - s) < 1e-5 * (1 + s ** 3))
    b_full = math.sqrt(max(0.0, 2 - 2 * f_s(n, 2 * math.pi).real))
    ok("R2 full turn: nought for even, two for odd, n=%d" % n, abs(b_full - (0 if n % 2 == 0 else 2)) < 1e-6)
# the trace is real by the symmetry of the weights
ok("R2 the trace is real", all(abs(f_s(n, 1.234).imag) < TOL for n in range(0, 12)))
# the placement is isometric data: the chord depends only on the relative element (invariance on both sides)
J1, J2, J3 = spin(3)
g1, g2, hh = expm(sc(-0.8j, J1)), expm(sc(-1.7j, J2)), expm(sc(-0.33j, J3))
ok("R2 invariance of the chord under left and right translation",
   abs(chord2(mm(hh, g1), mm(hh, g2)) - chord2(g1, g2)) < 1e-9 and abs(chord2(mm(g1, hh), mm(g2, hh)) - chord2(g1, g2)) < 1e-9)
# a distance: the triangle inequality on sampled triples of group elements (a remark added here)
els = [expm(add(add(sc(-1j * random.uniform(-2, 2), J1), sc(-1j * random.uniform(-2, 2), J2)), sc(-1j * random.uniform(-2, 2), J3))) for _ in range(8)]
tri = all(math.sqrt(chord2(a, c)) <= math.sqrt(chord2(a, b)) + math.sqrt(chord2(b, c)) + 1e-12 for a in els for b in els for c in els)
ok("R2 the chord obeys the triangle inequality on sampled elements", tri)
# monotone in the label near nought, not globally: one angle does not identify the label
ok("R2 one angle alone can fail: two labels with equal chord at an angle",
   abs((2 - 2 * f_s(1, 2 * math.pi).real) - (2 - 2 * f_s(3, 2 * math.pi).real)) < 1e-9)


# =============================================================== R3 of the audit
def chord2_multi(a, phi2):
    """a[n] = number of copies of label n/2; angle theta = phi2; returns B^2 on the direct sum."""
    d = sum((n + 1) * a[n] for n in range(len(a)))
    t = sum(a[n] * (n + 1) * f_s(n, phi2).real for n in range(len(a)))
    return 2 - 2 * t / d, d


def recover(a_true, M, noise=None, literal=False):
    """The theory's recovery: the sum is used for 0 <= k <= N only, and b_k = 0 for k > N.
    With literal=True the sum is (wrongly) used for k > N as well: a control.
    noise: one list of M errors of the squared chords (one data set)."""
    N = len(a_true) - 1
    d = sum((n + 1) * a_true[n] for n in range(N + 1))
    data = [chord2_multi(a_true, 2 * (2 * math.pi * r / M))[0] + (noise[r] if noise else 0.0) for r in range(M)]
    b = []
    for k in range(0, N + 3):
        acc = sum((1 - data[r] / 2) * cmath.exp(-1j * k * 2 * math.pi * r / M) for r in range(M))
        b.append(d * acc / M if (k <= N or literal) else 0.0)
    b = [x.real if isinstance(x, complex) else x for x in b]         # real parts, as the theory says
    return [b[n] - b[n + 2] for n in range(N + 1)], b


for trial in range(25):
    N = random.randint(1, 7)
    a_true = [random.randint(0, 3) for _ in range(N + 1)]
    if sum(a_true) == 0:
        a_true[N] = 1
    M = 2 * N + 1 + random.randint(0, 3)
    a_rec, b = recover(a_true, M)
    ok("R3 multiplicities recovered from M > 2N angles, trial %d" % trial, all(abs(x - y) < 1e-7 for x, y in zip(a_rec, a_true)))
    # b_k is the multiplicity of the weight k/2
    mult = [sum(a_true[n] for n in range(k, N + 1, 2)) for k in range(N + 1)]
    ok("R3 b_k counts the multiplicity of a weight, trial %d" % trial, all(abs(b[k] - mult[k]) < 1e-7 for k in range(N + 1)))
# control: the sum used beyond k = N aliases; the theory's condition b_k = 0 for k > N is needed
a_rec, _ = recover([0, 0, 0, 1], 7, literal=True)
ok("R3 control: without b_k = 0 for k > N the example is not recovered", any(abs(x - y) > 1e-3 for x, y in zip(a_rec, [0, 0, 0, 1])))
# without the total dimension only the ratios are determined: one and two copies give the same chord
ok("R3 one copy and two copies of a label have the same squared chord at every angle",
   all(abs(chord2_multi([0, 1], t)[0] - chord2_multi([0, 2], t)[0]) < 1e-12 for t in (0.3, 1.0, 2.2, 5.1)))
# control: with M <= 2N the recovery can fail (aliasing)
a_true = [0, 0, 0, 1]
a_rec, _ = recover(a_true, 6)
ok("R3 control: M = 2N is not enough", any(abs(x - y) > 1e-3 for x, y in zip(a_rec, a_true)))
# the example of dimension four at the angle 2 pi / 3
t = 2 * math.pi / 3
ok("R3 example: normalized traces -1/4 and 1/2", abs(f_s(3, t).real + 0.25) < TOL and abs(f_s(1, t).real - 0.5) < TOL)
ok("R3 example: squared chords 5/2 and 1", abs((2 - 2 * f_s(3, t).real) - 2.5) < TOL and abs((2 - 2 * f_s(1, t).real) - 1.0) < TOL)
a_rec, _ = recover([0, 0, 0, 1], 7)
ok("R3 example: seven samples recover one label 3/2", all(abs(x - y) < 1e-7 for x, y in zip(a_rec, [0, 0, 0, 1])))
a_rec, _ = recover([0, 2, 0, 0], 7)
ok("R3 example: seven samples recover two copies of 1/2", all(abs(x - y) < 1e-7 for x, y in zip(a_rec, [0, 2, 0, 0])))
# error bound: errors at most eps in each B^2 give at most d eps / 2 in each b and d eps in each a
for trial in range(15):
    N = random.randint(1, 5)
    a_true = [random.randint(0, 2) for _ in range(N + 1)]
    a_true[N] = max(1, a_true[N])
    d = sum((n + 1) * a_true[n] for n in range(N + 1))
    eps = 0.4 / d
    Ms = 2 * N + 3
    a_rec, b = recover(a_true, Ms, noise=[random.uniform(-eps, eps) for _ in range(Ms)])
    mult = [sum(a_true[n] for n in range(k, N + 1, 2)) for k in range(N + 1)]
    ok("R3 error bound on b, trial %d" % trial, all(abs(b[k] - mult[k]) <= d * eps / 2 + 1e-9 for k in range(N + 1)))
    ok("R3 error bound on a and exact recovery by rounding, trial %d" % trial,
       all(abs(x - y) <= d * eps + 1e-9 for x, y in zip(a_rec, a_true)) and [round(x) for x in a_rec] == a_true)
# the bound d eps / 2 on b is attained: the same error eps in every squared chord shifts b_0 by d eps / 2
for a_true in ([0, 1], [1, 0, 2], [0, 0, 0, 1]):
    N = len(a_true) - 1
    d = sum((n + 1) * a_true[n] for n in range(N + 1))
    eps = 0.01
    _, b_clean = recover(a_true, 2 * N + 1)
    _, b_shift = recover(a_true, 2 * N + 1, noise=[eps] * (2 * N + 1))
    ok("R3 the bound on b is attained by a constant error, a=%s" % a_true, abs(abs(b_shift[0] - b_clean[0]) - d * eps / 2) < 1e-9)
# dimension alone does not separate the two cases, the orbit does
ok("R3 dimension four in both cases", chord2_multi([0, 0, 0, 1], 1.0)[1] == 4 and chord2_multi([0, 2, 0, 0], 1.0)[1] == 4)

print("CHECKS PASSED: %d" % N_OK)
