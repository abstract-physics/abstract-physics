"""U29: finite capacity from a cost, without known levels (the study of energy spectra,
section 6).  Standard library only; floating point with a Jacobi eigenvalue routine, exact where said.
"""
import math
import random
from fractions import Fraction as Fr

random.seed(20261233)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def jacobi_eigs(A):
    """Eigenvalues of a real symmetric matrix (cyclic Jacobi rotations)."""
    n = len(A)
    a = [row[:] for row in A]
    for _ in range(100):
        off = sum(a[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-22:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-300:
                    continue
                th = 0.5 * math.atan2(2 * a[p][q], a[q][q] - a[p][p])
                c, s = math.cos(th), math.sin(th)
                for k in range(n):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p], a[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(n):
                    apk, aqk = a[p][k], a[q][k]
                    a[p][k], a[q][k] = c * apk - s * aqk, s * apk + c * aqk
    return sorted(a[i][i] for i in range(n))


def rnd_psd(n, scale):
    G = [[random.gauss(0, 1) for _ in range(n)] for _ in range(n)]
    return [[scale * sum(G[k][i] * G[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def quad(Q, v):
    return sum(v[i] * Q[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))


# ------------------------------------------------------------------ Theorem 2: the rank bound, levels not used to build the cut-off
good, n_used, n_tight = True, 0, 0
for _ in range(60):
    n = random.randint(5, 9)
    w = sorted(random.uniform(1.0, 30.0) for _ in range(n))  # a cost Q = diag(w) + positive part: Q >= 1 and not diagonal
    C = rnd_psd(n, random.uniform(0.0, 0.5))
    Q = [[C[i][j] + (w[i] if i == j else 0.0) for j in range(n)] for i in range(n)]
    eigs = jacobi_eigs(Q)                                    # the levels of Q, used only to count
    for m in range(1, n):
        eps = 1.0 / w[m]                                     # |(1 - P_m) psi|^2 <= Q[psi] / w_m, since Q >= sum w_k psi_k^2
        for _ in range(5):                                   # the hypothesis itself, on random vectors
            v = [random.gauss(0, 1) for _ in range(n)]
            good &= sum(x * x for x in v[m:]) <= eps * quad(Q, v) + 1e-9
        for c in (0.5 * w[m], 0.9 * w[m], 0.999 * w[m]):     # every c with eps c < 1
            count = sum(1 for e in eigs if e <= c)
            good &= count <= m
            n_used += 1
            n_tight += count == m
ok("60 random costs Q = diag(w) + a positive part in dimensions 5 to 9, with the coordinate cut-offs: the part outside the first m coordinates is at most Q/w_m on random vectors, and the number of levels of Q up to c is at most m whenever c/w_m < 1 (%d cases; the bound is attained in %d)" % (n_used, n_tight),
   good and n_tight > 50)

# the counting step by itself: a cut-off that is one to one on the low subspace
good = True
for _ in range(40):
    n = random.randint(4, 7)
    Q = rnd_psd(n, 1.0)
    Q = [[Q[i][j] + (1.0 if i == j else 0.0) for j in range(n)] for i in range(n)]
    eigs = jacobi_eigs(Q)
    m = random.randint(1, n - 1)
    # the best constant for the coordinate cut-off: eps = sup |(1-P)psi|^2 / Q[psi] = largest eigenvalue of the lower block of Q^-1
    # computed through the Schur complement: 1 / (smallest eigenvalue of the Schur complement of the upper block)
    A = [row[:m] for row in Q[:m]]
    B = [row[m:] for row in Q[:m]]
    D = [row[m:] for row in Q[m:]]
    # solve A X = B by Gaussian elimination
    aug = [A[i][:] + B[i][:] for i in range(m)]
    for c in range(m):
        piv = max(range(c, m), key=lambda r: abs(aug[r][c]))
        aug[c], aug[piv] = aug[piv], aug[c]
        aug[c] = [x / aug[c][c] for x in aug[c]]
        for r in range(m):
            if r != c:
                aug[r] = [x - aug[r][c] * y for x, y in zip(aug[r], aug[c])]
    X = [row[m:] for row in aug]
    S = [[D[i][j] - sum(B[k][i] * X[k][j] for k in range(m)) for j in range(n - m)] for i in range(n - m)]
    eps = 1.0 / jacobi_eigs(S)[0]
    for c in (0.5 / eps, 0.99 / eps):
        good &= sum(1 for e in eigs if e <= c) <= m
ok("40 random costs with the best constant of a coordinate cut-off (from a Schur complement): the count of levels up to c is at most the rank of the cut-off whenever eps c < 1", good)

# ------------------------------------------------------------------ the corollary for weights, and its condition
good = True
for _ in range(200):                                         # non-negative low weights: the tail is at most Q / W
    n, m = 8, random.randint(1, 6)
    w = [random.uniform(0.0, 2.0) for _ in range(m)] + [random.uniform(5.0, 9.0) for _ in range(n - m)]
    W = min(w[m:])
    psi = [random.gauss(0, 1) for _ in range(n)]
    Qv = sum(wk * x * x for wk, x in zip(w, psi)) + random.uniform(0, 1)
    good &= sum(x * x for x in psi[m:]) <= Qv / W + 1e-12
ok("200 random cases with non-negative costs of the low weights: the part of a vector outside the low weights is at most its cost over the least high cost", good)
r52, r25 = math.sqrt(5 / 2), math.sqrt(2 / 5)
Qc = lambda x, y: -x * x + 10 * y * y + (r52 * x + y) ** 2    # dominates -x^2 + 10 y^2, and is at least x^2 + y^2
xs, ys = -r25, 1.0
good = abs(Qc(xs, ys) - 48 / 5) < 1e-12 and ys * ys > Qc(xs, ys) / 10
for _ in range(2000):
    x, y = random.gauss(0, 1), random.gauss(0, 1)
    good &= Qc(x, y) >= x * x + y * y - 1e-12 and Qc(x, y) >= -x * x + 10 * y * y - 1e-12
    good &= y * y <= (1 + 1) * Qc(x, y) / 10 + 1e-12         # the constant (1 + c)/W with c = 1
ok("where a low cost is negative the constant 1/W fails: the cost -x^2 + 10 y^2 + (sqrt(5/2) x + y)^2 is at least x^2 + y^2 and at least -x^2 + 10 y^2 on 2000 random vectors, yet at (-sqrt(2/5), 1) it is 48/5 while ten times the part of weight one is 10; with the constant (1 + c)/W, c = 1 the bound on the low costs, the tail bound holds on all of them", good)

# the theory's count with its own threshold, whatever the sign of the low costs: a vector cut off to nought has
# cost at least W |psi|^2, so the number of levels of Q up to c is at most the rank for every c < W
good, n_cases, n_neg = True, 0, 0
for _ in range(150):
    n = random.randint(5, 8)
    m = random.randint(1, n - 2)
    w = [random.uniform(-6.0, 2.0) for _ in range(m)] + [random.uniform(8.0, 15.0) for _ in range(n - m)]
    C = rnd_psd(n, random.uniform(0.0, 0.4))
    Q = [[C[i][j] + (w[i] if i == j else 0.0) for j in range(n)] for i in range(n)]
    eigs = jacobi_eigs(Q)
    W = min(w[m:])
    for cc in (0.3 * W, 0.8 * W, 0.99 * W):
        good &= sum(1 for e in eigs if e <= cc) <= m
        n_cases += 1
    n_neg += min(w[:m]) < 0
ok("150 random costs with low costs between -6 and 2 (negative in %d) and a coupling: the number of levels up to c is at most the rank of the cut-off for every c below the least high cost (%d cases) - the count holds with the threshold itself, without a condition on the low costs" % (n_neg, n_cases),
   good and n_neg > 100)

# ------------------------------------------------------------------ the quadratic cost alpha N^2 and the bounded response
alpha = 0.7
dims = {k: random.randint(1, 3) for k in range(-40, 41)}
good = True
for E in (0.0, 0.5, 3.0, 20.0, 150.0):
    count = sum(d for k, d in dims.items() if alpha * k * k <= E)        # the levels of alpha N^2 up to E
    for m in range(0, 40):
        Wm = alpha * (m + 1) ** 2 + 1.0                      # least cost Q = q + 1 outside |k| <= m
        dm = sum(d for k, d in dims.items() if abs(k) <= m)
        if (E + 1.0) / Wm < 1:
            good &= count <= dm
# the same with a coupling between neighbouring weights that is relatively bounded (statement 4): one state per weight
nw = 21
ks = list(range(-10, 11))
Qc = [[0.0] * nw for _ in range(nw)]
for i, k in enumerate(ks):
    Qc[i][i] = alpha * k * k + 1.0
for i in range(nw - 1):
    cpl = 0.3 * math.sqrt(Qc[i][i] * Qc[i + 1][i + 1]) * random.uniform(-1, 1)      # |off-diagonal| below the geometric mean
    Qc[i][i + 1] = Qc[i + 1][i] = cpl
eigc = jacobi_eigs(Qc)
good_c = True
for m in range(0, 9):                                        # a vector with no part on |k| <= m has cost at least 0.4 times alpha (m+1)^2 + 1
    Wm = 0.4 * (alpha * (m + 1) ** 2 + 1.0)
    for cc in (0.5 * Wm, 0.99 * Wm):
        good_c &= sum(1 for e in eigc if e <= cc) <= 2 * m + 1
ok("the quadratic cost alpha N^2 with random multiplicities on the weights -40..40: for five energies the number of levels up to E is at most the dimension of the weights |k| <= m whenever (E + 1)/(alpha (m+1)^2 + 1) < 1 (a diagonal case: arithmetic); and with a coupling of neighbouring weights of relative size 0.3 the count stays at most 2m + 1 below 0.4 times the threshold", good and good_c)
counts = [sum(1 for k in range(-K, K + 1) if k * k / (1 + k * k) < 1.0) for K in (10, 100, 1000)]
# with the cost Q = N^2/(1 + N^2) + 1 <= 2 the best constant of the cut-off to |k| <= m is 1 / (least cost outside) >= 1/2
eps_m = [1.0 / min(k * k / (1 + k * k) + 1.0 for k in range(m + 1, m + 50)) for m in (0, 5, 50, 500)]
ok("the bounded response N^2/(1 + N^2) as a control: the number of its levels below one grows with the truncation (%d, %d, %d for weights up to 10, 100, 1000), and the constant of the cut-off to |k| <= m stays at %.4f, %.4f, %.4f, %.4f for m = 0, 5, 50, 500, never below one half: the constants do not tend to nought" % (tuple(counts) + tuple(eps_m)),
   counts == [21, 201, 2001] and all(e >= 0.5 for e in eps_m) and eps_m[0] > eps_m[-1])

# ------------------------------------------------------------------ stability under a relatively bounded change of the form
good, n_cases, n_noncomm = True, 0, 0
for _ in range(40):
    n = random.randint(5, 8)
    q0 = rnd_psd(n, 1.0)
    a, b0 = random.uniform(0.1, 0.8), random.uniform(0.0, 2.0)
    # a symmetric v with |v| <= a q0 + b0: take v = a' (R^t q0 R restricted) built as t * (a q0 + b0) with |t| <= 1 in a rotated basis
    base = [[a * q0[i][j] + (b0 if i == j else 0.0) for j in range(n)] for i in range(n)]
    # v = L^t T L with base = L^t L (Cholesky) and T symmetric of norm at most one: then |v[x]| <= base[x],
    # and v does not commute with q0 (off-diagonal correlations are allowed)
    Lc = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            sm = base[i][j] - sum(Lc[i][k] * Lc[j][k] for k in range(j))
            Lc[i][j] = math.sqrt(sm) if i == j else sm / Lc[j][j]
    Lt = [[Lc[j][i] for j in range(n)] for i in range(n)]    # base = Lc Lc^t = Lt^t Lt
    T = [[random.gauss(0, 1) for _ in range(n)] for _ in range(n)]
    T = [[(T[i][j] + T[j][i]) / 2 for j in range(n)] for i in range(n)]
    eT = jacobi_eigs(T)
    nT = max(abs(eT[0]), abs(eT[-1]))
    T = [[x / nT for x in row] for row in T]
    TL = [[sum(T[i][k] * Lt[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    v = [[sum(Lt[k][i] * TL[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    comm = max(abs(sum(q0[i][k] * v[k][j] - v[i][k] * q0[k][j] for k in range(n))) for i in range(n) for j in range(n))
    n_noncomm += comm > 1e-6
    q = [[q0[i][j] + v[i][j] for j in range(n)] for i in range(n)]
    e0, e1 = jacobi_eigs(q0), jacobi_eigs(q)
    for E in (0.5, 2.0, 6.0):
        # q >= (1 - a) q0 - b0, so levels of q up to E are at most the levels of q0 up to (E + b0)/(1 - a)
        good &= sum(1 for e in e1 if e <= E) <= sum(1 for e in e0 if e <= (E + b0) / (1 - a) + 1e-9)
        n_cases += 1
    for _ in range(5):
        x = [random.gauss(0, 1) for _ in range(n)]
        nx = sum(y * y for y in x)
        good &= (1 - a) * quad(q0, x) - b0 * nx - 1e-9 <= quad(q, x) <= (1 + a) * quad(q0, x) + b0 * nx + 1e-9
ok("40 random forms q0 with a change v, |v| <= a q0 + b0, a < 1, not commuting with q0 (in %d of 40): the two form norms bound each other with the constants 1 - a, 1 + a, b0, and the number of levels of q0 + v up to E is at most that of q0 up to (E + b0)/(1 - a) (%d cases)" % (n_noncomm, n_cases), good and n_noncomm >= 38)

print("CHECKS PASSED: %d" % N_OK)
