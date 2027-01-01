"""P25: the average over time of a direct evolution against the statistical state fixed by the weights
of the conserved labels.  Standard library only; floating point.
"""
import cmath
import math
import random

random.seed(20261223)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def tr_(A):
    return [list(r) for r in zip(*A)]


def dag(A):
    return [[A[j][i].conjugate() if isinstance(A[j][i], complex) else A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def diag(d):
    return [[d[i] if i == j else 0.0 for j in range(len(d))] for i in range(len(d))]


def lin(A, B, a=1.0, b=1.0):
    return [[a * x + b * y for x, y in zip(r, s)] for r, s in zip(A, B)]


def fro(A):
    return math.sqrt(sum(abs(x) ** 2 for r in A for x in r))


def solve_inv(M):
    n = len(M)
    A = [list(map(float, r)) + [1.0 if i == j else 0.0 for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r][c]))
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def rand_orthogonal(n):
    S = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            S[i][j] = random.uniform(-1, 1)
            S[j][i] = -S[i][j]
    I = diag([1.0] * n)
    return mm(lin(I, S, 1, -1), solve_inv(lin(I, S)))


def jacobi_eigenvalues(A, sweeps=60):
    """eigenvalues of a real symmetric matrix"""
    n = len(A)
    A = [r[:] for r in A]
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-18:
                    continue
                th = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
                c, s = math.cos(th), math.sin(th)
                for k in range(n):
                    A[k][p], A[k][q] = c * A[k][p] - s * A[k][q], s * A[k][p] + c * A[k][q]
                for k in range(n):
                    A[p][k], A[q][k] = c * A[p][k] - s * A[q][k], s * A[p][k] + c * A[q][k]
    return [A[i][i] for i in range(n)]


def entropy(rho):
    return -sum(x * math.log(x) for x in jacobi_eigenvalues(rho) if x > 1e-14)


n = 6
V = rand_orthogonal(n)
Vt = tr_(V)
E = [1.0, 1.0, 2.5, 2.5, 2.5, 4.0]                       # sectors of dimension 2, 3, 1
levels = sorted(set(E))
H = mm(mm(V, diag(E)), Vt)
P = {e: mm(mm(V, diag([1.0 if x == e else 0.0 for x in E])), Vt) for e in levels}
M = [[random.uniform(-1, 1) for _ in range(n)] for _ in range(n)]
rho = mm(M, tr_(M))
rho = [[x / trace(rho) for x in r] for r in rho]
ok("the model: an orthogonal change of basis, sectors of dimension 2, 3, 1, a state that is positive with trace one",
   fro(lin(mm(V, Vt), diag([1.0] * n), 1, -1)) < 1e-12 and abs(trace(rho) - 1) < 1e-12 and min(jacobi_eigenvalues(rho)) > -1e-12
   and [round(trace(P[e])) for e in levels] == [2, 3, 1])


def evolve(t):
    U = mm(mm(V, diag([cmath.exp(-1j * e * t) for e in E])), Vt)
    return mm(mm(U, rho), dag(U))


def time_average(T, steps):
    """Simpson's rule on the trajectory of the direct evolution"""
    acc = [[0j] * n for _ in range(n)]
    for k in range(steps + 1):
        wgt = 1 if k in (0, steps) else (4 if k % 2 else 2)
        acc = lin(acc, evolve(T * k / steps), 1, wgt)
    return [[x / (3 * steps) for x in r] for r in acc]


def dephase(r, proj):
    out = [[0.0] * n for _ in range(n)]
    for Pe in proj.values():
        out = lin(out, mm(mm(Pe, r), Pe))
    return out


def stat_state(r, proj):
    out = [[0.0] * n for _ in range(n)]
    for Pe in proj.values():
        out = lin(out, Pe, 1, trace(mm(r, Pe)) / trace(Pe))
    return out


bar = dephase(rho, P)
gap = min(abs(a - b) for a in levels for b in levels if a != b)
errs = {}
for T in (25.0, 100.0, 400.0):
    avg = time_average(T, int(40 * T))
    errs[T] = fro(lin(avg, bar, 1, -1))
    ok("the average of the direct evolution over the time %g differs from the block-diagonal part by %.2e, within 2 |rho| / (T gap) = %.2e" % (T, errs[T], 2 * fro(rho) / (T * gap)),
       errs[T] <= 2 * fro(rho) / (T * gap) + 1e-9)
ok("the difference is not zero at the shortest time, and times the length of the time it stays below 2 |rho| / gap (it oscillates within that envelope)",
   errs[25.0] > 1e-4 and all(T * e <= 2 * fro(rho) / gap + 1e-9 for T, e in errs.items()))
# the same average from the closed formula for each pair of sectors
T0 = 100.0
rp = mm(mm(Vt, rho), V)                                   # the state in the basis of the sectors
exact = [[rp[a][b] * (1.0 if E[a] == E[b] else (cmath.exp(-1j * (E[a] - E[b]) * T0) - 1) / (-1j * (E[a] - E[b]) * T0))
          for b in range(n)] for a in range(n)]
exact = mm(mm(V, exact), Vt)
ok("the average of the trajectory by quadrature agrees with the closed formula for each pair of sectors (difference %.1e)" % fro(lin(time_average(T0, 4000), exact, 1, -1)),
   fro(lin(time_average(T0, 4000), exact, 1, -1)) < 1e-8)

# the statistical state: only the weights of the sectors are used
w = {e: trace(mm(rho, P[e])) for e in levels}
sigma = stat_state(rho, P)
ok("the weights of the sectors are non-negative and add to one", all(x >= 0 for x in w.values()) and abs(sum(w.values()) - 1) < 1e-12)
for name, f in (("the energy", lambda e: e), ("its square", lambda e: e * e), ("the exponential of minus the energy", lambda e: math.exp(-e))):
    fH = mm(mm(V, diag([f(e) for e in E])), Vt)
    vals = (trace(mm(rho, fH)), trace(mm(bar, fH)), trace(mm(sigma, fH)), sum(f(e) * w[e] for e in levels))
    ok("a function of the conserved label (%s) is read alike by the state itself, its average over time, and the statistical state: it reads the shared weights and nothing else" % name,
       max(vals) - min(vals) < 1e-12)
A = [[random.uniform(-1, 1) for _ in range(n)] for _ in range(n)]
A = lin(A, tr_(A), 0.5, 0.5)
diff_A = trace(mm(bar, A)) - trace(mm(sigma, A))
ok("a general reading tells the average over time from the statistical state (difference %.3f): the two are not one state" % diff_A,
   abs(diff_A) > 1e-3)
# a reading whose compressions to the sectors are multiples of the identity, with elements between sectors
Ab = [[(3.0 if E[i] == 1.0 else (-1.0 if E[i] == 2.5 else 2.0)) if i == j else (0.0 if E[i] == E[j] else random.uniform(-1, 1)) for j in range(n)] for i in range(n)]
Ab = lin(Ab, tr_(Ab), 0.5, 0.5)
Ab = mm(mm(V, Ab), Vt)
vals = (trace(mm(rho, Ab)), trace(mm(bar, Ab)), trace(mm(sigma, Ab)))
ok("a reading with scalar compressions and elements between sectors: the average over time and the statistical state agree (%.5f), the state itself reads %.5f: here the average over time is needed" % (vals[1], vals[0]),
   abs(vals[1] - vals[2]) < 1e-12 and abs(vals[0] - vals[1]) > 1e-3)
S_rho, S_bar, S_sig = entropy(rho), entropy(bar), entropy(sigma)
ok("entropies: the state %.4f, its average over time %.4f, the statistical state %.4f, in this order" % (S_rho, S_bar, S_sig),
   S_rho <= S_bar + 1e-10 <= S_sig + 2e-10 and S_bar < S_sig - 1e-6)
worst = -1.0
for trial in range(100):                                  # states with the same weights and elements between sectors, some near sigma
    eps = 10.0 ** random.uniform(-3, 0)
    G = [[random.uniform(-1, 1) for _ in range(n)] for _ in range(n)]
    tau = lin(sigma, mm(G, tr_(G)), 1.0, eps / trace(mm(G, tr_(G))))
    tau = [[x / trace(tau) for x in r] for r in tau]
    # restore the weights of the sectors by rescaling the blocks: tau -> sum sqrt(w/w') P tau P sqrt(w/w')
    wt = {e: trace(mm(tau, P[e])) for e in levels}
    Sc = [[0.0] * n for _ in range(n)]
    for e in levels:
        Sc = lin(Sc, P[e], 1.0, math.sqrt(w[e] / wt[e]))
    tau = mm(mm(Sc, tau), Sc)
    if max(abs(trace(mm(tau, P[e])) - w[e]) for e in levels) > 1e-10 or min(jacobi_eigenvalues(tau)) < -1e-12:
        raise SystemExit("FAILED construction of a state with the given weights")
    worst = max(worst, entropy(tau) - S_sig)
ok("among 100 states with the same weights of the sectors and with elements between sectors, some within a thousandth of the statistical state, none has a larger entropy (largest difference %.1e)" % worst, -1e-4 < worst <= 1e-9)
worst = -1.0
for trial in range(200):                                  # random block-diagonal states with the same weights of the sectors
    tau = [[0.0] * n for _ in range(n)]
    for e in levels:
        idx = [i for i in range(n) if E[i] == e]
        B = [[random.uniform(-1, 1) if (i in idx and j in idx) else 0.0 for j in range(n)] for i in range(n)]
        blk = mm(B, tr_(B))
        blk = mm(mm(V, blk), Vt)
        tau = lin(tau, blk, 1, w[e] / trace(blk))
    worst = max(worst, entropy(tau) - S_sig)
ok("among 200 random block-diagonal states with the same weights none has a larger entropy than the statistical state (largest difference %.2e)" % worst, worst <= 1e-9)

# scalar blocks: the two coincide
offb = [[0.0 if E[i] == E[j] else 0.02 * random.uniform(-1, 1) for j in range(n)] for i in range(n)]
offb = mm(mm(V, lin(offb, tr_(offb), 0.5, 0.5)), Vt)
rho_s = lin(stat_state(rho, P), offb)                     # scalar blocks, with elements between sectors
ok("for a state whose blocks are multiples of the projections, with elements between sectors, the average over time is the statistical state",
   min(jacobi_eigenvalues(rho_s)) > 0 and fro(lin(rho_s, stat_state(rho_s, P), 1, -1)) > 1e-3
   and fro(lin(dephase(rho_s, P), stat_state(rho_s, P), 1, -1)) < 1e-12)

# a second conserved label that splits the sectors: a complete family
b = [0.0, 1.0, 0.0, 1.0, 2.0, 0.0]
Bop = mm(mm(V, diag(b)), Vt)
joint = {}
for i in range(n):
    joint[(E[i], b[i])] = mm(mm(V, diag([1.0 if k == i else 0.0 for k in range(n)])), Vt)
ok("a second conserved label commuting with the first makes every joint sector of dimension one",
   fro(lin(mm(H, Bop), mm(Bop, H), 1, -1)) < 1e-12 and all(abs(trace(Pj) - 1) < 1e-12 for Pj in joint.values()))
bar_j, sig_j = dephase(rho, joint), stat_state(rho, joint)
ok("for the complete family the block-diagonal part and the statistical state are one state",
   fro(lin(bar_j, sig_j, 1, -1)) < 1e-12)
E2 = [e + 0.37 * x for e, x in zip(E, b)]                 # an evolution whose label has no repeated value
levels2 = sorted(set(E2))
P2 = {e: mm(mm(V, diag([1.0 if x == e else 0.0 for x in E2])), Vt) for e in levels2}
T2 = 4000.0
rp2 = mm(mm(Vt, rho), V)
avg2 = [[rp2[a][b_] * (1.0 if a == b_ else (cmath.exp(-1j * (E2[a] - E2[b_]) * T2) - 1) / (-1j * (E2[a] - E2[b_]) * T2)) for b_ in range(n)] for a in range(n)]
avg2 = mm(mm(V, avg2), Vt)
gap2 = min(abs(a - b_) for a in levels2 for b_ in levels2 if a != b_)
ok("an evolution whose conserved label has no repeated value: its average over the time %g (closed formula) is within %.1e of that state, inside the bound %.1e" % (T2, fro(lin(avg2, sig_j, 1, -1)), 2 * fro(rho) / (T2 * gap2)),
   len(levels2) == n and fro(lin(avg2, sig_j, 1, -1)) <= 2 * fro(rho) / (T2 * gap2) and fro(lin(avg2, sig_j, 1, -1)) < 1e-2)
g = mm(mm(V, diag([e * e - 3 * x for e, x in zip(E, b)])), Vt)
ok("under the first evolution alone the average over time still reads every function of the two labels as the statistical state of the family does, and differs from it as a state (%.3f)" % fro(lin(bar, sig_j, 1, -1)),
   abs(trace(mm(bar, g)) - trace(mm(sig_j, g))) < 1e-12 and fro(lin(bar, sig_j, 1, -1)) > 1e-3)

S_j = entropy(sig_j)
ok("the statistical state depends on the family of labels given: entropies %.4f (average over time) <= %.4f (two labels) <= %.4f (one label)" % (S_bar, S_j, S_sig),
   S_bar <= S_j + 1e-10 and S_j <= S_sig + 1e-10 and S_j < S_sig - 1e-6)
unif = diag([1.0 / n] * n)
ok("for the uniform state the average over time under the first evolution is the statistical state of the family (so they need not differ)",
   fro(lin(dephase(unif, P), stat_state(unif, joint), 1, -1)) < 1e-12)

# a correlation at two times, averaged over the start: it tends to the reading of the block-diagonal part
B1 = lin(A, diag([0.0] * n), 1, 0)
B2 = mm(mm(V, diag([0.3, -1.0, 0.7, 0.2, -0.4, 1.1])), Vt)
B2 = lin(B2, offb, 1, 5.0)
tau1, tau2 = 0.4, 1.3


def heis(B, t):
    U = mm(mm(V, diag([cmath.exp(-1j * e * t) for e in E])), Vt)
    return mm(mm(dag(U), B), U)


Mop = mm(heis(B1, tau1), heis(B2, tau2))                  # the product of the two insertions at their times
MopE = mm(mm(Vt, Mop), V)
def start_average(T):
    tot = 0j
    for a in range(n):
        for b_ in range(n):
            ph = 1.0 if E[a] == E[b_] else (cmath.exp(-1j * (E[a] - E[b_]) * T) - 1) / (-1j * (E[a] - E[b_]) * T)
            tot += rp[a][b_] * ph * MopE[b_][a]
    return tot
lim = trace(mm(bar, Mop))
ok("a correlation of two insertions, averaged over the start time up to 4000, is within %.1e of its reading in the block-diagonal part, and differs from its reading in the statistical state by %.3f" % (abs(start_average(4000.0) - lim), abs(lim - trace(mm(sigma, Mop)))),
   abs(start_average(4000.0) - lim) < 1e-3 and abs(lim - trace(mm(sigma, Mop))) > 1e-3 and abs(start_average(40.0) - lim) > abs(start_average(4000.0) - lim))

# the law does not compose: two uncoupled two-level systems with equal gaps
pq = (0.9, 0.2)                                           # weights of the lower level of each
prod_state = [pq[0] * pq[1], pq[0] * (1 - pq[1]), (1 - pq[0]) * pq[1], (1 - pq[0]) * (1 - pq[1])]   # levels 0, 1, 1, 2
whole = [prod_state[0], (prod_state[1] + prod_state[2]) / 2, (prod_state[1] + prod_state[2]) / 2, prod_state[3]]
ok("composition: for two uncoupled systems with equal gaps the statistical state of the whole gives %.2f and %.2f to the two states of the middle sector, the product of the two statistical states %.2f and %.2f" % (whole[1], whole[2], prod_state[1], prod_state[2]),
   abs(whole[1] - 0.37) < 1e-12 and abs(prod_state[1] - 0.72) < 1e-12 and abs(prod_state[2] - 0.02) < 1e-12)

# ---------------------------------------------------------------- a finite classical model: a map of seven places
perm = [1, 2, 0, 4, 5, 6, 3]                              # cycles of lengths three and four
f = [random.uniform(0, 1) for _ in range(7)]
cyc = {0: [0, 1, 2], 1: [0, 1, 2], 2: [0, 1, 2], 3: [3, 4, 5, 6], 4: [3, 4, 5, 6], 5: [3, 4, 5, 6], 6: [3, 4, 5, 6]}


def orbit_average(x, steps):
    tot = 0.0
    for _ in range(steps):
        tot += f[x]
        x = perm[x]
    return tot / steps


ok("the average of a reading along the map over twelve steps, from every start, is its mean over the places with the same conserved label (the cycle)",
   all(abs(orbit_average(x, 12) - sum(f[y] for y in cyc[x]) / len(cyc[x])) < 1e-12 for x in range(7)))
ok("and it is not the mean over all places: the label of the start is a shared input",
   all(abs(orbit_average(x, 12) - sum(f) / 7) > 1e-6 for x in range(7)))
ok("after 1001 steps, a multiple of neither period, the average is within (period) max|f| / (2 * 1001) of that mean, and not equal to it",
   all(1e-9 < abs(orbit_average(x, 1001) - sum(f[y] for y in cyc[x]) / len(cyc[x])) <= len(cyc[x]) * max(f) / 2002 for x in range(7)))
# the weights kept by the map: the solutions of w(perm(x)) = w(x) are the weights constant on each cycle
Mrows = []
for x in range(7):
    row = [0.0] * 7
    row[perm[x]] += 1.0
    row[x] -= 1.0
    Mrows.append(row)
def rank(Mx):
    Mx = [r[:] for r in Mx]
    rk = 0
    for c in range(len(Mx[0])):
        pv = max(range(rk, len(Mx)), key=lambda r: abs(Mx[r][c]), default=None)
        if pv is None or abs(Mx[pv][c]) < 1e-12:
            continue
        Mx[rk], Mx[pv] = Mx[pv], Mx[rk]
        for r in range(len(Mx)):
            if r != rk:
                fct = Mx[r][c] / Mx[rk][c]
                Mx[r] = [u - fct * v for u, v in zip(Mx[r], Mx[rk])]
        rk += 1
        if rk == len(Mx):
            break
    return rk
ok("the weights kept by the map form a space of dimension two, the number of cycles: on each cycle the kept weight of total one is the uniform one", 7 - rank(Mrows) == 2)
one_cycle = [1, 2, 3, 4, 5, 6, 0]
x, tot = 3, 0.0
for _ in range(7):
    tot += f[x]
    x = one_cycle[x]
ok("for a map with one cycle the average over a period is the mean over all places", abs(tot / 7 - sum(f) / 7) < 1e-12)

print("CHECKS PASSED: %d" % N_OK)
