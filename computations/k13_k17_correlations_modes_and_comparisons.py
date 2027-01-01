#!/usr/bin/env python3
"""K13-K17: the theory's sections 10, 11, 12, 13.  Standard library only.
The theory's first program (section 11.4) uses numpy and scipy; its second (section 11.5) uses only the
math module.  Both are reproduced here with
Simpson quadrature, a matrix exponential by scaling and squaring, and Jacobi diagonalization, so that the same
assertions are made without those libraries.

 K13 (s.10)
  1. Smeared operators a(f) on two modes with a cutoff: [a(f), a^dagger(h)] = <f, h> below the cutoff; the bounds
     sqrt(N) |f| and sqrt(N+1) |f| on the sector N, with equality for the state (a^dagger(f))^N |0> and a
     control (the bound with N-1 fails); a chain of length m on the sector N against sqrt((N+m)!/N!) prod |f_j|;
     (N+m)!/N! <= m! (1+N)^m (exact).
  2. Two routes for an ordered correlation with a random Hermitian generator: the direct product of
     propagators, the spectral route with the exact projections (equal to rounding), and the route by bins of
     the spectrum, whose error is at most the telescoped bound and decreases with the mesh; a joint weight with
     a nonzero imaginary part exists.
  3. Connected moments by the partition formula with ordered blocks: nought beyond the first order for
     product moments; for the four operators a1(t), a2(t), a2^dagger, a1^dagger of the two-mode model the
     formula gives D - C1 C2, the value of K06.
 K14 (s.11.1-11.4)
  4. Compression: with a generator that commutes with the projection the compressed vector keeps its norm
     at all times, forwards and backwards; with a generic generator it loses norm.
  5. The theory's first program: the overlaps for a = 0, 0.5, 1, 2, 3 against g exp(-a^2/2) and the three
     printed decimals; the kinetic entries 1/2, 3/2 and the matrix diag(1,2,2,3); the contact matrix against
     g (1, 1/2, 3/4); the entry 00 -> 11 equal to g/2 = 0.1994711402; the exponential against the
     diagonalization at four times; the slope i D'(0) = g within 1e-9.
  6. The channel lost by keeping the two lowest modes: the one-dimensional compression differs from the
     four-dimensional one at the second order in the time, by (g/2)^2 t^2 / 2.
  7. Convergence of finite-mode calculations: in a model with a positive form on C^12 and increasing
     subspaces, u_M = (1 + H_M)^-1 P_M f is the projection of u in the form inner product; the form error does
     not increase with M and is nought at the end; the evolution converges.
 K15 (s.11.5)
  8. With gamma N1 N2 added: D_mix = exp(-i gamma t) D_L in the compression; the slope is gamma + g.
  9. The theory's second program (three cases, the three ratios); one distance cannot separate; the error
     of L is at most 2 delta / |r1 - r2|.
 K16 (s.12)
 10. Matrices with {gamma^mu, gamma^nu} = 2 eta^{mu nu}: (gamma.k + mu)(gamma.k - mu) = (k.k - mu^2) I for
     random k; control with a set that does not satisfy the relations.
 11. The scalar action on a periodic grid: its difference quotient is the sum of delta phi times
     -(Box + mu^2) phi, with the discrete operator.
 12. The curvature of D = d + A for matrix fields depending on the point: F' = U F U^-1 under
     A' = U A U^-1 - (dU) U^-1 (differences), control without the commutator term; the count of index pairs.
 K17 (s.13)
 13. The mixed difference of four energies is g in every sector; the average of the phases of two couplings
     g0 +- d is cos(d t) times the phase of the mean coupling.
"""
import cmath, math, random, itertools
random.seed(113)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
# ---- small linear algebra
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B)) if A[i][k] != 0) for j in range(len(B[0]))] for i in range(len(A))]
def mv(A, v): return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]
def dag(A): return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]
def ip(u, v): return sum(a.conjugate() * b for a, b in zip(u, v))
def nrm(v): return math.sqrt(ip(v, v).real)
def eye(n): return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
def add(A, B, s=1): return [[x + s * y for x, y in zip(r, t)] for r, t in zip(A, B)]
def scal(c, A): return [[c * x for x in r] for r in A]
def dist(A, B): return max(abs(x - y) for r, t in zip(A, B) for x, y in zip(r, t))
def expm(A, t=1.0, terms=28):
    n = len(A); nr = max(sum(abs(x) for x in row) for row in A) * abs(t)
    k = max(0, int(math.ceil(math.log2(nr))) + 3) if nr > 0 else 0
    tt = t / 2 ** k; R = eye(n); T = eye(n)
    for q in range(1, terms):
        T = [[x * tt / q for x in row] for row in mm(T, A)]; R = add(R, T)
    for _ in range(k): R = mm(R, R)
    return R
def herm(n, scale=1.0):
    H = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            z = complex(random.gauss(0, scale), random.gauss(0, scale) if i != j else 0)
            H[i][j] = z; H[j][i] = z.conjugate()
    return H
def jacobi(S, sweeps=60):
    """eigenvalues and orthonormal eigenvectors (columns) of a real symmetric matrix"""
    n = len(S); A = [row[:] for row in S]; V = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-30: break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300: continue
                th = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p]); c, s = math.cos(th), math.sin(th)
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk
                for k in range(n):
                    vkp, vkq = V[k][p], V[k][q]; V[k][p] = c * vkp - s * vkq; V[k][q] = s * vkp + c * vkq
    return [A[i][i] for i in range(n)], V
def simpson(f, lo=-12.0, hi=12.0, n=4800):
    h = (hi - lo) / n; s = f(lo) + f(hi)
    for i in range(1, n): s += (4 if i % 2 else 2) * f(lo + i * h)
    return s * h / 3
# ---- 1  two modes with a cutoff
K = 7; st = [(n, m) for n in range(K) for m in range(K)]; ix = {s: i for i, s in enumerate(st)}; dim = len(st)
def lower(mode):
    M = [[0j] * dim for _ in range(dim)]
    for (n, m), col in ix.items():
        o = (n, m)[mode]
        if o: M[ix[(n - 1, m) if mode == 0 else (n, m - 1)]][col] = math.sqrt(o)
    return M
A1, A2 = lower(0), lower(1); A1d, A2d = dag(A1), dag(A2)
def a_of(f): return add(scal(f[0].conjugate(), A1), scal(f[1].conjugate(), A2))
def rc(): return complex(random.gauss(0, 1), random.gauss(0, 1))
def sector_vec(N):
    v = [0j] * dim
    for n in range(N + 1): v[ix[(n, N - n)]] = rc()
    return v
for _ in range(6):
    f, h = [rc(), rc()], [rc(), rc()]; af, adh = a_of(f), dag(a_of(h))
    C = add(mm(af, adh), mm(adh, af), -1)
    for (n, m), col in ix.items():
        if n + m < K - 1:
            ok(all(abs(C[r][col] - (ip(f, h) if r == col else 0)) < 1e-10 for r in range(dim)), "1 commutator of smeared operators")
    for N in range(0, 4):
        psi = sector_vec(N); nf = math.sqrt(abs(f[0]) ** 2 + abs(f[1]) ** 2)
        ok(nrm(mv(af, psi)) <= math.sqrt(N) * nf * nrm(psi) + 1e-10, "1 bound of annihilation")
        ok(nrm(mv(dag(af), psi)) <= math.sqrt(N + 1) * nf * nrm(psi) + 1e-10, "1 bound of creation")
    # equality for (a^dagger(f))^N |0>, and the control
    vac = [0j] * dim; vac[ix[(0, 0)]] = 1.0; psi = vac
    for N in range(1, 4):
        psi = mv(dag(af), psi)
        ok(abs(nrm(mv(af, psi)) - math.sqrt(N) * nf * nrm(psi)) < 1e-9 * (1 + nrm(psi)), "1 equality for the state of N quanta in f")
        ok(N == 1 or nrm(mv(af, psi)) > math.sqrt(N - 1) * nf * nrm(psi) * (1 + 1e-6), "1 control: the bound with N - 1 fails")
    for N in range(0, 3):
        for m in range(1, 4):
            fs = [[rc(), rc()] for _ in range(m)]; psi = sector_vec(N); v = psi
            for g_ in fs: v = mv(dag(a_of(g_)) if random.random() < 0.7 else a_of(g_), v)
            bound = math.sqrt(math.factorial(N + m) / math.factorial(N)) * math.prod(math.sqrt(abs(g_[0]) ** 2 + abs(g_[1]) ** 2) for g_ in fs)
            ok(nrm(v) <= bound * nrm(psi) + 1e-9, "1 bound of a chain")
for N in range(0, 12):
    for m in range(0, 8):
        ok(math.factorial(N + m) <= math.factorial(N) * math.factorial(m) * (1 + N) ** m, "1 factorial ratio")
# ---- 2  two routes
n = 6
for _ in range(3):
    Hc = herm(n); Hr = [[(Hc[i][j].real if True else 0) for j in range(n)] for i in range(n)]   # real symmetric part: Jacobi is for real matrices
    Hs = [[(Hr[i][j] + Hr[j][i]) / 2 for j in range(n)] for i in range(n)]
    E, V = jacobi(Hs); Hm = [[complex(x) for x in row] for row in Hs]
    proj = [[[V[i][k] * V[j][k] + 0j for j in range(n)] for i in range(n)] for k in range(n)]
    B = [[[rc() for _ in range(n)] for _ in range(n)] for _ in range(3)]
    ts = sorted([random.uniform(0, 2) for _ in range(3)], reverse=True); psi = [rc() for _ in range(n)]
    U = lambda t: expm(scal(-1j, Hm), t)
    def chain(Uf):
        v = mv(Uf(ts[2]), psi); v = mv(B[2], v); v = mv(Uf(ts[1] - ts[2]), v); v = mv(B[1], v); v = mv(Uf(ts[0] - ts[1]), v); v = mv(B[0], v)
        return ip(mv(Uf(ts[0]), psi), v)
    direct = chain(U)
    # the same correlation formed from the operators at their times, B_j(t_j) = U(-t_j) B_j U(t_j)
    Bt = [mm(mm(U(-ts[j_]), B[j_]), U(ts[j_])) for j_ in range(3)]
    ok(abs(ip(psi, mv(Bt[0], mv(Bt[1], mv(Bt[2], psi)))) - direct) < 1e-9 * (1 + abs(direct)), "2 the ordered product equals the product of the operators at their times")
    Uspec = lambda t: [[sum(cmath.exp(-1j * t * E[k]) * proj[k][i][j] for k in range(n)) for j in range(n)] for i in range(n)]
    ok(abs(chain(Uspec) - direct) < 1e-9 * (1 + abs(direct)), "2 the spectral route equals the direct route")
    errs = []
    for mesh in (0.4, 0.1, 0.025):
        rep = lambda e: (math.floor(e / mesh) + 0.5) * mesh
        Ubin = lambda t: [[sum(cmath.exp(-1j * t * rep(E[k])) * proj[k][i][j] for k in range(n)) for j in range(n)] for i in range(n)]
        xi = [rc() for _ in range(n)]; t = 1.3
        ok(nrm([a - b for a, b in zip(mv(Ubin(t), xi), mv(U(t), xi))]) <= abs(t) * (mesh / 2) * nrm(xi) + 1e-9, "2 error of the binned evolution on a vector")
        err = abs(chain(Ubin) - direct); errs.append(err)
        opn = lambda M: math.sqrt(sum(abs(x) ** 2 for row in M for x in row))          # Frobenius norm bounds the operator norm
        tele = (ts[0] + (ts[0] - ts[1]) + (ts[1] - ts[2]) + ts[2]) * (mesh / 2) * opn(B[0]) * opn(B[1]) * opn(B[2]) * nrm(psi) ** 2
        ok(err <= tele + 1e-9, "2 the telescoped bound")
    ok(errs[2] < errs[0] or errs[0] < 1e-9, "2 the error decreases with the mesh")
    # the tail: a nonnegative generator (the eigenvalues replaced by their moduli), bins on [0, L] only
    Ea = [abs(e_) for e_ in E]; Lcut = sorted(Ea)[n // 2] + 1e-9; mesh = 0.05; t = 0.9
    Uex = [[sum(cmath.exp(-1j * t * Ea[k]) * proj[k][i][j] for k in range(n)) for j in range(n)] for i in range(n)]
    UL = [[sum(cmath.exp(-1j * t * (math.floor(Ea[k] / mesh) + 0.5) * mesh) * proj[k][i][j] for k in range(n) if Ea[k] <= Lcut) for j in range(n)] for i in range(n)]
    xi = [rc() for _ in range(n)]
    tail = nrm(mv([[sum(proj[k][i][j] for k in range(n) if Ea[k] > Lcut) for j in range(n)] for i in range(n)], xi))
    errv = nrm([a - b for a, b in zip(mv(UL, xi), mv(Uex, xi))])
    ok(errv <= abs(t) * (mesh / 2) * nrm(xi) + tail + 1e-9, "2 the bound with the tail beyond L")
    ok(tail > 1e-3 and errv > abs(t) * (mesh / 2) * nrm(xi) + 1e-6, "2 control: without the tail term the bound fails")
    w = [ip(psi, mv(proj[a], mv(B[0], mv(proj[b], psi)))) for a in range(n) for b in range(n)]
    ok(max(abs(z.imag) for z in w) > 1e-6, "2 joint weights can be complex")
# ---- 3  connected moments with ordered blocks
def partitions(s):
    s = list(s)
    if not s: yield []; return
    first, rest = s[0], s[1:]
    for k in range(len(rest) + 1):
        for comb in itertools.combinations(rest, k):
            block = [first] + list(comb); others = [x for x in rest if x not in comb]
            for p in partitions(others): yield [block] + p
def connected(C, J, memo):
    J = tuple(sorted(J))
    if J in memo: return memo[J]
    val = C(J)
    for p in partitions(J):
        if len(p) >= 2: val -= math.prod(connected(C, b, memo) for b in p)
    memo[J] = val; return val
cs = [rc() for _ in range(4)]
prod_moment = lambda J: math.prod(cs[j] for j in J)
memo = {}
ok(all(abs(connected(prod_moment, J, memo)) < 1e-9 for r in (2, 3, 4) for J in itertools.combinations(range(4), r)), "3 product moments have no connected part beyond the first order")
e1, e2, g, th = 0.9, 1.4, 0.8, 1.1
En = [e1 * a + e2 * b + g * a * b for (a, b) in st]
Um = [[cmath.exp(-1j * th * En[i]) if i == j else 0j for j in range(dim)] for i in range(dim)]
heis = lambda A: mm(mm(dag(Um), A), Um)
ops = [heis(A1), heis(A2), A2d, A1d]; v0 = ix[(0, 0)]
def moment(J):
    M = eye(dim)
    for j in sorted(J): M = mm(M, ops[j])
    return M[v0][v0]
Dc = connected(moment, (0, 1, 2, 3), {})
D = moment((0, 1, 2, 3)); C1 = moment((0, 3)); C2 = moment((1, 2))
ok(abs(Dc - (D - C1 * C2)) < 1e-10 and abs(Dc - cmath.exp(-1j * th * (e1 + e2)) * (cmath.exp(-1j * g * th) - 1)) < 1e-10, "3 the partition formula gives D - C1 C2 and the value of the two-mode model")
# ---- 4  compression
n = 5
Hb = herm(n); 
for i in range(n):
    for j in range(n):
        if (i < 2) != (j < 2): Hb[i][j] = 0j                     # block diagonal for the subspace of the first two
Hg = herm(n)
psi = [rc(), rc(), 0j, 0j, 0j]
for t in (0.3, 1.7, -0.9, -2.2):
    w = mv(expm(scal(-1j, Hb), t), psi); ok(abs(nrm(w[:2]) - nrm(psi)) < 1e-10, "4 commuting generator: the compressed vector keeps its norm")
    w = mv(expm(scal(-1j, Hg), t), psi); ok(nrm(w[:2]) < nrm(psi) - 1e-4, "4 control: a generic generator loses norm")
# ---- 5  the theory's first program
u = lambda x: math.pi ** (-0.25) * math.exp(-x * x / 2)
v = lambda x: math.sqrt(2) * x * u(x)
g = 1 / math.sqrt(2 * math.pi)
for a in (0, 0.5, 1, 2, 3):
    z = simpson(lambda x: u(x) ** 2 * u(x - a) ** 2)
    ok(abs(z - g * math.exp(-a * a / 2)) < 1e-12, "5 overlap at the distance %s" % a)
for a, dec in ((0, 0.3989422804), (1, 0.2419707245), (2, 0.0539909665)):
    ok(abs(g * math.exp(-a * a / 2) - dec) < 5e-11, "5 the printed decimals")
ok(abs(math.exp(-2) - 0.135335) < 5e-7 and abs(g / 2 - 0.1994711402) < 5e-11, "5 the ratio at two widths and the half")
du = lambda x: -x * u(x); dv = lambda x: math.sqrt(2) * (1 - x * x) * u(x)
ok(abs(simpson(lambda x: du(x) ** 2) - 0.5) < 1e-10 and abs(simpson(lambda x: dv(x) ** 2) - 1.5) < 1e-10 and abs(simpson(lambda x: du(x) * dv(x))) < 1e-12, "5 kinetic entries 1/2, 3/2 and no mixing")
b = [u, v]
W = [[simpson(lambda x: b[i](x) * b[j](x) * b[k](x) * b[l](x)) for k in range(2) for l in range(2)] for i in range(2) for j in range(2)]
ok(abs(W[0][3] - g / 2) < 1e-12, "5 the entry 00 -> 11 is g/2")
Wr = [[1, 0, 0, 0.5], [0, 0.5, 0.5, 0], [0, 0.5, 0.5, 0], [0.5, 0, 0, 0.75]]
ok(all(abs(W[i][j] - g * Wr[i][j]) < 1e-12 for i in range(4) for j in range(4)), "5 the contact matrix is g times (1, 1/2, 3/4)")
epsq = [simpson(lambda x: du(x) ** 2), simpson(lambda x: dv(x) ** 2)]                        # the kinetic entries, computed
kin4 = [epsq[i] + epsq[j] for i in range(2) for j in range(2)]
ok(all(abs(a - b) < 1e-9 for a, b in zip(kin4, (1, 2, 2, 3))), "5 the kinetic matrix diag(1, 2, 2, 3) from the computed entries")
H4 = [[kin4[i] * (i == j) + W[i][j] for j in range(4)] for i in range(4)]
ok(abs(H4[1][1] - (2 + g / 2)) < 1e-9 and abs(H4[3][3] - (3 + 0.75 * g)) < 1e-9, "5 diagonal entries of the compression")
E4, U4 = jacobi(H4); H4c = [[complex(x) for x in row] for row in H4]
for t in (0.01, 0.1, 1, 3):
    lhs = expm(scal(-1j, H4c), t)[0][0]; rhs = sum(cmath.exp(-1j * E4[k] * t) * U4[0][k] ** 2 for k in range(4))
    ok(abs(lhs - rhs) < 1e-10, "5 the exponential against the diagonalization")
Dt = lambda t: expm(scal(-1j, H4c), t)[0][0] - cmath.exp(-1j * t)
h = 1e-5
ok(abs(1j * (Dt(h) - Dt(-h)) / (2 * h) - g) < 1e-9, "5 the slope i D'(0) = g")
ok(abs(1j * (Dt(h) - Dt(-h)) / (2 * h) - 2 * g) > 1e-2, "5 control: the slope is not 2 g")
# ---- 6  the lost channel
for t in (0.002, 0.004):
    d4 = expm(scal(-1j, H4c), t)[0][0]; d1 = cmath.exp(-1j * (1 + g) * t)
    ok(abs(abs(d4 - d1) - (g / 2) ** 2 * t * t / 2) < 0.01 * (g / 2) ** 2 * t * t / 2, "6 the two compressions differ at second order by (g/2)^2 t^2 / 2 (within one per cent)")
# ---- 7  convergence of finite-mode calculations
N = 12
Hq = [[(i + 1.0 if i == j else 0.15 / (1 + abs(i - j))) for j in range(N)] for i in range(N)]     # a positive form: levels 1..N, coupled
def solve(A, bvec):
    n_ = len(A); M = [list(map(float, row)) + [float(bvec[i])] for i, row in enumerate(A)]
    for c in range(n_):
        p = max(range(c, n_), key=lambda r: abs(M[r][c])); M[c], M[p] = M[p], M[c]
        pv = M[c][c]; M[c] = [x / pv for x in M[c]]
        for r in range(n_):
            if r != c and M[r][c] != 0:
                fct = M[r][c]; M[r] = [x - fct * y for x, y in zip(M[r], M[c])]
    return [M[i][n_] for i in range(n_)]
fvec = [random.gauss(0, 1) for _ in range(N)]
Af = [[Hq[i][j] + (i == j) for j in range(N)] for i in range(N)]
ufull = solve(Af, fvec)
form_ip = lambda a_, b_: sum(a_[i] * Af[i][j] * b_[j] for i in range(N) for j in range(N))
prev = None; psi0 = [2.0 ** (-i) for i in range(N)]; Hqc = [[complex(x) for x in row] for row in Hq]   # a preparation concentrated on the low modes
tev = 0.7
exact = mv(expm(scal(-1j, Hqc), tev), [complex(x) for x in psi0]); everr = []
for M_ in (2, 4, 7, 10, 12):
    AM = [[Af[i][j] for j in range(M_)] for i in range(M_)]                                   # the restricted form on the first M coordinates
    uM = solve(AM, fvec[:M_]) + [0.0] * (N - M_)
    diff = [a_ - b_ for a_, b_ in zip(ufull, uM)]
    for k in range(M_):
        ek = [float(i == k) for i in range(N)]
        ok(abs(form_ip(ek, diff)) < 1e-8, "7 u - u_M is orthogonal to V_M in the form inner product")
    err = form_ip(diff, diff)
    ok(prev is None or err <= prev + 1e-9, "7 the form error does not increase"); prev = err
    HM = [[Hqc[i][j] if (i < M_ and j < M_) else 0j for j in range(N)] for i in range(N)]      # extended by nought
    everr.append(nrm([a_ - b_ for a_, b_ in zip(mv(expm(scal(-1j, HM), tev), [complex(x) for x in psi0]), exact)]))
ok(prev < 1e-12 and everr[-1] < 1e-10 and everr[0] > 1e-2, "7 the errors vanish when the subspace is the whole space")
ok(all(everr[i + 1] < everr[i] for i in range(4)) and everr[3] < 0.02, "7 the error of the evolution decreases along the subspaces and is small before the end")
HMw = [[3 * Hqc[i][j] if (i < 10 and j < 10) else 0j for j in range(N)] for i in range(N)]
ok(nrm([a_ - b_ for a_, b_ in zip(mv(expm(scal(-1j, HMw), tev), [complex(x) for x in psi0]), exact)]) > 0.2, "7 control: a wrong restricted generator does not converge")
# ---- 8  the collective term in the compression
gam = 0.7
H4g = [[H4c[i][j] + (gam if i == j else 0) for j in range(4)] for i in range(4)]             # N1 N2 = 1 on this sector
for t in (0.2, 1.1):
    ok(abs(expm(scal(-1j, H4g), t)[0][0] - cmath.exp(-1j * gam * t) * expm(scal(-1j, H4c), t)[0][0]) < 1e-10, "8 D_mix = exp(-i gamma t) D_L")
Dm = lambda t: expm(scal(-1j, H4g), t)[0][0] - cmath.exp(-1j * t)
ok(abs(1j * (Dm(h) - Dm(-h)) / (2 * h) - (gam + g)) < 1e-9, "8 the slope is gamma + g")
# ---- 9  the theory's second program
r = math.exp(-2); ratios = []
for local, collective in ((1, 0), (0, 1), (1, 1)):
    s0, s2 = local + collective, local * r + collective
    Lr = (s0 - s2) / (1 - r); gm = (s2 - r * s0) / (1 - r)
    ok(math.isclose(Lr, local, abs_tol=1e-12) and math.isclose(gm, collective, abs_tol=1e-12), "9 two distances return the strengths")
    ok(math.isclose(gm + Lr * math.exp(-0.5), collective + local * math.exp(-0.5)), "9 a third distance")
    ratios.append(s2 / s0)
ok(abs(ratios[0] - 0.135335) < 5e-7 and ratios[1] == 1 and abs(ratios[2] - 0.567668) < 5e-7 and abs(ratios[2] - (1 + math.exp(-2)) / 2) < 1e-15, "9 the three ratios")
ok(0.3 + 1.0 * r == 0.3 + r and abs((0.3 + 1.0 * r) - ((0.3 + 0.5 * r) + 0.5 * r)) < 1e-15, "9 illustration (an identity): (gamma, L) and (gamma + L r / 2, L / 2) give the same reading")
for _ in range(200):
    r1, r2 = random.uniform(0.05, 1), random.uniform(0.05, 1)
    if abs(r1 - r2) < 1e-3: continue
    L0, g0, dl = random.uniform(-2, 2), random.uniform(-2, 2), random.uniform(0, 0.1)
    S1 = g0 + L0 * r1 + random.uniform(-dl, dl); S2 = g0 + L0 * r2 + random.uniform(-dl, dl)
    ok(abs((S1 - S2) / (r1 - r2) - L0) <= 2 * dl / abs(r1 - r2) + 1e-12, "9 the error of L")
# ---- 10  Clifford
I2 = [[1, 0], [0, 1]]; Z2 = [[0, 0], [0, 0]]; sx = [[0, 1], [1, 0]]; sy = [[0, -1j], [1j, 0]]; sz = [[1, 0], [0, -1]]
def blk(a_, b_, c_, d_): return [[complex(x) for x in ra + rb] for ra, rb in zip(a_, b_)] + [[complex(x) for x in rc_ + rd] for rc_, rd in zip(c_, d_)]
neg = lambda M: [[-x for x in row] for row in M]
gam4 = [blk(I2, Z2, Z2, neg(I2))] + [blk(Z2, s_, neg(s_), Z2) for s_ in (sx, sy, sz)]
eta = [1, -1, -1, -1]
for mu in range(4):
    for nu in range(4):
        ok(dist(add(mm(gam4[mu], gam4[nu]), mm(gam4[nu], gam4[mu])), scal(2 * eta[mu] * (mu == nu), eye(4))) < 1e-12, "10 the relations")
bad = [gam4[0], mm(gam4[0], gam4[1]), gam4[2], gam4[3]]          # gamma^0 gamma^1 in the second place: it commutes with gamma^2
for _ in range(10):
    k = [random.uniform(-2, 2) for _ in range(4)]; mu_ = random.uniform(0.1, 2)
    slash = lambda G: [[sum(G[m][i][j] * k[m] for m in range(4)) for j in range(4)] for i in range(4)]      # gamma^mu k_mu with lower components k
    kk = sum(eta[m] * k[m] * k[m] for m in range(4))
    prod = mm(add(slash(gam4), scal(mu_, eye(4))), add(slash(gam4), scal(-mu_, eye(4))))
    ok(dist(prod, scal(kk - mu_ ** 2, eye(4))) < 1e-10, "10 the product is (k.k - mu^2) I")
    prodb = mm(add(slash(bad), scal(mu_, eye(4))), add(slash(bad), scal(-mu_, eye(4))))
    ok(dist(prodb, scal(prodb[0][0], eye(4))) > 1e-6 or abs(k[1] * k[2]) < 1e-3, "10 control: without the relations the product is not a multiple of the identity")
# ---- 11  the scalar action on a periodic grid
G = 10; mu2 = 0.6
phi = [[random.gauss(0, 1) for _ in range(G)] for _ in range(G)]; dphi = [[random.gauss(0, 1) for _ in range(G)] for _ in range(G)]
def Sact(p): return 0.5 * sum((p[(t + 1) % G][x] - p[t][x]) ** 2 - (p[t][(x + 1) % G] - p[t][x]) ** 2 - mu2 * p[t][x] ** 2 for t in range(G) for x in range(G))
box = lambda p, t, x: (p[(t + 1) % G][x] - 2 * p[t][x] + p[(t - 1) % G][x]) - (p[t][(x + 1) % G] - 2 * p[t][x] + p[t][(x - 1) % G])
eps = 1e-6
dS = (Sact([[a_ + eps * b_ for a_, b_ in zip(r1, r2)] for r1, r2 in zip(phi, dphi)]) - Sact([[a_ - eps * b_ for a_, b_ in zip(r1, r2)] for r1, r2 in zip(phi, dphi)])) / (2 * eps)
resp = sum(dphi[t][x] * (-(box(phi, t, x) + mu2 * phi[t][x])) for t in range(G) for x in range(G))
ok(abs(dS - resp) < 1e-6 * (1 + abs(resp)), "11 the variation of the scalar action is the response -(Box + mu^2) phi")
ok(abs(dS + resp) > 1e-3, "11 control: the sign matters")
# ---- 12  curvature and its transformation
def rm2(): return [[rc(), rc()], [rc(), rc()]]
A0c, A0x, A0y, A1c, A1x, A1y, T0, T1 = [rm2() for _ in range(8)]
lin = lambda C, X, Y, p: add(add(C, scal(p[0], X)), scal(p[1], Y))
Afield = lambda p: (lin(A0c, A0x, A0y, p), lin(A1c, A1x, A1y, p))
Ug = lambda p: expm(add(scal(p[0], T0), scal(p[1], T1)))
def inv2(M): d_ = M[0][0] * M[1][1] - M[0][1] * M[1][0]; return [[M[1][1] / d_, -M[0][1] / d_], [-M[1][0] / d_, M[0][0] / d_]]
hh = 1e-5
def dpart(F_, p, mu):
    q1 = list(p); q2 = list(p); q1[mu] += hh; q2[mu] -= hh
    return scal(1 / (2 * hh), add(F_(q1), F_(q2), -1))
def Aprime(p):
    U_ = Ug(p); Ui = inv2(U_); A_ = Afield(p)
    return tuple(add(mm(mm(U_, A_[mu]), Ui), mm(dpart(Ug, p, mu), Ui), -1) for mu in range(2))
def curv(Af_, p, comm=True):
    d0A1 = dpart(lambda q: Af_(q)[1], p, 0); d1A0 = dpart(lambda q: Af_(q)[0], p, 1); A_ = Af_(p)
    F_ = add(d0A1, d1A0, -1)
    return add(F_, add(mm(A_[0], A_[1]), mm(A_[1], A_[0]), -1)) if comm else F_
for _ in range(3):
    p = [random.uniform(-0.3, 0.3), random.uniform(-0.3, 0.3)]
    U_ = Ug(p); Ui = inv2(U_)
    ok(dist(curv(Aprime, p), mm(mm(U_, curv(Afield, p)), Ui)) < 1e-4, "12 the curvature transforms by conjugation")
    ok(dist(curv(Aprime, p, comm=False), mm(mm(U_, curv(Afield, p, comm=False)), Ui)) > 1e-2, "12 control: without the commutator term it does not")
for _ in range(20):
    Fm = [[0.0] * 4 for _ in range(4)]
    for m_ in range(4):
        for n_ in range(m_ + 1, 4): Fm[m_][n_] = random.gauss(0, 1); Fm[n_][m_] = -Fm[m_][n_]
    full = sum(eta[m_] * eta[n_] * Fm[m_][n_] ** 2 for m_ in range(4) for n_ in range(4))
    pairs = sum(eta[m_] * eta[n_] * Fm[m_][n_] ** 2 for m_ in range(4) for n_ in range(m_ + 1, 4))
    ok(abs(full / 4 - pairs / 2) < 1e-12, "12 one quarter of the full sum is one half of the sum over pairs")
# ---- 13
for _ in range(50):
    e1, e2, g_ = [random.uniform(-3, 3) for _ in range(3)]; a_, b_ = random.randint(0, 6), random.randint(0, 6)
    E = lambda n_, m_: e1 * n_ + e2 * m_ + g_ * n_ * m_
    ok(abs(E(a_ + 1, b_ + 1) - E(a_ + 1, b_) - E(a_, b_ + 1) + E(a_, b_) - g_) < 1e-9, "13 the mixed difference in every sector")
    g0, d_, t = random.uniform(0, 2), random.uniform(0.1, 1), random.uniform(0.1, 3)
    avg = (cmath.exp(-1j * (g0 + d_) * t) + cmath.exp(-1j * (g0 - d_) * t)) / 2
    ok(abs(avg - math.cos(d_ * t) * cmath.exp(-1j * g0 * t)) < 1e-12, "13 the average over two couplings")
    ok(abs(avg) <= 1 + 1e-12 and (abs(avg - cmath.exp(-1j * g0 * t)) > 1e-9 or abs(math.cos(d_ * t) - 1) < 1e-9), "13 illustration (follows from the check before): it differs from inserting the mean coupling")
print("checks:", cnt[0])
print("OK")
