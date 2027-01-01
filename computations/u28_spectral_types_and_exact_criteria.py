"""U28: spectral types of a real energy reading and their exact criteria (the study of energy
spectra, sections 1, 3 (counterexample), 4, 4.1, 5, 5.1, 5.2).  Standard library only; exact rational
arithmetic where said.
"""
import math
import random
from fractions import Fraction as Fr

random.seed(20261232)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def mv(a, v):
    return [sum(a[i][k] * v[k] for k in range(len(v))) for i in range(len(a))]


def ident(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def inv(a):
    n = len(a)
    m = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        p = m[c][c]
        m[c] = [x / p for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def orthogonal_rational(n):
    """A rational orthogonal matrix, by the Cayley transform of a random skew matrix."""
    while True:
        S = [[Fr(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                S[i][j] = Fr(random.randint(-3, 3), random.randint(1, 3))
                S[j][i] = -S[i][j]
        IpS = [[ident(n)[i][j] + S[i][j] for j in range(n)] for i in range(n)]
        ImS = [[ident(n)[i][j] - S[i][j] for j in range(n)] for i in range(n)]
        try:
            return mm(ImS, inv(IpS))
        except StopIteration:
            pass


def nsq(v):
    return sum(x * x for x in v)


# ------------------------------------------------------------------ weights on levels (section 4.1), exact
good_dec, good_bessel, good_mixed, good_orth = True, True, True, True
for _ in range(40):
    n = random.randint(3, 6)
    O = orthogonal_rational(n)
    Ot = [list(c) for c in zip(*O)]
    levels = [random.choice([-2, -1, 0, 1, 3]) for _ in range(n)]
    if len(set(levels)) < 2:
        levels[0], levels[1] = -2, 3
    H = mm(mm(O, [[Fr(levels[i]) if i == j else Fr(0) for j in range(n)] for i in range(n)]), Ot)
    P = {a: mm(mm(O, [[Fr(int(i == j and levels[i] == a)) for j in range(n)] for i in range(n)]), Ot) for a in set(levels)}
    for a in P:                                              # the projectors are those of H itself: H P_a = a P_a, and H is symmetric
        good_dec &= mm(H, P[a]) == [[a * x for x in row] for row in P[a]]
    good_dec &= H == [list(c) for c in zip(*H)]
    psi = [Fr(random.randint(-4, 4)) for _ in range(n)]
    if nsq(psi) == 0:
        psi[0] = Fr(1)
    w = {a: nsq(mv(P[a], psi)) for a in P}
    good_dec &= sum(w.values()) == nsq(psi)                  # finite dimension: all weight is on the levels
    for a in P:                                              # eigenvectors at different levels are orthogonal
        for b in P:
            if a != b:
                good_orth &= sum(x * y for x, y in zip(mv(P[a], psi), mv(P[b], psi))) == 0
    for cnt in (1, 2, 3):                                    # at most cnt levels carry at least 1/cnt of the weight
        good_bessel &= sum(1 for a in w if w[a] * cnt >= nsq(psi)) <= cnt
    # a subspace K (the span of some levels) and its complement: the weight on K, and the mixed criterion
    Kset = set(random.sample(sorted(P), random.randint(1, len(P) - 1)))
    PK = [[sum(P[a][i][j] for a in Kset) for j in range(n)] for i in range(n)]
    wK = nsq(mv(PK, psi))
    rest = [x - y for x, y in zip(psi, mv(PK, psi))]
    good_dec &= wK + nsq(rest) == nsq(psi)
    # one vector in K and one in the complement, of equal norms: their sum has half its weight on K
    u = mv(PK, [Fr(random.randint(1, 4)) for _ in range(n)])
    v0 = [Fr(random.randint(1, 4)) for _ in range(n)]
    v = [x - y for x, y in zip(v0, mv(PK, v0))]
    if nsq(u) != 0 and nsq(v) != 0:
        nu, nv = math.sqrt(nsq(u)), math.sqrt(nsq(v))
        mix = [float(x) / nu + float(y) / nv for x, y in zip(u, v)]          # the normalized sum, in floating point
        on_K = [sum(float(PK[i][j]) * mix[j] for j in range(n)) for i in range(n)]
        Wmix = sum(x * x for x in on_K) / sum(x * x for x in mix)
        good_mixed &= abs(Wmix - 0.5) < 1e-12
        # a control: with unequal norms the weight is not one half
        mix2 = [2 * float(x) / nu + float(y) / nv for x, y in zip(u, v)]
        on_K2 = [sum(float(PK[i][j]) * mix2[j] for j in range(n)) for i in range(n)]
        good_mixed &= abs(sum(x * x for x in on_K2) / sum(x * x for x in mix2) - 0.8) < 1e-12
ok("40 random symmetric rational matrices H with repeated levels and their projectors (H P_a = a P_a checked): the weights of a vector on the levels add to its squared norm, parts at different levels are orthogonal, at most n levels carry a fraction 1/n of the weight, and the weight on a sum of levels plus the weight on the complement is the squared norm", good_dec and good_orth and good_bessel)
ok("for each, a unit vector of the subspace and one of its complement add to a vector whose weight on the subspace, computed with the projector, is one half; with coefficients 2 and 1 it is 4/5 (the mixed criterion)", good_mixed)

# ------------------------------------------------------------------ the counterexample: one scale action, three types (exact)
# On L^2([0,1]) with psi(x) = sqrt(3) x:  |psi|^2 = 3 x^2,  integral over [a, b] is b^3 - a^3.
mass = lambda a, b: Fr(b) ** 3 - Fr(a) ** 3
atom_H3 = mass(0, Fr(1, 2))                                  # H3 = -1 on the first half: the level -1 carries this weight
shrink = [mass(Fr(1, 3) - e, Fr(1, 3) + e) for e in (Fr(1, 10), Fr(1, 100), Fr(1, 1000))]
ok("the counterexample with the vector sqrt(3) x on the unit interval: for the multiplication by x the weight of a window around 1/3 shrinks with the window (%s, %s, %s: no atom); for the operator equal to -1 on the first half the level -1 carries the weight 1/8 (the integral of 3 x^2 over the first half), strictly between nought and one (mixed); the scale action r I, a multiple of the identity, commutes with every operator" % tuple(str(float(x)) for x in shrink),
   atom_H3 == Fr(1, 8) and shrink[0] > shrink[1] > shrink[2] and shrink[2] < Fr(1, 100) and mass(0, 1) == 1)

# ------------------------------------------------------------------ Theorem 1 for diagonal operators
def windows_finite(lam, R, n_terms):
    return sum(1 for n in range(1, n_terms) if abs(lam(n)) <= R)


seqs = {"n": lambda n: float(n), "sqrt n": lambda n: math.sqrt(n), "(-1)^n n": lambda n: (-1) ** n * float(n),
        "0": lambda n: 0.0, "1/n": lambda n: 1.0 / n}
res = {}
for name, lam in seqs.items():
    c1, c2 = windows_finite(lam, 5.0, 2000), windows_finite(lam, 5.0, 20000)
    tail = max((1 + lam(n) ** 2) ** -0.5 for n in range(15000, 20000))
    res[name] = (c1 == c2, tail)
ok("levels n, sqrt n, (-1)^n n: the window |E| <= 5 holds the same number of levels among 2000 and among 20000, and the entries (1 + E^2)^(-1/2) of the resolvent are below %.3f beyond the 15000th; levels 0 and 1/n: the count grows with the truncation and the entries stay at %.3f and above" % (max(res[k][1] for k in ("n", "sqrt n", "(-1)^n n")), min(res[k][1] for k in ("0", "1/n"))),
   all(res[k][0] and res[k][1] < 0.01 for k in ("n", "sqrt n", "(-1)^n n")) and all((not res[k][0]) and res[k][1] > 0.99 for k in ("0", "1/n")))
good = True
for R in (1.0, 3.0, 10.0):                                   # the remainder of the truncated resolvent
    for name in ("n", "sqrt n", "(-1)^n n"):
        lam = seqs[name]
        rem = max((1 + lam(n) ** 2) ** -0.5 for n in range(1, 5000) if abs(lam(n)) > R)
        good &= rem <= (1 + R * R) ** -0.5 + 1e-15
ok("truncating the diagonal resolvent to the window |E| <= R leaves a remainder of norm at most (1 + R^2)^(-1/2), for R = 1, 3, 10 and the three sequences", good)
ok("no lower bound is needed, and no uniform gap follows: the levels (-1)^n n are unbounded both ways with finite windows; the levels sqrt n have adjacent differences %.4f at n = 10^4 and %.5f at n = 10^6, below 1/(2 sqrt n)" % (math.sqrt(10001) - 100, math.sqrt(1000001) - 1000),
   math.sqrt(10001) - 100 <= 1 / 200 and math.sqrt(1000001) - 1000 <= 1 / 2000)

# ------------------------------------------------------------------ the single test: approximation numbers of the graph-norm ball
def top_singular(M):
    """Largest singular value of a real matrix, by power iteration on M^t M."""
    n = len(M[0])
    v = [random.uniform(-1, 1) for _ in range(n)]
    Mt = [list(c) for c in zip(*M)]
    for _ in range(400):
        w = mv(Mt, mv(M, v))
        nrm = math.sqrt(sum(x * x for x in w)) or 1.0
        v = [x / nrm for x in w]
    return math.sqrt(sum(x * x for x in mv(M, v)))


def projector(vecs, n):
    """Orthogonal projector on the span of the given vectors (Gram-Schmidt)."""
    basis = []
    for v in vecs:
        w = v[:]
        for b in basis:
            c = sum(x * y for x, y in zip(w, b))
            w = [x - c * y for x, y in zip(w, b)]
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm > 1e-10:
            basis.append([x / nrm for x in w])
    return [[sum(b[i] * b[j] for b in basis) for j in range(n)] for i in range(n)]


n = 12
lam = [float(k) for k in range(n)]                           # levels 0, 1, ..., 11
s = [(1 + x * x) ** -0.5 for x in lam]                       # the graph-norm ball is the image of the unit ball under diag(s)
good, attained = True, True
for m in (1, 2, 4):
    best = sorted(s, reverse=True)[m]                        # the (m+1)-th largest: the best error with dimension m
    coord = [[float(i == j) for j in range(n)] for i in range(m)]
    Pc = projector(coord, n)
    errc = top_singular([[(float(i == j) - Pc[i][j]) * s[j] for j in range(n)] for i in range(n)])
    attained &= abs(errc - best) < 1e-6
    for _ in range(12):                                      # no subspace of dimension m does better
        V = [[random.gauss(0, 1) for _ in range(n)] for _ in range(m)]
        Pv = projector(V, n)
        err = top_singular([[(float(i == j) - Pv[i][j]) * s[j] for j in range(n)] for i in range(n)])
        good &= err >= best - 1e-6
ok("the approximation numbers of the graph-norm ball for the levels 0..11: with a subspace of dimension m = 1, 2, 4 the error is at least the (m+1)-th largest of (1 + E^2)^(-1/2) for 12 random subspaces each, and the span of the lowest levels attains it", good and attained)
errs_zero = []
for m in (1, 3, 6):                                          # H = 0: every fixed vector is approximated, the ball is not
    V = [[random.gauss(0, 1) for _ in range(n)] for _ in range(m)]
    Pv = projector(V, n)
    errs_zero.append(top_singular([[float(i == j) - Pv[i][j] for j in range(n)] for i in range(n)]))
ok("uniformity is essential: for H = 0 the error of every subspace of dimension below that of the space stays one (%.6f, %.6f, %.6f for dimensions 1, 3, 6 of 12), although each fixed vector is reached" % tuple(errs_zero),
   all(abs(e - 1) < 1e-6 for e in errs_zero))

# ------------------------------------------------------------------ the graph norm identity (complex Hermitian matrices)
good = True
for _ in range(40):
    n = random.randint(2, 5)
    A = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    H = [[(A[i][j] + A[j][i].conjugate()) / 2 for j in range(n)] for i in range(n)]
    psi = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)]
    Hpsi = mv(H, psi)
    lhs = sum(abs(x - 1j * y) ** 2 for x, y in zip(Hpsi, psi))
    rhs = sum(abs(x) ** 2 for x in Hpsi) + sum(abs(y) ** 2 for y in psi)
    good &= abs(lhs - rhs) < 1e-10 * (1 + rhs)
    B = [[A[i][j] for j in range(n)] for i in range(n)]      # control: for a matrix that is not Hermitian the identity fails
    Bpsi = mv(B, psi)
    good &= abs(sum(abs(x - 1j * y) ** 2 for x, y in zip(Bpsi, psi)) - sum(abs(x) ** 2 for x in Bpsi) - sum(abs(y) ** 2 for y in psi)) > 1e-6
ok("40 random Hermitian matrices: |(H - i) psi|^2 = |H psi|^2 + |psi|^2, so H - i carries the graph norm to the norm; for the matrices before symmetrization the identity fails", good)

# ------------------------------------------------------------------ the weaker test: an annihilating polynomial (exact)
def polyval(roots, H):
    n = len(H)
    out = ident(n)
    for e in roots:
        out = mm(out, [[H[i][j] - (Fr(e) if i == j else 0) for j in range(n)] for i in range(n)])
    return out


good, good_c = True, True
for _ in range(30):
    n = random.randint(4, 7)
    O = orthogonal_rational(n)
    Ot = [list(c) for c in zip(*O)]
    levels = [random.choice([0, 1, 4]) for _ in range(n)]
    if len(set(levels)) < 2:
        levels[0], levels[1] = 0, 1
    H = mm(mm(O, [[Fr(levels[i]) if i == j else Fr(0) for j in range(n)] for i in range(n)]), Ot)
    zero = [[Fr(0)] * n for _ in range(n)]
    good &= polyval(sorted(set(levels)), H) == zero
    drop = sorted(set(levels))[1:]                           # one level left out: no longer annihilating
    good_c &= polyval(drop, H) != zero
E2 = [[Fr(int(i == j and i >= 3)) for j in range(6)] for i in range(6)]     # diag(0,0,0,1,1,1): H^2 = H
ok("30 random symmetric matrices with levels among 0, 1, 4 and multiplicities up to 6: the product of (H - e) over the distinct levels vanishes, whatever the multiplicities, and with one level left out it does not; diag(0, I) obeys H^2 = H with two levels a distance one apart", good and good_c and mm(E2, E2) == E2)
good = True
for _ in range(200):                                         # spacing bounds the count
    L, delta = random.uniform(1, 10), random.uniform(0.2, 2)
    pts, x = [], random.uniform(0, delta)
    while x <= L:
        pts.append(x)
        x += delta * random.uniform(1.0, 1.6)
    good &= len(pts) <= 1 + math.floor(L / delta)
prog = [0.5 * j for j in range(9)]                           # equality: 9 levels spaced 1/2 in a window of length 4
ok("200 random families of levels with spacing at least delta in a window of length L: at most 1 + floor(L/delta) of them, with equality for nine levels spaced 1/2 in a window of length 4", good and len(prog) == 1 + math.floor(4 / 0.5))

print("CHECKS PASSED: %d" % N_OK)
