"""U26: how a pairing scales with the weights, when every scale is an isometry, and when an
aggregation carries a quotient action (the study of scale actions, sections 7 and 9).
Standard library only; exact rational arithmetic.
"""
import random
from fractions import Fraction as Fr

random.seed(20261230)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def tp(a):
    return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]


def add(a, b, cb=1):
    return [[a[i][j] + cb * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def scal(c, a):
    return [[c * x for x in row] for row in a]


def ident(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def zero(n, m=None):
    return [[Fr(0)] * (m or n) for _ in range(n)]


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


def rnd_invertible(n):
    while True:
        a = [[Fr(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
        try:
            inv(a)
            return a
        except StopIteration:
            pass


def setup(n, weights):
    S = rnd_invertible(n)
    Si = inv(S)
    P = {}
    for k in set(weights):
        D = [[Fr(int(i == j and weights[i] == k)) for j in range(n)] for i in range(n)]
        P[k] = mm(mm(S, D), Si)
    return S, Si, P


def F(P, r):
    out = zero(len(next(iter(P.values()))))
    for k, Pk in P.items():
        out = add(out, scal(Fr(r) ** k, Pk))
    return out


def rank(a):
    m = [row[:] for row in a]
    rk, rows, cols = 0, len(m), len(m[0])
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if m[r][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for r in range(rows):
            if r != rk and m[r][c] != 0:
                f = m[r][c] / m[rk][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[rk])]
        rk += 1
    return rk


# ------------------------------------------------------------------ the pairing between weight spaces
def balanced_weights():
    """Weights with equal multiplicities at k and -k, so that a non-degenerate pairing of opposite weights exists."""
    w = []
    for k in (1, 2):
        w += [k, -k] * random.randint(0, 2)
    w += [0] * random.randint(0, 2)
    if len(set(w)) < 2 or len(w) < 3:
        return balanced_weights()
    random.shuffle(w)
    return w


def block(P, g, i, j):
    return mm(mm(tp(P[i]), g), P[j])


good_scale, good_iso, good_both = True, True, True
n_full, n_kept, n_notkept, n_single = 0, 0, 0, 0
for _ in range(40):
    weights = balanced_weights()
    n = len(weights)
    S, Si, P = setup(n, weights)
    g0 = [[Fr(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    g0 = add(g0, tp(g0))                                      # a symmetric reference pairing, otherwise arbitrary
    r = Fr(random.randint(2, 7), random.randint(1, 5))
    if r == 1:
        r = Fr(3, 2)
    g = mm(mm(tp(F(P, r)), g0), F(P, r))
    for i in P:
        for j in P:
            good_scale &= block(P, g, i, j) == scal(r ** (i + j), block(P, g0, i, j))
    # a pairing that joins only opposite weights, non-degenerate: built in the adapted basis, then transported
    while True:
        h = [[Fr(random.randint(-3, 3)) if weights[a] + weights[b] == 0 else Fr(0) for b in range(n)] for a in range(n)]
        h = add(h, tp(h))
        if rank(h) == n:
            break
    g_opp = mm(mm(tp(Si), h), Si)
    n_full += rank(g_opp) == n
    good_iso &= mm(mm(tp(F(P, r)), g_opp), F(P, r)) == g_opp
    # the criterion both ways, on four kinds of pairing
    trials = [g0, g_opp]
    pairs = [(a, b) for a in range(n) for b in range(n) if weights[a] + weights[b] != 0]
    a, b = random.choice(pairs)                               # the kept pairing plus one entry between weights that are not opposite
    h1 = [row[:] for row in h]
    h1[a][b] += 1
    h1[b][a] += 1
    trials.append(mm(mm(tp(Si), h1), Si))
    n_single += 1
    h2 = [[Fr(random.randint(-3, 3)) if weights[a] + weights[b] == 0 else Fr(0) for b in range(n)] for a in range(n)]
    trials.append(mm(mm(tp(Si), h2), Si))                     # a second pairing of opposite weights, not symmetric
    for gt in trials:
        kept = mm(mm(tp(F(P, r)), gt), F(P, r)) == gt
        blocks_zero = all(block(P, gt, i, j) == zero(n) for i in P for j in P if i + j != 0)
        good_both &= kept == blocks_zero
        n_kept += kept
        n_notkept += (not kept)
ok("40 random actions (weights with equal multiplicities at k and -k, at least two occupied) with random symmetric pairings: between the weight spaces i and j the deformed pairing is r^(i+j) times the reference one", good_scale)
ok("for each, a non-degenerate pairing that joins only spaces of opposite weights (full rank in %d of 40) is kept by the scale exactly" % n_full, good_iso and n_full == 40)
ok("the criterion both ways on 160 pairings (random; of opposite weights only; the same plus one entry between weights that are not opposite; a second, not symmetric, of opposite weights): kept by one scale r different from one exactly when all blocks between weights that are not opposite vanish (kept %d, not kept %d)" % (n_kept, n_notkept),
   good_both and n_kept >= 80 and n_notkept >= 60)
# control: at r = -1 the necessity fails for an even sum of weights
Sm, Sim, Pm = setup(3, [1, 1, 0])
gm = [[Fr(2), Fr(1), Fr(0)], [Fr(1), Fr(3), Fr(0)], [Fr(0), Fr(0), Fr(1)]]
gm = mm(mm(tp(Sim), gm), Sim)                                 # a block between weight one and weight one, sum two
ok("control at r = -1, where (-1)^2 = 1: a pairing with a block between weight one and weight one is kept, so the condition that no non-zero power of the ratio is one is needed",
   mm(mm(tp(F(Pm, -1)), gm), F(Pm, -1)) == gm and block(Pm, gm, 1, 1) != zero(3))
# a simultaneous change of basis of the form and the action keeps isometry
Sx, Six, Px = setup(4, [1, -1, 2, -2])
hx = [[Fr(0), Fr(1), Fr(0), Fr(0)], [Fr(1), Fr(0), Fr(0), Fr(0)], [Fr(0), Fr(0), Fr(0), Fr(2)], [Fr(0), Fr(0), Fr(2), Fr(0)]]
gx = mm(mm(tp(Six), hx), Six)
Fx_ = F(Px, Fr(5, 2))
T = rnd_invertible(4)
Ti = inv(T)
ok("a simultaneous change of basis: with F' = T^-1 F T and g' = T^t g T, the kept pairing stays kept",
   mm(mm(tp(Fx_), gx), Fx_) == gx and mm(mm(tp(mm(mm(Ti, Fx_), T)), mm(mm(tp(T), gx), T)), mm(mm(Ti, Fx_), T)) == mm(mm(tp(T), gx), T))
r = Fr(5, 3)
Fb = [[r, Fr(0)], [Fr(0), 1 / r]]
swap, diag = [[Fr(0), Fr(1)], [Fr(1), Fr(0)]], [[Fr(1), Fr(0)], [Fr(0), Fr(-1)]]
ok("one action, two pairings: the reciprocal block keeps the pairing that joins its two directions and turns diag(1, -1) into diag(r^2, -r^-2)",
   mm(mm(tp(Fb), swap), Fb) == swap and mm(mm(tp(Fb), diag), Fb) == [[r * r, Fr(0)], [Fr(0), -1 / (r * r)]])

# ------------------------------------------------------------------ transport between scale labels
good = True
for _ in range(40):
    n = random.randint(2, 5)
    Fa, Fbm, Fc = rnd_invertible(n), rnd_invertible(n), rnd_invertible(n)
    Mba, Mcb, Mca = mm(Fbm, inv(Fa)), mm(Fc, inv(Fbm)), mm(Fc, inv(Fa))
    good &= mm(Mcb, Mba) == Mca
ok("40 random triples of invertible frames at three scale labels: the transports compose, M_cb M_ba = M_ca", good)

# ------------------------------------------------------------------ a quotient action under an aggregation
def kernel_kept(A, M):                                       # is ker A carried into ker A by M ?  <=>  rank [A ; A M] = rank A
    return rank(A + mm(A, M)) == rank(A)


good_resp, good_gen, n_fail, n_keptnt, good_one = True, True, 0, 0, True
for trial in range(60):
    n = random.randint(3, 6)
    weights = [random.choice([-1, 0, 1, 2]) for _ in range(n)]
    if len(set(weights)) < 2:
        weights[0], weights[1] = 1, -1
    S, Si, P = setup(n, weights)
    r = Fr(random.randint(2, 7), random.randint(1, 5))
    if r == 1:
        r = Fr(4, 3)
    # an aggregation that respects the decomposition: it reads the adapted coordinates of some of the weights
    keep = [k for k in P if random.random() < 0.6] or [next(iter(P))]
    rows = [[Fr(int(a == b)) for b in range(n)] for a in range(n) if weights[a] in keep]
    A = mm(rows, Si)
    proj_ok = all(kernel_kept(A, P[k]) for k in P)
    fam_ok = kernel_kept(A, F(P, r)) and kernel_kept(A, F(P, r * r + 1))
    good_resp &= proj_ok and fam_ok
    # an aggregation for the two-sided test: random in one third of the trials; otherwise its kernel is a sum
    # of subspaces of the weight spaces (not whole weight spaces), so that the kept side is not trivial
    if trial % 3 == 0:
        B = [[Fr(random.randint(-3, 3)) for _ in range(n)] for _ in range(random.randint(1, n - 1))]
    else:
        # in adapted coordinates: mix coordinates of one weight among themselves, drop some coordinates
        rowsB = []
        for k in P:
            idx = [a for a in range(n) if weights[a] == k]
            for _ in range(random.randint(0, len(idx))):
                row = [Fr(0)] * n
                for a in idx:
                    row[a] = Fr(random.randint(-2, 2))
                rowsB.append(row)
        if not rowsB:
            rowsB = [[Fr(int(b == 0)) for b in range(n)]]
        B = mm(rowsB, Si)
    p_ok = all(kernel_kept(B, P[k]) for k in P)
    f_ok = all(kernel_kept(B, F(P, Fr(x))) for x in (2, 3, 5, 7, 11, 13, 17))
    good_gen &= p_ok == f_ok
    n_fail += (not f_ok)
    n_keptnt += f_ok and 0 < rank(B) < n
    # one ratio whose powers at the occupied weights are distinct already decides
    good_one &= kernel_kept(B, F(P, Fr(3))) == p_ok
ok("60 random actions (at least two occupied weights) with an aggregation that reads the adapted coordinates of some weights: its kernel is kept by every projection and by the family at two ratios", good_resp)
ok("for 60 aggregations (20 random; 40 whose kernel is a sum of subspaces of weight spaces): the kernel is kept by the family (tested at seven ratios) exactly when it is kept by every projection (kept with a proper non-zero kernel in %d, not kept in %d); the one ratio 3, whose powers at the occupied weights are distinct, decides the same in all 60" % (n_keptnt, n_fail),
   good_gen and good_one and n_fail >= 12 and n_keptnt >= 20)
r = Fr(5, 3)
agg = lambda v: v[0] + v[1]
x, y = [Fr(1), Fr(0)], [Fr(0), Fr(1)]
Fx, Fy = [r * x[0], x[1] / r], [r * y[0], y[1] / r]
ok("where closure fails: the sum of the two components is one for (1, 0) and for (0, 1), and after the reciprocal block at r = 5/3 it is r and 1/r (%s and %s): no quotient action for this aggregation; at r = -1 the block is minus the identity and the sums stay equal" % (agg(Fx), agg(Fy)),
   agg(x) == agg(y) and agg(Fx) == r and agg(Fy) == 1 / r and r != 1 / r
   and agg([-x[0], -x[1]]) == agg([-y[0], -y[1]]))

# a map that intertwines on the image and does not compose off it: Pi x = (x, 0), U(r)(a, b) = (r a, 2 b)
good = True
for _ in range(100):
    rr, tt = Fr(random.randint(1, 9), random.randint(1, 9)), Fr(random.randint(1, 9), random.randint(1, 9))
    x0, a0, b0 = Fr(random.randint(-5, 5)), Fr(random.randint(-5, 5)), Fr(random.randint(1, 5))
    Um = lambda rho, v: (rho * v[0], 2 * v[1])
    good &= Um(rr, (x0, Fr(0))) == (rr * x0, Fr(0))                     # Pi F(r) x = U(r) Pi x
    good &= Um(rr, Um(tt, (x0, Fr(0)))) == Um(rr * tt, (x0, Fr(0)))     # it composes on the image
    good &= Um(rr, Um(tt, (a0, b0))) != Um(rr * tt, (a0, b0))           # and not off it
    bad = lambda rho, v: (rho * v[0], v[1] + 1)                         # the example first given: it does not intertwine
    good &= bad(rr, (x0, Fr(0))) != (rr * x0, Fr(0))
ok("statement 5, the image: the map U(r)(a, b) = (ra, 2b) intertwines with multiplication by r on the image of x -> (x, 0) and composes there, and does not compose off the image (100 random cases); the map (ra, b + 1) does not intertwine", good)

print("CHECKS PASSED: %d" % N_OK)
