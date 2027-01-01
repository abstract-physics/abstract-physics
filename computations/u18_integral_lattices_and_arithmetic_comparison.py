"""U18: integral lattices and the arithmetic comparison of rotation representations.

Checks for section 6 of the integrated study (Theorem 6
and its limitation) and for the results R1 and R6.  Standard library only.  Exact
arithmetic (Fraction, integers) wherever the statement is exact.
"""
import math
import random
from fractions import Fraction as Fr
from itertools import combinations

random.seed(20261223)
N_OK = 0


# Assertions that confirm a definition, an algebraic identity or a constructed case. They are asserted,
# counted apart from the checks, and their number is printed at the end.
import atexit
CONSTRUCTED = [0]


def okc(a, b):
    cond, name = (a, b) if isinstance(b, str) else (b, a)
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1
    print("ok  " + name + "  [confirms a definition, an identity or a constructed case]")


atexit.register(lambda: print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0]))


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def vp(k, p):
    k = abs(k)
    v = 0
    while k % p == 0:
        k //= p
        v += 1
    return v


def vpq(x, p):
    """valuation of a non-zero rational"""
    x = Fr(x)
    return vp(x.numerator, p) - vp(x.denominator, p)


# ------------------------------------------------------------------ R1
# Values of a shared label of q values at two points at separation l, comparison scale u
# (the comparison theorem of the article [H], part (2)): geometric and finite places l ln q,
# an infinite place (l + u/2) ln q.
for q in (1, 2, 3, 4, 5, 9, 16):
    for l, u in ((0.5, 0.3), (1.0, 1.0), (2.7, 0.8)):
        Hg = l * math.log(q)
        Pfin = l * math.log(q)
        Pinf = (l + u / 2) * math.log(q)
        okc("R1 q from the infinite and a finite place, q=%d l=%.1f" % (q, l), abs(math.exp(2 * (Pinf - Pfin) / u) - q) < 1e-9)
        l2 = l + 0.37
        slope = (l2 * math.log(q) - Hg) / (l2 - l)
        okc("R1 q from two separations, q=%d l=%.1f" % (q, l), abs(math.exp(slope) - q) < 1e-9)
        okc("R1 the label of one irreducible action, q=%d l=%.1f" % (q, l), abs((math.exp(slope) - 1) / 2 - (q - 1) / 2) < 1e-9)
# the number of components alone does not tell one label 3/2 from two copies of 1/2
okc("R1 four components in both cases", (2 * Fr(3, 2) + 1) == 4 and 2 * (2 * Fr(1, 2) + 1) == 4)


# ------------------------------------------------------------------ the lattices
def E_F_monomial(n):
    """E b_k = k b_{k-1}, F b_k = (n-k) b_{k+1}; entries as dictionaries k -> coefficient"""
    return {k: Fr(k) for k in range(1, n + 1)}, {k: Fr(n - k) for k in range(0, n)}


def rescale(n, t):
    """new basis c_k = t_k b_k: E c_k = (k t_k / t_{k-1}) c_{k-1}, F c_k = ((n-k) t_k / t_{k+1}) c_{k+1}"""
    E, F = E_F_monomial(n)
    return {k: E[k] * t[k] / t[k - 1] for k in E}, {k: F[k] * t[k] / t[k + 1] for k in F}


def mat_E_F(n):
    d = n + 1
    Em = [[Fr(j) if i == j - 1 else Fr(0) for j in range(d)] for i in range(d)]
    Fm = [[Fr(n - j) if i == j + 1 else Fr(0) for j in range(d)] for i in range(d)]
    return Em, Fm


def mmq(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


for n in range(1, 13):
    E, F = E_F_monomial(n)
    Em, Fm = mat_E_F(n)
    d = n + 1
    comm = [[mmq(Em, Fm)[i][j] - mmq(Fm, Em)[i][j] for j in range(d)] for i in range(d)]
    ok("lattice of monomials: [E, F] = H with whole-number matrices, n=%d" % n,
       comm == [[Fr(n - 2 * i) if i == j else Fr(0) for j in range(d)] for i in range(d)])
    ok("lattice of monomials: after removing the zero row and column E and F have the entries 1..n, n=%d" % n,
       sorted(Em[k - 1][k] for k in range(1, d)) == [Fr(k) for k in range(1, n + 1)]
       and sorted(Fm[k + 1][k] for k in range(0, n)) == [Fr(k) for k in range(1, n + 1)])
    # the formula for a diagonal change of lattice against the matrix change of basis T^-1 E T
    tt = [Fr(random.randint(1, 9), random.randint(1, 9)) for _ in range(d)]
    E3, F3 = rescale(n, tt)
    ok("a diagonal change of lattice as a change of basis of the matrices, n=%d" % n,
       all(Em[k - 1][k] * tt[k] / tt[k - 1] == E3[k] for k in range(1, d)) and all(Fm[k + 1][k] * tt[k] / tt[k + 1] == F3[k] for k in range(0, n)))
    t = [Fr(1, math.factorial(k)) for k in range(n + 1)]          # divided powers
    E2, F2 = rescale(n, t)
    ok("divided powers: every non-zero entry of E is one, n=%d" % n, all(v == 1 for v in E2.values()))
    ok("divided powers: F has the entries (k+1)(n-k), n=%d" % n, all(F2[k] == (k + 1) * (n - k) for k in F2))
    # the product of the raising and the lowering coefficient across one step is the same on every lattice
    for trial in range(3):
        t = [Fr(random.randint(1, 30), random.randint(1, 30)) for _ in range(n + 1)]
        E3, F3 = rescale(n, t)
        ok("invariant product k(n-k+1) under a diagonal change of lattice, n=%d trial %d" % (n, trial),
           all(E3[k] * F3[k - 1] == k * (n - k + 1) for k in range(1, n + 1)))


# ------------------------------------------------------------------ Smith factors of diag(1..n)
def smith_diag(entries):
    """invariant factors of a diagonal whole-number matrix from gcds of minors"""
    m = len(entries)
    dets = []
    for r in range(1, m + 1):
        g = 0
        for c in combinations(entries, r):
            prod = 1
            for x in c:
                prod *= x
            g = math.gcd(g, prod)
        dets.append(g)
    return [dets[0]] + [dets[i] // dets[i - 1] for i in range(1, m)]


for n in range(1, 11):
    sm = smith_diag(list(range(1, n + 1)))
    ok("Smith factors divide in a chain, n=%d" % n, all(sm[i + 1] % sm[i] == 0 for i in range(n - 1)))
    for p in primes_upto(n):
        ok("valuations of the diagonal and of the Smith factors agree, n=%d p=%d" % (n, p),
           sorted(vp(k, p) for k in range(1, n + 1)) == sorted(vp(x, p) for x in sm))
ok("Smith factors of diag(1..6) are not the diagonal entries", smith_diag([1, 2, 3, 4, 5, 6]) == [1, 1, 1, 2, 6, 60])


# ------------------------------------------------------------------ Theorem 6
def P_local(vals, p, lam, l=1.0):
    return l * math.log(sum(p ** (-lam * v / l) for v in vals))


def D(n, lam, l=1.0):
    return sum(l * math.log(n) - P_local([vp(k, p) for k in range(1, n + 1)], p, lam, l) for p in primes_upto(n))


def slope0(n):
    return math.lgamma(n + 1) / n


for n in range(1, 61):
    ms = 0.5 * math.log(n * (n + 1) * (2 * n + 1) / 6)
    sharper = 0.5 * math.log((n + 1) * (2 * n + 1) / 6)
    ok("T6 slope bounds: log(n!)/n <= (1/2) log((n+1)(2n+1)/6) <= (1/2) log(n(n+1)(2n+1)/6), n=%d" % n,
       slope0(n) <= sharper + 1e-12 and sharper <= ms + 1e-12 and (n == 1 or (slope0(n) < sharper < ms)))
    prev = 0.0
    good = True
    for lam in (0.01, 0.1, 0.5, 1.0, 2.0, 5.0, 20.0):
        d = D(n, lam)
        good &= -1e-12 <= d <= lam * slope0(n) + 1e-12 <= lam * ms + 1e-12
        good &= d >= prev - 1e-12                                   # non-decreasing
        prev = d
    ok("T6 0 <= D <= lam log(n!)/n <= (lam/2) log(n(n+1)(2n+1)/6), non-decreasing, n=%d" % n, good)
    ok("T6 every loss is non-negative at each prime, n=%d" % n,
       all(math.log(n) - P_local([vp(k, p) for k in range(1, n + 1)], p, 0.7) >= -1e-12 for p in primes_upto(n)))
for n in range(2, 31):
    h = 1e-5
    ok("T6 initial slope log(n!)/n, n=%d" % n, abs(D(n, h) / h - slope0(n)) < 1e-3)
    ok("T6 the slope increases strictly with n, n=%d" % n, slope0(n) > slope0(n - 1))
    ok("T6 because log(n+1) exceeds the preceding average, n=%d" % n, math.log(n + 1) > slope0(n))
    # derivative = weighted mean of a_k = v_p(k) log p, second derivative = - weighted variance (per prime)
    for p in primes_upto(min(n, 7)):
        a = [vp(k, p) * math.log(p) for k in range(1, n + 1)]
        lam = 0.8
        w = [math.exp(-lam * x) for x in a]
        mean = sum(wi * x for wi, x in zip(w, a)) / sum(w)
        var = sum(wi * (x - mean) ** 2 for wi, x in zip(w, a)) / sum(w)
        L = lambda t: math.log(n) - math.log(sum(math.exp(-t * x) for x in a))
        d1 = (L(lam + 1e-5) - L(lam - 1e-5)) / 2e-5
        d2 = (L(lam + 1e-4) + L(lam - 1e-4) - 2 * L(lam)) / 1e-8
        ok("T6 derivative of a loss is the weighted mean, n=%d p=%d" % (n, p), abs(d1 - mean) < 1e-7)
        ok("T6 second derivative is minus the weighted variance, n=%d p=%d" % (n, p), abs(d2 + var) < 1e-5)
    for a_, b_ in ((0.0, 0.4), (0.3, 1.7), (2.0, 9.0)):
        inc = D(n, b_) - (D(n, a_) if a_ > 0 else 0.0)
        ok("T6 0 <= D(b) - D(a) <= (b-a) log(n!)/n, n=%d a=%.1f" % (n, a_), -1e-12 <= inc <= (b_ - a_) * slope0(n) + 1e-12)
    ok("T6 concave: midpoint above the chord, n=%d" % n, D(n, 1.0) >= 0.5 * (D(n, 0.4) + D(n, 1.6)) - 1e-12)
    ok("T6 loss over scale non-increasing, n=%d" % n, D(n, 0.5) / 0.5 >= D(n, 2.0) / 2.0 - 1e-12)
    lim = sum(math.log(n / sum(1 for k in range(1, n + 1) if k % p)) for p in primes_upto(n))
    ok("T6 at large scale the loss counts the entries not divisible by the prime, n=%d" % n, abs(D(n, 60.0) - lim) < 1e-9)
for lam in (0.2, 1.0, 3.3):
    ok("T6 n = 2 in closed form, lam=%.1f" % lam, abs(D(2, lam) - math.log(2 / (1 + 2 ** (-lam)))) < 1e-12)
ok("T6 n = 2 initial slope log(2)/2", abs(slope0(2) - math.log(2) / 2) < 1e-12)
ok("T6 n = 1: no loss, the rank tells it from the zero action", D(1, 1.0) == 0.0)
# the sum over primes of the first-order losses is the logarithm of the product of the entries over n
for n in range(1, 25):
    tot = sum(sum(vp(k, p) * math.log(p) for k in range(1, n + 1)) for p in primes_upto(n)) / n
    ok("T6 first-order loss summed over primes, n=%d" % n, abs(tot - slope0(n)) < 1e-10)
# the cited bound with the height log of the Frobenius norm holds at every separation
for n in (2, 5, 12):
    for l in (0.4, 1.0, 3.0):
        for u in (0.3, 2.0):
            ok("T6 bound by scale times height at separation l, n=%d l=%.1f u=%.1f" % (n, l, u),
               D(n, u, l) <= u * 0.5 * math.log(n * (n + 1) * (2 * n + 1) / 6) + 1e-12)

# the article's own consequence for a matrix: the first-order loss at a prime is (log p / q) times the
# sum of the valuations of the Smith factors, at least (log p / q)(q - rank modulo p); summed over primes
for n in range(1, 41):
    tot = 0.0
    good = True
    for p in primes_upto(n):
        first = math.log(p) / n * sum(vp(k, p) for k in range(1, n + 1))
        rank_mod_p = sum(1 for k in range(1, n + 1) if k % p)
        good &= first >= math.log(p) / n * (n - rank_mod_p) - 1e-12
        tot += (n - rank_mod_p) * math.log(p)
    ok("T6 first-order loss against the rank modulo p, and the sum bounded by n log of the Frobenius norm, n=%d" % n,
       good and tot <= n * 0.5 * math.log(n * (n + 1) * (2 * n + 1) / 6) + 1e-9)

# limitation: on the lattice of divided powers the loss vanishes (the entries of the rescaled E are used)
for n in range(1, 13):
    E2, _ = rescale(n, [Fr(1, math.factorial(k)) for k in range(n + 1)])
    ok("limitation: on divided powers E has unit entries and no loss, n=%d" % n,
       all(abs(math.log(n) - P_local([vpq(E2[k], p) for k in range(1, n + 1)], p, 1.3)) < 1e-12 for p in primes_upto(n + 1)))

# ------------------------------------------------------------------ the three lattices compared
def loss_of(vals_by_prime, n, lam):
    """total loss of a diagonal matrix with n entries, given for each prime the list of (possibly halved) valuations"""
    return sum(math.log(n) - math.log(sum(p ** (-lam * v) for v in vals)) for p, vals in vals_by_prime.items())


def vals_of(entries, n, half=False):
    out = {}
    for p in primes_upto(max(2, n * n + 1)):
        vals = [(Fr(vpq(x, p), 2) if half else vpq(x, p)) for x in entries]
        if any(vals):
            out[p] = [float(v) for v in vals]
    return out


for n in range(1, 13):
    hh = 1e-6
    res = []
    for name, eE, eF, half in (("monomials", [Fr(k) for k in range(1, n + 1)], [Fr(n - k) for k in range(n)], False),
                               ("divided powers", [Fr(1)] * n, [Fr((k + 1) * (n - k)) for k in range(n)], False),
                               ("orthonormal", [Fr(k * (n - k + 1)) for k in range(1, n + 1)], [Fr(k * (n - k + 1)) for k in range(1, n + 1)], True)):
        sE = loss_of(vals_of(eE, n, half), n, hh) / hh
        sF = loss_of(vals_of(eF, n, half), n, hh) / hh
        res.append(sE + sF)
    ok("the initial slopes of the losses of raising and lowering, computed from the entries, add to 2 log(n!)/n on three lattices of weight vectors, n=%d" % n,
       all(abs(x - 2 * slope0(n)) < 1e-4 * (1 + slope0(n)) for x in res))
# only to first order: at a finite scale the two losses do not add to the same number on different lattices
m_ = 2 * loss_of(vals_of([Fr(1), Fr(2)], 2), 2, 1.0)
d_ = loss_of(vals_of([Fr(1), Fr(1)], 2), 2, 1.0) + loss_of(vals_of([Fr(2), Fr(2)], 2), 2, 1.0)
ok("control: at scale one the sum of the two losses differs between two lattices (0.575 against 0.693)",
   abs(m_ - 2 * math.log(2 / 1.5)) < 1e-12 and abs(d_ - math.log(2)) < 1e-12 and abs(m_ - d_) > 0.1)


# a lattice not spanned by multiples of the weight vectors: n = 2, basis b0, b1, w = (b0 + b2)/2
def smith_general(M):
    """invariant factors of a whole-number matrix from the gcds of its minors (small sizes)"""
    r, c = len(M), len(M[0])
    out, prev = [], 1
    for kk in range(1, min(r, c) + 1):
        g = 0
        for rows in combinations(range(r), kk):
            for cols in combinations(range(c), kk):
                sub = [[M[i][j] for j in cols] for i in rows]
                if kk == 1:
                    dt = sub[0][0]
                elif kk == 2:
                    dt = sub[0][0] * sub[1][1] - sub[0][1] * sub[1][0]
                else:
                    dt = (sub[0][0] * (sub[1][1] * sub[2][2] - sub[1][2] * sub[2][1]) - sub[0][1] * (sub[1][0] * sub[2][2] - sub[1][2] * sub[2][0])
                          + sub[0][2] * (sub[1][0] * sub[2][1] - sub[1][1] * sub[2][0]))
                g = math.gcd(g, abs(dt))
        if g == 0:
            break
        out.append(g // prev)
        prev = g
    return out


# columns are the images of b0, b1, w in the basis (b0, b1, w): E b0 = 0, E b1 = b0, E w = b1; F b0 = 2 b1, F b1 = 2 w - b0, F w = b1
Ew = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
Fw = [[0, -1, 0], [2, 0, 1], [0, 2, 0]]
ok("control: on the lattice b0, b1, (b0+b2)/2 both operators are integral with all invariant factors one",
   smith_general(Ew) == [1, 1] and smith_general(Fw) == [1, 1])
ok("control: there the two slopes add to nought, not to log 2: the invariance holds only for lattices of weight vectors",
   sum(math.log(x) for x in smith_general(Ew) + smith_general(Fw)) == 0.0 and abs(2 * slope0(2) - math.log(2)) < 1e-12)

for n in range(1, 16):
    for p in primes_upto(n):
        t = [Fr(random.randint(1, 40), random.randint(1, 40)) for _ in range(n + 1)]
        E3, F3 = rescale(n, t)
        ok("at each prime the valuations of the two coefficients across a step add to that of k(n-k+1), n=%d p=%d" % (n, p),
           all(vpq(E3[k], p) + vpq(F3[k - 1], p) == vp(k * (n - k + 1), p) for k in range(1, n + 1)))

# ------------------------------------------------------------------ R6
for n in range(1, 81):
    for p in primes_upto(n):
        R = 0
        while p ** (R + 1) <= n:
            R += 1
        c = [n // p ** r - n // p ** (r + 1) for r in range(R + 1)]
        cnt = [sum(1 for k in range(1, n + 1) if vp(k, p) == r) for r in range(R + 1)]
        if c != cnt or sum(c) != n:
            raise SystemExit("FAILED R6 counts n=%d p=%d" % (n, p))
ok("R6 the counts c_r for all n up to 80 and all primes up to n (each compared above)", sum(len(primes_upto(n)) for n in range(1, 81)) > 0)


def solve_exact(A, b):
    m = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(m):
        piv = next(r for r in range(c, m) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(m):
            if r != c and M[r][c] != 0:
                M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
    return [M[i][m] for i in range(m)]


def recover_counts(vals, p, R):
    """from R+1 values of exp(P/l) at z_i = p^(-i) (u/l = 1, .., R+1), exactly"""
    zs = [Fr(1, p ** i) for i in range(1, R + 2)]
    ys = [sum(z ** v for v in vals) for z in zs]
    return solve_exact([[z ** r for r in range(R + 1)] for z in zs], ys)


for trial in range(40):
    n = random.randint(1, 30)
    entries = [random.randint(1, 200) for _ in range(n)]
    for p in (2, 3, 5):
        vals = [vp(x, p) for x in entries]
        R = max(vals)
        rec = recover_counts(vals, p, R)
        ok("R6 counts recovered from R+1 scales, trial %d p=%d" % (trial, p), rec == [vals.count(r) for r in range(R + 1)])
# control: with only R scales the counts are not determined
vals_a, vals_b = [0, 0, 1, 1], None
zs = [Fr(1, 2)]
target = sum(zs[0] ** v for v in vals_a)
ok("R6 control: without the rank, one scale does not separate the counts (2,2) from others with the same value",
   target == Fr(3) and any(Fr(a) + Fr(b, 2) == target and (a, b) != (2, 2) for a in range(5) for b in range(7)))
ok("R6 with the rank known the value at z = 1 is one more equation: here it then fixes (2,2)",
   [(a, b) for a in range(5) for b in range(7) if a + b == 4 and Fr(a) + Fr(b, 2) == target] == [(2, 2)])


def smith_from_valuations(entries):
    n = len(entries)
    fac = [1] * n
    for p in primes_upto(max(entries)):
        vals = sorted(vp(x, p) for x in entries)
        for i in range(n):
            fac[i] *= p ** vals[i]
    return fac


ok("R6 the example n = 4: 2 + z + z^2 at the prime two, 3 + z at three",
   [[vp(k, 2) for k in range(1, 5)].count(r) for r in range(3)] == [2, 1, 1] and [[vp(k, 3) for k in range(1, 5)].count(r) for r in range(2)] == [3, 1])
ok("R6 the example n = 4: invariant factors 1, 1, 2, 12 with product 24",
   smith_from_valuations([1, 2, 3, 4]) == [1, 1, 2, 12] and smith_diag([1, 2, 3, 4]) == [1, 1, 2, 12])
for n in range(1, 11):
    ok("R6 invariant factors from sorted valuations agree with those from minors, n=%d" % n,
       smith_from_valuations(list(range(1, n + 1))) == smith_diag(list(range(1, n + 1))))
for trial in range(15):
    entries = [random.randint(1, 60) for _ in range(random.randint(1, 6))]
    ok("R6 the same for random diagonal matrices, trial %d" % trial, smith_from_valuations(entries) == smith_diag(entries))
ok("R6 a change of lattice that is not unimodular changes the result (divided powers: all ones)",
   smith_from_valuations([1, 1, 1, 1]) == [1, 1, 1, 1] != smith_from_valuations([1, 2, 3, 4]))

# ------------------------------------------------------------------ scale and separation (two parameters)
for n in (3, 8, 20):
    vals = [vp(k, 2) for k in range(1, n + 1)]
    for lam, d, t in ((0.7, 1.3, 2.5), (2.0, 0.4, 0.3), (1.0, 1.0, 7.0)):
        ok("value homogeneous of degree one in scale and separation, n=%d" % n,
           abs(P_local(vals, 2, t * lam, t * d) - t * P_local(vals, 2, lam, d)) < 1e-10)
        ok("the scale relation P_u(T; l) = u P_1(T; l/u), n=%d" % n,
           abs(P_local(vals, 2, lam, d) - lam * P_local(vals, 2, 1.0, d / lam)) < 1e-10)
        ok("the value per unit separation depends on scale over separation only, n=%d" % n,
           abs(P_local(vals, 2, lam, d) / d - P_local(vals, 2, 2 * lam, 2 * d) / (2 * d)) < 1e-12)
ok("control: the value itself is not a function of the ratio alone",
   abs(P_local([0, 1, 0, 2], 2, 2.0, 1.0) - P_local([0, 1, 0, 2], 2, 1.0, 0.5)) > 0.1)

# ------------------------------------------------------------------ two pairings of a multiplet
for n in range(1, 9):
    d = n + 1
    Em = [[Fr(j) if i == j - 1 else Fr(0) for j in range(d)] for i in range(d)]
    Fm = [[Fr(n - j) if i == j + 1 else Fr(0) for j in range(d)] for i in range(d)]
    B = [[Fr((-1) ** k, math.comb(n, k)) if l == n - k else Fr(0) for l in range(d)] for k in range(d)]

    def invariant(X):
        return all(sum(X[m][i] * B[m][j] for m in range(d)) + sum(B[i][m] * X[m][j] for m in range(d)) == 0
                   for i in range(d) for j in range(d))

    ok("the pairing with entries (-1)^k / C(n,k) is invariant under raising and lowering, n=%d" % n, invariant(Em) and invariant(Fm))
    L = 1
    for k in range(d):
        L = L * math.comb(n, k) // math.gcd(L, math.comb(n, k))
    prim = [L // math.comb(n, k) for k in range(d)]
    ok("its primitive whole-number entries, n=%d" % n, math.gcd(*prim) == 1 if d > 1 else True)
    loss = sum(math.log(d) - math.log(sum(p ** (-1.0 * vp(x, p)) for x in prim)) for p in primes_upto(max(prim + [2])))
    ok("the form with reciprocal entries has a loss exactly when a primitive entry is not a unit, n=%d" % n,
       (loss > 1e-12) == any(x != 1 for x in prim))
# the invariant element of the product of the multiplet with itself, on the lattice of monomials:
# sum_k (-1)^k C(n,k) b_k (x) b_{n-k}; its whole-number entries are the binomial coefficients
def carries(n, k, p):
    """number of carries when k and n-k are added in base p (Kummer)"""
    c, carry, a, b = 0, 0, k, n - k
    while a or b or carry:
        s_ = a % p + b % p + carry
        carry = 1 if s_ >= p else 0
        c += carry
        a //= p
        b //= p
    return c


for n in range(1, 13):
    d = n + 1
    t = {(k, n - k): (-1) ** k * math.comb(n, k) for k in range(d)}
    # (E (x) 1 + 1 (x) E) t = 0 and the same for F, with E b_k = k b_{k-1}, F b_k = (n-k) b_{k+1}
    outE, outF = {}, {}
    for (i, j), c in t.items():
        if i >= 1:
            outE[(i - 1, j)] = outE.get((i - 1, j), 0) + c * i
        if j >= 1:
            outE[(i, j - 1)] = outE.get((i, j - 1), 0) + c * j
        if i < n:
            outF[(i + 1, j)] = outF.get((i + 1, j), 0) + c * (n - i)
        if j < n:
            outF[(i, j + 1)] = outF.get((i, j + 1), 0) + c * (n - j)
    ok("the element with binomial entries is annihilated by raising and lowering, n=%d" % n,
       all(v == 0 for v in outE.values()) and all(v == 0 for v in outF.values()))
    for p in primes_upto(n + 1):
        ok("valuation of a binomial coefficient is the number of carries, n=%d p=%d" % (n, p),
           all(vp(math.comb(n, k), p) == carries(n, k, p) for k in range(d)))
    loss = sum(math.log(d) - math.log(sum(p ** (-1.0 * vp(math.comb(n, k), p)) for k in range(d))) for p in primes_upto(n + 1))
    ok("its loss is positive exactly when some binomial coefficient is not one, n=%d" % n, (loss > 1e-12) == (n >= 2))
ok("three components: entries 1, 2, 1 and local value log(5/2) at the prime two, scale one",
   abs(math.log(1 + 2 ** (-1.0) + 1) - math.log(2.5)) < 1e-12)
ok("three components: primitive entries 2, 1, 2 and local value log 2 at the prime two, scale one",
   abs(math.log(2 * 2 ** (-1.0) + 1) - math.log(2)) < 1e-12)

# ------------------------------------------------------------------ where the sum stands (statement 10)
for trial in range(40):
    m = random.randint(2, 6)
    v = [random.uniform(-2, 2) for _ in range(m)]
    W = random.uniform(0.2, 3)
    val = W * math.log(sum(math.exp(x / W) for x in v))
    Z = sum(math.exp(x / W) for x in v)
    pstar = [math.exp(x / W) / Z for x in v]
    ent = lambda q: -sum(x * math.log(x) for x in q if x > 0)
    ok("variational identity: equality at the maximizing weights, trial %d" % trial,
       abs(val - (W * ent(pstar) + sum(a * b for a, b in zip(pstar, v)))) < 1e-10)
    q = [random.random() for _ in range(m)]
    q = [x / sum(q) for x in q]
    kl = sum(a * math.log(a / b) for a, b in zip(q, pstar))
    ok("variational identity: for other weights the gap is W times the relative entropy, trial %d" % trial,
       abs(val - (W * ent(q) + sum(a * b for a, b in zip(q, v))) - W * kl) < 1e-9 and kl > 0)
# the theory's display: the value of a direct sum of two shared-label blocks against a probability average of their values
for q1, q2, pr, l in ((2, 3, 0.5, 1.0), (1, 1, 0.3, 2.0), (4, 2, 0.0, 0.7), (5, 5, 1.0, 1.0)):
    ok("direct sum against a probability average of values: strictly larger, q=(%d,%d) p=%.1f" % (q1, q2, pr),
       l * math.log(q1 + q2) > pr * l * math.log(q1) + (1 - pr) * l * math.log(q2) + 1e-12)
# for losses there is no ordering: the loss of diag(1) + diag(1,2) at the prime two against the average of the two losses
ds = lambda u: math.log(3 / (2 + 2 ** (-u)))
av = lambda pr, u: pr * 0.0 + (1 - pr) * math.log(2 / (1 + 2 ** (-u)))
ok("control: for losses the average can lie above or below the loss of the direct sum",
   av(0.1, 2.0) > ds(2.0) and av(0.9, 2.0) < ds(2.0))

print("CHECKS PASSED: %d" % N_OK)
