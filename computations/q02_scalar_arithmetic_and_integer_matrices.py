"""Q02: the arithmetic of scalars, the comparison for integer matrices, the local gap.
Topical paper on arithmetic tensor geometry, chapters 5, 6 and 9.  Standard library only; exact arithmetic for integers and fractions,
floating point for logarithms with a stated tolerance.
"""
import math
import random
from fractions import Fraction as F

random.seed(502)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


CONSTRUCTED = [0]


def okc(name, cond):
    """An assertion that confirms a definition, an algebraic identity or a constructed case: asserted,
    printed with its mark, and counted apart from the checks."""
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1
    print("ok  " + name + "  [confirms a definition, an identity or a constructed case]")


def factor(m):
    out, p = {}, 2
    while p * p <= m:
        while m % p == 0:
            out[p] = out.get(p, 0) + 1
            m //= p
        p += 1
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


# ------------------------------------------------------------------ the balance of scalars over the integers
worst = max(abs(sum(v * math.log(p) for p, v in factor(m).items()) - math.log(m)) for m in range(1, 3000))
ok("every integer from 1 to 2999: the losses v_p(m) log p at the primes add to log m (largest deviation %.1e)" % worst, worst < 1e-12)
okc("with the absolute value at two squared the balance of m = 2 reads 2 log 2 against log 2: the normalization is a separate input",
   abs(2 * math.log(2) - math.log(2)) > 0.6)

# ------------------------------------------------------------------ Gaussian integers: one multiplication counted twice
def gauss_norm(a, b):
    return a * a + b * b


cnt, counted = 0, 0
for _ in range(200):
    a, b = random.randint(-30, 30), random.randint(-30, 30)
    if (a, b) == (0, 0):
        continue
    # multiplication by a + b i in the basis 1, i has the columns (a, b) and (-b, a)
    Mab = [[a, -b], [b, a]]
    det = Mab[0][0] * Mab[1][1] - Mab[0][1] * Mab[1][0]
    if det != gauss_norm(a, b):
        raise SystemExit("FAILED determinant")
    # the index of the image lattice, counted directly on a fundamental box of the quotient
    if det <= 400:
        seen = set()
        for x in range(0, det):
            for y in range(0, det):
                # reduce (x, y) modulo the lattice spanned by (a, b), (-b, a): coordinates in that basis
                u, v = F(a * x + b * y, det), F(-b * x + a * y, det)
                seen.add((u - math.floor(u), v - math.floor(v)))
        if len(seen) != det:
            raise SystemExit("FAILED index")
        counted += 1
    cnt += 1
ok("%d Gaussian integers a + b i: the determinant of the multiplication in the basis 1, i is a^2 + b^2, and for the %d of them with determinant up to 400 it is the number of classes of the quotient lattice, counted" % (cnt, counted), cnt > 150 and counted > 30)
okc("1 + i: determinant 2 and 2 = -i (1 + i)^2, so the place above two has e = 2, f = 1; the absolute values 2^(-1/2) and sqrt 2 have logarithms that cancel",
   gauss_norm(1, 1) == 2 and (complex(0, -1) * complex(1, 1) ** 2 == 2) and abs(-0.5 * math.log(2) + math.log(math.sqrt(2))) < 1e-15)

# ------------------------------------------------------------------ a ring of finite rank that is not finitely generated
m_ = 6
okc("Z[1/2]: a list of fractions with denominators up to 2^%d has the common denominator 2^%d and does not generate 2^-%d" % (m_, m_, m_ + 1),
   all((F(k, 2 ** j) * 2 ** m_).denominator == 1 for j in range(m_ + 1) for k in range(-5, 6)) and (F(1, 2 ** (m_ + 1)) * 2 ** m_).denominator == 2)

# ------------------------------------------------------------------ the Smith form of an integer matrix
def smith(A):
    A = [row[:] for row in A]
    m, n = len(A), len(A[0])
    out, r = [], 0
    while r < min(m, n):
        piv = [(abs(A[i][j]), i, j) for i in range(r, m) for j in range(r, n) if A[i][j] != 0]
        if not piv:
            break
        _, i, j = min(piv)
        A[r], A[i] = A[i], A[r]
        for row in A:
            row[r], row[j] = row[j], row[r]
        done = False
        while not done:
            done = True
            for i in range(r + 1, m):
                q = A[i][r] // A[r][r]
                A[i] = [a - q * b for a, b in zip(A[i], A[r])]
                if A[i][r] != 0:
                    A[r], A[i] = A[i], A[r]
                    done = False
            for j in range(r + 1, n):
                q = A[r][j] // A[r][r]
                for row in A:
                    row[j] -= q * row[r]
                if A[r][j] != 0:
                    for row in A:
                        row[r], row[j] = row[j], row[r]
                    done = False
            if done:
                bad = [(i, j) for i in range(r + 1, m) for j in range(r + 1, n) if A[i][j] % A[r][r] != 0]
                if bad:
                    i, _ = bad[0]
                    A[r] = [a + b for a, b in zip(A[r], A[i])]
                    done = False
        out.append(abs(A[r][r]))
        r += 1
    return out


def loss_sum(dfac, lam):
    r = len(dfac)
    primes = set()
    for d in dfac:
        primes |= set(factor(d))
    total = 0.0
    for p in primes:
        total += math.log(r) - math.log(sum(p ** (-lam * factor(d).get(p, 0)) for d in dfac))
    return total


ok("diag(1, 2) at scale one: only the prime two contributes, log(4/3) = %.6f, below (1/2) log 5 = %.6f; the entries have no common divisor, so the content misses this loss" % (loss_sum([1, 2], 1.0), 0.5 * math.log(5)),
   abs(loss_sum([1, 2], 1.0) - math.log(4 / 3)) < 1e-12 and loss_sum([1, 2], 1.0) < 0.5 * math.log(5) and math.gcd(1, 2) == 1)
worst_margin, cases = float("inf"), 0
for _ in range(300):
    m, n = random.randint(1, 4), random.randint(1, 4)
    A = [[random.randint(-6, 6) for _ in range(n)] for _ in range(m)]
    d = smith(A)
    if not d:
        continue
    for a, b in zip(d, d[1:]):
        if b % a != 0:
            raise SystemExit("FAILED divisibility of the invariant factors")
    frob = math.sqrt(sum(x * x for row in A for x in row))
    for lam in (0.3, 1.0, 2.5):
        lhs = loss_sum(d, lam)
        mid = lam / len(d) * math.log(math.prod(d))
        rhs = lam * math.log(frob)
        if not (-1e-12 <= lhs <= mid + 1e-12 <= rhs + 2e-12):
            raise SystemExit("FAILED comparison %r %r %r" % (lhs, mid, rhs))
        worst_margin = min(worst_margin, rhs - lhs)
    cases += 1
ok("%d random integer matrices up to 4 x 4, three scales: 0 <= sum of the losses at the primes <= (lambda / r) log of the product of the invariant factors <= lambda log of the Frobenius norm" % cases, cases > 250 and worst_margin >= -1e-12)

# ------------------------------------------------------------------ the local gap and the freedom of a ray
Q5 = [[3, -4], [4, 3]]
QQt = [[sum(Q5[i][k] * Q5[j][k] for k in range(2)) for j in range(2)] for i in range(2)]
ok("5 Q with Q = (1/5) [[3, -4], [4, 3]]: (5Q)(5Q)^T = 25 I, so that its Schmidt coefficients are those of the identity; invariant factors 1 and 25; the largest absolute value at five of an entry is one",
   QQt == [[25, 0], [0, 25]] and smith(Q5) == [1, 25] and all(x % 5 != 0 for row in Q5 for x in row))
def gap_at(dfac, p, lam, log_size=0.0):
    """The local gap H + lambda log F - P of a matrix with the invariant factors dfac, at the prime p."""
    return math.log(len(dfac)) + lam * log_size - math.log(sum(p ** (-lam * factor(d).get(p, 0)) for d in dfac))


for lam in (0.5, 1.0, 2.0):
    gap = gap_at(smith(Q5), 5, lam)
    if not (abs(gap - math.log(2 / (1 + 5 ** (-2 * lam)))) < 1e-12 and gap > 0 and abs(gap_at(smith([[1, 0], [0, 1]]), 5, lam)) < 1e-15):
        raise SystemExit("FAILED gap")
ok("its gap at five, from its invariant factors, is log(2 / (1 + 5^(-2 lambda))) > 0 while that of the identity is zero, at lambda = 0.5, 1, 2: the gap is not a function of the Schmidt coefficients", True)
# a family of rational rotations that tends to the identity: n = 5k + 2, M_n = [[n^2 - 1, -2n], [2n, n^2 - 1]], Q_n = M_n / (n^2 + 1)
fam_ok, fam_cases, fam_worst = True, 0, 1.0
for k in range(1, 41):
    n = 5 * k + 2
    M = [[n * n - 1, -2 * n], [2 * n, n * n - 1]]
    d1, d2 = smith(M)
    r = factor(n * n + 1).get(5, 0)
    near = max(abs((n * n - 1) / (n * n + 1) - 1), 2 * n / (n * n + 1))
    fam_ok = fam_ok and r >= 1 and factor(d1).get(5, 0) == 0 and factor(d2).get(5, 0) == 2 * r and d1 * d2 == (n * n + 1) ** 2 and near <= 2 / n
    for lam in (0.5, 1.0, 2.0):
        g = gap_at([d1, d2], 5, lam)
        bound = math.log(2 / (1 + 5 ** (-2 * lam)))
        fam_ok = fam_ok and abs(g - math.log(2 / (1 + 5 ** (-2 * r * lam)))) < 1e-12 and g >= bound - 1e-12
        fam_worst = min(fam_worst, g - bound)
    fam_cases += 1
ok("%d members n = 5k + 2 of the family Q_n = M_n / (n^2 + 1): the entries of Q_n - I are at most 2/n, the invariant factors of M_n have the exponents 0 and 2 ord_5(n^2 + 1) >= 2 at five, and the gap at five is log(2 / (1 + 5^(-2 r lambda))), never below that of 5Q, at three scales: the gap stays bounded away from that of the identity along a sequence that tends to it" % fam_cases,
   fam_ok and fam_cases == 40 and fam_worst >= -1e-12)
for m in (2, 6, 10):
    for lam in (0.7, 1.0):
        d = [1, 3]
        for p, vp in factor(m).items():              # at each prime of m the loss grows by lambda v_p(m) log p
            before = math.log(2) - math.log(sum(p ** (-lam * factor(x).get(p, 0)) for x in d))
            after = math.log(2) - math.log(sum(p ** (-lam * factor(m * x).get(p, 0)) for x in d))
            if abs((after - before) - lam * vp * math.log(p)) > 1e-12:
                raise SystemExit("FAILED scalar freedom")
ok("multiplying diag(1, 3) by m = 2, 6, 10: the raw loss at each prime of m grows by lambda v_p(m) log p, so the raw loss is not a reading of the ray", True)

# ------------------------------------------------------------------ the criterion for common laws in a small case
# two tests, two local evaluations at one place; the set of attainable vectors is the segment between the two
# evaluation vectors; a common law exists exactly when the support function is non-negative in every non-negative direction
def support_nonneg(vecs, steps=2000):
    return all(max(math.cos(t) * x + math.sin(t) * y for x, y in vecs) >= -1e-12
               for t in (k * (math.pi / 2) / steps for k in range(steps + 1)))


def meets_orthant(vecs, steps=2000):
    (x1, y1), (x2, y2) = vecs
    return any(x1 + s * (x2 - x1) >= -1e-12 and y1 + s * (y2 - y1) >= -1e-12 for s in (k / steps for k in range(steps + 1)))


agree, feasible = 0, 0
for _ in range(400):
    vecs = [(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(2)]
    feasible += meets_orthant(vecs)
    if support_nonneg(vecs) == meets_orthant(vecs):
        agree += 1
ok("400 random pairs of evaluation vectors for two tests: a mixture meets both targets exactly when the largest value in every non-negative direction is non-negative (%d of 400 agree; %d feasible, %d not)" % (agree, feasible, 400 - feasible),
   agree == 400 and 50 < feasible < 350)

print("CHECKS PASSED: %d" % N_OK)
print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0])
