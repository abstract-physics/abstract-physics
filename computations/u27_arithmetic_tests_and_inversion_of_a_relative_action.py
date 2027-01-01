"""U27: the tests of one scale action by the local values of arithmetic tensor geometry, and the
arithmetic inversion of a relative action (the study of scale actions, sections 5, 5.1, 5.2;
the study of energy spectra, section 7).  Standard library only.
"""
import math
import random
from fractions import Fraction as Fr

random.seed(20261231)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def solve(A, b):                                           # exact Gauss
    n = len(A)
    M = [[Fr(x) for x in row] + [Fr(bb)] for row, bb in zip(A, b)]
    for c in range(n):
        piv = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


# ------------------------------------------------------------------ the geometric reading (section 5, placement)
def B2(d, r, t):                                            # squared Frobenius distance of F(r), F(t) in an adapted orthonormal basis
    return sum(dk * (r ** k - t ** k) ** 2 for k, dk in d.items())


good = True
cases = []
for _ in range(40):
    N = random.randint(1, 3)
    d = {k: random.randint(0, 4) for k in range(-N, N + 1)}
    if sum(d.values()) == 0:
        d[1] = 1
    cases.append((N, d))
    sig = random.uniform(-0.5, 0.5)
    delta = 1e-5
    lim = sum(dk * k * k * math.exp(2 * k * sig) for k, dk in d.items())
    good &= abs(B2(d, math.exp(sig + delta), math.exp(sig)) / delta ** 2 - lim) < 1e-3 * (1 + lim)
    d0 = dict(d)
    d0[0] = d[0] + 7                                         # weight nought is invisible to this reading
    good &= B2(d0, 1.3, 0.8) == B2(d, 1.3, 0.8)
ok("40 random families of multiplicities with weights up to 3: the squared distance of F(e^(s+h)) and F(e^s) over h^2 tends to sum d_k k^2 e^(2ks), and the multiplicity of weight nought does not enter it", good)
good = True
for N, d in cases[:20]:                                      # the multiplicities of the non-zero weights from the reading: a Laurent polynomial in z = e^(2s)
    ks = [k for k in range(-N, N + 1) if k != 0]
    zs = [Fr(j + 2, 3) for j in range(len(ks))]
    A = [[Fr(k * k) * z ** k for k in ks] for z in zs]
    b = [sum(Fr(dk * k * k) * z ** k for k, dk in d.items()) for z in zs]
    rec = solve(A, b)
    good &= rec == [Fr(d[k]) for k in ks]
ok("for 20 of them: the reading at 2N positive ratios gives back the multiplicities of all non-zero weights exactly", good)

# ------------------------------------------------------------------ the arithmetic reading (section 5, coefficients; E section 7.2)
def local_value(d, N, p, u):                                 # exp(P_{p,u}) = sum d_k z^(N+k), z = p^-u
    z = p ** (-u)
    return sum(dk * z ** (N + k) for k, dk in d.items())


def vp_int(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


good, good_joint, good_other = True, True, True
for N, d in cases:
    p = random.choice([2, 3, 5])
    dim = sum(d.values())
    L = lambda u: math.log(dim) - math.log(local_value(d, N, p, u))
    frob = math.sqrt(sum(dk * p ** (2 * (N + k)) for k, dk in d.items()))
    for u in (0.1, 0.7, 2.0):
        good &= -1e-12 <= L(u) <= u * math.log(frob) + 1e-12
    mean_k = sum(k * dk for k, dk in d.items()) / dim
    var_k = sum(k * k * dk for k, dk in d.items()) / dim - mean_k ** 2
    e = 1e-4
    good &= abs((L(e) - L(0.0)) / e - math.log(p) * (N + mean_k)) < 2e-3 * (1 + N)
    good &= abs((L(2 * e) - 2 * L(e) + L(0.0)) / e ** 2 + math.log(p) ** 2 * var_k) < 5e-3 * (1 + var_k)
    good &= all(L(u1) <= L(u2) + 1e-12 for u1, u2 in ((0.0, 0.3), (0.3, 0.9), (0.9, 2.5)))     # monotone
    # the joint identification, each side from its own reading: the geometric second moment from the
    # quotient B^2/(d h^2), the first moment from the difference quotient of the loss, the right side from
    # the second difference of the loss
    hgeo = 1e-4
    second_geo = B2(d, math.exp(hgeo), 1.0) / (dim * hgeo ** 2)
    first_ar = (L(e) - L(0.0)) / e / math.log(p) - N
    var_ar = -(L(2 * e) - 2 * L(e) + L(0.0)) / e ** 2 / math.log(p) ** 2
    good_joint &= abs(second_geo - first_ar ** 2 - var_ar) < 2e-2 * (1 + second_geo)
    # a prime outside the matrix: the loss vanishes (the entries are powers of p only)
    other = 7 if p != 7 else 11
    good_other &= all(vp_int(p ** (N + k), other) == 0 for k in d)
ok("the same 40 families at a prime 2, 3 or 5: the loss lies between nought and u log of the Frobenius norm, increases with u, has the initial slope log p (N + mean weight) and the second rate minus (log p)^2 times the variance of the weights", good)
ok("the joint identification with each side from its own reading: the geometric second moment (from the quotient of the squared distance) less the square of the first moment (from the difference quotient of the loss, less the shift) agrees with minus the second difference of the loss over (log p)^2, within the error of the differences; at another prime every entry has valuation nought, so the loss there vanishes", good_joint and good_other)
good = True
for N, d in cases[:20]:                                      # all multiplicities, weight nought included, from 2N+1 arithmetic readings
    zs = [Fr(1, j + 2) for j in range(2 * N + 1)]            # the values z = p^-u at 2N+1 distinct positive u, as exact numbers
    A = [[z ** (N + k) for k in range(-N, N + 1)] for z in zs]
    b = [sum(Fr(dk) * z ** (N + k) for k, dk in d.items()) for z in zs]
    good &= solve(A, b) == [Fr(d[k]) for k in range(-N, N + 1)]
ok("for 20 of them: the local value at 2N+1 distinct scales gives back every multiplicity, that of weight nought included", good)
d3 = {1: 1, 0: 1, -1: 1}                                     # F(r) = diag(r, 1, 1/r)
r = 1.7
ok("the example diag(r, 1, 1/r): the polynomial is 1 + z + z^2, the squared geometric value (r-1)^2 + (1/r-1)^2, the mean weight nought and the second moment and variance 2/3",
   abs(B2(d3, r, 1.0) - ((r - 1) ** 2 + (1 / r - 1) ** 2)) < 1e-14 and sum(k * dk for k, dk in d3.items()) == 0
   and abs(sum(k * k * dk for k, dk in d3.items()) / 3 - 2 / 3) < 1e-15 and local_value(d3, 1, 2, 1.0) == 1 + 0.5 + 0.25)
dE = {-1: 2, 0: 1, 1: 3}                                     # the example of the study of spectra: 2 + z + 3 z^2
dim = 6
m1 = Fr(sum(k * dk for k, dk in dE.items()), dim)
m2 = Fr(sum(k * k * dk for k, dk in dE.items()), dim)
levels = {}
for k, dk in dE.items():                                     # the levels of the cost alpha N^2, in units of alpha
    levels[k * k] = levels.get(k * k, 0) + dk
ok("the example 2 + z + 3z^2 at the prime two: second moment 5/6, mean weight 1/6, variance 29/36; for the cost alpha N^2 the levels computed from the weights are nought with multiplicity one and alpha with multiplicity five, and the mean cost is alpha times the second moment",
   m2 == Fr(5, 6) and m1 == Fr(1, 6) and m2 - m1 ** 2 == Fr(29, 36) and levels == {0: 1, 1: 5}
   and Fr(sum(l * c for l, c in levels.items()), dim) == m2)

# ------------------------------------------------------------------ the dimension of a shared label, and the capacity bound
good, n_cap = True, 0
for _ in range(100):
    q, ell, u = random.randint(2, 40), random.uniform(0.2, 3), random.uniform(0.1, 2)
    Pfin, Pinf = ell * math.log(q), (ell + u / 2) * math.log(q)
    good &= abs(math.exp(2 * (Pinf - Pfin) / u) - q) < 1e-9 * q
    Bm = random.uniform(0.5, 6)                              # a bound on the cost: the largest whole q with l log q <= B is floor(e^(B/l))
    qmax = max(qq for qq in range(1, 500000) if ell * math.log(qq) <= Bm) if math.exp(Bm / ell) < 4e5 else None
    if qmax is not None:
        good &= qmax == math.floor(math.exp(Bm / ell) + 1e-9) or abs(math.exp(Bm / ell) - round(math.exp(Bm / ell))) < 1e-6
        n_cap += 1
ok("100 random cases: the number of values of a shared label is exp(2 (P_inf - P_fin)/u); and in %d of them (the others too large to search) the largest whole number of labels with cost at most B at separation l, found by search, is the floor of e^(B/l)" % n_cap, good and n_cap > 50)
good = True
for _ in range(50):                                          # labels on two wires across the same ends: dimensions multiply, costs add
    q1, q2, ell = random.randint(2, 9), random.randint(2, 9), random.uniform(0.2, 3)
    good &= abs(ell * math.log(q1) + ell * math.log(q2) - ell * math.log(q1 * q2)) < 1e-12
ok("50 random pairs of wires across the same ends: the costs of their labels add to the cost of a label with the product of the dimensions (an identity of the logarithm, kept as a check of the code)", good)

# ------------------------------------------------------------------ the inversion of a relative action (section 5.2)
def vp(n, p):
    n, e = abs(n), 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def primes_of(n):
    n, out, p = abs(n), [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def smith2(T):                                               # the two factors of a 2 x 2 whole-number matrix of non-zero determinant
    g = math.gcd(math.gcd(abs(T[0][0]), abs(T[0][1])), math.gcd(abs(T[1][0]), abs(T[1][1])))
    det = abs(T[0][0] * T[1][1] - T[0][1] * T[1][0])
    return g, det // g


def smith_euclid(T):
    """The two factors by row and column operations (an independent reduction)."""
    a = [row[:] for row in T]
    while True:
        # move a non-zero entry of least absolute value to the corner
        cand = [(abs(a[i][j]), i, j) for i in range(2) for j in range(2) if a[i][j] != 0]
        _, i0, j0 = min(cand)
        a[0], a[i0] = a[i0], a[0]
        for row in a:
            row[0], row[j0] = row[j0], row[0]
        piv = a[0][0]
        q = a[1][0] // piv
        a[1] = [a[1][c] - q * a[0][c] for c in range(2)]
        q = a[0][1] // piv
        for row in a:
            row[1] -= q * row[0]
        if a[1][0] == 0 and a[0][1] == 0:
            if a[1][1] % piv == 0:
                return abs(piv), abs(a[1][1])
            a[0][1] = a[1][1]                                # add the second row's entry to the first row and go on
            a[0] = [a[0][0], a[1][1]]


good = True
for _ in range(2000):
    T = [[random.randint(-12, 12) for _ in range(2)] for _ in range(2)]
    if T[0][0] * T[1][1] - T[0][1] * T[1][0] == 0:
        continue
    good &= smith2(T) == smith_euclid(T)
good &= smith2([[2, 0], [0, 4]]) == (2, 4) and smith_euclid([[2, 0], [0, 4]]) == (2, 4)
ok("the two factors (greatest common divisor of the entries; determinant over it) agree with an independent reduction by row and column operations on 2000 random whole-number matrices; diag(2, 4) has the factors (2, 4)", good)

good, n_irr, good_trace = True, 0, True
for _ in range(200):
    D = random.choice([2, 3, 5, 7])                          # a rational relative action a I + b J with a^2 - D b^2 = 1
    t = Fr(random.randint(1, 6), random.randint(7, 15))
    if D * t * t >= 1:
        continue
    a, b = (1 + D * t * t) / (1 - D * t * t), 2 * t / (1 - D * t * t)
    M = [[a, D * b], [b, a]]
    lam = float(a) + math.sqrt(D) * float(b)
    eta = math.log(lam)
    h = math.lcm(a.denominator, b.denominator, (D * b).denominator)
    for mult in (1, 3, 10):                                  # any clearing denominator gives the same answer
        hh = h * mult
        T = [[int((M[i][j] - (1 if i == j else 0)) * hh) for j in range(2)] for i in range(2)]
        d1, d2 = smith2(T)
        S = 0.5 * math.log(d1 * d2)
        good &= abs(2 * math.asinh(math.exp(S) / (2 * hh)) - eta) < 1e-9
        good &= abs(abs(T[0][0] * T[1][1] - T[0][1] * T[1][0]) - hh * hh * 4 * math.sinh(eta / 2) ** 2) < 1e-6 * hh * hh
        # only the product of the factors enters: |det(M - I)| = tr M - 2, and the parameter is arcosh(tr M / 2)
        tr = 2 * a
        good_trace &= Fr(d1 * d2, hh * hh) == tr - 2 and abs(math.acosh(float(tr) / 2) - eta) < 1e-9
        good_trace &= math.isqrt(D) ** 2 != D                # the eigenvalues a +- b sqrt(D) are irrational
        # the local losses: only primes of the determinant; their initial slopes add to S; the bound u S; the form without a limit
        u = 0.37
        tot, Srec, slope = 0.0, 0.0, 0.0
        for p in primes_of(d1 * d2):
            Lp = lambda uu: math.log(2) - math.log(p ** (-uu * vp(d1, p)) + p ** (-uu * vp(d2, p)))
            tot += Lp(u)
            slope += (Lp(1e-6) - Lp(0.0)) / 1e-6
            y1, y2 = 2 * math.exp(-Lp(u)), 2 * math.exp(-Lp(2 * u))
            Srec += -math.log((y1 * y1 - y2) / 2) / (2 * u)
        good &= abs(slope - S) < 1e-4 * (1 + S) and tot <= u * S + 1e-12 and abs(Srec - S) < 1e-9 * (1 + S)
        frob = math.sqrt(sum(x * x for row in T for x in row))
        good &= tot <= u * math.log(frob) + 1e-12
    n_irr += 1
ok("%d random rational relative actions a I + b J (a^2 - D b^2 = 1, D not a square, eigenvalues irrational): from the two factors of h (M - I), 2 arsinh(e^S/(2h)) is the parameter of the action, for three clearing denominators; the initial slopes at the primes of the determinant add to S, the losses are at most u S and u log of the Frobenius norm, and two readings at each such prime give S without a limit" % n_irr,
   good and n_irr > 100)
ok("only the product of the two factors enters: d1 d2 / h^2 = tr M - 2 exactly, and the parameter is arcosh(tr M / 2), in all of them", good_trace)

# outside the setting the formula returns a number that is not a parameter of the action
def formula(Mi):
    T = [[Mi[i][j] - (1 if i == j else 0) for j in range(2)] for i in range(2)]
    d1, d2 = smith2(T)
    return 2 * math.asinh(math.sqrt(d1 * d2) / 2)


quarter, six, neg, detm = [[0, -1], [1, 0]], [[0, -1], [1, 1]], [[-1, -1], [-1, -2]], [[1, 1], [1, 0]]
lam_neg = (3 + math.sqrt(5)) / 2                             # the matrix with trace -3 has eigenvalues -lam, -1/lam
ok("controls outside the setting (determinant one and trace above two): for the quarter turn (eigenvalues +-i) the formula returns %.3f, for an element of order six %.3f, for trace -3 it returns %.3f where the eigenvalues are negative with log|lambda| = %.3f, and for determinant -1 it returns %.3f where log(lambda) = %.3f: none is a parameter of the action, and the positive factors do not show which case holds" % (formula(quarter), formula(six), formula(neg), math.log(lam_neg), formula(detm), math.log((1 + math.sqrt(5)) / 2)),
   abs(formula(quarter) - 1.317) < 1e-3 and abs(formula(neg) - math.log(lam_neg)) > 0.5
   and abs(formula(detm) - math.log((1 + math.sqrt(5)) / 2)) > 0.3)
good, n_uni, n_first = True, 0, 0
while n_uni < 100:                                           # left multiplication by whole-number matrices of determinant +1 or -1 keeps the two factors
    T = [[random.randint(-9, 9) for _ in range(2)] for _ in range(2)]
    if T[0][0] * T[1][1] - T[0][1] * T[1][0] == 0:
        continue
    if n_uni % 3 == 0:                                       # a common divisor, so that the first factor matters
        g = random.choice([2, 3, 6])
        T = [[g * x for x in row] for row in T]
    U = [[1, random.randint(-3, 3)], [0, 1]]
    V = [[1, 0], [random.randint(-3, 3), 1]]
    W = [[sum(U[i][k] * V[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    if n_uni % 2 == 1:                                       # determinant -1: exchange the rows
        W = [W[1], W[0]]
    WT = [[sum(W[i][k] * T[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    good &= smith2(WT) == smith2(T) == smith_euclid(WT)
    n_first += smith2(T)[0] > 1
    n_uni += 1
ok("100 whole-number matrices of non-zero determinant (in %d the first factor exceeds one): multiplication on the left by a whole-number matrix of determinant one (50) or minus one (50) keeps both factors" % n_first, good and n_first >= 30)
M = [[Fr(3, 2), Fr(0)], [Fr(0), Fr(2, 3)]]
T = [[int(6 * (M[i][j] - (1 if i == j else 0))) for j in range(2)] for i in range(2)]
U, V = [[-1, -1], [-2, -3]], [[-1, 2], [-1, 3]]
UT = [[sum(U[i][k] * T[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
UTV = [[sum(UT[i][k] * V[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
ok("the worked example: M = diag(3/2, 2/3), h = 6, h (M - I) = diag(3, -2), carried by two whole-number matrices of determinant plus or minus one to diag(1, 6); with S = log(6)/2 the parameter is log(3/2)",
   T == [[3, 0], [0, -2]] and UTV == [[1, 0], [0, 6]] and smith2(T) == (1, 6) and abs(2 * math.asinh(math.exp(0.5 * math.log(6)) / 12) - math.log(1.5)) < 1e-14)
ident2 = [[1, 0], [0, 1]]
shear = [[1, 1], [0, 1]]                                    # eigenvalue one twice, not the identity
diff = [[shear[i][j] - (1 if i == j else 0) for j in range(2)] for i in range(2)]
ok("controls: for the identity the difference M - I is the zero matrix (no logarithm is taken of it; the distance is set to nought), and for a matrix with a repeated eigenvalue one that is not the identity the difference is not zero and has determinant nought, outside the formula",
   all(x == 0 for row in [[ident2[i][j] - (1 if i == j else 0) for j in range(2)] for i in range(2)] for x in row) and any(x != 0 for row in diff for x in row)
   and diff[0][0] * diff[1][1] - diff[0][1] * diff[1][0] == 0)

print("CHECKS PASSED: %d" % N_OK)
