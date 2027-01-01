"""U31: the minimum criterion of a scale direction, generation, the three types and the rational
hyperbolic branch (the study of scale actions, sections 1, 2, 6, 6.1).  Standard library only;
exact rational arithmetic unless said.
"""
import math
import random
from fractions import Fraction as Fr

random.seed(20261235)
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
    return [list(c) for c in zip(*a)]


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


I2 = [[Fr(1), Fr(0)], [Fr(0), Fr(1)]]

# ------------------------------------------------------------------ the countermodel (section 1)
sols1 = [g for g in (Fr(n, d) for n in range(-40, 41) for d in range(1, 9)) if 3 * g == g * g + 2]
sols2 = [x for x in (Fr(n, d) for n in range(-40, 41) for d in range(1, 9)) if 3 * x - x * x == 2]
ok("the countermodel A(g) = 3g, B(g) = g^2 + 2, L(X) = 3X, R(Y) = -Y, K = 2: both forms select exactly 1 and 2 among the rationals with numerator up to 40 and denominator up to 8, and A differs from B (at g = 0: 0 against 2); the discriminant 9 - 8 = 1 shows there is no other solution",
   sorted(set(sols1)) == [1, 2] and sorted(set(sols2)) == [1, 2] and 3 * 0 != 0 * 0 + 2)

# ------------------------------------------------------------------ the ratio of a reading
good = True
for _ in range(200):
    g, k, y = (Fr(random.randint(1, 9), random.randint(1, 9)) for _ in range(3))
    e = random.randint(-3, 3)
    h = lambda z: z ** e                                     # a reading with a ratio independent of the state
    r = lambda a: h(a * y) / h(y)
    good &= r(g) == g ** e and r(g * k) == r(g) * r(k)
    h2 = lambda z: z * z + 1                                 # a reading whose ratio depends on the state
    rr = lambda a, z: h2(a * z) / h2(z)
    good &= rr(g * k, y) == rr(g, k * y) * rr(k, y)          # the cocycle law
dep = (lambda z: (2 * z) ** 2 + 1)(Fr(1)) / 2 != (lambda z: (2 * z) ** 2 + 1)(Fr(3)) / 10
ok("200 random cases on the positive rationals under multiplication: for the reading y^e the ratio is g^e, independent of the state, and composes; for the reading y^2 + 1 the ratio depends on the state (5/2 at y = 1, 37/10 at y = 3 for g = 2) and satisfies the cocycle law r(gk, y) = r(g, ky) r(k, y), as the ratio of every reading does", good and dep)
good = True
for _ in range(200):                                         # the quotient by the kernel, for the group Z^2 with r(m, n) = 2^m
    a, b = (random.randint(-5, 5), random.randint(-5, 5)), (random.randint(-5, 5), random.randint(-5, 5))
    r = lambda v: Fr(2) ** v[0]
    in_kernel = (b[0] - a[0]) == 0
    good &= (r(a) == r(b)) == in_kernel
ok("the group of pairs of whole numbers with the ratio 2^m: two elements have equal ratios exactly when their difference lies in the kernel (200 random pairs)", good)

# ------------------------------------------------------------------ the gap of an additional direction
good, n_zero, n_pos = True, 0, 0
for trial in range(120):
    m = random.randint(3, 5)
    B = [[Fr(random.randint(-3, 3)) for _ in range(2)] for _ in range(m)]
    G = mm(tp(B), B)
    if G[0][0] * G[1][1] - G[0][1] * G[1][0] == 0:
        continue
    P = mm(mm(B, inv(G)), tp(B))
    good &= mm(P, P) == P and tp(P) == P
    if trial % 2 == 0:                                       # a candidate in the span of the two columns
        c = [Fr(random.randint(-3, 3)), Fr(random.randint(-3, 3))]
        b = [sum(B[i][j] * c[j] for j in range(2)) for i in range(m)]
    else:
        b = [Fr(random.randint(-3, 3)) for _ in range(m)]
    Pb = [sum(P[i][j] * b[j] for j in range(m)) for i in range(m)]
    rest = [x - y for x, y in zip(b, Pb)]
    gap = sum(x * y for x, y in zip(b, rest))
    good &= gap == sum(x * x for x in rest) and gap >= 0
    # rank of [B | b]: three exactly when the gap is positive
    aug = [B[i] + [b[i]] for i in range(m)]
    gram3 = mm(tp(aug), aug)
    det3 = (gram3[0][0] * (gram3[1][1] * gram3[2][2] - gram3[1][2] * gram3[2][1])
            - gram3[0][1] * (gram3[1][0] * gram3[2][2] - gram3[1][2] * gram3[2][0])
            + gram3[0][2] * (gram3[1][0] * gram3[2][1] - gram3[1][1] * gram3[2][0]))
    good &= (gap > 0) == (det3 != 0)
    n_zero += gap == 0
    n_pos += gap > 0
ok("random pairs of response columns with a candidate third: P = B (B^t B)^-1 B^t is a symmetric projection, the gap b^t (I - P) b is the squared norm of (I - P) b, and it is positive exactly when the three columns are independent (gap nought in %d cases, positive in %d)" % (n_zero, n_pos),
   good and n_zero >= 40 and n_pos >= 40)

# ------------------------------------------------------------------ generation: formal derivation and formal exponential
good = True
for _ in range(100):                                         # D = r d/dr on Laurent polynomials, as dictionaries of coefficients
    p = {k: Fr(random.randint(-3, 3)) for k in random.sample(range(-4, 5), 4)}
    q = {k: Fr(random.randint(-3, 3)) for k in random.sample(range(-4, 5), 4)}
    D = lambda f: {k: k * c for k, c in f.items()}
    def mul(f, g):
        out = {}
        for i, a in f.items():
            for j, b in g.items():
                out[i + j] = out.get(i + j, 0) + a * b
        return {k: c for k, c in out.items() if c != 0}
    def add(f, g):
        out = dict(f)
        for k, c in g.items():
            out[k] = out.get(k, 0) + c
        return {k: c for k, c in out.items() if c != 0}
    good &= {k: c for k, c in D(mul(p, q)).items() if c != 0} == add(mul(D(p), q), mul(p, D(q)))
    # and it is r d/dr: against a difference quotient of the function at r = 1.7
    ev = lambda f, r: sum(float(c) * r ** k for k, c in f.items())
    hq = 1e-6
    good &= abs(1.7 * (ev(p, 1.7 + hq) - ev(p, 1.7 - hq)) / (2 * hq) - ev(D(p), 1.7)) < 1e-5 * (1 + abs(ev(D(p), 1.7)))
ok("the formal derivation D(r^k) = k r^k on 100 random pairs of Laurent polynomials with exponents between -4 and 4: D(pq) = D(p) q + p D(q), with no limit taken; and D p agrees with r dp/dr by a difference quotient", good)
good = True
for _ in range(40):
    X = [[Fr(random.randint(-2, 2)) for _ in range(2)] for _ in range(2)]
    F = [I2]
    for k in range(8):                                       # (k + 1) F_{k+1} = X F_k
        F.append([[x / (k + 1) for x in row] for row in mm(X, F[k])])
    Xp, fact = I2, 1
    for k in range(9):
        good &= [[fact * x for x in row] for row in F[k]] == Xp
        Xp, fact = mm(X, Xp), fact * (k + 1)
    # the second form for the formal series: with DF = XF and X constant, the coefficients of D^2 F are those of X^2 F
    for k in range(7):
        lhs = [[(k + 2) * (k + 1) * x for x in row] for row in F[k + 2]]
        good &= lhs == mm(mm(X, X), F[k])
ok("the recurrence (k + 1) F_{k+1} = X F_k for 40 random rational matrices: k! F_k = X^k, and the coefficients of the second derivative are those of X^2 F (the second form with constant X and K = X^2), exactly", good)

# ------------------------------------------------------------------ condition B and the three types (floating point)
def fmm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def expm(X, alpha):
    term = [[1.0, 0.0], [0.0, 1.0]]
    tot = [row[:] for row in term]
    for d in range(1, 60):
        term = [[x * alpha / d for x in row] for row in fmm(term, X)]
        tot = [[tot[i][j] + term[i][j] for j in range(2)] for i in range(2)]
    return tot


def close(a, b, tol=1e-9):
    return all(abs(a[i][j] - b[i][j]) < tol * (1 + abs(b[i][j])) for i in range(2) for j in range(2))


Pr = [[1.0, 0.0], [0.0, -1.0]]
good = True
for _ in range(60):
    typ = random.choice([-1, 1, 0])
    a = random.uniform(0.3, 3) * random.choice([-1, 1])
    b = typ / a if typ != 0 else 0.0
    X = [[0.0, a], [b, 0.0]]                                 # P X P = -X forces the diagonal to vanish; X^2 = ab I
    good &= close(fmm(X, X), [[a * b, 0.0], [0.0, a * b]])
    good &= close(fmm(fmm(Pr, X), Pr), [[0.0, -a], [-b, 0.0]])
    al = random.uniform(-2, 2)
    E = expm(X, al)
    c, s = (math.cos(al), math.sin(al)) if typ == -1 else (math.cosh(al), math.sinh(al)) if typ == 1 else (1.0, al)
    good &= close(E, [[c, s * a], [s * b, c]])
    good &= close(fmm(fmm(Pr, E), Pr), expm(X, -al))         # reversal by the reflection
    be = random.uniform(-2, 2)
    good &= close(fmm(E, expm(X, be)), expm(X, al + be))     # exponentials of one generator compose and commute
Xd = [[0.7, 1.0], [1.0, 0.0]]                                # a generator with a non-zero diagonal entry: the reflection condition fails
ok("60 random generators with zero diagonal and ab = -1, 1 or 0: X^2 = ab I, and the series of e^(alpha X) is I cos + X sin, I cosh + X sinh or I + alpha X; reversal by the reflection diag(1, -1) gives the inverse, and exponentials of one generator compose; for a generator with a diagonal entry the reflection does not give the inverse",
   good and not close(fmm(fmm(Pr, expm(Xd, 0.5)), Pr), expm(Xd, -0.5)))
good = True
for _ in range(40):                                          # the mixed coefficient of the two orders of product is the commutator
    X = [[random.uniform(-1, 1) for _ in range(2)] for _ in range(2)]
    Y = [[random.uniform(-1, 1) for _ in range(2)] for _ in range(2)]
    comm = [[fmm(X, Y)[i][j] - fmm(Y, X)[i][j] for j in range(2)] for i in range(2)]
    errs = []
    for s in (1e-2, 1e-3):
        t = s
        d = [[(fmm(expm(X, s), expm(Y, t))[i][j] - fmm(expm(Y, t), expm(X, s))[i][j]) / (s * t) for j in range(2)] for i in range(2)]
        errs.append(max(abs(d[i][j] - comm[i][j]) for i in range(2) for j in range(2)))
    good &= errs[1] < 5e-3 and (errs[1] < 0.2 * errs[0] + 1e-9)       # the error falls with the step: first order in the step
ok("40 random pairs of generators: the difference of the two orders of e^(sX) e^(tY), divided by st, approaches the commutator [X, Y] with an error that falls at least fivefold when the step goes from 10^-2 to 10^-3", good)
bounded = True
for _ in range(30):                                          # ab = -1 with any a: bounded for all alpha, by max(1, |a|, 1/|a|)
    a = random.uniform(0.2, 5)
    Xc = [[0.0, a], [-1 / a, 0.0]]
    bounded &= all(max(abs(x) for row in expm(Xc, al) for x in row) <= max(1.0, a, 1 / a) + 1e-9 for al in (0.7, 3.0, 8.0))
big = lambda X, al: max(abs(x) for row in expm(X, al) for x in row)
ok("branch selection: for ab = 1 the entries of e^(alpha X) grow like e^alpha (%.1f at alpha = 8) with one growing and one decaying direction; for ab = -1 and 30 random a they stay bounded by max(1, |a|, 1/|a|); for ab = 0 with X not nought they grow linearly (%.1f at alpha = 8)" % (big([[0.0, 1.0], [1.0, 0.0]], 8.0), big([[0.0, 1.0], [0.0, 0.0]], 8.0)),
   bounded and big([[0.0, 1.0], [1.0, 0.0]], 8.0) > 1000 and all(big([[0.0, 1.0], [-1.0, 0.0]], al) <= 1 + 1e-9 for al in (1.0, 4.0, 8.0))
   and abs(big([[0.0, 1.0], [0.0, 0.0]], 8.0) - 8.0) < 1e-9)

# ------------------------------------------------------------------ the rational hyperbolic branch (exact)
good, n = True, 0
for _ in range(600):
    D = Fr(random.randint(1, 7), random.randint(1, 3))
    t = Fr(random.randint(-9, 9), random.randint(1, 12))
    if D * t * t >= 1:
        continue
    a, b = (1 + D * t * t) / (1 - D * t * t), 2 * t / (1 - D * t * t)
    M = [[a, D * b], [b, a]]
    form = [[Fr(1), Fr(0)], [Fr(0), -D]]
    good &= a * a - D * b * b == 1 and a >= 1 and b / (a + 1) == t
    good &= mm(mm(tp(M), form), M) == form
    J = [[Fr(0), D], [Fr(1), Fr(0)]]
    good &= mm(M, J) == mm(J, M)
    t2 = Fr(random.randint(-9, 9), random.randint(1, 12))
    if D * t2 * t2 < 1:
        a2, b2 = (1 + D * t2 * t2) / (1 - D * t2 * t2), 2 * t2 / (1 - D * t2 * t2)
        M2 = [[a2, D * b2], [b2, a2]]
        good &= mm(M, M2) == [[a * a2 + D * b * b2, D * (a * b2 + b * a2)], [a * b2 + b * a2, a * a2 + D * b * b2]]
        # the parameters add in the hyperbolic angle: t = tanh(eta/2)/sqrt(D), so t12 = (t + t2)/(1 + D t t2)
        a12, b12 = a * a2 + D * b * b2, a * b2 + b * a2
        good &= b12 / (a12 + 1) == (t + t2) / (1 + D * t * t2)
    good &= mm(M, [[a, -D * b], [-b, a]]) == I2
    # the converse: a point of the branch obtained by composition (not from a parameter) comes back from t = b/(a + 1)
    ac, bc = a * a + D * b * b, 2 * a * b
    tc = bc / (ac + 1)
    good &= ac * ac - D * bc * bc == 1 and ac >= 1 and D * tc * tc < 1
    good &= ac == (1 + D * tc * tc) / (1 - D * tc * tc) and bc == 2 * tc / (1 - D * tc * tc)
    lam = float(a) + math.sqrt(float(D)) * float(b)
    good &= abs(lam * (float(a) - math.sqrt(float(D)) * float(b)) - 1) < 1e-9
    eta = math.log(lam)
    good &= abs(math.cosh(eta) - float(a)) < 1e-9 * float(a) and abs(math.sinh(eta) - math.sqrt(float(D)) * float(b)) < 1e-9 * (1 + abs(float(b)) * 3)
    n += 1
ok("%d random rational points of the hyperbolic branch M = aI + bJ, a^2 - D b^2 = 1, from the parameter t: the form diag(1, -D) is kept, M commutes with J, the law of composition and the inverse hold, the parameter is recovered as b/(a + 1) and composes as (t + t')/(1 + D t t'), the eigenvalues are reciprocal, and a = cosh eta, sqrt(D) b = sinh eta" % n, good and n > 150)
good, n_comm = True, 0
for trial in range(60):                                      # a matrix commuting with J has the form
    D = Fr(random.randint(1, 7))
    x, y = Fr(random.randint(-5, 5)), Fr(random.randint(-5, 5))
    N = [[x, Fr(random.randint(-5, 5))], [y, Fr(random.randint(-5, 5))]]
    if trial % 2 == 0:                                       # half of them of the form x I + y J
        N = [[x, D * y], [y, x]]
    J = [[Fr(0), D], [Fr(1), Fr(0)]]
    commutes = mm(N, J) == mm(J, N)
    good &= commutes == (N[0][1] == D * N[1][0] and N[1][1] == N[0][0])
    n_comm += commutes
ok("60 matrices, half of the form x I + y J and half random (%d commute): commuting with J holds exactly when the diagonal entries are equal and the upper right entry is D times the lower left" % n_comm, good and 30 <= n_comm < 45)
eta_target, Dv = 0.9137, 3.0
errs = []
for den in (10, 1000, 100000):
    t = Fr(math.tanh(eta_target / 2) / math.sqrt(Dv)).limit_denominator(den)
    a, b = (1 + 3 * t * t) / (1 - 3 * t * t), 2 * t / (1 - 3 * t * t)
    errs.append(abs(math.log(float(a) + math.sqrt(Dv) * float(b)) - eta_target))
ok("density: rational parameters with denominators up to 10, 1000, 100000 give points of the branch (exactly on it) whose hyperbolic angle approaches a given real one (errors %.1e, %.1e, %.1e)" % tuple(errs),
   errs[0] > errs[1] > errs[2] and errs[2] < 1e-8)

print("CHECKS PASSED: %d" % N_OK)
