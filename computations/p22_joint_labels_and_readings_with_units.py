"""P22: joint labels of commuting operators, labels of blocks, and readings with units
(rows I.7, I.11, III.1).  Standard library only; exact arithmetic with fractions.
"""
import itertools
import random
from fractions import Fraction as Fr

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


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def add(A, B, c=1):
    return [[A[i][j] + c * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def sc(c, A):
    return [[c * x for x in r] for r in A]


def eye(n):
    return [[Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]


def zero(n):
    return [[Fr(0)] * n for _ in range(n)]


def inv(M):
    n = len(M)
    A = [r[:] + eye(n)[i] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def rand_invertible(n):
    while True:
        M = [[Fr(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
        try:
            inv(M)
            return M
        except StopIteration:
            continue


def spectral_projections(A, values):
    """Lagrange polynomials of A at its distinct eigenvalues"""
    n = len(A)
    out = {}
    for a in values:
        P = eye(n)
        for b in values:
            if b != a:
                P = mm(P, sc(Fr(1) / (a - b), add(A, sc(b, eye(n)), -1)))
        out[a] = P
    return out


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def tr_(M):
    return [list(r) for r in zip(*M)]


def rand_orthogonal(n):
    """Cayley transform of a random rational skew matrix: orthogonal with rational entries"""
    while True:
        S = zero(n)
        for i in range(n):
            for j in range(i + 1, n):
                S[i][j] = Fr(random.randint(-2, 2), random.randint(1, 3))
                S[j][i] = -S[i][j]
        try:
            return mm(add(eye(n), S, -1), inv(add(eye(n), S)))
        except StopIteration:
            continue


def diag(d):
    return [[d[i] if i == j else Fr(0) for j in range(len(d))] for i in range(len(d))]


def poly_AB(A, B):                       # p(A, B) = A^2 B + 3 B - 2 A, and p on numbers
    return add(add(mm(mm(A, A), B), sc(Fr(3), B)), sc(Fr(2), A), -1)


def p_num(a, b):
    return a * a * b + 3 * b - 2 * a


for trial in range(12):
    n = 6
    V = rand_orthogonal(n)
    Vt = tr_(V)
    da = [Fr(random.choice((1, 2, 5))) for _ in range(n)]              # repeated values allowed
    db = [Fr(random.choice((-2, 3, 7))) for _ in range(n)]
    A = mm(mm(V, diag(da)), Vt)
    B = mm(mm(V, diag(db)), Vt)
    PA = spectral_projections(A, sorted(set(da)))                      # polynomials in A alone
    PB = spectral_projections(B, sorted(set(db)))                      # polynomials in B alone
    ok("self-adjoint commuting operators; their spectral projections are self-adjoint and commute, trial %d" % trial,
       mm(V, Vt) == eye(n) and A == tr_(A) and B == tr_(B) and mm(A, B) == mm(B, A)
       and all(P == tr_(P) for P in list(PA.values()) + list(PB.values()))
       and all(mm(P, Q) == mm(Q, P) for P in PA.values() for Q in PB.values()))
    ok("the spectral projections are a resolution of the identity, trial %d" % trial,
       all(mm(P, P) == P for P in PA.values()) and sum((trace(P) for P in PA.values()), Fr(0)) == n
       and all(mm(PA[a], PA[b]) == zero(n) for a in PA for b in PA if a != b))
    J = {(a, b): mm(PA[a], PB[b]) for a in PA for b in PB}
    ok("the joint projections are idempotent, mutually orthogonal and add to the identity, trial %d" % trial,
       all(mm(P, P) == P for P in J.values()) and all(mm(J[k], J[l]) == zero(n) for k in J for l in J if k != l)
       and [[sum(J[k][i][j] for k in J) for j in range(n)] for i in range(n)] == eye(n))
    ok("on each joint projection the pair of values is the joint label, trial %d" % trial,
       all(mm(A, J[(a, b)]) == sc(a, J[(a, b)]) and mm(B, J[(a, b)]) == sc(b, J[(a, b)]) for (a, b) in J))
    ok("the rank of a joint projection is the number of basis vectors with that pair of values, trial %d" % trial,
       all(trace(J[(a, b)]) == sum(1 for i in range(n) if da[i] == a and db[i] == b) for (a, b) in J))
    full = [k for k in J if trace(J[k]) > 0]
    states = {k: sc(Fr(1) / trace(J[k]), J[k]) for k in full}
    ok("every state carried by one joint projection is a state (self-adjoint, positive, trace one) with sharp readings of both, trial %d" % trial,
       all(r == tr_(r) and trace(r) == 1 and mm(r, r) == sc(Fr(1) / trace(J[k]), r) for k, r in states.items())
       and all(trace(mm(A, r)) == k[0] and trace(mm(mm(A, A), r)) == k[0] ** 2 and trace(mm(B, r)) == k[1]
               and trace(mm(mm(B, B), r)) == k[1] ** 2 for k, r in states.items()))
    # a general state: M M^T normalized; its reading of a polynomial in A and B is the weighted mean over the joint labels
    M = [[Fr(random.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    rho = mm(M, tr_(M))
    rho = sc(Fr(1) / trace(rho), rho)
    w = {k: trace(mm(rho, J[k])) for k in J}
    ok("the weights of the joint labels in a state are non-negative and add to one; a polynomial in the two operators reads their weighted mean, trial %d" % trial,
       all(x >= 0 for x in w.values()) and sum(w.values()) == 1
       and trace(mm(rho, poly_AB(A, B))) == sum(p_num(a, b) * w[(a, b)] for (a, b) in J))
    # an operator commuting with both: selection rule and conservation of the joint weights
    T = mm(mm(V, [[Fr(random.randint(-2, 2)) + (5 if i == j else 0) if (da[i], db[i]) == (da[j], db[j]) else Fr(0) for j in range(n)] for i in range(n)]), Vt)
    try:
        Ti = inv(T)
    except StopIteration:
        T, Ti = eye(n), eye(n)
    ok("an operator commuting with both keeps every joint range, has no part between different joint labels, and keeps the joint weights, trial %d" % trial,
       mm(T, A) == mm(A, T) and mm(T, B) == mm(B, T) and all(mm(J[k], mm(T, J[k])) == mm(T, J[k]) for k in J)
       and all(mm(mm(J[k], T), J[l]) == zero(n) for k in J for l in J if k != l)
       and all(trace(mm(mm(mm(T, rho), Ti), J[k])) == w[k] for k in J))
    # control: an operator that does not commute with A fails to keep at least one range
    Tn = [[Fr(random.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
    if len(PA) > 1 and mm(Tn, A) != mm(A, Tn):
        ok("control: an operator that does not commute with the first operator fails to keep one of its ranges, trial %d" % trial,
           any(mm(P, mm(Tn, P)) != mm(Tn, P) for P in PA.values()))

# a commuting pair that is not built from a common diagonal form: operators on the two factors of a product
V1, V2 = rand_orthogonal(3), rand_orthogonal(2)
M1 = mm(mm(V1, diag([Fr(1), Fr(1), Fr(4)])), tr_(V1))
M2 = mm(mm(V2, diag([Fr(-1), Fr(2)])), tr_(V2))


def kron(A_, B_):
    return [[A_[i][j] * B_[k][l] for j in range(len(A_)) for l in range(len(B_))] for i in range(len(A_)) for k in range(len(B_))]


A = kron(M1, eye(2))
B = kron(eye(3), M2)
PA = spectral_projections(A, [Fr(1), Fr(4)])
PB = spectral_projections(B, [Fr(-1), Fr(2)])
ok("operators on the two factors of a product commute; the joint projections have the ranks 2, 2, 1, 1",
   mm(A, B) == mm(B, A) and sorted(trace(mm(P, Q)) for P in PA.values() for Q in PB.values()) == [1, 1, 2, 2]
   and all(mm(mm(P, Q), mm(P, Q)) == mm(P, Q) for P in PA.values() for Q in PB.values()))
# completeness: with a third commuting operator every joint range has dimension one
C3 = kron(mm(mm(V1, diag([Fr(0), Fr(6), Fr(0)])), tr_(V1)), eye(2))
PC = spectral_projections(C3, [Fr(0), Fr(6)])
ranks = [trace(mm(mm(P, Q), R)) for P in PA.values() for Q in PB.values() for R in PC.values()]
ok("a third commuting operator splits the degenerate ranges: every non-empty joint range then has dimension one (a complete family)",
   mm(C3, A) == mm(A, C3) and sorted(r for r in ranks if r) == [1] * 6)

# values must be distinct: with coinciding values the projections are not functions of the operator
P1 = [[Fr(1), Fr(0)], [Fr(0), Fr(0)]]
P2 = add(eye(2), P1, -1)
Q1 = [[Fr(1, 2), Fr(1, 2)], [Fr(1, 2), Fr(1, 2)]]
A7 = add(sc(Fr(7), P1), sc(Fr(7), P2))
B2 = add(sc(Fr(3), Q1), sc(Fr(-1), add(eye(2), Q1, -1)))
ok("control: with coinciding values (7 P1 + 7 P2) the operators commute and the given projections do not",
   mm(A7, B2) == mm(B2, A7) and mm(P1, Q1) != mm(Q1, P1))
# two operators that do not commute
A = [[Fr(1), Fr(0)], [Fr(0), Fr(-1)]]
B = [[Fr(0), Fr(1)], [Fr(1), Fr(0)]]
PA = spectral_projections(A, [Fr(-1), Fr(1)])
PB = spectral_projections(B, [Fr(-1), Fr(1)])
ok("two non-commuting operators: the product of two spectral projections is not a projection, and no eigenvector is common",
   mm(A, B) != mm(B, A) and mm(mm(PA[Fr(1)], PB[Fr(1)]), mm(PA[Fr(1)], PB[Fr(1)])) != mm(PA[Fr(1)], PB[Fr(1)])
   and all(mm(P, Q) != mm(Q, P) for P in PA.values() for Q in PB.values()))
A3 = diag([Fr(1), Fr(2), Fr(3)])
B3 = [[Fr(5), Fr(0), Fr(0)], [Fr(0), Fr(0), Fr(1)], [Fr(0), Fr(1), Fr(0)]]
e1 = [[Fr(1)], [Fr(0)], [Fr(0)]]
ok("two non-commuting operators can share an eigenvector: a joint label (1, 5) on a proper subspace",
   mm(A3, B3) != mm(B3, A3) and mm(A3, e1) == e1 and mm(B3, e1) == sc(Fr(5), e1))
Po = [[Fr(1), Fr(0)], [Fr(0), Fr(0)]]
Qo = [[Fr(1), Fr(1)], [Fr(0), Fr(0)]]
ok("for projections that are not self-adjoint a product can be idempotent without commutation",
   mm(Qo, Qo) == Qo and mm(mm(Po, Qo), mm(Po, Qo)) == mm(Po, Qo) and mm(Po, Qo) != mm(Qo, Po))
# without self-adjointness the weights of a genuine state need not lie between zero and one
Pob = [[Fr(1), Fr(3)], [Fr(0), Fr(0)]]
rho = [[Fr(1, 2), Fr(1, 2)], [Fr(1, 2), Fr(1, 2)]]
ok("for a diagonalizable operator that is not self-adjoint the weights of a state can be 2 and -1",
   mm(Pob, Pob) == Pob and mm(rho, rho) == rho and trace(mm(rho, Pob)) == 2 and trace(mm(rho, add(eye(2), Pob, -1))) == -1)
# a state with weights in two ranges: no joint label, a weighted mean as reading; one operator can still be sharp
D1, D2 = diag([Fr(1), Fr(1), Fr(4)]), diag([Fr(-1), Fr(2), Fr(2)])
rho = diag([Fr(1, 4), Fr(3, 4), Fr(0)])
ok("a state with weights 1/4 and 3/4 in two joint ranges: the first operator is sharp, the second reads the weighted mean 5/4 with a spread",
   trace(mm(rho, D1)) == 1 and trace(mm(rho, mm(D1, D1))) == 1 and trace(mm(rho, D2)) == Fr(5, 4)
   and trace(mm(rho, mm(D2, D2))) != Fr(5, 4) ** 2)

# ---------------------------------------------------------------- labels of representations
h = Fr(1, 2)
sx = [[Fr(0), h], [h, Fr(0)]]
sz = [[h, Fr(0)], [Fr(0), -h]]
syi = [[Fr(0), h], [-h, Fr(0)]]                      # i times the second matrix, real
I2 = eye(2)
Jx = add(kron(sx, I2), kron(I2, sx))
Jz = add(kron(sz, I2), kron(I2, sz))
Jyi = add(kron(syi, I2), kron(I2, syi))
Cas = add(add(mm(Jx, Jx), mm(Jz, Jz)), mm(Jyi, Jyi), -1)          # Jy^2 = -(i Jy)^2
Pt = sc(Fr(1, 2), Cas)                                             # projector on the value 2 (values 0 and 2)
ok("two spins one half: the invariant has the value 2 on a range of dimension three",
   mm(Pt, Pt) == Pt and trace(Pt) == 3 and mm(Cas, Pt) == sc(Fr(2), Pt))
ok("the generators map the block into itself and the invariant keeps its value there",
   all(mm(G, Pt) == mm(Pt, G) and mm(Cas, mm(G, Pt)) == sc(Fr(2), mm(G, Pt)) for G in (Jx, Jz, Jyi)))
ok("inside the block the third component gives a second label with the values 1, 0, -1, each once",
   sorted(trace(mm(P, Pt)) for P in spectral_projections(Jz, [Fr(-1), Fr(0), Fr(1)]).values()) == [1, 1, 1])
# an operator that does not commute with the third component can keep one weight vector and must move another
J3 = diag([Fr(1), Fr(0), Fr(-1)])
Tk = [[Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(0), Fr(1)], [Fr(0), Fr(1), Fr(0)]]
W = spectral_projections(J3, [Fr(1), Fr(0), Fr(-1)])
ok("an operator not commuting with the third component keeps the top weight vector and fails to keep another weight range",
   mm(Tk, J3) != mm(J3, Tk) and mm(Tk, e1) == e1 and any(mm(P, mm(Tk, P)) != mm(Tk, P) for P in W.values()))
# three spins one half: the class one half occurs twice
I4 = eye(4)


def three(a, b, c):
    return kron(kron(a, b), c)


def total(sg):
    return add(add(three(sg, I2, I2), three(I2, sg, I2)), three(I2, I2, sg))


Kx, Kz, Kyi = total(sx), total(sz), total(syi)
Cas3 = add(add(mm(Kx, Kx), mm(Kz, Kz)), mm(Kyi, Kyi), -1)
Phi = sc(Fr(1, 3), add(Cas3, sc(Fr(3, 4), eye(8)), -1))          # value 15/4
Plo = add(eye(8), Phi, -1)                                        # value 3/4
ok("three spins one half: the invariant has the values 15/4 and 3/4 on two blocks of dimension four",
   mm(Phi, Phi) == Phi and trace(Phi) == 4 and trace(Plo) == 4 and mm(Cas3, Phi) == sc(Fr(15, 4), Phi)
   and mm(Cas3, Plo) == sc(Fr(3, 4), Plo))
ok("the block of the value 3/4 has dimension four = two (carrier) times two (multiplicity): each weight occurs twice in it",
   [trace(mm(P, Plo)) for P in spectral_projections(Kz, [Fr(-3, 2), Fr(-1, 2), Fr(1, 2), Fr(3, 2)]).values()] == [0, 2, 2, 0])
S12 = add(add(three(sx, sx, I2), three(sz, sz, I2)), three(syi, syi, I2), -1)       # the product of the first two spins
PS = spectral_projections(S12, [Fr(-3, 4), Fr(1, 4)])
ok("an operator commuting with the whole action separates the two copies, which the invariant does not: ranks 2 and 2 inside the block",
   all(mm(S12, G) == mm(G, S12) for G in (Kx, Kz, Kyi)) and mm(S12, Plo) == mm(Plo, S12)
   and sorted(trace(mm(P, Plo)) for P in PS.values()) == [2, 2])

# ---------------------------------------------------------------- readings with units
for trial in range(20):
    q, qref = Fr(random.randint(1, 50)), Fr(random.randint(1, 50))
    u = Fr(random.randint(1, 9), random.randint(1, 9))
    if (q / u) / (qref / u) != q / qref:
        raise SystemExit("FAILED ratio under a change of unit")
ok("a reading with a fixed zero: the ratio to a reference does not depend on the unit, 20 random cases", True)
ok("a reading with a free zero: the ratio of values changes with the zero", (Fr(3) + 1) / (Fr(2) + 1) != Fr(3, 2))
for trial in range(20):
    x, x0 = Fr(random.randint(-9, 9)), Fr(random.randint(-9, 9))
    x1 = x0 + random.randint(1, 9)
    c, u = Fr(random.randint(-9, 9)), Fr(random.randint(1, 9), random.randint(1, 9))
    f = lambda y: (y + c) / u
    if (f(x) - f(x0)) / (f(x1) - f(x0)) != (x - x0) / (x1 - x0):
        raise SystemExit("FAILED ratio of differences")
ok("a reading with a free zero: the ratio of differences depends neither on the zero nor on the unit, 20 random cases", True)
for trial in range(30):
    k, p = Fr(random.randint(1, 9), random.randint(1, 5)), random.choice((-2, -1, 1, 2, 3))
    q2 = Fr(random.randint(1, 9))
    q1 = k * q2 ** p
    u1, u2 = Fr(random.randint(2, 9)), Fr(random.randint(2, 9))
    if q1 / u1 != (k * u2 ** p / u1) * (q2 / u2) ** p:
        raise SystemExit("FAILED power law under a change of units")
    if u2 ** p != u1 and q1 / u1 == k * (q2 / u2) ** p:
        raise SystemExit("FAILED control with the constant not rescaled")
ok("a power law keeps its form with the constant rescaled by u2^p / u1, and not with the constant left as it was, 30 random cases", True)
for trial in range(20):
    a, b = Fr(random.randint(1, 9)), Fr(random.randint(1, 9))
    q2 = Fr(random.randint(1, 9))
    q1 = a * q2 + b
    u1, u2 = Fr(random.randint(2, 9)), Fr(random.randint(2, 9))
    if q1 / u1 != (a * u2 / u1) * (q2 / u2) + b / u1:
        raise SystemExit("FAILED relation with two constants")
ok("a relation with two constants keeps its form when both constants are rescaled, 20 random cases", True)
fpow = lambda x: x ** 3
faff = lambda x: x + 1
ok("with one multiplicative constant: a power satisfies f(l x) = g(l) f(x), and x + 1 does not",
   fpow(Fr(2) * 5) / fpow(Fr(5)) == fpow(Fr(2) * 7) / fpow(Fr(7)) and faff(Fr(2) * 1) / faff(Fr(1)) != faff(Fr(2) * 2) / faff(Fr(2)))


def rank(M):
    M = [r[:] for r in M]
    rk = 0
    for c in range(len(M[0])):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk


E3 = [[Fr(1), Fr(0), Fr(0)], [Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1)]]           # rows: units; columns: readings
E4 = [r + [x] for r, x in zip(E3, (Fr(1), Fr(-1), Fr(0)))]                          # with a constant of unit u1 / u2
ok("three readings with independent units have no unit-free product of powers; with one constant of unit u1/u2 there is exactly one",
   3 - rank(E3) == 0 and 4 - rank(E4) == 1)
okc("if two proportionalities hold, the third constant is the product of the two",
   all((Fr(k12) * k23) * q3 == Fr(k12) * (Fr(k23) * q3) for k12 in (2, 5) for k23 in (3, 7) for q3 in (1, 4)))
# the three readings of P10 in the branch omega^2 = c^2 k^2 + Om^2, with a reference C for the energy
for trial in range(20):
    a_, c_, Om = Fr(random.randint(1, 5)), Fr(random.randint(1, 5)), Fr(random.randint(1, 5))
    kk = Fr(1, random.randint(50, 99))
    # omega(k) = Om + c^2 k^2 / (2 Om) + O(k^4): the second derivative at rest is c^2 / Om
    if (Om + c_ ** 2 * kk ** 2 / (2 * Om)) ** 2 - (c_ ** 2 * kk ** 2 + Om ** 2) != c_ ** 4 * kk ** 4 / (4 * Om ** 2):
        raise SystemExit("FAILED expansion at rest")
    m = a_ / (c_ ** 2 / Om)
    C1, C2 = Fr(random.randint(0, 9)), Fr(random.randint(10, 19))
    if not (C1 + a_ * Om != C2 + a_ * Om and (C1 + a_ * Om) - C1 == m * c_ ** 2):
        raise SystemExit("FAILED rest energy with a reference")
okc("in the square-root branch the mass a / omega''(0) does not see the reference of energy, and the rest energy above the reference is m c^2, 20 random cases", True)
aw, bw = Fr(3), Fr(2)
om = lambda k, V: (bw * k * k + V) / aw
second = lambda V: (om(Fr(1, 7), V) + om(Fr(-1, 7), V) - 2 * om(Fr(0), V)) * 49          # exact for a quadratic
ok("degeneracy: in the branch a omega = b k^2 + V two levels V give different rest energies and one mass a^2 / 2b",
   aw * om(Fr(0), Fr(1)) != aw * om(Fr(0), Fr(4)) and aw / second(Fr(1)) == aw / second(Fr(4)) == aw ** 2 / (2 * bw))
for trial in range(20):
    qa, qb, Ef = Fr(random.randint(1, 9)), Fr(random.randint(-9, -1)), Fr(random.randint(1, 9))
    u = Fr(random.randint(2, 9))
    if not ((qa / u) * (u * Ef) == qa * Ef and ((qa / u) * (u * Ef)) / ((qb / u) * (u * Ef)) == qa / qb):
        raise SystemExit("FAILED charge and field units")
ok("only the product of charge and field is read: a change of the unit of charge with the inverse change of the field changes nothing, and the ratio of two charges in one field is unit-free and signed, 20 random cases", True)
structs = [(1, 2), (2, 1), (0, 3)]
ok("degeneracy in general: distinct structures share a reading, and a second reading separates them",
   len({a + b for a, b in structs}) == 1 and len({a - b for a, b in structs}) == 3)

print("CHECKS PASSED: %d" % N_OK)
