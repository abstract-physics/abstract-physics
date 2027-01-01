#!/usr/bin/env python3
"""U16: one product of directions and its two realizations.  Standard library only.
 1. The matrix M(u) of a direction u (traceless, self-adjoint, two by two).  For random directions:
    M(u) M(v) = (u.v) 1 + i M(u x v); the commutator over 2i is M(u x v); M(u)^2 = (u.u) 1.
 2. For a unit direction the eigenvalues of M(u) are +1 and -1 (trace nought, determinant -1), whatever the
    direction; (1 + M(u))/2 is a projection of trace one, and the mean of M(v) in it is u.v: the direction is
    read back from the state, continuously, while each single reading has two values; conversely every
    self-adjoint projection of trace one is such a state for one unit direction.
 3. Turning: U(theta) M(u) U(theta)* = M(R(theta) u) for the turning R about the third axis, U built from the
    half angle; after a full turn U = -1 and R is the identity; after two full turns U = 1.
    Control: with the whole angle in U the relation fails.
 4. The bracket in the normalization common to all sizes: S(u) = M(u)/2 satisfies S(u) S(v) - S(v) S(u) =
    i S(u x v); three matrices of size three give N(u) with the same relation, for random directions; the
    readings of N(m) for every unit m are -1, 0, 1 (N^3 = N, N^2 not 1), those of S(m) are +1/2 and -1/2.
    The generators of turnings of space, A(u): w -> u x w, satisfy A(u) A(v) - A(v) A(u) = A(u x v): the
    same bracket.  The product formula of part 1 holds for two copies of M side by side (size four) and
    fails for N: it belongs to the smallest irreducible size and to sums of copies of it.
 5. Turning about any axis n by the angle theta: U = cos(theta/2) 1 - i sin(theta/2) M(n) turns the direction
    by the usual formula of a turning about n.  For the matrices of size three a full turn about the third
    axis is +1, for size two it is -1.
 6. Not every state of two components is a direction: a mixture of two directions has a mean vector inside
    the ball.
"""
import cmath, math, random
random.seed(516)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
def M(u): return [[u[2], u[0] - 1j * u[1]], [u[0] + 1j * u[1], -u[2]]]
def mul(A, B): n = len(A); return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def add(A, B, c=1): return [[A[i][j] + c * B[i][j] for j in range(len(A))] for i in range(len(A))]
def sc(c, A): return [[c * x for x in r] for r in A]
def dist(A, B): return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A)))
def cross(u, v): return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
def dot(u, v): return sum(a * b for a, b in zip(u, v))
I2 = [[1, 0], [0, 1]]
for _ in range(40):
    u = [random.uniform(-1, 1) for _ in range(3)]; v = [random.uniform(-1, 1) for _ in range(3)]
    ok(dist(mul(M(u), M(v)), add(sc(dot(u, v), I2), sc(1j, M(cross(u, v))))) < 1e-13, "1 the product of two matrices of directions")
    ok(dist(sc(1 / 2j, add(mul(M(u), M(v)), mul(M(v), M(u)), -1)), M(cross(u, v))) < 1e-13, "1 the commutator over 2i is the matrix of the cross product")
    ok(dist(mul(M(u), M(u)), sc(dot(u, u), I2)) < 1e-13, "1 the square")
for _ in range(40):
    u = [random.gauss(0, 1) for _ in range(3)]; n = math.sqrt(dot(u, u)); u = [x / n for x in u]
    A = M(u); tr = A[0][0] + A[1][1]; det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    ok(abs(tr) < 1e-13 and abs(det + 1) < 1e-13, "2 the readings are +1 and -1 for every unit direction")
    P = sc(0.5, add(I2, A)); ok(dist(mul(P, P), P) < 1e-13 and abs(P[0][0] + P[1][1] - 1) < 1e-13, "2 a projection of trace one")
    v = [random.uniform(-1, 1) for _ in range(3)]; PM = mul(P, M(v))
    ok(abs(PM[0][0] + PM[1][1] - dot(u, v)) < 1e-13, "2 the mean of M(v) in the state of u is u.v")
for _ in range(10):
    z = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(2)]; nz = math.sqrt(sum(abs(x) ** 2 for x in z)); z = [x / nz for x in z]
    P = [[z[i] * z[j].conjugate() for j in range(2)] for i in range(2)]
    u = [2 * P[1][0].real, 2 * P[1][0].imag, (P[0][0] - P[1][1]).real]
    ok(abs(dot(u, u) - 1) < 1e-12 and dist(P, sc(0.5, add(I2, M(u)))) < 1e-12, "2 every self-adjoint projection of trace one is the state of a unit direction")
Q = [[1, 1], [0, 0]]
ok(dist(mul(Q, Q), Q) < 1e-15 and abs(Q[0][0] + Q[1][1] - 1) < 1e-15 and all(dist(Q, sc(0.5, add(I2, M(e)))) > 0.4 for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, -1])), "2 control: an idempotent of trace one that is not self-adjoint is no such state")
def U(th): return [[cmath.exp(-0.5j * th), 0], [0, cmath.exp(0.5j * th)]]
def dag(A): return [[A[j][i].conjugate() if isinstance(A[j][i], complex) else A[j][i] for j in range(len(A))] for i in range(len(A))]
def R(th, u): return [math.cos(th) * u[0] - math.sin(th) * u[1], math.sin(th) * u[0] + math.cos(th) * u[1], u[2]]
for _ in range(30):
    th = random.uniform(-7, 7); u = [random.uniform(-1, 1) for _ in range(3)]
    ok(dist(mul(mul(U(th), M(u)), dag(U(th))), M(R(th, u))) < 1e-12, "3 conjugation by the matrix of the half angle turns the direction")
    W = [[cmath.exp(-1j * th), 0], [0, cmath.exp(1j * th)]]
    if abs(math.sin(th)) > 0.2 and abs(u[0]) + abs(u[1]) > 0.2:
        ok(dist(mul(mul(W, M(u)), dag(W)), M(R(th, u))) > 1e-3, "3 control: with the whole angle the relation fails")
ok(dist(U(2 * math.pi), sc(-1, I2)) < 1e-12 and dist(U(4 * math.pi), I2) < 1e-12, "3 after a full turn the matrix is -1, after two it is 1")
ok(max(abs(a - b) for a, b in zip(R(2 * math.pi, [0.3, -0.4, 0.5]), [0.3, -0.4, 0.5])) < 1e-12, "3 after a full turn the direction has returned")
s = 1 / math.sqrt(2)
J = [[[0, s, 0], [s, 0, s], [0, s, 0]], [[0, -1j * s, 0], [1j * s, 0, -1j * s], [0, 1j * s, 0]], [[1, 0, 0], [0, 0, 0], [0, 0, -1]]]
I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
def N(u):
    out = [[0] * 3 for _ in range(3)]
    for k in range(3): out = add(out, sc(u[k], J[k]))
    return out
def A(u): return [[0, -u[2], u[1]], [u[2], 0, -u[0]], [-u[1], u[0], 0]]
def com(X, Y): return add(mul(X, Y), mul(Y, X), -1)
for _ in range(40):
    u = [random.uniform(-1, 1) for _ in range(3)]; v = [random.uniform(-1, 1) for _ in range(3)]; w = cross(u, v)
    ok(dist(com(sc(0.5, M(u)), sc(0.5, M(v))), sc(0.5j, M(w))) < 1e-13, "4 the bracket for size two in the common normalization")
    ok(dist(com(N(u), N(v)), sc(1j, N(w))) < 1e-13, "4 the same bracket for size three")
    ok(dist(com(A(u), A(v)), A(w)) < 1e-13, "4 the same bracket for the generators of turnings of space")
    ok(dist(mul(N(u), N(v)), add(sc(dot(u, v), I3), sc(1j, N(w)))) > 1e-3, "4 the product formula of part 1 fails for size three")
    D4 = lambda x: [[M(x)[i % 2][j % 2] if i // 2 == j // 2 else 0 for j in range(4)] for i in range(4)]
    I4 = [[float(i == j) for j in range(4)] for i in range(4)]
    ok(dist(mul(D4(u), D4(v)), add(sc(dot(u, v), I4), sc(1j, D4(w)))) < 1e-13, "4 the product formula holds for two copies side by side")
    m = [random.gauss(0, 1) for _ in range(3)]; nn = math.sqrt(dot(m, m)); m = [x / nn for x in m]
    ok(dist(mul(mul(N(m), N(m)), N(m)), N(m)) < 1e-12 and dist(mul(N(m), N(m)), I3) > 0.3, "4 the readings of size three are -1, 0, 1 for every unit direction")
for _ in range(30):
    n_ = [random.gauss(0, 1) for _ in range(3)]; nn = math.sqrt(dot(n_, n_)); n_ = [x / nn for x in n_]
    th = random.uniform(-6, 6); u = [random.uniform(-1, 1) for _ in range(3)]
    Un = add(sc(math.cos(th / 2), I2), sc(-1j * math.sin(th / 2), M(n_)))
    cu = cross(n_, u); turned = [math.cos(th) * u[k] + math.sin(th) * cu[k] + (1 - math.cos(th)) * dot(n_, u) * n_[k] for k in range(3)]
    ok(dist(mul(mul(Un, M(u)), dag(Un)), M(turned)) < 1e-12, "5 the turning about any axis by conjugation with the half angle")
E3 = [[cmath.exp(-2j * math.pi), 0, 0], [0, 1, 0], [0, 0, cmath.exp(2j * math.pi)]]
ok(dist(E3, I3) < 1e-12 and dist(U(2 * math.pi), sc(-1, I2)) < 1e-12, "5 a full turn is +1 on three components and -1 on two")
u = [0.0, 0.0, 1.0]; v = [1.0, 0.0, 0.0]
rho = add(sc(0.5 * 0.7, add(I2, M(u))), sc(0.5 * 0.3, add(I2, M(v))))
mean = [(lambda X: (X[0][0] + X[1][1]).real)(mul(rho, M(e))) for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]
ok(abs(math.sqrt(dot(mean, mean)) - math.sqrt(0.58)) < 1e-12 and dot(mean, mean) < 1, "6 a mixture has its mean vector inside the ball")
print("checks:", cnt[0])
print("OK")
