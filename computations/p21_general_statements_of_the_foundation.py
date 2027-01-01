"""P21: general statements at the level of the foundation.

Examples and counterexamples for the general definitions and propositions of the note.
Standard library only; exact arithmetic where the statement is exact.
"""
import itertools
import math
import random
from fractions import Fraction as Fr

random.seed(20261223)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ---------------------------------------------------------------- I.1, I.3: partial actions
X = list(range(6))


def rand_partial():
    return {x: random.choice(X) for x in X if random.random() < 0.7}


def pcomp(g, f):
    return {x: g[f[x]] for x in f if f[x] in g}


for trial in range(200):
    f, g, h = rand_partial(), rand_partial(), rand_partial()
    if pcomp(h, pcomp(g, f)) != pcomp(pcomp(h, g), f):
        raise SystemExit("FAILED associativity of partial composition")
    gf = pcomp(g, f)
    if set(gf) != {x for x in f if f[x] in g}:
        raise SystemExit("FAILED domain of a composite")
ok("partial actions: composition associative and defined exactly where both steps are, 200 random triples (each compared above)", len(X) == 6)
# typed actions: object type and output type may differ (three finite types)
Sx, Mx, Nx = list(range(4)), list("abcde"), [True, False]
for trial in range(100):
    f = {x: random.choice(Mx) for x in Sx if random.random() < 0.7}
    g = {m: random.choice(Nx) for m in Mx if random.random() < 0.7}
    h = {b: random.choice(Sx) for b in Nx if random.random() < 0.7}
    if pcomp(h, pcomp(g, f)) != pcomp(pcomp(h, g), f) or set(pcomp(g, f)) != {x for x in f if f[x] in g}:
        raise SystemExit("FAILED typed composition")
ok("typed actions between three different types: composition associative, defined exactly where both steps are, 100 random triples", len(Mx) == 5)
noncomm = sum(1 for _ in range(200) if (lambda a, b: pcomp(a, b) != pcomp(b, a))(rand_partial(), rand_partial()))
ok("partial actions: most random pairs do not commute (%d of 200)" % noncomm, noncomm > 150)
ok("a general action need not be an associative operation (subtraction)", (5 - 3) - 1 != 5 - (3 - 1))
# an action with no split between action and state: one set, a binary operation; the induced maps still compose associatively
op = {(a, b): (a * a + b) % 5 for a in range(5) for b in range(5)}
ind = lambda a: {g: op[(a, g)] for g in range(5)}
ok("self-action on one set: the operation is not associative, the induced maps compose associatively",
   any(op[(op[(a, b)], c)] != op[(a, op[(b, c)])] for a in range(5) for b in range(5) for c in range(5))
   and all(pcomp(ind(a), pcomp(ind(b), ind(c))) == pcomp(pcomp(ind(a), ind(b)), ind(c)) for a in range(5) for b in range(5) for c in range(5)))
# invertibility of an action on its domain: exactly when it is injective there
for trial in range(50):
    f = rand_partial()
    inj = len(set(f.values())) == len(f)
    inv = {v: k for k, v in f.items()}
    ok("an action has an inverse on its range exactly when it is injective, trial %d" % trial, inj == all(inv[f[x]] == x for x in f))
# local actions on different members commute; on the same member they need not
G = [3, 1, 4]
u = lambda G, i, fn: [fn(v) if k == i else v for k, v in enumerate(G)]
ok("local actions on different members, each a map of its own member alone, commute", u(u(G, 0, lambda v: v + 1), 2, lambda v: 2 * v) == u(u(G, 2, lambda v: 2 * v), 0, lambda v: v + 1))
# control: an action that changes one member by a map depending on another member need not commute
a12 = lambda H: [H[0] + H[1], H[1]]
a21 = lambda H: [H[0], H[1] + H[0]]
ok("control: changes of different members that depend on the other member need not commute", a21(a12([1, 1])) != a12(a21([1, 1])))
ok("local actions on the same member need not commute", u(u(G, 0, lambda v: v + 1), 0, lambda v: 2 * v) != u(u(G, 0, lambda v: 2 * v), 0, lambda v: v + 1))
# aggregation: the mean of two is not associative; the aggregation carrying weights is, and is the mean of all
mean2 = lambda a, b: (a + b) / 2
ok("the mean of two is not an associative aggregation", mean2(mean2(Fr(0), Fr(0)), Fr(4)) != mean2(Fr(0), mean2(Fr(0), Fr(4))))
wagg = lambda p, q: (p[0] + q[0], (p[0] * p[1] + q[0] * q[1]) / (p[0] + q[0]))
for trial in range(100):
    pts = [(Fr(random.randint(1, 9)), Fr(random.randint(-9, 9), random.randint(1, 5))) for _ in range(4)]
    a = wagg(wagg(wagg(pts[0], pts[1]), pts[2]), pts[3])
    b = wagg(pts[0], wagg(pts[1], wagg(pts[2], pts[3])))
    c = wagg(wagg(pts[2], pts[0]), wagg(pts[3], pts[1]))
    tot = sum(w for w, _ in pts)
    if not (a == b == c == (tot, sum(w * x for w, x in pts) / tot)):
        raise SystemExit("FAILED weighted aggregation")
ok("the aggregation that carries weights is associative, commutative, and gives the weighted mean of all, 100 random families", True)
# a collective action commuting with the aggregation: a common shift does, a common squaring does not
pts = [(Fr(1), Fr(2)), (Fr(3), Fr(-1))]
ok("a common shift commutes with the aggregation, a common squaring does not",
   wagg((pts[0][0], pts[0][1] + 5), (pts[1][0], pts[1][1] + 5))[1] == wagg(*pts)[1] + 5
   and wagg((pts[0][0], pts[0][1] ** 2), (pts[1][0], pts[1][1] ** 2))[1] != wagg(*pts)[1] ** 2)

# ---------------------------------------------------------------- I.4: structured zero
# rule and argument changed together: P'(phi z) = psi(P z) with psi vanishing only at zero keeps the zero set
P = lambda z: z[0] - z[1]
phi = lambda z: (3 * z[0] + 1, 3 * z[1] + 1)
P2 = lambda z: (z[0] - z[1]) ** 3
grid = [(Fr(a), Fr(b)) for a in range(-4, 5) for b in range(-4, 5)]
ok("a joint change of rule and argument intertwined by a map vanishing only at zero keeps the zero set",
   all((P(z) == 0) == (P2(phi(z)) == 0) for z in grid))
ok("control: a map psi with a further zero enlarges the zero set", any((P(z) == 0) != ((P(z) * (P(z) - 1)) == 0) for z in grid))
# differentiable case: f(t) = P(lam(t), Z(t)); rate = (dP/dlam) lam' + (dP/dZ) Z' : the two changes separated
Pl = lambda lam, Z: lam * Z - 1.0                      # readout rule depends on lam
for trial in range(20):
    lam = lambda t, a=random.uniform(0.5, 2): a + 0.3 * t
    Zc = lambda t, lam=lam: 1.0 / lam(t)               # the argument follows the rule: the reading stays zero
    Zf = lambda t, lam=lam: 1.0 / lam(0)               # the argument does not follow
    h = 1e-6
    t0 = random.uniform(0, 1)
    rate = lambda Zp: Zp(t0) * (lam(t0 + h) - lam(t0 - h)) / (2 * h) + lam(t0) * (Zp(t0 + h) - Zp(t0 - h)) / (2 * h)
    tot = lambda Zp: (Pl(lam(t0 + h), Zp(t0 + h)) - Pl(lam(t0 - h), Zp(t0 - h))) / (2 * h)
    ok("the rate of the reading is the change of the rule plus the change of the argument, trial %d" % trial,
       abs(rate(Zc) - tot(Zc)) < 1e-6 and abs(rate(Zf) - tot(Zf)) < 1e-6)
    ok("the reading stays zero along the path where the two changes cancel, and leaves zero where they do not, trial %d" % trial,
       abs(Pl(lam(t0), Zc(t0))) < 1e-12 and abs(rate(Zc)) < 1e-6 and (t0 < 1e-3 or abs(Pl(lam(t0), Zf(t0))) > 1e-4))
# the tangent condition at one parameter is necessary and not sufficient
ok("control: a vanishing rate at the start alone does not keep the reading zero (t squared)", (0.0 ** 2 == 0.0) and (2 * 0.0 == 0.0) and (0.5 ** 2 != 0.0))

# ---------------------------------------------------------------- I.5: common solution set
rels = [lambda g: (g * g - g) % 7 == 0, lambda g: (g * g * g - g) % 7 == 0]
S = [g for g in range(7) if all(r(g) for r in rels)]
ok("a common solution set: existence", S == [0, 1])
ok("closure differs from existence: the set is kept by squaring and not by adding one",
   all((g * g) % 7 in S for g in S) and not all((g + 1) % 7 in S for g in S))
perms = [p for p in itertools.permutations(range(7)) if all(r(g) == r(p[g]) for r in rels for g in range(7))]
ok("the invertible maps preserving each relation in both directions form a group and preserve the common set (%d maps)" % len(perms),
   all(tuple(p[q[g]] for g in range(7)) in perms for p in perms for q in perms) and all(sorted(p[g] for g in S) == S for p in perms))
# a map preserving the relations in both directions need not be invertible: the preserving maps form a monoid
collapse = {0: 0, 1: 0, 2: 2, 3: 2}
Sc = {0, 1}
ok("control: a map preserving a relation in both directions need not be invertible",
   all((g in Sc) == (collapse[g] in Sc) for g in range(4)) and len(set(collapse.values())) < 4)
ok("joint compatibility can fail though each relation has solutions", [g for g in range(7) if (g - 1) % 7 == 0 and (g - 2) % 7 == 0] == [])
# integrability of a one-form: closed is not exact on a domain with a hole; the period decides
def period(cx, cy, r, n=20000):
    tot = 0.0
    for k in range(n):
        t0, t1 = 2 * math.pi * k / n, 2 * math.pi * (k + 1) / n
        x, y = cx + r * math.cos((t0 + t1) / 2), cy + r * math.sin((t0 + t1) / 2)
        dx, dy = r * (math.cos(t1) - math.cos(t0)), r * (math.sin(t1) - math.sin(t0))
        tot += (-y * dx + x * dy) / (x * x + y * y)
    return tot
ok("the angle form: period 2 pi around the hole, zero around a loop that does not enclose it",
   abs(period(0, 0, 1) - 2 * math.pi) < 1e-6 and abs(period(3, 0, 1)) < 1e-6)
hh = 1e-5
curl = lambda x, y: ((lambda X, Y: X / (X * X + Y * Y))(x + hh, y) - (lambda X, Y: X / (X * X + Y * Y))(x - hh, y)) / (2 * hh) \
    - ((lambda X, Y: -Y / (X * X + Y * Y))(x, y + hh) - (lambda X, Y: -Y / (X * X + Y * Y))(x, y - hh)) / (2 * hh)
ok("it is closed away from the hole", all(abs(curl(x, y)) < 1e-6 for x, y in ((1.0, 0.5), (-0.7, 1.2), (2.0, -1.0))))

# ---------------------------------------------------------------- I.8: composable evolution
frames = {a: random.sample(range(6), 6) for a in range(4)}
inv = lambda p: [p.index(k) for k in range(6)]
U = lambda b, a: [frames[b][inv(frames[a])[x]] for x in range(6)]
ok("frames give a composable evolution with identities",
   all([U(c, b)[U(b, a)[x]] for x in range(6)] == U(c, a) for a in range(4) for b in range(4) for c in range(4)) and all(U(a, a) == list(range(6)) for a in range(4)))
ok("it is invertible and factors through any reference parameter",
   all([U(a, b)[U(b, a)[x]] for x in range(6)] == list(range(6)) for a in range(4) for b in range(4))
   and all([U(b, 0)[U(0, a)[x]] for x in range(6)] == U(b, a) for a in range(4) for b in range(4)))
ok("a family depending on both parameters need not be composable", (1 + (2 - 1) ** 2) * (1 + (1 - 0) ** 2) != (1 + (2 - 0) ** 2))
f = lambda t: abs(t) + 1
ok("composable without a generator: a ratio of a function that has no derivative at one parameter",
   all(abs(f(c) / f(b) * (f(b) / f(a)) - f(c) / f(a)) < 1e-12 for a in (-1, 0, 2) for b in (-1, 0, 2) for c in (-1, 0, 2))
   and abs((f(1e-6) - f(0)) / 1e-6 - (f(0) - f(-1e-6)) / 1e-6) > 1)
# a constraint is a separate datum: the same composable evolution carries one constraint and not another
shift = lambda b, a: (lambda x: x + 2 * (b - a))                      # composable: shifts add
ok("the shift by twice the difference of parameters is composable",
   all(shift(c, b)(shift(b, a)(x)) == shift(c, a)(x) for a in range(3) for b in range(3) for c in range(3) for x in range(5)))
ok("it carries the constraint of being even and does not carry the constraint of being at most four",
   all(shift(b, a)(x) % 2 == 0 for a in range(3) for b in range(3) for x in range(0, 6, 2))
   and not all(shift(b, a)(x) <= 4 for a in range(3) for b in range(3) for x in range(5)))
# an ordered evolution can be composable without being invertible
proj = lambda b, a: (lambda v: v if a == b else (v[0], 0))
ok("an ordered evolution (a <= b): composable and not injective",
   all(proj(c, b)(proj(b, a)(v)) == proj(c, a)(v) for a in range(3) for b in range(a, 3) for c in range(b, 3) for v in ((1, 2), (0, 5)))
   and proj(1, 0)((0, 1)) == proj(1, 0)((0, 2)))
# differentiable case: the generator does not depend on the starting parameter
V = lambda t: [[math.cosh(t), math.sinh(2 * t)], [0.0, math.exp(-t)]]
def m2(A, B): return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def i2(A):
    d = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]
gen = lambda b, a, h=1e-6: m2([[(m2(V(b + h), i2(V(a)))[i][j] - m2(V(b - h), i2(V(a)))[i][j]) / (2 * h) for j in range(2)] for i in range(2)], i2(m2(V(b), i2(V(a)))))
ok("the generator of a composable differentiable evolution does not depend on the start",
   max(abs(gen(0.7, 0.1)[i][j] - gen(0.7, -0.4)[i][j]) for i in range(2) for j in range(2)) < 1e-6)

# ---------------------------------------------------------------- I.9: indexed families
Xs = list(range(5))
Gf = [random.randint(-9, 9) for _ in Xs]
def act_index(tau, Gm):                     # (tau G)_x = G_{tau^-1 x}: the value at x is moved to tau(x)
    out = [None] * len(Gm)
    for x in range(len(Gm)):
        out[tau[x]] = Gm[x]
    return out


def act_fibre(g, Gm):
    return [g[x](Gm[x]) for x in range(len(Gm))]


for trial in range(50):
    tau = random.sample(Xs, 5)
    g = [lambda v, c=random.randint(-3, 3): v + c for _ in Xs]
    lhs = act_index(tau, act_fibre(g, Gf))                               # values changed, then index changed
    moved = [None] * 5
    for x in Xs:
        moved[tau[x]] = g[x]                                             # the change of values carried along
    rhs = act_fibre(moved, act_index(tau, Gf))
    if lhs != rhs:
        raise SystemExit("FAILED exchange of index and fibre transformations")
ok("a change of the values then of the index is the change of the index then the carried change of the values, 50 random cases", len(Xs) == 5)
tau = [1, 2, 0, 3, 4]
tinv = [tau.index(k) for k in Xs]
gshift = [lambda v: v + 1, lambda v: v + 2, lambda v: v + 3, lambda v: v, lambda v: v]
gorbit = [lambda v: v + 7, lambda v: v + 7, lambda v: v + 7, lambda v: v - 2, lambda v: v + 4]   # one change on each orbit of tau
ok("they do not commute in general, and do when the change of values is constant along the orbits",
   act_index(tau, act_fibre(gshift, Gf)) != act_fibre(gshift, act_index(tau, Gf))
   and act_index(tau, act_fibre(gorbit, Gf)) == act_fibre(gorbit, act_index(tau, Gf)))
Q = lambda v: v[0] + v[1]
H1 = lambda v: (v[1], 0)
H2 = lambda v: (0, -v[1])
Hs = lambda v: (H1(v)[0] + H2(v)[0], H1(v)[1] + H2(v)[1])
ok("a quantity conserved by the sum of two interactions (which is not zero) and by neither",
   all(Q(Hs(v)) == 0 for v in ((1, 0), (3, -2), (0, 1))) and Q(H1((0, 1))) != 0 and Q(H2((0, 1))) != 0 and Hs((0, 1)) != (0, 0))
ok("coexisting interactions need not commute", (lambda v: H1((v[1], v[0])))((1, 2)) != (lambda v: (H1(v)[1], H1(v)[0]))((1, 2)))

# ---------------------------------------------------------------- I.21: finite-resolution agreement
D = [k / 10 for k in range(11)]
O1 = lambda z: math.sin(z)
O2 = lambda z: z - z ** 3 / 6
O3 = lambda z: z
e12 = max(abs(O1(z) - O2(z)) for z in D)
e23 = max(abs(O2(z) - O3(z)) for z in D)
e13 = max(abs(O1(z) - O3(z)) for z in D)
ok("tolerances add under composition of comparisons", e13 <= e12 + e23 + 1e-15)
# with a map F that is not the identity the second comparison must hold on the image of the domain
Fm = lambda z: z + 1
A1 = lambda z: 0.0
A2 = lambda z: 0.0
A3 = lambda z: 0.0 if z == 0 else 100.0
ok("control: if the second comparison holds on the domain and not on its image, the tolerances do not add",
   abs(A1(0) - A2(Fm(0))) == 0 and abs(A2(0) - A3(0)) == 0 and abs(A1(0) - A3(Fm(Fm(0)) - 1)) == 100)
ok("for a finite domain the condition is a bound on the largest of the distances", max(abs(O1(z) - O2(z)) for z in D) == e12 and all(abs(O1(z) - O2(z)) <= e12 for z in D))
ok("agreement on a finite domain says nothing outside it", abs(O1(3.0) - O2(3.0)) > 100 * e12)
ok("zero tolerance on the domain is equality of the readings there and no more",
   max(abs((lambda z: z * (z - 1) * (z - 2))(z)) for z in (0, 1, 2)) == 0 and (lambda z: z * (z - 1) * (z - 2))(3) != 0)
ok("a Lipschitz change of calibration scales the tolerance", max(abs(3 * O1(z) - 3 * O2(z)) for z in D) <= 3 * e12 + 1e-15)
eta = 0.01
obs1 = [O1(z) + random.uniform(-eta, eta) for z in D]
obs2 = [O2(z) + random.uniform(-eta, eta) for z in D]
dobs = max(abs(a - b) for a, b in zip(obs1, obs2))
ok("observed values differ by at most the tolerance plus twice the error of observation, and conversely",
   dobs <= e12 + 2 * eta + 1e-15 and e12 <= dobs + 2 * eta + 1e-15)

print("CHECKS PASSED: %d" % N_OK)
