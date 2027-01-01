#!/usr/bin/env python3
"""J07 — criteria of full equivalence (DC VII.1–VII.3; package EG-6a).

Standard library only; exact (finite combinatorics and fractions).

  P1  The theorem of DC VII.1 on random pairs of finite models with common names of actions
      and tests: (a) the sets of complete records realized by the two models, computed from
      the records over all words up to a sufficient length; (b) independently, the coarsest
      relation between states of the two models that preserves readings and is preserved by
      actions, computed by partition refinement on the disjoint union, and whether it reaches
      every state on both sides.  (a) equal exactly when (b) total.  When it is, the induced
      classes are as many as the records.  The models are random, or one is built from the
      other by doubling states (then renamed: these must be equivalent), or by doubling and
      changing one reading or one action.
  P2  Limits of finite checks: the eventually zero strings and all strings (strings cut at a
      length N + 1) realize the same records for every list of tests that looks at fewer than
      N + 1 places (by the construction of the two sets), and differ on the complete records; two pairs of fair bits with equal laws of
      each coordinate and different joint laws.
  P3  DC (23a), (24): for random finite families and readouts, a bijection T with P_c = T P_d
      exists exactly when the fibres are equal (T searched by building its table); when an
      evolution U preserves the common classes, T U_d = U_c T; a case where U does not
      preserve the classes and no induced evolution exists.  The identity P_c R_d P_d = P_c
      when the reconstruction stays in the class.
  P4  DC VII.3: x -> x^3 on rationals of the unit interval is strictly increasing with
      |x^3 - y^3| <= 3 |x - y|, and x^3 / x is below any positive constant at small x: no lower
      bound of this kind.
"""
from fractions import Fraction as F
import itertools
import random

random.seed(20261229)
checks = 0
by_construction = 0


def ok(cond, what, constructed=False):
    """constructed=True marks a check that confirms a definition or a construction, or repeats
    another check, and cannot fail for a mathematical reason; such checks are counted separately."""
    global checks, by_construction
    if not cond:
        raise SystemExit("FAILED: " + what)
    if constructed:
        by_construction += 1
    else:
        checks += 1


def records(n, acts, tests, L):
    words = [w for l in range(L + 1) for w in itertools.product(range(len(acts)), repeat=l)]
    out = []
    for x in range(n):
        rec = []
        for w in words:
            y = x
            for a in w:
                y = acts[a][y]
            rec.append(tuple(t[y] for t in tests))
        out.append(tuple(rec))
    return out


def union_classes(nD, actsD, testsD, nC, actsC, testsC):
    """partition refinement on the disjoint union (states of C are shifted by nD)"""
    n = nD + nC
    acts = [aD + [nD + y for y in aC] for aD, aC in zip(actsD, actsC)]
    tests = [tD + tC for tD, tC in zip(testsD, testsC)]
    label = [tuple(t[x] for t in tests) for x in range(n)]
    while True:
        new = [(label[x],) + tuple(label[a[x]] for a in acts) for x in range(n)]
        if len(set(new)) == len(set(label)):
            return label, acts
        label = new


def random_model(n, na, nt):
    return [[random.randrange(n) for _ in range(n)] for _ in range(na)], [[random.randint(0, 1) for _ in range(n)] for _ in range(nt)]


def double_state(n, acts, tests):
    """a copy of one state: the new state behaves as the old one"""
    s = random.randrange(n)
    acts2 = [a + [a[s]] for a in acts]
    tests2 = [t + [t[s]] for t in tests]
    return n + 1, acts2, tests2


# ---------------------------------------------------------------- P1
print("P1  equal record images and full equivalence")
equal = unequal = 0
for trial in range(600):
    nD = random.randint(1, 6)
    na, nt = random.randint(1, 2), random.randint(1, 2)
    actsD, testsD = random_model(nD, na, nt)
    kind = trial % 4
    if kind == 0:
        nC = random.randint(1, 6)
        actsC, testsC = random_model(nC, na, nt)
    elif kind == 1:                                         # the same model with states doubled
        nC, actsC, testsC = nD, [list(a) for a in actsD], [list(t) for t in testsD]
        for _ in range(random.randint(1, 3)):
            nC, actsC, testsC = double_state(nC, actsC, testsC)
        perm = list(range(nC))
        random.shuffle(perm)                                # and renamed
        inv = [perm.index(i) for i in range(nC)]
        actsC = [[perm[a[inv[y]]] for y in range(nC)] for a in actsC]
        testsC = [[t[inv[y]] for y in range(nC)] for t in testsC]
    elif kind == 2:                                         # doubled, then one reading changed
        nC, actsC, testsC = double_state(nD, [list(a) for a in actsD], [list(t) for t in testsD])
        y = random.randrange(nC)
        testsC[0][y] = 1 - testsC[0][y]
    else:                                                   # doubled, then one action changed
        nC, actsC, testsC = double_state(nD, [list(a) for a in actsD], [list(t) for t in testsD])
        actsC[0][random.randrange(nC)] = random.randrange(nC)
    L = nD + nC
    recD, recC = records(nD, actsD, testsD, L), records(nC, actsC, testsC, L)
    images_equal = set(recD) == set(recC)
    label, acts = union_classes(nD, actsD, testsD, nC, actsC, testsC)
    clsD, clsC = set(label[:nD]), set(label[nD:])
    total = clsD == clsC                                    # every state has a partner on the other side
    ok(images_equal == total, "equal record images exactly when the coarsest correspondence is total")
    if kind == 1:
        ok(total, "a model with states doubled and renamed is equivalent to the original")
    if total:
        for a in acts:                                      # the map of classes intertwines the actions
            step = {}
            for x in range(nD + nC):
                ok(step.setdefault(label[x], label[a[x]]) == label[a[x]], "the action is well defined on classes of both models together", constructed=True)
        ok(len(clsD) == len(set(recD)), "as many classes as records")
        equal += 1
    else:
        unequal += 1
ok(equal >= 150 and unequal >= 150, "both outcomes occur")
print("    600 pairs of finite models (random; one doubled and renamed; one reading changed; one action changed):")
print("    the record images are equal exactly when the coarsest correspondence reaches every state of both;")
print("    then it is a bijection of the classes that intertwines the actions (%d equivalent, %d not)" % (equal, unequal))

# ---------------------------------------------------------------- P2
print("P2  limits of finite checks")
for N in range(2, 9):
    allstr = set(itertools.product((0, 1), repeat=N + 1))                  # strings cut at length N + 1
    evzero = {s for s in allstr if s[N] == 0}                              # zero at the last place kept
    for n in range(1, N + 1):
        ok({s[:n] for s in allstr} == {s[:n] for s in evzero}, "the same records for tests that look at fewer than N + 1 places", constructed=True)
    ok(allstr != evzero and (1,) * (N + 1) in allstr - evzero, "the complete records differ: all ones", constructed=True)
p = {(x, y): (F(1, 2) if x == y else F(0)) for x in (0, 1) for y in (0, 1)}
q = {(x, y): (F(1, 2) if x != y else F(0)) for x in (0, 1) for y in (0, 1)}
ok(all(sum(p[b, y] for y in (0, 1)) == sum(q[b, y] for y in (0, 1)) == F(1, 2) for b in (0, 1))
   and all(sum(p[x, b] for x in (0, 1)) == sum(q[x, b] for x in (0, 1)) == F(1, 2) for b in (0, 1)) and p != q,
   "equal laws of each coordinate, different joint laws")
print("    N = 2 … 8: every finite list of tests gives the same records for the two sets of strings, the complete")
print("    records differ; the pairs (B, B) and (B, 1 - B) have equal laws of each coordinate and different joint laws")

# ---------------------------------------------------------------- P3
print("P3  common generating data")
bij = nobij = conj = nocls = 0
for _ in range(800):
    n = random.randint(2, 8)
    Pd = [random.randint(0, 3) for _ in range(n)]
    if random.random() < 0.5:
        ren = list(range(4))
        random.shuffle(ren)
        Pc = [ren[v] for v in Pd]
    else:
        Pc = [random.randint(0, 3) for _ in range(n)]
    table, well = {}, True
    for x in range(n):
        if table.setdefault(Pd[x], Pc[x]) != Pc[x]:
            well = False
    exists = well and len(set(table.values())) == len(table) and set(table.values()) == set(Pc)
    fibres = all((Pd[x] == Pd[y]) == (Pc[x] == Pc[y]) for x in range(n) for y in range(n))
    ok(exists == fibres, "a bijection T with P_c = T P_d exists exactly when the fibres are equal")
    bij += exists
    nobij += not exists
    if exists:
        U = [random.randrange(n) for _ in range(n)]
        preserves = all(Pd[U[x]] == Pd[U[y]] for x in range(n) for y in range(n) if Pd[x] == Pd[y])
        if preserves:
            Ud = {Pd[x]: Pd[U[x]] for x in range(n)}
            Uc = {Pc[x]: Pc[U[x]] for x in range(n)}
            ok(all(table[Ud[d]] == Uc[table[d]] for d in Ud), "T U_d = U_c T")
            conj += 1
        else:
            Ud, clash = {}, False
            for x in range(n):
                if Ud.setdefault(Pd[x], Pd[U[x]]) != Pd[U[x]]:
                    clash = True
            ok(clash, "U does not preserve the classes: no induced evolution", constructed=True)
            nocls += 1
        R = {d: random.choice([x for x in range(n) if Pd[x] == d]) for d in set(Pd)}
        ok(all(Pc[R[Pd[x]]] == Pc[x] for x in range(n)), "P_c R_d P_d = P_c", constructed=True)
ok(bij > 150 and nobij > 150 and conj > 15 and nocls > 60, "all cases occur")
print("    800 random cases (%d with a bijection, %d without): existence exactly for equal fibres; T U_d = U_c T in the" % (bij, nobij))
print("    %d cases where U preserves the classes, no induced evolution in the %d others; P_c R_d P_d = P_c" % (conj, nocls))

# ---------------------------------------------------------------- P4
print("P4  the cube")
grid = [F(i, 60) for i in range(61)]
ok(all(x ** 3 < y ** 3 for x, y in zip(grid, grid[1:])) and grid[0] ** 3 == 0 and grid[-1] ** 3 == 1, "strictly increasing from 0 to 1")
ok(all(abs(x ** 3 - y ** 3) <= 3 * abs(x - y) for x in grid for y in grid), "|x^3 - y^3| <= 3 |x - y|")
for c in (F(1, 10), F(1, 1000), F(1, 10 ** 6)):
    x = c / 2 if c < 1 else F(1, 2)
    ok(x ** 3 < c * x, "below c x at a small x: no lower bound with the constant c")
print("    increasing with |x^3 - y^3| <= 3|x - y| on a grid; for c = 1/10, 1/1000, 10^-6 a point x with x^3 < c x")

print("checks: %d (and %d that confirm definitions or repeat a check)" % (checks, by_construction))
print("OK")
