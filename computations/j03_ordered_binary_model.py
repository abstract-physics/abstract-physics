#!/usr/bin/env python3
"""J03 — the ordered binary model: ranks, the reading, boundary pairs (DC III.1–III.3; package EG-3a).

Standard library only; exact (integers and fractions).

  P1  DC (6): for all words up to length 12 the rank from the recursion k -> 2k + b equals the
      sum of b_j 2^(n-j); at each level the ranks are 0 … 2^n - 1 in the order of the words
      (0 before 1, first difference decides); the two children of a word have the ranks 2k, 2k+1.
  P2  DC (7): for all words w up to length 8 and all extensions v up to length 6,
      0 <= r_m - r_n <= 2^-n - 2^-m; the upper bound is attained exactly by the all-ones
      extension and the lower exactly by the all-zeros one.
  P3  DC (10) at finite levels: for all pairs of words of equal length up to 10, the ranks
      differ by one exactly when the pair is (w 0 1…1, w 1 0…0).
  P4  DC (8)-(10) for eventually constant strings (prefix up to length 7, then all zeros or all
      ones): the reading R as an exact fraction; R(x) = R(y) exactly when x = y or the pair is
      of the boundary form; 2^-n |k_n(x) - k_n(y)| equals |R(x) - R(y)| up to 2^-n at every
      level n up to 40, and exactly from the level where both tails are constant when both
      tails are zero.
  P5  DC III.1: the diagonal string differs from every string of a list; cylinders: the words
      of a level with a given prefix split into the two child cylinders, disjoint and both not
      empty.
"""
from fractions import Fraction as F
import itertools
import random

random.seed(20261225)
checks = 0


def ok(cond, what):
    global checks
    if not cond:
        raise SystemExit("FAILED: " + what)
    checks += 1

# Assertions that confirm a definition, an algebraic identity or a constructed case. They are asserted,
# counted apart from the checks, and their number is printed at the end.
import atexit
CONSTRUCTED = [0]


def okc(a, b):
    cond, name = (a, b) if isinstance(b, str) else (b, a)
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1


atexit.register(lambda: print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0]))


def rank(w):
    k = 0
    for b in w:
        k = 2 * k + b
    return k


# ---------------------------------------------------------------- P1
print("P1  ranks")
for n in range(0, 13):
    words = list(itertools.product((0, 1), repeat=n))       # in the order 0 before 1, first difference decides
    ranks = [rank(w) for w in words]
    ok(ranks == list(range(2 ** n)), "the ranks of a level are 0 … 2^n - 1 in the order of the words")
    for w in words:
        ok(rank(w) == sum(b * 2 ** (n - j) for j, b in enumerate(w, 1)), "recursion against the sum")
        ok(rank(w + (0,)) == 2 * rank(w) and rank(w + (1,)) == 2 * rank(w) + 1, "children at 2k and 2k + 1")
print("    words up to length 12: the recursion equals the sum; a level is ranked 0 … 2^n - 1 in its order;")
print("    the children of rank k have the ranks 2k and 2k + 1")

# ---------------------------------------------------------------- P2
print("P2  the nested readings")
for n in range(0, 9):
    for w in itertools.product((0, 1), repeat=n):
        rn = F(rank(w), 2 ** n)
        for L in range(1, 7):
            for v in itertools.product((0, 1), repeat=L):
                d = F(rank(w + v), 2 ** (n + L)) - rn
                hi = F(1, 2 ** n) - F(1, 2 ** (n + L))
                ok(0 <= d <= hi, "0 <= r_m - r_n <= 2^-n - 2^-m")
                ok((d == hi) == all(v) and (d == 0) == (not any(v)), "the bounds are attained by all ones and by all zeros only")
print("    words up to length 8 with extensions up to length 6: (7) holds; the upper bound is attained exactly by")
print("    the all-ones extension, the lower exactly by the all-zeros one")

# ---------------------------------------------------------------- P3
print("P3  adjacent ranks")


def boundary(x, y):
    """(x, y) = (w 0 1…1, w 1 0…0) for words of equal length"""
    if len(x) != len(y) or x == y:
        return False
    i = next(i for i in range(len(x)) if x[i] != y[i])
    return x[i] == 0 and y[i] == 1 and all(x[i + 1:]) and not any(y[i + 1:])


adjacent = 0
for n in range(1, 11):
    words = list(itertools.product((0, 1), repeat=n))
    for x, y in itertools.product(words, repeat=2):
        ok((rank(y) - rank(x) == 1) == boundary(x, y), "ranks differ by one exactly for the boundary form")
    for k in range(2 ** n - 1):
        ok(boundary(words[k], words[k + 1]), "every pair of neighbours is of the boundary form")
        adjacent += 1
print("    lengths up to 10: the ranks of two words differ by one exactly when the pair is (w 0 1…1, w 1 0…0);")
print("    all %d pairs of neighbours are of this form" % adjacent)

# ---------------------------------------------------------------- P4
print("P4  the reading of infinite strings")


def R(prefix, tail):
    n = len(prefix)
    return F(rank(prefix), 2 ** n) + (F(1, 2 ** n) if tail else 0)


def kn(prefix, tail, n):
    w = (tuple(prefix) + (tail,) * n)[:n]
    return rank(w)


def canonical(prefix, tail):
    p = list(prefix)
    while p and p[-1] == tail:
        p.pop()
    return (tuple(p), tail)


def boundary_inf(a, b):
    (p, t), (q, s) = canonical(*a), canonical(*b)
    if t == 1 and s == 0 and p and q and p[-1] == 0 and q[-1] == 1 and p[:-1] == q[:-1]:
        return True
    return False


strings = [(w, t) for n in range(0, 8) for w in itertools.product((0, 1), repeat=n) for t in (0, 1)]
sample = [(random.choice(strings), random.choice(strings)) for _ in range(6000)]
sample += [((w + (0,), 1), (w + (1,), 0)) for n in range(0, 6) for w in itertools.product((0, 1), repeat=n)]
equal_distinct = 0
for a, b in sample:
    same = canonical(*a) == canonical(*b)
    eq = R(*a) == R(*b)
    ok(eq == (same or boundary_inf(a, b) or boundary_inf(b, a)), "R equal exactly for equal strings and boundary pairs")
    equal_distinct += eq and not same
    for n in range(1, 41):
        d = F(abs(kn(*a, n) - kn(*b, n)), 2 ** n)
        ok(abs(d - abs(R(*a) - R(*b))) <= F(1, 2 ** n), "the finite separations converge to |R(x) - R(y)|")
    if a[1] == 0 and b[1] == 0:
        n = max(len(a[0]), len(b[0]))
        ok(F(abs(kn(*a, n) - kn(*b, n)), 2 ** n) == abs(R(*a) - R(*b)), "exact from the level where both tails are zero")
ok(equal_distinct >= 60, "enough boundary pairs in the sample")
ok(R((0,), 1) == R((1,), 0) == F(1, 2) and kn((0,), 1, 9) == 2 ** 8 - 1 and kn((1,), 0, 9) == 2 ** 8, "the theory's example")
print("    %d pairs of eventually constant strings (%d distinct pairs with equal reading): R(x) = R(y) exactly for" % (len(sample), equal_distinct))
print("    x = y and for boundary pairs; the finite separations are within 2^-n of |R(x) - R(y)|;")
print("    0111… and 1000… have the prefix ranks 2^(n-1) - 1 and 2^(n-1)")

# ---------------------------------------------------------------- P5
print("P5  the diagonal; cylinders")
for _ in range(200):
    N = random.randint(1, 30)
    rows = [[random.randint(0, 1) for _ in range(N)] for _ in range(N)]
    diag = [1 - rows[j][j] for j in range(N)]
    okc(all(diag[j] != rows[j][j] for j in range(N)), "the diagonal string differs from the row j at the place j")
    ok(all(diag != r for r in rows), "the diagonal string is not in the list")
for n in range(0, 8):
    for w in itertools.product((0, 1), repeat=n):
        level = [x for x in itertools.product((0, 1), repeat=n + 2) if x[:n] == w]
        c0 = [x for x in level if x[n] == 0]
        c1 = [x for x in level if x[n] == 1]
        ok(sorted(c0 + c1) == sorted(level) and not set(c0) & set(c1) and c0 and c1, "a cylinder is the disjoint union of its two children, both not empty")
print("    200 random lists: the diagonal string differs from every member; every cylinder up to depth 7 is the")
print("    disjoint union of two children that are not empty")

print("checks: %d" % checks)
print("OK")
