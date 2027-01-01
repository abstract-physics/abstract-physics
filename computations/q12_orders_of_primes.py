"""Primes as independent directions of steps of the scale: tests of ATG.10.C05 and ATG.10.C06.
Standard library only. Order of the prime p: the place x converts unless the exponent of p in x + 1 is odd."""
import cmath
import math
from fractions import Fraction

def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

N = 2 ** 5 * 3 ** 7          # 69984 places; finite, so strengths below about 2e-3 are not resolved, a common period of the classes used
def places(primes):
    return [x for x in range(N) if all(vp(x + 1, p) % 2 == 0 for p in primes)]
def strength(xs, q):
    q = Fraction(q)
    return abs(sum(cmath.exp(-2j * math.pi * float((q * x) % 1)) for x in xs)) / len(xs)

ok = True
# the period-doubling order is the order of the prime two
s = "a"
while len(s) < 4096:
    s = "".join({"a": "ab", "b": "aa"}[c] for c in s)
ok &= all((s[x] == "b") == (vp(x + 1, 2) % 2 == 1) for x in range(4096))
print("(1)  period doubling: place b exactly where the exponent of two in x + 1 is odd:", ok)

for p in (2, 3):
    xs = places([p])
    dens = len(xs) / N
    row = []
    for r in range(0, 5):
        f = strength(xs, Fraction(1, p ** r))
        ok &= abs(f - p ** (-r)) < 3e-3
        row.append("%.4f" % f)
    print("(1)  prime %d: share of converting places %.4f (p/(p+1) = %.4f); strength at 1/p^r, r = 0..4: %s" % (p, dens, p / (p + 1), " ".join(row)))

xs = places([2, 3])
print("(2)  order of the primes two and three together: share %.4f (= 2/3 * 3/4 = 0.5)" % (len(xs) / N))
print("   label        strength   1/denominator")
for q in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6), Fraction(5, 12), Fraction(7, 18), Fraction(1, 36), Fraction(5, 72), Fraction(1, 5), Fraction(1, 7)):
    f = strength(xs, q)
    pred = 1 / q.denominator if all(q.denominator % d for d in (5, 7)) else 0.0
    ok &= abs(f - pred) < 3e-3
    print("   %-10s   %.4f     %.4f" % (q, f, pred))

print("(3)  lattice of steps: rates w0 2^a 3^b, cubic term, constant = 1/(2^6 3^4); doubling from (a, b): label 6 * 8^a * 27^b * constant")
c0 = Fraction(1, 2 ** 6 * 3 ** 4)
for a, b in ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (2, 2)):
    q = 6 * 8 ** a * 27 ** b * c0
    f = strength(xs, q)
    ok &= abs(f - 1 / q.denominator) < 3e-3
    print("   (a, b) = (%d, %d): label %-12s strength %.4f = 1/%d" % (a, b, q, f, q.denominator))

print("(3)  the mismatch does not depend on the path: w -> 6 w")
k = lambda w: w ** 3
d1 = 3 * (k(2) - 2 * k(1)) + (k(6) - 3 * k(2))
d2 = 2 * (k(3) - 3 * k(1)) + (k(6) - 2 * k(3))
ok &= d1 == d2 == k(6) - 6 * k(1)
print("   by doubling then tripling %d, by tripling then doubling %d, directly %d" % (d1, d2, k(6) - 6 * k(1)))

print("(2)  the cap at each prime and the local saturation")
for q in (Fraction(2, 3), Fraction(3, 2), Fraction(2, 27), Fraction(16, 27)):
    f = strength(xs, q)
    ok &= abs(f - 1 / q.denominator) < 3e-3
    print("   label %-6s strength %.4f = 1/%d (the product of the inverse sizes without the cap would give %s)" % (q, f, q.denominator, Fraction(q.numerator, q.denominator) if q.numerator in (2, 3, 16) else ""))
print("(5)  test of four readings: F(q) F(8 * 27 q) = F(8 q) F(27 q)")
for q in (Fraction(1, 2 ** 2 * 3 ** 2), Fraction(5, 2 * 3 ** 3), Fraction(7, 2 * 3 ** 2), Fraction(1, 2 ** 4 * 3)):
    l, r = strength(xs, q) * strength(xs, 216 * q), strength(xs, 8 * q) * strength(xs, 27 * q)
    ok &= abs(l - r) < 2e-2 * max(l, r)
    print("   q = %-10s  %.3e  %.3e" % (q, l, r))
print("(4)  two rates close in size, far apart in the lattice: 2^8 and 3^5 (ratio %.4f)" % (2 ** 8 / 3 ** 5))
for nm, a, b in (("2^8", 8, 0), ("3^5", 0, 5)):
    q = 6 * 8 ** a * 27 ** b * Fraction(1, 2 ** 5 * 3 ** 7)
    print("   doubling from the rate %s: label %s, strength %.4f" % (nm, q, strength(xs, q)))
print("ALL CHECKS PASSED" if ok else "A CHECK FAILED")
