"""Cascades of conversions along the scale: tests of ATG.10.C02 to ATG.10.C04.
Standard library only. Thin converting layers at the places of an ordered chain; strength = |sum exp(-i G x)| / N."""
import cmath
import math

def chain(rule, la, lb, n):
    s = "a"
    while len(s) < n:
        s = "".join(rule[q] for q in s)
    xs, x = [], 0.0
    for q in s[:n]:
        xs.append(x)
        x += la if q == "a" else lb
    return xs

def strength(xs, G):
    return abs(sum(cmath.exp(-1j * G * x) for x in xs)) / len(xs)

N = 20000
tau = (1 + 5 ** .5) / 2
lam = 1 + 2 ** .5
fib = chain({"a": "ab", "b": "a"}, tau, 1.0, N)
sil = chain({"a": "aab", "b": "a"}, lam, 1.0, N)
cf = 2 * math.pi / 5 ** .5
cs = 2 * math.pi / (2 * 2 ** .5)
ok = True

print("(1)  integers of the cascade: b^2 = t b + 1, odd j: b^(2j) - t b^j - 1 = (L_j - t) b^j")
for t in (1, 2, 3):
    b = (t + math.sqrt(t * t + 4)) / 2
    row = []
    for j in (3, 5, 7):
        L = round(b ** j + (-1 / b) ** j)
        ok &= abs(b ** (2 * j) - t * b ** j - 1 - (L - t) * b ** j) < 1e-6 * b ** (2 * j)
        row.append("j=%d: %d" % (j, L - t))
    print("   t = %d: %s" % (t, ", ".join(row)))

print("(2)  Fibonacci order, w_n + w_(n+1) -> w_(n+2), advance with the terms w^3 and w^5 together, both constants = c")
print("   n   strength   (terms: 3 tau^(3n+3) + 10 tau^(5n+5))")
for n in range(0, 4):
    D = cf * (3 * tau ** (3 * n + 3) + 10 * tau ** (5 * n + 5))
    w = [tau ** (n + i) for i in range(3)]
    ok &= abs(cf * sum(s * (v ** 3 + v ** 5) for s, v in zip((-1, -1, 1), w)) / D - 1) < 1e-9
    f = strength(fib, D)
    print("   %d   %.4f" % (n, f))
ok &= f > 0.999

print("(2)  the strength is a function of the conjugate: |sin z / z|, z = pi tau y' / sqrt 5")
for n in range(-2, 3):
    yc = 3 * (-1 / tau) ** (3 * n + 3)
    z = math.pi * tau * yc / 5 ** .5
    pred = abs(math.sin(z) / z)
    f = strength(fib, cf * 3 * tau ** (3 * n + 3))
    ok &= abs(pred - f) < 2e-3
    print("   n = %2d   computed %.4f   formula %.4f" % (n, f, pred))

print("(3)  silver order (lengths 1 + sqrt 2 and 1), w_n + 2 w_(n+1) -> w_(n+2), cubic term: 12 lam^(3n+3)")
for n in range(0, 3):
    w = [lam ** (n + i) for i in range(3)]
    D = cs * (w[2] ** 3 - 2 * w[1] ** 3 - w[0] ** 3)
    ok &= abs(D / (cs * 12 * lam ** (3 * n + 3)) - 1) < 1e-9
    f = strength(sil, D)
    print("   n = %d   %.4f" % (n, f))
ok &= f > 0.999

# exact arithmetic in Z[sqrt 2] for the large labels: x = m + k sqrt 2, G / (2 pi) = (u + v sqrt 2) / (2 sqrt 2)
from math import isqrt
P = 10 ** 60
R2 = isqrt(2 * P * P)
def silver_counts(n):
    s = "a"
    while len(s) < n:
        s = "".join({"a": "aab", "b": "a"}[q] for q in s)
    out, na, nb = [], 0, 0
    for q in s[:n]:
        out.append((na + nb, na))
        if q == "a":
            na += 1
        else:
            nb += 1
    return out
SC = silver_counts(N)
def mul(p, q):
    return (p[0] * q[0] + 2 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])
def power(p, n):
    r = (1, 0)
    for _ in range(n):
        r = mul(r, p)
    return r
def strength_exact(y):
    u, v = y
    z = 0j
    for m, k in SC:
        A, B = u * m + 2 * v * k, u * k + v * m
        fr = ((B % 2) * P * 2 + (A * R2) % (4 * P)) % (4 * P)
        z += cmath.exp(-2j * math.pi * (fr / (4 * P)))
    return abs(z) / len(SC)
def label(b, c1, c0, n):
    b3 = power(b, 3)
    b6 = mul(b3, b3)
    e = (b6[0] - c1 * b3[0] + c0, b6[1] - c1 * b3[1])
    return mul(power(b, 3 * n), e)
ok &= abs(strength_exact((12 * power((1, 1), 3)[0], 12 * power((1, 1), 3)[1])) - strength(sil, cs * 12 * lam ** 3)) < 1e-6
print("(4)  the step need not be a unit: b = 2 + sqrt 2 (norm 2, conjugate 0.586), 4 w_(n+1) -> w_(n+2) + 2 w_n, silver order (exact labels)")
for n in range(0, 6):
    y = label((2, 1), 4, 2, n)
    f = strength_exact(y)
    print("   n = %d   %.4f   conjugate of the label %.2e" % (n, f, abs(y[0] - y[1] * 2 ** .5) if n < 3 else abs((y[0] * y[0] - 2 * y[1] * y[1]) / (y[0] + y[1] * 2 ** .5))))
ok &= f > 0.999
print("(4)  a step whose conjugate is larger than one: b = 3 + sqrt 2 (conjugate 1.586), 6 w_(n+1) -> w_(n+2) + 7 w_n (exact labels)")
worst = 0
for n in range(0, 6):
    f = strength_exact(label((3, 1), 6, 7, n))
    worst = max(worst, f) if n >= 1 else worst
    print("   n = %d   %.4f" % (n, f))
ok &= worst < 0.05 and f < 0.002
print("(5)  precision: constant wrong by the fraction e, Fibonacci order, cubic term, strength at the step n")
for e in (1e-6, 1e-5, 1e-4):
    row = []
    for n in range(0, 4):
        row.append("%.3f" % strength(fib, cf * 3 * tau ** (3 * n + 3) * (1 + e)))
    print("   e = %.0e: %s   (bound: e * D_n * length of about 1; D_n * length = %s)" % (e, " ".join(row), " ".join("%.0e" % (cf * 3 * tau ** (3 * n + 3) * fib[-1]) for n in range(4))))
print("ALL CHECKS PASSED" if ok else "A CHECK FAILED")
