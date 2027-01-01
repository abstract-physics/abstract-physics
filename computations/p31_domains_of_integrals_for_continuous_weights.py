"""P31: domains of integrals for weights on a continuous set.
Standard library only; floating point.
"""
import math

N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def integral(f, a, b, m=20000):                            # Simpson
    h = (b - a) / m
    return h / 3 * sum((1 if i in (0, m) else 4 if i % 2 else 2) * f(a + i * h) for i in range(m + 1))


# the Gaussian weight: its integral over growing boxes settles for a positive parameter and grows without bound otherwise
vals = [integral(lambda x: math.exp(-0.7 * x * x), -L, L) for L in (10, 20, 40)]
ok("the weight exp(-0.7 x^2): its integral over boxes of half-width 10, 20, 40 settles at sqrt(pi/0.7) = %.6f" % math.sqrt(math.pi / 0.7),
   all(abs(v - math.sqrt(math.pi / 0.7)) < 1e-9 for v in vals))
vals0 = [integral(lambda x: math.exp(-0.0 * x * x), -L, L) for L in (10, 20, 40)]
valsn = [integral(lambda x: math.exp(0.01 * x * x), -L, L) for L in (10, 20, 40)]
ok("at parameter nought the integral is the size of the box (20, 40, 80), and at a negative parameter it grows faster: no state on the whole line",
   all(abs(v - 2 * L) < 1e-9 for v, L in zip(vals0, (10, 20, 40))) and valsn[2] > 100 * valsn[1] > 100 * valsn[0])

# a free coordinate: the weight is constant in the place; on a box it is normalized, and the mean of a reading depends on the box
box_mean = lambda L: integral(lambda x: x * x, -L, L) / (2 * L)
ok("a constant weight on a box of half-width L is normalized by 2L, and the mean of x^2 is L^2/3 (3.0000 at L = 3): a reading of the box, not of the system alone",
   abs(box_mean(3.0) - 3.0) < 1e-9 and abs(box_mean(6.0) - 12.0) < 1e-9)

# the weight 1/(1+x^2): integrable (the integral over growing boxes tends to pi), while the mean of x^2 grows with the box
w = lambda x: 1 / (1 + x * x)
z = [integral(w, -L, L, 200000) for L in (10, 100, 1000)]
m2 = [integral(lambda x: x * x * w(x), -L, L, 200000) / zz for L, zz in zip((10, 100, 1000), z)]
ok("the weight 1/(1+x^2): its integral over boxes of half-width 10, 100, 1000 tends to pi (%.4f, %.4f, %.4f), while the mean of x^2 grows with the box (%.1f, %.1f, %.1f): the weight has a domain wider than that of this mean" % (z[0], z[1], z[2], m2[0], m2[1], m2[2]),
   abs(z[2] - math.pi) < 3e-3 and z[0] < z[1] < z[2] < math.pi and m2[0] > 1 and m2[1] > 8 * m2[0] and m2[2] > 8 * m2[1]
   and all(abs(m - 2 * (L - math.atan(L)) / (2 * math.atan(L))) < 1e-3 * m for m, L in zip(m2, (10, 100, 1000))))
ok("the same by the exact forms: the integral is 2 arctan L and the integral of x^2 w is 2 (L - arctan L)",
   all(abs(integral(w, -L, L, 200000) - 2 * math.atan(L)) < 1e-6 and abs(integral(lambda x: x * x * w(x), -L, L, 200000) - 2 * (L - math.atan(L))) < 1e-6 for L in (10, 100)))
# a mean that does exist in this weight: a bounded reading
b = [integral(lambda x: math.cos(x) * w(x), -L, L, 400000) for L in (100, 1000)]
ok("a bounded reading has a mean in it: the integral of cos(x)/(1+x^2) settles at pi/e = %.5f" % (math.pi / math.e),
   abs(b[1] - math.pi / math.e) < 2e-3 and abs(b[0] - b[1]) < 2e-3)

# the entropy of a continuous weight: relative to the measure, and with its own domain
ent_box = lambda L: integral(lambda x: -(1 / L) * math.log(1 / L), 0.0, L)
ok("the uniform density on a box of length L has the entropy log L (%.4f at L = 0.5, negative; %.4f at L = 3): it changes with the unit of length" % (ent_box(0.5), ent_box(3.0)),
   abs(ent_box(0.5) - math.log(0.5)) < 1e-9 and abs(ent_box(3.0) - math.log(3.0)) < 1e-9 and ent_box(0.5) < 0)
# a density on (0, 1/e) that is integrable while rho log rho is not: rho = 1 / (x log^2 x), with integral 1 over (0, 1/e)
# in the variable t = -log x: rho dx = dt / t^2 and log rho = t - 2 log t, so -rho log rho dx = -(t - 2 log t) / t^2 dt
mass = lambda T: integral(lambda t: 1 / (t * t), 1.0, T, 200000)   # the mass of rho on exp(-T) < x < 1/e, integrated
ent_part = lambda T: integral(lambda t: -(t - 2 * math.log(t)) / (t * t), 1.0, T, 200000)   # the entropy integral over the same set
ok("a density with total mass one whose entropy integral has no finite value: on the part exp(-T) < x < 1/e the mass is 1 - 1/T (0.9990 at T = 1000) while the integral of -rho log rho is %.2f, %.2f, %.2f at T = 10, 100, 1000 (it falls like -log T)" % (ent_part(10), ent_part(100), ent_part(1000)),
   abs(mass(1000) - 0.999) < 1e-9 and abs(mass(10) - 0.9) < 1e-9 and ent_part(10) - ent_part(100) > 1.5 and ent_part(100) - ent_part(1000) > 1.5
   and abs((ent_part(100) - ent_part(1000)) - math.log(10)) < 0.1)
# a correlation exists where both variances do
gw = lambda x: math.exp(-x * x)
zg = integral(gw, -12, 12)
corr = integral(lambda x: x * (x * x) * gw(x), -12, 12) / zg
v1 = integral(lambda x: x * x * gw(x), -12, 12) / zg
v2 = integral(lambda x: x ** 4 * gw(x), -12, 12) / zg
ok("in the weight exp(-x^2) the readings x and x^2 have second moments (%.3f, %.3f) and their product has a mean (%.1e), bounded by the root of the product of the two" % (v1, v2, abs(corr)),
   abs(v1 - 0.5) < 1e-9 and abs(v2 - 0.75) < 1e-9 and abs(corr) <= math.sqrt(v1 * v2))

print("CHECKS PASSED: %d" % N_OK)
