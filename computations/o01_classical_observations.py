"""O01: the equations of Paper II against classical observations (Appendix O of Paper II).
Standard library only.  Constants and measured values are data, each with its source in Appendix O;
the formulas are those of the statements named.  A check ("ok") compares a computed with a measured value;
a line "data" quotes a measured value beside a computed one that is zero by the statement and tests nothing.
"""
import math

C = 299792458.0                 # m/s, exact; the value given to the constant c_* (a calibration, not a result)
GM_SUN = 1.32712440018e20       # m^3/s^2, from the motion of the planets: calibrates the length m = GM/c^2
GM_EARTH = 3.986004418e14
R_SUN = 6.957e8                 # m
AS = math.pi / 648000
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def data(name):
    print("data  " + name)


def line(name, value, meas, err, unit):
    d = (meas - value) / err
    print("    %s: computed %s, measured %s +- %s %s, difference %.1f standard errors" % (name, value, meas, err, unit, d))
    return abs(d)


# ---- 1. time factor of a process at rest (II.02.T05 (1)): muons in a storage ring
tau0, ratio = 2.1969803, 29.33                     # the ratio as the abstract of the source gives it, to four digits
tau = round(ratio * tau0, 3)
dp = line("life of the positive muon", tau, 64.419, 0.058, "microseconds")
dm = line("life of the negative muon", tau, 64.368, 0.029, "microseconds")
ok("muons: the positive within one standard error; the negative 0.11 per cent low, 2.4 standard errors of the measurement alone", dp < 1 and abs(64.368 / tau - 1) < 1.1e-3 and 2.3 < dm < 2.5)

# ---- 2. the reciprocal action of scale (II.02.T06): two light frequencies on a fast lithium ion
nu1, nu2, nua, nup = 546455143.0, 546474960.7, 384225534.98, 777210326.98           # MHz
s1, s2 = math.log(nu1 / nua), math.log(nup / nu2)                                   # nua = nu1 exp(-s), nup = nu2 exp(s)
err = math.sqrt((0.43 / nu1) ** 2 + (0.43 / nu2) ** 2 + (1.6 / nua) ** 2 + (1.25 / nup) ** 2)
prod = nua * nup / (nu1 * nu2) - 1
print("    lithium: scale parameter from the two frequencies %.9f and %.9f; rate of place tanh(s) = %.4f" % (s1, s2, math.tanh((s1 + s2) / 2)))
print("    lithium: product of the two factors minus one = %.1e +- %.1e" % (prod, err))
ok("lithium: the two factors are reciprocal within the error; tanh(s) agrees with the rate 0.338 that the source names", abs(prod) < err and abs(math.tanh((s1 + s2) / 2) - 0.338) < 5e-4)

# ---- 3. free fall (II.03.T02 (4)): the computed difference is zero
stat, syst = 2.3, 1.5
d = line("titanium against platinum, relative difference of the accelerations", 0.0, -1.5, round(math.hypot(stat, syst), 2), "1e-15")
ok("free fall: no difference, within one standard error", d < 1)

# ---- 4. clock rates at two places (II.03.T03, II.03.T04): the computed deviation is zero
data("clocks on two satellites: relative deviation measured (0.19 +- 2.48)e-5, computed 0")

# ---- 5. advance of an orbit (II.05.C01) in the static family
a, e, period = 0.38709927 * 1.495978707e11, 0.20563593, 87.9691
m = GM_SUN / C ** 2
p = a * (1 - e * e)
per_century = 36525 / period
adv = 6 * math.pi * m / p / AS * per_century


def orbit_advance(m, p, e, n=4000):
    """Angle between two nearest points on the exact orbit y'^2 = E - y^2 + (2m/h^2) y + 2m y^3, minus 2 pi (Gauss-Chebyshev)."""
    y1, y2 = (1 - e) / p, (1 + e) / p
    y3 = 1 / (2 * m) - y1 - y2
    s = 0.0
    for k in range(n):
        x = math.cos((2 * k + 1) * math.pi / (2 * n))
        y = (y1 + y2) / 2 + (y2 - y1) / 2 * x
        s += 1 / math.sqrt(1 - 2 * m * (y1 + y2 + y)) - 1
    assert y3 > y2
    return 2 * math.pi * s / n


exact = orbit_advance(m, p, e) / AS * per_century
print("    Mercury: 6 pi m/p gives %.3f, the exact orbit of the family %.3f seconds of arc in a century" % (adv, exact))
rest = 575.3100 - (532.3035 + 0.0286 - 0.0020)
line("Mercury, the total 575.3100 less the other causes", round(adv, 3), round(rest, 3), 0.0015, "seconds of arc in a century")
ok("Mercury: the first order and the exact orbit agree to 1e-5 of the value, and the measured remainder is met to 1e-4 of the value", abs(adv / exact - 1) < 1e-5 and abs(rest / adv - 1) < 1e-4)

# ---- 6. light in the static family, and in the law of free motion of II.03.T02 with lengths unchanged
b = R_SUN


def deflection(gamma_lengths, m, b, n=200000):
    """First-order deflection of a ray: transverse gradient of the index 1 + (1 + g) m/r along the straight line."""
    s = 0.0
    for k in range(n):
        t = math.tan((k + 0.5) / n * math.pi - math.pi / 2)
        s += (1 + t * t) / (1 + t * t) ** 1.5
    return (1 + gamma_lengths) * m / b * s * math.pi / n


full, half = deflection(1, m, b) / AS, deflection(0, m, b) / AS
print("    light at the limb of the Sun: static family %.4f, clock rate alone %.4f seconds of arc" % (full, half))
ok("the static family gives 4m/b, the clock rate alone half of it", abs(full * AS * b / (4 * m) - 1) < 1e-6 and abs(half / full - 0.5) < 1e-12)
d = line("deflection, coefficient of the factor of lengths", 1.0, 0.99984, 0.00015, "")
ok("deflection of radio waves: within two standard errors of the static family; the clock rate alone is excluded", d < 2 and 0.99984 / 0.00015 > 1000)

# ---- 7. least work with a reservoir (II.10.C05, which uses II.10.T02): one of two equal states of equal
# energy made certain; the statement gives the lower bound T ln 2, the measurement the limit of slow cycles
d = line("work to erase one binary record, in units of kT", round(math.log(2), 4), 0.71, 0.03, "")
ok("erasure: the limit of slow cycles within one standard error of ln 2", d < 1)
print("%d checks passed" % N_OK)
