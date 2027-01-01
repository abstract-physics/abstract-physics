"""O02: the equations of Paper III against classical observations (Appendix O of Paper III).
Standard library only.  Constants are the CODATA values of 2022 (exact where so defined).
"""
import math

H, C, E, K = 6.62607015e-34, 299792458.0, 1.602176634e-19, 1.380649e-23             # exact
RINF, ALPHA, MP_ME = 10973731.568157, 7.2973525643e-3, 1836.152673426
ME = 2 * H * RINF / (C * ALPHA ** 2)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


# ---- 1. frequency and wave number of a free mode (III.02.T02): electrons on nickel
lam = H / math.sqrt(2 * ME * 54 * E) * 1e10
grating = 2.15 * math.sin(math.radians(50))
print("    electrons of 54 eV: wave length %.3f, from the maximum at 50 degrees and the spacing 2.15: %.3f (units of 1e-10 m)" % (lam, grating))
ok("electron diffraction: agreement to 1.5 per cent", abs(grating / lam - 1) < 0.015)

# ---- 2. levels in the potential of a point charge: III.02.C01 (second order in space) and the first-order equation III.06.C02
meas = 2466061413187018.0
red = 1 / (1 + 1 / MP_ME)
wave = red * RINF * C * (1 - 0.25)


def level(n, k):
    """Level of the first-order equation, in units of the rest reading, minus one; k = j + 1/2."""
    d = n - k + math.sqrt(k * k - ALPHA ** 2)
    x = (ALPHA / d) ** 2
    return -x / (math.sqrt(1 + x) * (1 + math.sqrt(1 + x)))


first = red * (level(2, 1) - level(1, 1)) * ME * C * C / H
print("    hydrogen 1S-2S: wave equation %.6e, first-order equation %.7e, measured %.13e Hz" % (wave, first, meas))
print("    relative differences: %.1e and %.1e; the second is %.2f GHz" % (wave / meas - 1, first / meas - 1, (first - meas) / 1e9))
ok("hydrogen: the wave equation to 1e-5, the first-order equation to 4e-6", abs(wave / meas - 1) < 1e-5 and abs(first / meas - 1) < 4e-6)
split = red * (level(2, 2) - level(2, 1)) * ME * C * C / H / 1e9
print("    levels of n = 2: splitting of j = 3/2 and 1/2 computed %.3f GHz; 2S and 2P with j = 1/2 coincide in this equation, measured apart by 1.0578 GHz" % split)
ok("levels of n = 2 of the first-order equation: splitting of j = 3/2 and j = 1/2 between 10.9 and 11.0 GHz", 10.9 < split < 11.0)

# ---- 3. balance of phase covectors on the square-root branch: scattering of X-rays by electrons
lc = H / (ME * C) * 1e10


def shift(theta, lam0):
    """Solve w0 + mu = w + sqrt(mu^2 + q^2), q^2 = w0^2 + w^2 - 2 w0 w cos(theta), for w by bisection (in inverse lengths)."""
    mu, w0 = 1 / lc, 1 / lam0
    lo, hi = 0.0, w0
    for _ in range(200):
        w = (lo + hi) / 2
        f = w0 + mu - w - math.sqrt(mu * mu + w0 * w0 + w * w - 2 * w0 * w * math.cos(theta))
        lo, hi = (w, hi) if f > 0 else (lo, w)
    return 1 / lo - lam0


for deg in (45, 90, 135):
    t = math.radians(deg)
    print("    scattering at %d degrees: shift of the wave length %.4f, (h/mc)(1 - cos) = %.4f (units of 1e-10 m)" % (deg, shift(t, 0.7107), lc * (1 - math.cos(t))))
    ok("scattering at %d degrees: the balance gives the law (h/mc)(1 - cos)" % deg, abs(shift(t, 0.7107) - lc * (1 - math.cos(t))) < 1e-9)

# ---- 4. the law of free bosonic modes (III.08.C01) with two polarizations and frequency c|k|
n, top = 200000, 60.0
integral = sum((x ** 3 / math.expm1(x)) for x in ((i + 0.5) * top / n for i in range(n))) * top / n
sigma = 2 * math.pi * K ** 4 / (H ** 3 * C ** 2) * integral
print("    radiation: constant %.6e computed, 5.66967e-8 +- 0.00076e-8 measured (W m^-2 K^-4)" % sigma)
ok("radiation: within one standard error", abs(sigma - 5.66967e-8) < 0.00076e-8 * 1.0 and abs(integral - math.pi ** 4 / 15) < 1e-8)

# ---- 5. correlations of two parts (III.04.T05)
corr = lambda x: math.cos(2 * x)
a, b, a2, b2 = 0.0, math.radians(22.5), math.radians(45), math.radians(67.5)
s = corr(a - b) - corr(a - b2) + corr(a2 - b) + corr(a2 - b2)
print("    photon pairs: %.4f for perfect analysers, 2.70 +- 0.05 for those used, measured 2.697 +- 0.015, bound of a commuting description 2" % s)
ok("photon pairs: the value is 2 sqrt 2; the measured one agrees with the value for the analysers used and exceeds 2 by 46 standard errors", abs(s - 2 * math.sqrt(2)) < 1e-12 and abs(2.697 - 2.70) < 0.05 and (2.697 - 2) / 0.015 > 46)
print("%d checks passed" % N_OK)
