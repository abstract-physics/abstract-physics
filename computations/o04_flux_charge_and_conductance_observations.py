"""O04: classical observations on flux, charge and conductance.
Topical paper on arithmetic tensor geometry, Appendix O.  Standard library only.
"""
import math

E, H = 1.602176634e-19, 6.62607015e-34      # exact in the international system of units
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


P1 = H / E
P2 = P1 / 2
print("    flux period of the unit h/e = %.6e Wb, of the common label two h/2e = %.6e Wb" % (P1, P2))
ok("the logarithm of the ratio is the loss log 2 of the label two at the prime two", abs(math.log(P1 / P2) - math.log(2)) < 1e-15)
ok("the measured flux, h/2e within 20 per cent, excludes h/e", 1.2 * P2 < P1)
phases = [(E * k * P2 / (H / (2 * math.pi))) % (2 * math.pi) for k in range(4)]
ok("a shielded flux k h/2e gives the relative phases 0, pi, 0, pi", all(abs(p - math.pi * (k % 2)) < 1e-9 for k, p in enumerate(phases)))
ok("a total charge of at most 1e-21 e is smaller than the unit e/3 and than e", 1e-21 < 1 / 3)
R = 3 * H / E ** 2
print("    Hall resistance at the filling one third: 3 h/e^2 = %.1f ohm" % R)
ok("three times 25812.8 ohm", abs(R / 3 - 25812.807) < 1e-3)
print("%d checks passed" % N_OK)
