"""O03: relations between branches against observations (Appendix O of Paper IV) and one return of a cycle
(Appendix O of the topical paper on arithmetic tensor geometry).  Standard library only.
"""
import cmath
import math

N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def data(name):
    print("data  " + name)


# ---- 1. difference of rest frequencies and difference of inertias (IV.01.T01, IV.01.C01)
u, me = 931.49410242e6, 510998.95                    # eV
rest = 186.9557501 * u - 29 * me                     # rest reading of the ion Re-187 (29+), electron binding neglected
r, dr = 202.2 / rest, 0.5 / rest
print("    rhenium ion: relative change of the inertia by the inner excitation, computed %.4e +- %.4e, measured 1.161e-9 +- 0.010e-9" % (r, dr))
ok("rhenium: within one standard error", abs(r - 1.161e-9) < 0.010e-9)
data("neutron capture: 1 - (difference of masses) c^2/(energy) measured (-1.4 +- 4.4)e-7, computed 0")


# ---- 2. a wave on the static configuration, slow and at first order (III.06.C04; IV.03.T02)
def phase(g, k, T, mass_over_a, v0):
    """Phase of two paths separated by k at t = 0, exchanged at T, joined at 2T, in the potential m g z: action over a plus light phases."""
    vr = k / mass_over_a

    def leg(z, v):
        z1, v1 = z + v * T - g * T * T / 2, v - g * T
        # action of m v^2/2 - m g z along a leg, exactly (polynomial in time)
        s = mass_over_a * ((v * v / 2 - g * z) * T - g * v * T * T + g * g * T ** 3 / 3)
        return z1, v1, s
    za, va, sa = leg(0.0, v0 + vr)
    zb, vb, sb = leg(0.0, v0)
    ph_a, ph_b = 0.0 + sa - k * za, sb + k * zb
    za2, va2, s2 = leg(za, va - vr)
    zb2, vb2, s3 = leg(zb, vb + vr)
    ph_a, ph_b = ph_a + s2, ph_b + s3 - k * zb2
    return ph_a - ph_b, za2 - zb2


g, k, T = 9.8, 1.0e3, 0.16
vals = [phase(g, k, T, x, 1.7)[0] for x in (2.0e3, 5.0e3, 1.0e4)]
print("    two paths in the clock rate of the Earth: phase %.6f for three inertias, k g T^2 = %.6f" % (abs(vals[0]), k * g * T * T))
ok("the phase is k g T^2 and does not contain the inertia", all(abs(abs(v) - k * g * T * T) < 1e-6 for v in vals))
data("caesium atoms against a falling mirror: relative difference of the accelerations measured (7 +- 7)e-9, computed 0")

# ---- 3. return of a two-component vector (ATG.03.T06 (2))
turn = lambda t: (cmath.exp(-0.5j * t), cmath.exp(0.5j * t))
t1, t2 = turn(2 * math.pi), turn(4 * math.pi)
ok("the vector changes its sign after one turn and returns after two", abs(t1[0] + 1) + abs(t1[1] + 1) < 1e-12 and abs(t2[0] - 1) + abs(t2[1] - 1) < 1e-12)
print("    neutrons: period of the vector 720 degrees computed, 716.8 +- 3.8 measured, difference %.1f standard errors" % ((716.8 - 720) / 3.8))
ok("neutrons: within one standard error of two turns, 94 from one turn", abs(716.8 - 720) < 3.8 and (716.8 - 360) / 3.8 > 93)
print("%d checks passed" % N_OK)
