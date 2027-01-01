#!/usr/bin/env python3
"""Light in materials: tests of the statements of light_in_materials.md.

Run (standard library only, about half a minute):
    python3 -I light_in_materials.py > light_in_materials.out

Tests
  A  A model system in which the rule can fail: a plane oscillator with an isotropic and a k-fold
     non-linear term, driven by rotating fields. The components of its steady motion are computed
     by integration and compared with the rule "label kept modulo the lattice".
  B  Lattices: the labels exchanged with a material, found by enumeration from the turns that keep
     the material, against the closed forms (plain axis, screw axis, rotation with reflection,
     rotation with a shift in time, three-fold patches); invariant factors by the Smith form.
  C  Tables of the selection rules for k in {2,3,4,6}, and the orders for which every class prime
     to k is +1 or -1.
  E  A locked comb in a structured ring: the rates and orders of its readings.
  D  The scale: a stack of layers with thicknesses in geometric progression; a reading of it as a
     function of the logarithm of the frequency; the zeros of the difference between the reading
     at the frequency and at its h-th multiple.
"""
import cmath
import math
from fractions import Fraction
from itertools import product

OK = []


def check(name, cond):
    OK.append((name, bool(cond)))
    print(f"   [{'pass' if cond else 'FAIL'}] {name}")


# ---------------------------------------------------------------- A
def steady_components(k, eps, drive, beta=0.3, w0=1.6, gam=0.9, hmax=9, nper=40, nsub=512, nsamp=64):
    """z'' + gam z' + w0^2 z + beta |z|^2 z + eps conj(z)^(k-1) = E(t);  E(t) = sum A e^{i h t}.
    The term in eps is the gradient of eps Re(z^k)/k, unchanged by 1/k of a turn of the plane.
    Returns the components c_h of the steady motion, z(t) = sum_h c_h e^{i h t}, h signed."""
    def E(t):
        return sum(A * cmath.exp(1j * h * t) for h, A in drive)

    def acc(t, z, v):
        f = E(t) - gam * v - w0 * w0 * z - beta * abs(z) ** 2 * z
        if eps:
            f -= eps * z.conjugate() ** (k - 1)
        return f

    T = 2 * math.pi
    dt = T / nsub
    z, v, t = 0j, 0j, 0.0
    samples = []
    stride = nsub // nsamp
    for step in range(nper * nsub):
        if step >= (nper - 1) * nsub and step % stride == 0:
            samples.append(z)
        k1z, k1v = v, acc(t, z, v)
        k2z, k2v = v + 0.5 * dt * k1v, acc(t + 0.5 * dt, z + 0.5 * dt * k1z, v + 0.5 * dt * k1v)
        k3z, k3v = v + 0.5 * dt * k2v, acc(t + 0.5 * dt, z + 0.5 * dt * k2z, v + 0.5 * dt * k2v)
        k4z, k4v = v + dt * k3v, acc(t + dt, z + dt * k3z, v + dt * k3v)
        z += dt * (k1z + 2 * k2z + 2 * k3z + k4z) / 6
        v += dt * (k1v + 2 * k2v + 2 * k3v + k4v) / 6
        t += dt
    n = len(samples)
    comp = {}
    for h in range(-hmax, hmax + 1):
        comp[h] = sum(samples[j] * cmath.exp(-2j * math.pi * h * j / n) for j in range(n)) / n
    return comp


def test_A():
    print("A. Model system: components of the steady motion against the rule")
    print("   signed harmonic h: sense +1 for h > 0, sense -1 for h < 0; rule: h = p (mod D),")
    print("   D = gcd(p + q, p k) for the pump (p, sense +1) with (q, sense -1); D = k for one")
    print("   circular part (p = 1, q absent); isotropic material: k = 0.")
    hmax = 9
    cases = []
    for k in (0, 2, 3, 4, 5, 6):
        cases.append((k, [(1, 0.8)], 1, None))
    for k in (0, 2, 3, 4, 6):
        cases.append((k, [(1, 0.6), (-2, 0.5)], 1, 2))
    for k in (0, 2, 3, 4, 6):
        cases.append((k, [(1, 0.6), (-3, 0.5)], 1, 3))
    for k in (0, 5):
        cases.append((k, [(2, 0.6), (-3, 0.5)], 2, 3))
    print("   k  pump      D   present h (|c_h| > 1e-9)                      largest forbidden   least allowed")
    for k, drive, p, q in cases:
        eps = 0.25 if k else 0.0
        comp = steady_components(k if k else 3, eps, drive, hmax=hmax)
        if q is None:
            D = k
        else:
            D = math.gcd(p + q, p * k)
        def allowed(h):
            return (h - p) % D == 0 if D else h == p
        present = sorted(h for h in comp if abs(comp[h]) > 1e-9)
        forb = max([abs(comp[h]) for h in comp if not allowed(h)] or [0.0])
        low = [h for h in comp if allowed(h) and abs(h) <= 5]
        least = min(abs(comp[h]) for h in low)
        pump = "+1" if q is None else f"+{p},-{q}"
        print(f"   {k}  {pump:8s} {D:2d}   {str(present):48s} {forb:9.2e}          {least:9.2e}")
        check(f"k={k} pump {pump}: no forbidden component", forb < 1e-10)
        check(f"k={k} pump {pump}: every allowed |h| <= 5 present", least > 1e-9)


# ---------------------------------------------------------------- B
def annihilator(gens, box, moduli):
    """Labels n in the box with <n, theta> an integer for every generating turn theta (Fractions)."""
    res = set()
    for n in product(*[range(-b, b + 1) for b in box]):
        if all((sum(Fraction(ni) * ti for ni, ti in zip(n, th))).denominator == 1 for th in gens):
            res.add(n)
    return res


def smith2(a, b, c, d):
    """Invariant factors of the lattice generated by the rows (a, b), (c, d)."""
    g = math.gcd(math.gcd(a, b), math.gcd(c, d))
    det = abs(a * d - b * c)
    return (g, det // g) if g else (0, 0)


def test_B():
    print("B. Lattices of materials: enumeration against the closed forms")
    B = 13
    ok = True
    for k in (2, 3, 4, 6):
        for j in range(k):
            M = annihilator([(Fraction(1, k), Fraction(j, k)), (Fraction(0), Fraction(1))], (B, B), None)
            F = {(m, G) for m in range(-B, B + 1) for G in range(-B, B + 1) if (m + j * G) % k == 0}
            ok &= M == F
    check("screw axis k_j: lattice m + j G = 0 (mod k), all k in {2,3,4,6}, all j", ok)
    print("   invariant factors of the screw lattice generated by (k,0), (-j,1):",
          {(k, j): smith2(k, 0, -j, 1) for k in (3, 4, 6) for j in (0, 1, 2)})
    ok = True
    for p, q in ((1, 2), (1, 3), (2, 3), (2, 4), (3, 3), (1, 1)):
        # the pump parts (p, +1), (q, -1) in the labels (frequency, turn)
        G = {(a * p + b * q, a - b) for a in range(-40, 41) for b in range(-40, 41)}
        F = {(h, s) for h in range(-B, B + 1) for s in range(-B, B + 1) if (h - p * s) % (p + q) == 0}
        ok &= {x for x in G if abs(x[0]) <= B and abs(x[1]) <= B} == F
        # the turns that keep the pump: time shift j/(p+q) of the period with p j/(p+q) of a turn
        A = annihilator([(Fraction(1, p + q), Fraction(-p, p + q))], (B, B), None)
        ok &= A == F
        for k in (2, 3, 4, 5, 6):
            D = math.gcd(p + q, p * k)
            GM = {(h, s + k * m) for (h, s) in G for m in range(-12, 13)}
            F2 = {(h, s) for h in range(-B, B + 1) for s in range(-B, B + 1) if (h - p * s) % D == 0}
            ok &= {x for x in GM if abs(x[0]) <= B and abs(x[1]) <= B} == F2
    check("pump of two circular parts: lattice h = p s (mod p+q); with a material: mod gcd(p+q, p k)", ok)
    ok = True
    for k in (2, 3, 4, 6, 5):
        # rotation by 1/k with the reflection; the reflection is the half circle of a turn whose
        # label z counts the parts along the axis
        M = annihilator([(Fraction(1, k), Fraction(1, 2))], (B, 3), None)
        if k % 2 == 0:
            F = {(j, z) for j in range(-B, B + 1) for z in range(-3, 4)
                 if (z % 2 == 0 and j % k == 0) or (z % 2 == 1 and (j - k // 2) % k == 0)}
        else:
            F = {(j, z) for j in range(-B, B + 1) for z in range(-3, 4) if z % 2 == 0 and j % k == 0}
        ok &= M == F
    check("rotation with reflection: closed forms for even and odd order", ok)
    ok = True
    for N in (2, 3, 4, 5):
        # three-fold patches on a line, each turned by 1/(3N) of a circle against its neighbour:
        # labels (G, a): G the wave number across, in units of the period of N sites
        M = annihilator([(Fraction(1, N), Fraction(1, 3 * N)), (Fraction(0), Fraction(1, 3))], (B, B), None)
        F = {(G, a) for G in range(-B, B + 1) for a in range(-B, B + 1) if a % 3 == 0 and (G + a // 3) % N == 0}
        ok &= M == F
    check("row of turned three-fold patches: a = 3 n, G = -n (mod N)", ok)
    ok = True
    for k1, k2 in ((3, 6), (3, 4), (3, 2), (2, 6), (4, 6), (5, 10), (5, 4)):
        M = annihilator([(Fraction(math.gcd(k1, k2) * 0 + 1, 1),)], (60,), None)
        S = {a * k1 + b * k2 for a in range(-30, 31) for b in range(-30, 31)}
        g = math.gcd(k1, k2)
        ok &= {x for x in S if abs(x) <= 30} == {x for x in range(-30, 31) if x % g == 0}
    check("two structures about one centre: k1 Z + k2 Z = gcd Z", ok)


# ---------------------------------------------------------------- C
def test_C():
    print("C. Selection rules: h quanta of the sense +1 in, one quantum of the sense s' out")
    for k in (2, 3, 4, 6):
        same = [h for h in range(1, 20) if (h - 1) % k == 0]
        opp = [h for h in range(1, 20) if (h + 1) % k == 0]
        print(f"   k={k}: same sense h = {same}")
        print(f"        other sense h = {opp}")
    units = []
    for k in range(1, 200):
        if all(h % k in (1 % k, (k - 1) % k) for h in range(k) if math.gcd(h, k) == 1):
            units.append(k)
    print("   orders k < 200 for which every class prime to k is +1 or -1:", units)
    check("these orders are 1, 2, 3, 4, 6", units == [1, 2, 3, 4, 6])
    print("   classes prime to k other than +-1: ",
          {k: [h for h in range(k) if math.gcd(h, k) == 1 and h not in (1, k - 1)] for k in (5, 8, 10, 12)})
    print("   k=5, pump +1 without winding, harmonic h -> (sense, winding of least size):")
    for h in range(1, 8):
        outs = []
        for s in (1, -1):
            l = min((l for l in range(-2, 3) if (h - s - l) % 5 == 0), key=abs)
            outs.append((s, l))
        print(f"      h={h}: {outs}")
    print("   odd kind, labels in half circles kept modulo 2k; classes equal to their reverse:")
    for k in (2, 3, 4, 6):
        sr = [m for m in range(1, 2 * k, 2) if (2 * m) % (2 * k) == 0]
        print(f"      k={k}: odd classes {list(range(1, 2 * k, 2))}, self-reverse {sr}")
    print("   one quantum of sense s into two parts of the odd kind: m1 + m2 = 2 s (mod 2k), k=3, s=+1:",
          sorted({(a, b) for a in (1, 3, 5) for b in (1, 3, 5) if (a + b - 2) % 6 == 0}))
    print("   map of the kept labels under the h-th harmonic, x -> h x (mod k):")
    for k in (2, 3, 4, 6):
        print(f"      k={k}: bijective for h in {[h for h in range(1, 13) if math.gcd(h, k) == 1]}")


# ---------------------------------------------------------------- D
def stack_reflection(w, b, Jthin, Jthick, na, nb, ta, tb, nin):
    """Reflection coefficient, at the frequency w (rate of light one), of the stack of pairs
    j = -Jthin..Jthick with the thicknesses ta b^j, tb b^j and the indices na, nb, seen from the
    thin side. Recursion for the admittance from the thick side (stable with absorption)."""
    Y = nb
    for j in range(Jthick, -Jthin - 1, -1):
        for n, t in ((nb, tb * b ** j), (na, ta * b ** j)):
            d = n * w * t
            if abs(d.imag) > 30:  # nothing returns through the layer: it is seen as unbounded
                Y = n
                continue
            tn = cmath.tan(d)
            Y = n * (Y - 1j * n * tn) / (n - 1j * Y * tn)
    return (nin - Y) / (nin + Y)


def test_D():
    print("D. The scale: layers in geometric progression (factor b per pair), indices without")
    print("   dependence on the frequency: 1.5 + 0.03 i and 2.5 + 0.03 i (absorbing)")
    na, nb = 1.5 + 0.03j, 2.5 + 0.03j
    nin = 2.0
    for b in (2.0, 4.0, 3.0):
        Jthin = {2.0: 26, 3.0: 17, 4.0: 13}[b]
        Jthick = {2.0: 11, 3.0: 7, 4.0: 6}[b]
        npts = 240
        R = []
        for i in range(2 * npts):
            w = b ** (i / npts)
            R.append(abs(stack_reflection(w, b, Jthin, Jthick, na, nb, 0.4, 0.6, nin)) ** 2)
        dev = max(abs(R[i + npts] - R[i]) for i in range(npts))
        mean = sum(R[:npts]) / npts
        swing = max(R[:npts]) - min(R[:npts])
        print(f"   b={b}: mean of the reading {mean:.4f}, swing over one period {swing:.4f},"
              f" largest difference between w and b w: {dev:.2e}")
        check(f"b={b}: the reading is periodic in log w with the period log b", dev < 1e-5 and swing > 1e-2)
        f = R[:npts]
        for h in (2, 3, 4, 5):
            c = math.log(h) / math.log(b)
            shift = round((c % 1.0) * npts) % npts
            Dm = [f[(i + shift) % npts] - f[i] for i in range(npts)]
            zeros = sum(1 for i in range(npts) if Dm[i] * Dm[(i + 1) % npts] < 0)
            ident = max(abs(x) for x in Dm) < 1e-9
            print(f"      h={h}: step of the scale log_b h = {c:.4f}; "
                  + ("the difference vanishes identically" if ident else f"sign changes per period: {zeros}"))
            check(f"b={b}, h={h}: identically zero or at least two zeros per period", ident or zeros >= 2)
    print("   closed scale direction: number of steps M of the h-th multiple before the return (h^M in b^Z):")
    for b, h in ((2, 2), (4, 2), (8, 2), (9, 3), (27, 3), (8, 4), (6, 2), (3, 2), (36, 6)):
        M = None
        x = Fraction(1)
        for m in range(1, 13):
            x *= h
            y = x
            while y.denominator == 1 and y % b == 0 and y > 1:
                y /= b
            if y == 1:
                M = m
                break
        print(f"      b={b}, h={h}: M = {M if M else 'none (never returns)'}")
    print("   scale steps of quasi-periodic chains (rank two): b + det/b = trace")
    for name, tr, det in (("golden", 1, -1), ("silver", 2, -1), ("b + 1/b = 3", 3, 1), ("b + 1/b = 4", 4, 1)):
        bb = (tr + math.sqrt(tr * tr - 4 * det)) / 2
        print(f"      {name}: trace {tr}, det {det}, b = {bb:.6f}")


# ---------------------------------------------------------------- E
def test_E():
    print("E. Locked comb of g pulses in a ring whose structure returns after 1/k of a turn")
    print("   parts: frequency index g j (units of the rate of one round), mode number m0 + g j - k l")
    ok = True
    for g, k in ((1, 1), (4, 6), (3, 6), (2, 3), (5, 4), (6, 4), (12, 8), (7, 7)):
        m0 = 50
        parts = [(g * j, m0 + g * j - k * l) for j in range(-6, 7) for l in range(-6, 7)]
        local, total, snap = set(), set(), set()
        for (f1, m1) in parts:
            for (f2, m2) in parts:
                local.add(f1 - f2)            # frequencies of the intensity at one place
                snap.add(m1 - m2)             # angular orders of the intensity at one time
                if m1 == m2:
                    total.add(f1 - f2)        # frequencies of the energy summed round the ring
        L = g * k // math.gcd(g, k)
        gl = math.gcd(*[abs(x) for x in local if x]) if any(local) else 0
        gt = math.gcd(*[abs(x) for x in total if x]) if any(total) else 0
        gs = math.gcd(*[abs(x) for x in snap if x])
        print(f"   g={g}, k={k}: at one place multiples of {gl}; summed round the ring multiples of {gt}"
              f" (lcm = {L}); pattern at one time returns after 1/{gs} of a turn (gcd = {math.gcd(g, k)})")
        ok &= gl == g and gt == L and gs == math.gcd(g, k)
    check("local rate g, total rate lcm(g,k), pattern order gcd(g,k)", ok)
    print("   stages in which lines are only gained (g to a proper divisor): longest chains")
    for g in (2, 4, 6, 12, 30, 7):
        def omega(n):
            c, d = 0, 2
            while n > 1:
                while n % d == 0:
                    n //= d
                    c += 1
                d += 1
            return c
        print(f"      g={g}: at most {omega(g)} stages")


if __name__ == "__main__":
    test_A()
    test_B()
    test_C()
    test_D()
    test_E()
    bad = [n for n, c in OK if not c]
    print(f"SUMMARY: {len(OK) - len(bad)} of {len(OK)} checks passed" + ("" if not bad else f"; FAILED: {bad}"))
