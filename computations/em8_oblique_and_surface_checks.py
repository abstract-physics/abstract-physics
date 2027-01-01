#!/usr/bin/env python3
"""Oblique incidence and surface sources: numerical checks.
Pure Python.  Each check has a wrong variant that must be rejected.

A wave with tangential wave number kx at a plane where rho_s and H change.  For the generator
perpendicular to the plane of incidence (case s) the amplitude u = a_y obeys
    (H u')' + (w^2 rho - kx^2 H) u = 0,
and for the generator in the plane of incidence (case p) the amplitude u = H Y_y obeys the same
equation with H -> 1/rho, rho -> 1/H.  With P the coefficient under the derivative and
kz_i^2 = rho_i w^2/H_i - kx^2, the conditions at a sharp plane (u and P u' continuous) give
    r = (P1 kz1 - P2 kz2)/(P1 kz1 + P2 kz2),   t = 1 + r.
The checks solve the equation through a transition layer of width d and let d become small.

K1  case s: r, t of the layer tend to the formulas as d -> 0 (three widths; the error falls).
    Wrong variant: the formula of case p.
K2  case p: the same.  Wrong variant: the formula of case s.
K3  the flux P kz (1 - |r|^2) = P2 kz2 |t|^2 holds for the layer at any width.  Wrong variant:
    without the factors P.
K4  no reflection: at kx^2 = w^2 (rho1 H1 - rho2 H2)/(H1^2 - H2^2) (case s) and at
    kx^2 = w^2 (1/(rho1 H1) - 1/(rho2 H2))/(1/rho1^2 - 1/rho2^2) (case p) the reflected amplitude of
    a thin layer is small.  Wrong variant: another kx.
K5  beyond kx^2 = rho2 w^2/H2 the wave does not enter side 2: |r| = 1.  Wrong variant: below it.
K6  a sheet of transport K exp(-i w t) on the plane between the two regions sends out waves of
    amplitude A = i gamma K/(H1 k1 + H2 k2) on both sides (a layer of sources of small width).
    Wrong variant: H1 k1 alone in the denominator.
K7  the power carried away on both sides equals the work done on the field at the sheet, at any
    width.  Wrong variant: the flux of one side only.
"""
import cmath, math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))

rho1, H1, rho2, H2, w, gamma = 1.3, 2.1, 3.4, 3.0, 1.7, 0.8
L = 6.0

def step(x):                     # smooth step from 0 to 1
    return 0.5 * (1 + math.tanh(x))

def coeffs(case, d):
    if case == 's':
        P1, P2, Q1, Q2 = H1, H2, rho1, rho2
    else:
        P1, P2, Q1, Q2 = 1 / rho1, 1 / rho2, 1 / H1, 1 / H2
    P = lambda z: P1 + (P2 - P1) * step(z / d)
    Q = lambda z: Q1 + (Q2 - Q1) * step(z / d)
    return P1, P2, Q1, Q2, P, Q

def kz(Pv, Qv, kx):              # kz^2 = w^2 Q/P - kx^2
    return cmath.sqrt(w * w * Qv / Pv - kx * kx)

def scatter(case, kx, d, n=24000):
    """integrate (u, v = P u') from +L to -L, outgoing (or decaying) on the right"""
    P1, P2, Q1, Q2, P, Q = coeffs(case, d)
    k1, k2 = kz(P1, Q1, kx), kz(P2, Q2, kx)
    u = cmath.exp(1j * k2 * L); v = 1j * P2 * k2 * u
    hh = -2 * L / n
    def f(z, u, v):
        return v / P(z), -(w * w * Q(z) - kx * kx * P(z)) * u
    z = L
    for _ in range(n):
        a1, b1 = f(z, u, v)
        a2, b2 = f(z + hh / 2, u + hh / 2 * a1, v + hh / 2 * b1)
        a3, b3 = f(z + hh / 2, u + hh / 2 * a2, v + hh / 2 * b2)
        a4, b4 = f(z + hh, u + hh * a3, v + hh * b3)
        u += hh / 6 * (a1 + 2 * a2 + 2 * a3 + a4); v += hh / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
        z += hh
    # u = A e^{i k1 z} + B e^{-i k1 z},  v = i P1 k1 (A e^{..} - B e^{..}) at z = -L
    e = cmath.exp(1j * k1 * z)
    A = (u + v / (1j * P1 * k1)) / (2 * e); B = (u - v / (1j * P1 * k1)) * e / 2
    return B / A, 1 / A, k1, k2, P1, P2

def formula(case, kx):
    P1, P2, Q1, Q2, _, _ = coeffs(case, 1.0)
    p1, p2 = P1 * kz(P1, Q1, kx), P2 * kz(P2, Q2, kx)
    r = (p1 - p2) / (p1 + p2)
    return r, 1 + r

kx0 = 0.9
for case, other, name in (('s', 'p', 'K1 case s'), ('p', 's', 'K2 case p')):
    errs, vals = [], []
    for d in (0.04, 0.02, 0.01):
        r, t, *_ = scatter(case, kx0, d)
        rf, tf = formula(case, kx0)
        errs.append(max(abs(r - rf), abs(t - tf)))
        vals.append((r, t))
    falling = errs[0] > 1.7 * errs[1] > 1.7 * 1.7 * errs[2]          # the error is of first order in the width
    # the width taken to zero: first and second order removed with the three widths d, d/2, d/4
    r_ext = (8 * vals[2][0] - 6 * vals[1][0] + vals[0][0]) / 3; t_ext = (8 * vals[2][1] - 6 * vals[1][1] + vals[0][1]) / 3
    rw, tw = formula(other, kx0)
    report(name + ': r, t of a layer, the width taken to zero, against the formulas (the error falls in proportion: %s)' % falling,
           max(abs(r_ext - rf), abs(t_ext - tf)) if falling else 1.0, 1e-4, abs(r_ext - rw))

r, t, k1, k2, P1, P2 = scatter('s', kx0, 0.3)
dev = abs(P1 * k1.real * (1 - abs(r) ** 2) - P2 * k2.real * abs(t) ** 2) / (P1 * k1.real)
ctl = abs(k1.real * (1 - abs(r) ** 2) - k2.real * abs(t) ** 2) / k1.real
r, t, k1, k2, P1, P2 = scatter('p', kx0, 0.3)
dev = max(dev, abs(P1 * k1.real * (1 - abs(r) ** 2) - P2 * k2.real * abs(t) ** 2) / (P1 * k1.real))
report('K3 flux through a layer of any width, both cases', dev, 1e-7, ctl)

# K4: other coefficients for which the two special wave numbers exist
def with_coeffs(vals, fn):
    global rho1, H1, rho2, H2
    old = (rho1, H1, rho2, H2); rho1, H1, rho2, H2 = vals
    try:
        return fn()
    finally:
        rho1, H1, rho2, H2 = old

def k4():
    out = []
    kxs2 = w * w * (rho1 * H1 - rho2 * H2) / (H1 ** 2 - H2 ** 2)
    kxp2 = w * w * (1 / (rho1 * H1) - 1 / (rho2 * H2)) / (1 / rho1 ** 2 - 1 / rho2 ** 2)
    for case, k2_ in (('s', kxs2), ('p', kxp2)):
        ok_range = 0 < k2_ < min(rho1 * w * w / H1, rho2 * w * w / H2)
        kx = math.sqrt(k2_) if ok_range else 0.0
        ra, *_ = scatter(case, kx, 0.02)
        rb, *_ = scatter(case, kx, 0.01)
        rf, _ = formula(case, kx)
        oa, *_ = scatter(case, 0.5 * kx, 0.02)
        ob, *_ = scatter(case, 0.5 * kx, 0.01)
        out.append((ok_range, abs(2 * rb - ra), abs(rf), abs(2 * ob - oa)))
    return out
res_s = with_coeffs((1.0, 3.0, 1.5, 1.2), k4)[0]      # case s special wave number exists
res_p = with_coeffs((1.0, 2.0, 3.0, 2.5), k4)[1]      # case p special wave number exists
dev = max(res_s[1], res_p[1], res_s[2] * 1e3, res_p[2] * 1e3) if res_s[0] and res_p[0] else 1.0
report('K4 no reflection at the two special tangential wave numbers (width taken to zero)', dev, 1e-4, min(res_s[3], res_p[3]))

def k5():
    lim1, lim2 = rho1 * w * w / H1, rho2 * w * w / H2
    kx_in = math.sqrt(0.5 * (lim1 + lim2))            # between the two limits: propagates on side 1 only
    kx_below = math.sqrt(0.6 * min(lim1, lim2))
    r, *_ = scatter('s', kx_in, 0.05)
    rb, *_ = scatter('s', kx_below, 0.05)
    rp, *_ = scatter('p', kx_in, 0.05)
    return lim1 > lim2, max(abs(abs(r) - 1), abs(abs(rp) - 1)), abs(abs(rb) - 1)
ok5, dev5, ctl5 = with_coeffs((3.4, 3.0, 1.3, 2.1), k5)   # side 1 has the larger limit
report('K5 beyond the limit of side 2 the modulus of r is 1, both cases', dev5 if ok5 else 1.0, 1e-6, ctl5)

# K6, K7: a sheet of transport at normal incidence (kx = 0), source gamma K g(z) exp(-i w t):
#   (H a')' + w^2 rho a = -gamma K g(z)
def sheet(d, ds, n=24000):
    P = lambda z: H1 + (H2 - H1) * step(z / d)
    Q = lambda z: rho1 + (rho2 - rho1) * step(z / d)
    g = lambda z: math.exp(-z * z / (2 * ds * ds)) / (ds * math.sqrt(2 * math.pi))
    k1, k2 = w * math.sqrt(rho1 / H1), w * math.sqrt(rho2 / H2)
    hh = 2 * L / n
    zs = [-L + i * hh for i in range(n + 1)]
    def run(z0, u, v, hstep):
        us, vs = [u], [v]
        z = z0
        def f(z, u, v):
            return v / P(z), -(w * w * Q(z)) * u
        for _ in range(n):
            a1, b1 = f(z, u, v)
            a2, b2 = f(z + hstep / 2, u + hstep / 2 * a1, v + hstep / 2 * b1)
            a3, b3 = f(z + hstep / 2, u + hstep / 2 * a2, v + hstep / 2 * b2)
            a4, b4 = f(z + hstep, u + hstep * a3, v + hstep * b3)
            u += hstep / 6 * (a1 + 2 * a2 + 2 * a3 + a4); v += hstep / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
            z += hstep
            us.append(u); vs.append(v)
        return us, vs
    uL, vL = run(-L, cmath.exp(1j * k1 * L), -1j * H1 * k1 * cmath.exp(1j * k1 * L), hh)       # exp(-i k1 z)
    uR, vR = run(L, cmath.exp(1j * k2 * L), 1j * H2 * k2 * cmath.exp(1j * k2 * L), -hh)        # exp(+i k2 z)
    uR.reverse(); vR.reverse()
    mid = n // 2
    W = uL[mid] * vR[mid] - vL[mid] * uR[mid]                    # P (uL uR' - uL' uR), constant
    f_src = [-gamma * 1.0 * g(z) for z in zs]                    # K = 1
    def integ(vals):
        s = vals[0] + vals[-1]
        for i in range(1, n):
            s += vals[i] * (4 if i % 2 else 2)
        return s * hh / 3
    cL = integ([uL[i] * f_src[i] for i in range(n + 1)]) / W     # a = cL uR on the far right
    cR = integ([uR[i] * f_src[i] for i in range(n + 1)]) / W     # a = cR uL on the far left
    # the field inside, for the work: a(z) = (uR(z) int_{-L}^z uL f + uL(z) int_z^L uR f)/W
    cum = [0j] * (n + 1)
    for i in range(1, n + 1):
        cum[i] = cum[i - 1] + 0.5 * hh * (uL[i] * f_src[i] + uL[i - 1] * f_src[i - 1])
    cumR = [0j] * (n + 1)
    for i in range(n - 1, -1, -1):
        cumR[i] = cumR[i + 1] + 0.5 * hh * (uR[i] * f_src[i] + uR[i + 1] * f_src[i + 1])
    a = [(uR[i] * cum[i] + uL[i] * cumR[i]) / W for i in range(n + 1)]
    # work done on the field per unit area and time, averaged: (1/2) Re(gamma K g conj(-i w a)) integrated
    work = integ([0.5 * (gamma * g(zs[i]) * (-1j * w * a[i]).conjugate()).real for i in range(n + 1)])
    flux_right = 0.5 * w * H2 * k2 * abs(cL) ** 2
    flux_left = 0.5 * w * H1 * k1 * abs(cR) ** 2
    return cL, cR, work, flux_left, flux_right, k1, k2

errs6, vals6 = [], []
for d, ds in ((0.04, 0.04), (0.02, 0.02), (0.01, 0.01)):
    cL, cR, work, fl, fr, k1, k2 = sheet(d, ds)
    A = 1j * gamma / (H1 * k1 + H2 * k2)
    errs6.append(max(abs(cL - A), abs(cR - A)) / abs(A))
    vals6.append((cL, cR))
A_wrong = 1j * gamma / (H1 * k1)
fall6 = errs6[0] > 1.7 * errs6[1] > 1.7 * 1.7 * errs6[2]
cL0 = (8 * vals6[2][0] - 6 * vals6[1][0] + vals6[0][0]) / 3; cR0 = (8 * vals6[2][1] - 6 * vals6[1][1] + vals6[0][1]) / 3
report('K6 a sheet of transport between the two regions: amplitude i gamma K/(H1 k1 + H2 k2), widths taken to zero (the error falls in proportion: %s)'
       % fall6, max(abs(cL0 - A), abs(cR0 - A)) / abs(A) if fall6 else 1.0, 1e-4, abs(cL0 - A_wrong) / abs(A))
cL, cR, work, fl, fr, k1, k2 = sheet(0.3, 0.2)
report('K7 power on both sides equals the work at the sheet, at any width', abs(fl + fr - work) / work, 1e-5, abs(fr - work) / work)

print('| check | deviation | tolerance | wrong variant deviates by | passed |')
print('|---|---|---|---|---|')
for name, dev, tol, control, okk in results:
    print('| %s | %.2e | %.0e | %.2e | %s |' % (name, dev, tol, control, 'yes' if okk else 'NO'))
allok = all(r[4] for r in results)
print()
print('%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'FAILED'))
raise SystemExit(0 if allok else 1)
