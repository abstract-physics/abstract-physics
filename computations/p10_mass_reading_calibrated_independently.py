#!/usr/bin/env python3
"""P10: a mass reading calibrated independently of the rest energy.  Standard library only.
A packet of modes exp(i k x - i theta) with the spectral relation w(k), action constant a, under a uniform force F
(each wave number advances at the rate F/a and each phase at the rate w of the present wave number).  The mean
place is computed from the superposed wave itself, by quadrature (a test on the line of readings that are the
same along any direction).
 1. For w = sqrt(c^2 k^2 + W^2), two species W1, W2 with one a and one c: the acceleration of the mean place of a
    packet at rest gives the inertia m = F/acceleration; it equals a W / c^2; so a W = m c^2 holds as a result;
    the difference of the two masses is a (W1 - W2)/c^2: the reading keeps the spectral difference.
 2. The rate of place stays below c and approaches it (c is read from the same packet at late times).
 3. For w = (b k^2 + V)/a, two species with different V and one b: the rest energies differ and the inertia is
    the same a^2/(2b): a rest level by itself carries no mass.
 4. Derivatives: w' and w'' by differences against the closed forms; c^2 - w'^2 = c^2 W^2 / w^2.
 5. In the branch of 3 the spacing of the levels in a magnetic field, 2 b |qB| / a, is
    a |qB| / m with the inertia read from the packet.  (The rule that a force advances each wave number at the
    rate F/a is built into this program; it is not tested by it, and no reading of the charge is made.)
"""
import math, cmath
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
a_ = 0.8; c_ = 1.7; F = 0.05
def theta(w, k0, t, n=40):
    h = t / n; s = w(k0) + w(k0 + F * t / a_)
    for j in range(1, n): s += (4 if j % 2 else 2) * w(k0 + F * j * h / a_)
    return s * h / 3
def mean_place(w, t, sk=0.04, J=30):
    ks = [3 * sk * j / J for j in range(-J, J + 1)]; g = [math.exp(-k * k / (4 * sk * sk)) for k in ks]
    th = [theta(w, k, t) if t > 0 else 0.0 for k in ks]
    Lx = 150.0 + 2.5 * abs(t); N = 600; dx = 2 * Lx / N; num = 0.0; den = 0.0
    for i in range(N):
        x = -Lx + (i + 0.5) * dx + c_ * 0.0
        psi = sum(g[j] * cmath.exp(1j * ((ks[j] + F * t / a_) * x - th[j])) for j in range(len(ks)))
        p = abs(psi) ** 2; num += p * x; den += p
    return num / den
masses = []
for W in (0.9, 1.6):
    w = lambda k, W=W: math.sqrt(c_ * c_ * k * k + W * W)
    h = 0.6; x0, x1, x2 = mean_place(w, 0.0), mean_place(w, h), mean_place(w, 2 * h)
    acc = (x2 - 2 * x1 + x0) / (h * h); m = F / acc; masses.append(m)
    ok(abs(m / (a_ * W / c_ ** 2) - 1) < 0.02, "1 the inertia read from the packet is a W / c^2")
    h2 = h / 2; xs0, xs1, xs2 = mean_place(w, 0.0, sk=0.02), mean_place(w, h2, sk=0.02), mean_place(w, 2 * h2, sk=0.02)
    m_narrow = F / ((xs2 - 2 * xs1 + xs0) / (h2 * h2))
    ok(abs(m_narrow / (a_ * W / c_ ** 2) - 1) < 0.6 * abs(m / (a_ * W / c_ ** 2) - 1) + 1e-4, "1 the reading converges as the packet is made narrower in wave number and the time shorter")
    v0 = (4 * mean_place(w, 1e-2) - mean_place(w, 2e-2) - 3 * mean_place(w, 0.0)) / 2e-2
    ok(abs(v0) < 1e-4, "1 the packet starts at rest (its rate of place at the start)")
    ok(abs(x0) < 1e-9, "1 the packet starts at the origin")
ok(abs((masses[1] - masses[0]) / (a_ * (1.6 - 0.9) / c_ ** 2) - 1) < 0.03 and masses[1] > masses[0] * 1.5, "1 the reading keeps the spectral difference")
w = lambda k: math.sqrt(c_ * c_ * k * k + 0.9 ** 2); rates = []
for t in (20.0, 60.0, 180.0):
    rates.append((mean_place(w, t + 0.5, J=20) - mean_place(w, t - 0.5, J=20)) / 1.0)
ok(rates[0] < rates[1] < rates[2] < c_ and c_ - rates[2] < 0.01 * c_, "2 the rate of place stays below c and approaches it")
inert = []
for V in (0.3, 2.0):
    b = 0.5; w3 = lambda k, V=V: (b * k * k + V) / a_
    h = 0.6; x0, x1, x2 = mean_place(w3, 0.0), mean_place(w3, h), mean_place(w3, 2 * h); inert.append(F / ((x2 - 2 * x1 + x0) / (h * h)))
ok(abs(inert[0] - inert[1]) < 1e-9 and abs(inert[0] / (a_ ** 2 / (2 * 0.5)) - 1) < 1e-4, "3 different rest levels, one inertia a^2/(2b)")
for W in (0.9, 1.6):
    for k in (0.0, 0.4, 2.0):
        w = lambda q: math.sqrt(c_ * c_ * q * q + W * W); e = 1e-4
        d1 = (w(k + e) - w(k - e)) / (2 * e); d2 = (w(k + e) - 2 * w(k) + w(k - e)) / (e * e)
        ok(abs(d1 - c_ ** 2 * k / w(k)) < 1e-7, "4 the rate of place")
        ok(abs(d2 - c_ ** 2 * W ** 2 / w(k) ** 3) < 1e-5, "4 the second derivative")
        ok(abs(c_ ** 2 - d1 ** 2 - c_ ** 2 * W ** 2 / w(k) ** 2) < 1e-6, "4 the gap of the rate below c")
qB = 0.37; b = 0.5
ok(abs(2 * b * abs(qB) / a_ - a_ * abs(qB) / inert[0]) < 1e-4, "5 the level spacing 2b|qB|/a is a|qB|/m with the inertia read from the packet")
print("checks:", cnt[0])
print("OK")
