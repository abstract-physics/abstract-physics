#!/usr/bin/env python3
"""Moments that turn and media (a dynamical matter with moments; media as
populations of moments): numerical checks.  Pure Python.  Each check has a wrong variant that must
be rejected.

Moments that turn: a density of moments M of carriers at rest, each with mu = g S (EM (31)) and
dS/dt = mu x B (the torque of EM section 10 taken as the rate of S), so  dM/dt = g M x B,  together
with the field equations with the source curl M (EM (42)), written in the dictionary:
    eps dE/dt = curl(B/kappa - M),   dB/dt = -curl E.

T1  small turning about a uniform B0 along z, driven by a rotating b: the circular components
    obey m = chi b with chi = g M0/(g B0 - w) and g M0/(g B0 + w) (residual of the equation by
    finite differences).  Wrong variant: the two exchanged.
T2  waves along B0 in space and time (the full equations on a ring): a circular wave started as
    the mode of  k^2 (1/kappa - chi(w)) = eps w^2  keeps that w (phase after the run), for both
    senses.  Wrong variant: the w of the field without moments.
T3  the same equations at large amplitude: the sum over the ring of
    eps|E|^2/2 + |B|^2/(2 kappa) - M.B  is constant.  Wrong variant: without the term -M.B.
T4  a ball of aligned moments: the field of the transport M x n on its surface is (2/3) kappa M at
    interior points (centre and off centre) and the field EM (57) of the total moment outside.
    Wrong variant: kappa M inside.
T5  the exterior formula EM (57) averaged over directions vanishes (so the mean field inside the
    ball must come from the contact term, (2/3) kappa mu at the place of each moment).
    Wrong variant: the average of the first term alone.
T6  a population of moments of fixed size with weights exp(mu.B/theta): the mean alignment is
    coth x - 1/x with x = mu B/theta, with slope 1/3 at small x.  Wrong variant: slope 1/2.
T7  two opposite charges at a small separation: the static potential tends to that of the moment
    p = q d (the error falls as the square of the separation).  Wrong variant: half the moment.
"""
import cmath, math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))

eps, kap, g, B0, M0 = 1.3, 0.7, 0.9, 1.1, 0.4

# ---------------------------------------------------------------- T1
def t1(sign, chi):
    w = 0.37
    b0 = 1e-3
    def b(t):   # rotating: b_x + i s b_y = b0 exp(-i w t)
        return b0 * math.cos(w * t), -sign * b0 * math.sin(w * t)
    def m(t):
        bx, by = b(t)
        return chi * bx, chi * by
    t, h = 0.83, 1e-4
    mx1, my1 = m(t + h); mx0, my0 = m(t - h)
    dmx, dmy = (mx1 - mx0) / (2 * h), (my1 - my0) / (2 * h)
    mx, my = m(t); bx, by = b(t)
    rx = dmx - g * (B0 * my - M0 * by)
    ry = dmy - g * (-B0 * mx + M0 * bx)
    return math.hypot(rx, ry) / (g * M0 * b0)
w1 = 0.37
chi_p, chi_m = g * M0 / (g * B0 - w1), g * M0 / (g * B0 + w1)
report('T1 circular response of turning moments, both senses', max(t1(+1, chi_p), t1(-1, chi_m)), 1e-6, min(t1(+1, chi_m), t1(-1, chi_p)))

# ---------------------------------------------------------------- T2, T3: the ring
N = 48
k = 0.8
Lz = 2 * math.pi / k
dz = Lz / N
def dzf(f):   # fourth-order central difference on the ring
    return [(-f[(i + 2) % N] + 8 * f[(i + 1) % N] - 8 * f[(i - 1) % N] + f[(i - 2) % N]) / (12 * dz) for i in range(N)]
def rhs(s):
    Ex, Ey, Bx, By, Mx, My, Mz = s
    hx = [Bx[i] / kap - Mx[i] for i in range(N)]
    hy = [By[i] / kap - My[i] for i in range(N)]
    dhx, dhy, dEx, dEy = dzf(hx), dzf(hy), dzf(Ex), dzf(Ey)
    dEx_t = [-dhy[i] / eps for i in range(N)]
    dEy_t = [dhx[i] / eps for i in range(N)]
    dBx_t = dEy
    dBy_t = [-dEx[i] for i in range(N)]
    dMx = [g * (My[i] * B0 - Mz[i] * By[i]) for i in range(N)]
    dMy = [g * (Mz[i] * Bx[i] - Mx[i] * B0) for i in range(N)]
    dMz = [g * (Mx[i] * By[i] - My[i] * Bx[i]) for i in range(N)]
    return [dEx_t, dEy_t, dBx_t, dBy_t, dMx, dMy, dMz]
def axpy(s, d, c):
    return [[s[j][i] + c * d[j][i] for i in range(N)] for j in range(7)]
def rk4(s, dt):
    k1 = rhs(s); k2 = rhs(axpy(s, k1, dt / 2)); k3 = rhs(axpy(s, k2, dt / 2)); k4 = rhs(axpy(s, k3, dt))
    return [[s[j][i] + dt / 6 * (k1[j][i] + 2 * k2[j][i] + 2 * k3[j][i] + k4[j][i]) for i in range(N)] for j in range(7)]
def energy(s, with_moment=True):
    Ex, Ey, Bx, By, Mx, My, Mz = s
    tot = 0.0
    for i in range(N):
        tot += eps * (Ex[i] ** 2 + Ey[i] ** 2) / 2 + (Bx[i] ** 2 + By[i] ** 2 + B0 ** 2) / (2 * kap)
        if with_moment:
            tot -= Mx[i] * Bx[i] + My[i] * By[i] + Mz[i] * B0
    return tot * dz
def mode_w(sign, lo, hi):
    # root of k^2 (1/kappa - chi(w)) - eps w^2, chi = g M0/(g B0 - sign w)
    f = lambda w: k * k * (1 / kap - g * M0 / (g * B0 - sign * w)) - eps * w * w
    a, b = lo, hi
    fa = f(a)
    for _ in range(200):
        mid = (a + b) / 2
        if (f(mid) > 0) == (fa > 0):
            a = mid
        else:
            b = mid
    return (a + b) / 2
def start(sign, w, b0):
    chi = g * M0 / (g * B0 - sign * w)
    s = [[0.0] * N for _ in range(7)]
    for i in range(N):
        ph = k * i * dz
        bx, by = b0 * math.cos(ph), sign * b0 * math.sin(ph)
        s[2][i], s[3][i] = bx, by
        # E_x + i s E_y = -i s (w/k) (b_x + i s b_y)
        s[0][i], s[1][i] = (w / k) * by, -(w / k) * bx
        s[4][i], s[5][i] = chi * bx, chi * by
        s[6][i] = math.sqrt(M0 * M0 - s[4][i] ** 2 - s[5][i] ** 2)
    return s
w_free = k / math.sqrt(eps * kap)
devs, ctls = [], []
for sign, lo, hi in ((+1, 0.01, g * B0 - 0.05), (-1, 0.05, 3.0)):
    w = mode_w(sign, lo, hi)
    s = start(sign, w, 1e-4)
    T, dt = 6.0, 0.01
    for _ in range(int(round(T / dt))):
        s = rk4(s, dt)
    phase = cmath.phase(complex(s[2][0], sign * s[3][0]))          # b_x + i s b_y at z = 0 is b0 exp(-i w t)
    def angle_err(x):
        return abs((x + math.pi) % (2 * math.pi) - math.pi)
    devs.append(angle_err(phase + w * T))
    ctls.append(angle_err(phase + w_free * T))
    amp = math.hypot(s[2][0], s[3][0]) / 1e-4
    devs.append(abs(amp - 1))
report('T2 a circular wave along B0 keeps the frequency of the mode with moments, both senses', max(devs), 1e-4, min(ctls))

w = mode_w(+1, 0.01, g * B0 - 0.05)
s = start(+1, w, 0.25)
e0, f0 = energy(s), energy(s, False)
dmax, fmax = 0.0, 0.0
for n in range(400):
    s = rk4(s, 0.01)
    if n % 20 == 19:
        dmax = max(dmax, abs(energy(s) - e0)); fmax = max(fmax, abs(energy(s, False) - f0))
scale = abs(e0 - (B0 ** 2 / (2 * kap) - M0 * B0) * Lz) + 1e-30      # the part of the energy that belongs to the wave
report('T3 energy of field and moments together at large amplitude', dmax / scale, 1e-6, fmax / scale)

# ---------------------------------------------------------------- T4: a ball of aligned moments
def surface_field(x, n_th=240, n_ph=240, R=1.0, M=1.0):
    """(1/4 pi) int K x (x - x')/|x - x'|^3 dS',  K = M z x n   (the factor kappa left out)"""
    bx = by = bz = 0.0
    for i in range(n_th):
        th = math.pi * (i + 0.5) / n_th
        st, ct = math.sin(th), math.cos(th)
        for j in range(n_ph):
            ph = 2 * math.pi * (j + 0.5) / n_ph
            nx, ny, nz = st * math.cos(ph), st * math.sin(ph), ct
            Kx, Ky, Kz = -M * ny, M * nx, 0.0                       # z x n
            rx, ry, rz = x[0] - R * nx, x[1] - R * ny, x[2] - R * nz
            r3 = (rx * rx + ry * ry + rz * rz) ** 1.5
            w_ = R * R * st * (math.pi / n_th) * (2 * math.pi / n_ph) / (4 * math.pi * r3)
            bx += w_ * (Ky * rz - Kz * ry); by += w_ * (Kz * rx - Kx * rz); bz += w_ * (Kx * ry - Ky * rx)
    return bx, by, bz
dev4 = 0.0
for x in ((0.0, 0.0, 0.0), (0.3, 0.1, 0.2), (-0.2, 0.4, -0.3)):
    b = surface_field(x)
    dev4 = max(dev4, abs(b[0]), abs(b[1]), abs(b[2] - 2.0 / 3))
xo = (1.4, -0.9, 1.7)
b = surface_field(xo)
r = math.sqrt(sum(c * c for c in xo)); nvec = [c / r for c in xo]
mtot = 4 * math.pi / 3                                             # total moment along z
ext = [mtot * (3 * nvec[i] * nvec[2] - (1.0 if i == 2 else 0.0)) / (4 * math.pi * r ** 3) for i in range(3)]
dev4 = max(dev4, max(abs(b[i] - ext[i]) for i in range(3)) / max(abs(e) for e in ext))
b_in = surface_field((0.3, 0.1, 0.2))
report('T4 a ball of aligned moments: (2/3) kappa M inside, the field of the total moment outside', dev4, 1e-4, abs(b_in[2] - 1.0))

# ---------------------------------------------------------------- T5
n_th, n_ph = 200, 200
avg = [0.0, 0.0, 0.0]; first = [0.0, 0.0, 0.0]
for i in range(n_th):
    th = math.pi * (i + 0.5) / n_th
    for j in range(n_ph):
        ph = 2 * math.pi * (j + 0.5) / n_ph
        n = (math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th))
        w_ = math.sin(th) * (math.pi / n_th) * (2 * math.pi / n_ph) / (4 * math.pi)
        for c in range(3):
            avg[c] += w_ * (3 * n[c] * n[2] - (1.0 if c == 2 else 0.0))
            first[c] += w_ * 3 * n[c] * n[2]
report('T5 the exterior formula averaged over directions vanishes', max(abs(a) for a in avg), 1e-4, abs(first[2]))

# ---------------------------------------------------------------- T6
def mean_alignment(x, n=4000):
    num = den = 0.0
    for i in range(n):
        c = -1 + 2 * (i + 0.5) / n
        wgt = math.exp(x * c)
        num += c * wgt; den += wgt
    return num / den
dev6 = max(abs(mean_alignment(x) - (1 / math.tanh(x) - 1 / x)) for x in (0.3, 1.0, 2.5, 6.0))
slope = mean_alignment(1e-3) / 1e-3
report('T6 mean alignment coth x - 1/x; slope 1/3', max(dev6, abs(slope - 1 / 3)), 1e-5, abs(slope - 0.5))

# ---------------------------------------------------------------- T7
def pair_potential(x, d, q=1.0):
    rp = math.sqrt(x[0] ** 2 + x[1] ** 2 + (x[2] - d / 2) ** 2)
    rm = math.sqrt(x[0] ** 2 + x[1] ** 2 + (x[2] + d / 2) ** 2)
    return q / (4 * math.pi * eps) * (1 / rp - 1 / rm)
x = (0.7, -0.4, 0.9); r = math.sqrt(sum(c * c for c in x))
errs = []
for d in (0.08, 0.04, 0.02):
    dip = d * x[2] / (4 * math.pi * eps * r ** 3)
    errs.append(abs(pair_potential(x, d) - dip) / abs(dip))
quad = errs[0] / errs[1] > 3.5 and errs[1] / errs[2] > 3.5
half = abs(pair_potential(x, 0.02) - 0.5 * 0.02 * x[2] / (4 * math.pi * eps * r ** 3)) / abs(0.02 * x[2] / (4 * math.pi * eps * r ** 3))
report('T7 two opposite charges: the potential of the moment q d (error as the square of the separation: %s)' % quad, errs[2] if quad else 1.0, 1e-3, half)

print('| check | deviation | tolerance | wrong variant deviates by | passed |')
print('|---|---|---|---|---|')
for name, dev, tol, control, okk in results:
    print('| %s | %.2e | %.0e | %.2e | %s |' % (name, dev, tol, control, 'yes' if okk else 'NO'))
allok = all(r[4] for r in results)
print()
print('%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'FAILED'))
raise SystemExit(0 if allok else 1)
