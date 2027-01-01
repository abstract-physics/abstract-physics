#!/usr/bin/env python3
"""Further terms (the balance of moment of momentum with the
gradient term; terms outside MS (12); couplings outside the conditions of the theorem of uniqueness): numerical checks.
Pure Python.  Each check has a wrong variant that must be rejected.

U1  the gradient term: the added stress  dT_ij = -(eta/4)[Y_j Lap Y_i - Y_l d_i d_j Y_l + (1/2) delta_ij |grad Y|^2]
    is not symmetric; its axial part is (eta/4) Y x Lap Y, and this is the divergence of the couple
    stress N_il = (eta/4)(Y x d_l Y)_i, for a field Y in space.  Wrong variant: N with the other sign.
U2  the cross term theta X.Y: its contributions to the two field equations are grad theta . Y and
    d_t theta Y - grad theta x X (from div Y = 0 and d_t Y = curl X), for an arbitrary generator in
    space and time.  Wrong variant: + grad theta x X.
U3  with theta growing uniformly in time the two circular waves have  rho w^2 = H k^2 -+ theta' k
    (residual of the equation in space and time).  Wrong variant: the signs exchanged.
U4  the term w.(X x Y) with a uniform vector w, the scalar included: the transverse mode with the
    generator across w has  A w_^2 = B k^2 + 2 w_ (k.w);  the one with the generator along the part of
    w across k has  A w_^2 = B k^2 + 2 w_ (k.w) + k^2 |w_perp|^2/A  (residual of the full mode system).
    Wrong variant: the first relation for the second mode.
U5  coefficients that differ along one axis (H = diag(Hp, Hp, Hl)): for k across the axis the two
    directions of the generator have rho w^2 = Hl k^2 and Hp k^2.  Wrong variant: exchanged.
U6  the term (c/2)(div X)^2: the potential of a point charge is (1 - exp(-r/l))/(4 pi eps r),
    l^2 = c/rho_s; it solves eps (1 - l^2 Lap) Lap Phi = 0 off the charge, tends to 1/(4 pi eps r) far
    away and is finite at the charge.  Wrong variant: the potential 1/(4 pi eps r) (fails the finiteness).
U7  quartic terms c1 |X|^4 + c2 |X|^2 |Y|^2 + c3 |Y|^4 + c4 (X.Y)^2: a free wave of the quadratic
    functional with any profile stays a solution when c1 H^2 + c2 rho H + c3 rho^2 = 0, and not otherwise.
U8  with quartic terms a circular wave of amplitude A is an exact solution with
    (rho + 4 c1 w^2 A^2 + 2 c2 k^2 A^2) w^2 = (H - 2 c2 w^2 A^2 - 4 c3 k^2 A^2) k^2.
    Wrong variant: the relation of the quadratic functional.
U9  a term -(mu/2)|a|^2 (which breaks the redundancy): transverse modes have rho w^2 = H k^2 + mu.
    Wrong variant: without mu.
"""
import math
results = []
def report(name, dev, tol, control):
    results.append((name, dev, tol, control, dev <= tol and control > 100 * tol))

def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
def dot(a, b):
    return sum(x * y for x, y in zip(a, b))
def add(*vs):
    return [sum(c) for c in zip(*vs)]
def scal(s, v):
    return [s * c for c in v]

# an arbitrary generator and scalar in space and time
def a_fn(x, y, z, t):
    return [math.sin(0.7 * x + 0.3 * y - 0.5 * z + 0.9 * t) + 0.3 * x * z,
            math.cos(0.4 * x - 0.8 * y + 0.6 * z - 0.7 * t) + 0.2 * y * t,
            math.sin(0.5 * x + 0.6 * y + 0.2 * z + 0.4 * t) * math.cos(0.3 * y) + 0.1 * x * y]
def psi_fn(x, y, z, t):
    return math.cos(0.6 * x - 0.2 * y + 0.5 * z + 0.8 * t) + 0.2 * z * t
h = 1e-3
def d(f, p, i, hh=h):
    q1 = list(p); q2 = list(p); q1[i] += hh; q2[i] -= hh
    f1, f2 = f(*q1), f(*q2)
    if isinstance(f1, list):
        return [(u - v) / (2 * hh) for u, v in zip(f1, f2)]
    return (f1 - f2) / (2 * hh)
def curl_of(f):
    def g(x, y, z, t):
        p = (x, y, z, t)
        dx, dy, dz = d(f, p, 0), d(f, p, 1), d(f, p, 2)
        return [dy[2] - dz[1], dz[0] - dx[2], dx[1] - dy[0]]
    return g
Y_fn = curl_of(a_fn)
def X_fn(x, y, z, t):
    p = (x, y, z, t)
    at = d(a_fn, p, 3)
    return [at[i] + d(psi_fn, p, i) for i in range(3)]
P0 = (0.31, -0.42, 0.27, 0.53)

# ---------------------------------------------------------------- U1 (a field Y given in closed form)
def Yc(x, y, z, t=0.0):
    return [math.sin(0.7 * y - 0.4 * z) + 0.3 * math.cos(0.5 * x * 0 + 0.9 * z),
            math.cos(0.6 * z + 0.3 * x) + 0.2 * math.sin(0.8 * x),
            math.sin(0.5 * x - 0.9 * y) + 0.1 * math.cos(0.4 * y)]      # each component free of its own coordinate: div Y = 0
eta = 0.9
H3 = 2e-3
def lapY(p):
    out = [0.0, 0.0, 0.0]
    y0 = Yc(*p)
    for i in range(3):
        q1 = list(p); q2 = list(p); q1[i] += H3; q2[i] -= H3
        y1, y2 = Yc(*q1), Yc(*q2)
        for c in range(3):
            out[c] += (y1[c] - 2 * y0[c] + y2[c]) / H3 ** 2
    return out
def d2Y(p, i, j):
    def f(*q):
        return d(Yc, q + (0.0,) if len(q) == 3 else q, j, H3)
    return d(lambda x, y, z: d(Yc, (x, y, z), j, H3), p, i, H3)
def dT(p):
    Yv, L = Yc(*p), lapY(p)
    grads = [d(Yc, p, l, H3) for l in range(3)]
    g2 = sum(c * c for gr in grads for c in gr)
    T = [[0.0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            dd = d2Y(p, i, j)
            T[i][j] = -(eta / 4) * (Yv[j] * L[i] - dot(Yv, dd) + (0.5 * g2 if i == j else 0.0))
    return T
def N(p, sign=1.0):
    Yv = Yc(*p)
    return [[sign * (eta / 4) * cross(Yv, d(Yc, p, l, H3))[i] for l in range(3)] for i in range(3)]
p3 = (0.31, -0.42, 0.27)
T = dT(p3)
axial = [T[1][2] - T[2][1], T[2][0] - T[0][2], T[0][1] - T[1][0]]
target = scal(eta / 4, cross(Yc(*p3), lapY(p3)))
def divN(sign):
    out = [0.0, 0.0, 0.0]
    for l in range(3):
        q1 = list(p3); q2 = list(p3); q1[l] += H3; q2[l] -= H3
        n1, n2 = N(tuple(q1), sign), N(tuple(q2), sign)
        for i in range(3):
            out[i] += (n1[i][l] - n2[i][l]) / (2 * H3)
    return out
sc = max(abs(c) for c in target)
dev = max(max(abs(axial[i] - target[i]) for i in range(3)), max(abs(divN(1.0)[i] - target[i]) for i in range(3))) / sc
ctl = max(abs(divN(-1.0)[i] - target[i]) for i in range(3)) / sc
report('U1 gradient term: the axial part of the stress is the divergence of the couple stress (eta/4) Y x d_l Y', dev, 1e-4, ctl)

# ---------------------------------------------------------------- U2
def theta_fn(x, y, z, t):
    return 0.4 * math.sin(0.5 * x - 0.3 * y + 0.2 * z + 0.6 * t) + 0.3 * t
def thY(x, y, z, t):
    return scal(theta_fn(x, y, z, t), Y_fn(x, y, z, t))
def thX(x, y, z, t):
    return scal(theta_fn(x, y, z, t), X_fn(x, y, z, t))
hh2 = 2e-3
gth = [d(theta_fn, P0, i) for i in range(3)]
tht = d(theta_fn, P0, 3)
div_thY = sum(d(thY, P0, i, hh2)[i] for i in range(3))
dt_thY = d(thY, P0, 3, hh2)
dx, dy, dz = d(thX, P0, 0, hh2), d(thX, P0, 1, hh2), d(thX, P0, 2, hh2)
curl_thX = [dy[2] - dz[1], dz[0] - dx[2], dx[1] - dy[0]]
Yv, Xv = Y_fn(*P0), X_fn(*P0)
lhs_vec = [dt_thY[i] - curl_thX[i] for i in range(3)]
rhs_vec = add(scal(tht, Yv), scal(-1.0, cross(gth, Xv)))
rhs_wrong = add(scal(tht, Yv), cross(gth, Xv))
sc = max(abs(c) for c in rhs_vec)
dev = max(abs(div_thY - dot(gth, Yv)) / abs(dot(gth, Yv)), max(abs(lhs_vec[i] - rhs_vec[i]) for i in range(3)) / sc)
ctl = max(abs(lhs_vec[i] - rhs_wrong[i]) for i in range(3)) / sc
report('U2 cross term: grad theta . Y and d_t theta Y - grad theta x X', dev, 1e-4, ctl)

# ---------------------------------------------------------------- U3
rho, H, k, thp = 1.3, 2.1, 0.8, 0.35
def u3(s, branch):
    # a = (cos phi, s sin phi, 0), phi = k z - w t;  rho a_tt + H curl curl a + theta' curl a = 0
    w = math.sqrt((H * k * k - branch * s * thp * k) / rho)
    def af(x, y, z, t):
        ph = k * z - w * t
        return [math.cos(ph), s * math.sin(ph), 0.0]
    p = (0.2, -0.1, 0.4, 0.3)
    att = [(u - 2 * v + w_) / h ** 2 for u, v, w_ in zip(af(p[0], p[1], p[2], p[3] + h), af(*p), af(p[0], p[1], p[2], p[3] - h))]
    c1 = curl_of(af); c2 = curl_of(c1)
    res = add(scal(rho, att), scal(H, c2(*p)), scal(thp, c1(*p)))
    return max(abs(c) for c in res) / (H * k * k)
report('U3 circular waves with theta growing in time: rho w^2 = H k^2 - s theta\' k', max(u3(+1, 1), u3(-1, 1)), 1e-4, min(u3(+1, -1), u3(-1, -1)))

# ---------------------------------------------------------------- U4
A_, B_ = 1.3, 2.1
wv = [0.2, -0.1, 0.3]
kv = [0.5, 0.4, -0.6]
def cadd(*vs):
    return [sum(c) for c in zip(*vs)]
def cscal(sc, v):
    return [sc * c for c in v]
def u4(a, extra):
    """the full mode system, with the scalar: X = -i w a + i k psi, Y = i k x a, D = A X + Y x w, G = B Y - w x X;
    scalar equation k.D = 0, vector equation -i w D + i k x G = 0.  w_ is taken from
    A w^2 - 2 w (k.w) - B k^2 - extra = 0; psi from the scalar equation."""
    kk = dot(kv, kv); kw = dot(kv, wv)
    w_ = (2 * kw + math.sqrt(4 * kw * kw + 4 * A_ * (B_ * kk + extra))) / (2 * A_)
    psi = dot(a, wv) / A_
    X = cadd(cscal(-1j * w_, a), cscal(1j * psi, kv))
    Y = cscal(1j, cross(kv, a))
    D = cadd(cscal(A_, X), cross(Y, wv))
    G = cadd(cscal(B_, Y), cscal(-1.0, cross(wv, X)))
    vec = cadd(cscal(-1j * w_, D), cscal(1j, cross(kv, G)))
    sca = dot(kv, D)
    return max(abs(sca), max(abs(c) for c in vec)) / (B_ * kk * max(abs(c) for c in a))
kk_ = dot(kv, kv)
w_perp = add(wv, scal(-dot(wv, kv) / kk_, kv))              # the part of w across k
a_across = cross(kv, wv)                                    # across k and across w
a_along = w_perp                                            # across k, along the part of w across k
extra2 = kk_ * dot(w_perp, w_perp) / A_
report('U4 the term w.(X x Y), with the scalar: A w^2 = B k^2 + 2 w (k.w) for the generator across w, and with k^2 |w_perp|^2/A added for the generator along w_perp',
       max(u4(a_across, 0.0), u4(a_along, extra2)), 1e-10, u4(a_along, 0.0))

# ---------------------------------------------------------------- U5
Hp, Hl = 2.1, 3.4
def u5(Ha, Hb):
    kx = 0.7
    out = 0.0
    for a, Hexp in (([0.0, 1.0, 0.0], Ha), ([0.0, 0.0, 1.0], Hb)):
        ka = cross([kx, 0, 0], a)
        Hka = [Hp * ka[0], Hp * ka[1], Hl * ka[2]]
        force = scal(-1.0, cross([kx, 0, 0], Hka))                # -k x (H (k x a)) = rho w^2 a
        out = max(out, max(abs(force[i] - Hexp * kx * kx * a[i]) for i in range(3)))
    return out
report('U5 coefficients differing along one axis: two relations for k across the axis', u5(Hl, Hp), 1e-12, u5(Hp, Hl))

# ---------------------------------------------------------------- U6
eps, ell = 1.3, 0.4
def phi(r):
    return (1 - math.exp(-r / ell)) / (4 * math.pi * eps * r)
def lap_radial(f, r, hh=1e-3):
    return (f(r + hh) - 2 * f(r) + f(r - hh)) / hh ** 2 + (2 / r) * (f(r + hh) - f(r - hh)) / (2 * hh)
dev6 = 0.0
for r in (0.3, 0.8, 1.5):
    l1 = lambda s: lap_radial(phi, s)
    val = eps * (l1(r) - ell ** 2 * lap_radial(l1, r, 5e-3))
    dev6 = max(dev6, abs(val) / abs(eps * l1(r)))
far = abs(phi(12.0) * 4 * math.pi * eps * 12.0 - 1)
at0 = abs(phi(1e-6) * 4 * math.pi * eps * ell - 1)
coul0 = 1 / (4 * math.pi * eps * 1e-6) * 4 * math.pi * eps * ell
report('U6 the term (c/2)(div X)^2: the potential (1 - exp(-r/l))/(4 pi eps r), finite at the charge', max(dev6, far, at0), 1e-4, abs(coul0 - 1))

# ---------------------------------------------------------------- U7, U8
def quartic_residual(c1, c2, c3, c4, XY, p):
    """residual of d_t D + curl G for X = d_t a, Y = curl a (psi = 0, given in closed form), D = dL/dX, G = -dL/dY"""
    def D(*q):
        X, Y = XY(*q)
        x2, y2, xy = dot(X, X), dot(Y, Y), dot(X, Y)
        return add(scal(rho + 4 * c1 * x2 + 2 * c2 * y2, X), scal(2 * c4 * xy, Y))
    def G(*q):
        X, Y = XY(*q)
        x2, y2, xy = dot(X, X), dot(Y, Y), dot(X, Y)
        return add(scal(H - 2 * c2 * x2 - 4 * c3 * y2, Y), scal(-2 * c4 * xy, X))
    hh = 2e-4
    dD = d(D, p, 3, hh)
    gx, gy, gz = d(G, p, 0, hh), d(G, p, 1, hh), d(G, p, 2, hh)
    cG = [gy[2] - gz[1], gz[0] - gx[2], gx[1] - gy[0]]
    return max(abs(dD[i] + cG[i]) for i in range(3))
kq = 0.8; wq = kq * math.sqrt(H / rho)
def linear_wave(x, y, z, t):                                       # a profile that is not a single harmonic
    ph = kq * z - wq * t
    fp = 0.5 * math.cos(ph) + 0.4 * math.cos(2 * ph + 0.4)         # derivative of the profile of a_x
    return [-wq * fp, 0.0, 0.0], [0.0, kq * fp, 0.0]               # X = d_t a, Y = curl a
pq = (0.1, 0.2, 0.37, 0.21)
lam = 0.6
good = quartic_residual(lam * rho ** 2, -2 * lam * rho * H, lam * H ** 2, 0.7, linear_wave, pq)
good2 = quartic_residual(0.5 * rho ** 2, 0.0, -0.5 * H ** 2, 0.3, linear_wave, pq)
bad = quartic_residual(0.5, 0.2, 0.3, 0.7, linear_wave, pq)
report('U7 quartic terms: a free wave of any profile remains a solution iff c1 H^2 + c2 rho H + c3 rho^2 = 0', max(good, good2), 1e-6, bad)
c1, c2, c3, c4, Aq = 0.5, 0.2, 0.3, 0.7, 0.6
def circ_w(kk):
    # (rho + 4 c1 w^2 A^2 + 2 c2 k^2 A^2) w^2 = (H - 2 c2 w^2 A^2 - 4 c3 k^2 A^2) k^2: a quadratic in w^2
    a2 = Aq * Aq
    qa = 4 * c1 * a2; qb = rho + 4 * c2 * kk * kk * a2; qc = -(H - 4 * c3 * kk * kk * a2) * kk * kk
    return math.sqrt((-qb + math.sqrt(qb * qb - 4 * qa * qc)) / (2 * qa))
kc = 0.5
def circ(wc):
    def f(x, y, z, t):
        ph = kc * z - wc * t                                        # a = A (cos ph, sin ph, 0)
        return [wc * Aq * math.sin(ph), -wc * Aq * math.cos(ph), 0.0], [-kc * Aq * math.cos(ph), -kc * Aq * math.sin(ph), 0.0]
    return f
report('U8 quartic terms: a circular wave with its own relation between w and k', quartic_residual(c1, c2, c3, c4, circ(circ_w(kc)), pq), 1e-6, quartic_residual(c1, c2, c3, c4, circ(kc * math.sqrt(H / rho)), pq))

# ---------------------------------------------------------------- U9
mu = 0.9
def u9(m_):
    w9 = math.sqrt((H * k * k + m_) / rho)
    def af(x, y, z, t):
        return [math.cos(k * z - w9 * t), 0.0, 0.0]
    p = (0.2, -0.1, 0.4, 0.3)
    att = [(u - 2 * v + w_) / h ** 2 for u, v, w_ in zip(af(p[0], p[1], p[2], p[3] + h), af(*p), af(p[0], p[1], p[2], p[3] - h))]
    c2_ = curl_of(curl_of(af))
    res = add(scal(rho, att), scal(H, c2_(*p)), scal(mu, af(*p)))
    return max(abs(c) for c in res) / (H * k * k)
report('U9 a term that breaks the redundancy: rho w^2 = H k^2 + mu', u9(mu), 1e-4, u9(0.0))

print('| check | deviation | tolerance | wrong variant deviates by | passed |')
print('|---|---|---|---|---|')
for name, dev, tol, control, okk in results:
    print('| %s | %.2e | %.0e | %.2e | %s |' % (name, dev, tol, control, 'yes' if okk else 'NO'))
allok = all(r[4] for r in results)
print()
print('%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'FAILED'))
raise SystemExit(0 if allok else 1)
