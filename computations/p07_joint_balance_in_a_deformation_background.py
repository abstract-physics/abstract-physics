#!/usr/bin/env python3
"""P07: the joint balance of field, charges, the scalar of deformation and matter, in three
dimensions.  Standard library only.  Derivatives by fourth-order central differences of analytic functions.

Generators a(x,t), psi(x,t) and a scalar sigma(x,t) are chosen freely (localized).  X = d_t a + grad psi,
Y = curl a.  Coefficients rho_s = rho0 exp(mu sigma), H = rho_s c0^2 exp(-2 lam sigma).  The sources are those the
equations assign:  rho_c = -div(rho_s X)/gam,  C = (d_t(rho_s X) + curl(H Y))/gam,
rho_m = (-K lap sigma - R)/g,  R = rho_s'/2 |X|^2 - H'/2 |Y|^2.
 1. Charge is conserved: d_t rho_c + div C = 0.
 2. Energy of the field: d_t u + div P = -R d_t sigma + gam C.X, P = -H X x Y; control without the exchange term.
 3. Momentum of the field: d_t g_i - d_j T_ij = R d_i sigma + gam rho_c X_i - gam (C x Y)_i, g = -rho_s X x Y;
    controls: without the exchange term; with the sources of the equations for uniform coefficients.
 4. The scalar: d_t u_s + div P_s = (g rho_m + R) d_t sigma;  d_j S_ij = -(g rho_m + R) d_i sigma.
 5. Field and scalar together: energy source gam C.X + g rho_m d_t sigma; momentum source
    -g rho_m d_i sigma + gam rho_c X_i - gam (C x Y)_i  (no term with R is left).
 6. Moment of momentum about the origin: d_t (x x g)_i - d_l (eps_ijk x_j T_kl) = (x x right side of 3)_i.
 7. Integrated over space (quadrature on a grid, localized fields): the integral of div P is nought, and the
    rate of the integral of u is the integral of the right side of 2; the same for one component of g.
 8. A particle (place r, momentum p, energy K(p), rate of place dK/dp) under q(E + v x B) + g m grad sigma, in
    these fields: the rate of K - g m sigma(r,t) is q v.E - g m d_t sigma, for K = p^2/2m and K = sqrt(m^2+p^2);
    control: with a rate of place that is not dK/dp the balance fails.
 9. In a background that does not answer (uniform rho_s) the energy of the field of a charge at rest of Gaussian
    shape of width w is gam^2 q^2/(8 pi^{3/2} rho_s w): finite for every w, unbounded as w -> 0.
10. The particle's force against the field's own loss: q(E + v x B) equals minus (gam rho X - gam C x Y) for
    rho = q, C = q v (the densities of the particle per unit of its shape), built from X, Y directly.
11. In the background that answers (rho_s = rho0 exp(mu sigma), sigma obeying its equation with no mass source)
    a point charge at rest has the closed solution exp(mu sigma/2) = 1 + A/r, A = (|mu|/2) sqrt(c/K),
    c = gam^2 q^2/(16 pi^2 rho0): it solves the equation (differences), and the energy of field and scalar
    together is finite: 8 pi sqrt(c K)/|mu| (quadrature of both parts), where the formula of 9 is unbounded.
"""
import math, random
random.seed(407)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
gam, K_, g_, rho0, c0, mu, lam = 0.7, 1.3, 0.9, 1.1, 1.4, 0.35, 0.45
def bump(c, w): return lambda p: math.exp(-((p[0] - c[0]) ** 2 + (p[1] - c[1]) ** 2 + (p[2] - c[2]) ** 2) / (2 * w * w))
def mk(nterm):
    T = [([random.uniform(-0.8, 0.8) for _ in range(3)], random.uniform(0.7, 0.9), random.uniform(-1, 1), random.uniform(0.5, 1.5), random.uniform(0, 6)) for _ in range(nterm)]
    return lambda p: sum(A * bump(c, w)(p) * math.cos(om * p[3] + ph) for (c, w, A, om, ph) in T)
a = [mk(2), mk(2), mk(2)]; psi = mk(2); sig = mk(2)
hD = 0.02
def D(f, i):
    def df(p):
        q = list(p); r = 0.0
        for s, wgt in ((-2, 1 / 12.0), (-1, -8 / 12.0), (1, 8 / 12.0), (2, -1 / 12.0)):
            q[i] = p[i] + s * hD; r += wgt * f(q)
        return r / hD
    return df
da = [[D(a[i], j) for j in range(4)] for i in range(3)]; dpsi = [D(psi, j) for j in range(4)]; dsig = [D(sig, j) for j in range(4)]
Xf = [lambda p, i=i: da[i][3](p) + dpsi[i](p) for i in range(3)]
Yf = [lambda p: da[2][1](p) - da[1][2](p), lambda p: da[0][2](p) - da[2][0](p), lambda p: da[1][0](p) - da[0][1](p)]
rs = lambda p: rho0 * math.exp(mu * sig(p)); Hf = lambda p: rs(p) * c0 ** 2 * math.exp(-2 * lam * sig(p))
cross = lambda u, v: [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
dot = lambda u, v: sum(x * y for x, y in zip(u, v))
def curl(F): return [lambda p: D(F[2], 1)(p) - D(F[1], 2)(p), lambda p: D(F[0], 2)(p) - D(F[2], 0)(p), lambda p: D(F[1], 0)(p) - D(F[0], 1)(p)]
def div(F): return lambda p: sum(D(F[i], i)(p) for i in range(3))
rX = [lambda p, i=i: rs(p) * Xf[i](p) for i in range(3)]; HY = [lambda p, i=i: Hf(p) * Yf[i](p) for i in range(3)]
cHY = curl(HY)
rhoc = lambda p: -div(rX)(p) / gam
Cf = [lambda p, i=i: (D(rX[i], 3)(p) + cHY[i](p)) / gam for i in range(3)]
Cuni = [lambda p, i=i: (rs(p) * D(Xf[i], 3)(p) + Hf(p) * curl(Yf)[i](p)) / gam for i in range(3)]      # equations for uniform coefficients
vec = lambda F, p: [f(p) for f in F]
def Rf(p):
    X, Y = vec(Xf, p), vec(Yf, p); return mu * rs(p) / 2 * dot(X, X) - (mu - 2 * lam) * Hf(p) / 2 * dot(Y, Y)
u = lambda p: rs(p) / 2 * dot(vec(Xf, p), vec(Xf, p)) + Hf(p) / 2 * dot(vec(Yf, p), vec(Yf, p))
Pf = [lambda p, i=i: -Hf(p) * cross(vec(Xf, p), vec(Yf, p))[i] for i in range(3)]
gf = [lambda p, i=i: -rs(p) * cross(vec(Xf, p), vec(Yf, p))[i] for i in range(3)]
def Tf(i, j):
    def t(p):
        X, Y = vec(Xf, p), vec(Yf, p); dl = 1.0 if i == j else 0.0
        return rs(p) * (X[i] * X[j] - dl * dot(X, X) / 2) + Hf(p) * (Y[i] * Y[j] - dl * dot(Y, Y) / 2)
    return t
lap = lambda p: sum(D(dsig[i], i)(p) for i in range(3))
rhom = lambda p: (-K_ * lap(p) - Rf(p)) / g_
us = lambda p: K_ / 2 * sum(dsig[i](p) ** 2 for i in range(3))
Ps = [lambda p, i=i: -K_ * dsig[3](p) * dsig[i](p) for i in range(3)]
def Sf(i, j): return lambda p: K_ * (dsig[i](p) * dsig[j](p) - (sum(dsig[k](p) ** 2 for k in range(3)) / 2 if i == j else 0.0))
tol = 2e-6; seen_ex_e = 0.0; seen_ex_m = 0.0; seen_uni = 0.0
for trial in range(6):
    p = [random.uniform(-0.9, 0.9) for _ in range(3)] + [random.uniform(0, 3)]
    X, Y, C = vec(Xf, p), vec(Yf, p), vec(Cf, p); R = Rf(p); rc = rhoc(p); st = dsig[3](p); gs = [dsig[i](p) for i in range(3)]
    scale = 1 + abs(u(p))
    ok(abs(D(rhoc, 3)(p) + div(Cf)(p)) < 2e-5 * scale, "1 charge is conserved")
    eL = D(u, 3)(p) + div(Pf)(p); eR = -R * st + gam * dot(C, X)
    ok(abs(eL - eR) < tol * scale, "2 the energy of the field"); seen_ex_e = max(seen_ex_e, abs(R * st))
    CY = cross(C, Y); CuY = cross(vec(Cuni, p), Y)
    for i in range(3):
        mL = D(gf[i], 3)(p) - sum(D(Tf(i, j), j)(p) for j in range(3))
        mR = R * gs[i] + gam * rc * X[i] - gam * CY[i]
        ok(abs(mL - mR) < tol * scale, "3 the momentum of the field"); seen_ex_m = max(seen_ex_m, abs(R * gs[i]))
        seen_uni = max(seen_uni, abs(gam * CY[i] - gam * CuY[i]))
        ok(abs(sum(D(Sf(i, j), j)(p) for j in range(3)) + (g_ * rhom(p) + R) * gs[i]) < tol * scale, "4 the stress of the scalar")
        jL = D(gf[i], 3)(p) - sum(D(Tf(i, j), j)(p) - D(Sf(i, j), j)(p) for j in range(3))
        ok(abs(jL - (-g_ * rhom(p) * gs[i] + gam * rc * X[i] - gam * CY[i])) < tol * scale, "5 momentum of field and scalar together")
    ok(abs(D(us, 3)(p) + div(Ps)(p) - (g_ * rhom(p) + R) * st) < tol * scale, "4 the energy of the scalar")
    ok(abs(D(lambda q: u(q) + us(q), 3)(p) + div([lambda q, i=i: Pf[i](q) + Ps[i](q) for i in range(3)])(p) - (gam * dot(C, X) + g_ * rhom(p) * st)) < tol * scale, "5 energy of field and scalar together")
    rhs = [R * gs[i] + gam * rc * X[i] - gam * CY[i] for i in range(3)]; xr = cross(p[:3], rhs)
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        Lg = D(lambda q: q[j] * gf[k](q) - q[k] * gf[j](q), 3)(p) - sum(D(lambda q, l=l: q[j] * Tf(k, l)(q) - q[k] * Tf(j, l)(q), l)(p) for l in range(3))
        ok(abs(Lg - xr[i]) < tol * scale, "6 moment of momentum about the origin")
ok(seen_ex_e > 1e-3, "2 control: the exchange term of the energy is present (without it the balance fails)")
ok(seen_ex_m > 1e-3, "3 control: the exchange term of the momentum is present (without it the balance fails)")
ok(seen_uni > 1e-3, "3 control: the sources of the equations for uniform coefficients do not balance")
# 7 integrated
Lb = 4.95; Ng = 22; hg = 2 * Lb / Ng; t0 = 0.8
pts = [[-Lb + (i + 0.5) * hg, -Lb + (j + 0.5) * hg, -Lb + (k + 0.5) * hg] for i in range(Ng) for j in range(Ng) for k in range(Ng)]
integ = lambda f, t: sum(f(q + [t]) for q in pts) * hg ** 3
ht = 0.02
dU = (integ(u, t0 - 2 * ht) - 8 * integ(u, t0 - ht) + 8 * integ(u, t0 + ht) - integ(u, t0 + 2 * ht)) / (12 * ht)
src = integ(lambda p: -Rf(p) * dsig[3](p) + gam * dot(vec(Cf, p), vec(Xf, p)), t0)
flux = integ(div(Pf), t0); U0 = integ(u, t0)
ok(abs(flux) < 1e-6 * U0, "7 the integral of the divergence of the flux is nought")
ok(abs(dU - src) < 1e-5 * U0 and abs(dU) > 1e-3 * U0, "7 the rate of the energy of the field in all space")
dG = (integ(gf[0], t0 - 2 * ht) - 8 * integ(gf[0], t0 - ht) + 8 * integ(gf[0], t0 + ht) - integ(gf[0], t0 + 2 * ht)) / (12 * ht)
srcg = integ(lambda p: Rf(p) * dsig[0](p) + gam * rhoc(p) * Xf[0](p) - gam * cross(vec(Cf, p), vec(Yf, p))[0], t0)
ok(abs(dG - srcg) < 1e-5 * U0 and abs(dG) > 1e-4 * U0, "7 the rate of the momentum of the field in all space")
# 8 a particle
q_, m_ = 0.8, 1.7
def force(r, v, t):
    p4 = list(r) + [t]; E = [-gam * x for x in vec(Xf, p4)]; B = [gam * y for y in vec(Yf, p4)]; vB = cross(v, B)
    return [q_ * (E[i] + vB[i]) + g_ * m_ * dsig[i](p4) for i in range(3)], E
for name, Kf, vf in (("quadratic", lambda p: dot(p, p) / (2 * m_), lambda p: [x / m_ for x in p]),
                     ("square root", lambda p: math.sqrt(m_ ** 2 + dot(p, p)), lambda p: [x / math.sqrt(m_ ** 2 + dot(p, p)) for x in p]),
                     ("control", lambda p: math.sqrt(m_ ** 2 + dot(p, p)), lambda p: [x / m_ for x in p])):
    r = [0.2, -0.1, 0.3]; p = [0.9, 0.4, -0.6]; t = 0.0; dt = 0.01; work = 0.0
    W0 = Kf(p) - g_ * m_ * sig(r + [t])
    def rate(r, p, t):
        v = vf(p); F, E = force(r, v, t); return v, F, q_ * dot(v, E) - g_ * m_ * dsig[3](list(r) + [t])
    for step in range(200):
        k1 = rate(r, p, t); r2 = [r[i] + dt / 2 * k1[0][i] for i in range(3)]; p2 = [p[i] + dt / 2 * k1[1][i] for i in range(3)]
        k2 = rate(r2, p2, t + dt / 2); r3 = [r[i] + dt / 2 * k2[0][i] for i in range(3)]; p3 = [p[i] + dt / 2 * k2[1][i] for i in range(3)]
        k3 = rate(r3, p3, t + dt / 2); r4 = [r[i] + dt * k3[0][i] for i in range(3)]; p4 = [p[i] + dt * k3[1][i] for i in range(3)]
        k4 = rate(r4, p4, t + dt)
        r = [r[i] + dt / 6 * (k1[0][i] + 2 * k2[0][i] + 2 * k3[0][i] + k4[0][i]) for i in range(3)]
        p = [p[i] + dt / 6 * (k1[1][i] + 2 * k2[1][i] + 2 * k3[1][i] + k4[1][i]) for i in range(3)]
        work += dt / 6 * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2]); t += dt
    gap = abs(Kf(p) - g_ * m_ * sig(r + [t]) - W0 - work)
    if name == "control": ok(gap > 1e-3, "8 control: a rate of place that is not dK/dp breaks the balance")
    else:
        ok(gap < 1e-7, "8 the energy of the particle, " + name); ok(abs(work) > 1e-3, "8 the work is present, " + name)
# 9 self-energy of a Gaussian charge
for w in (0.5, 0.25, 0.125):
    N = 40000; Rm = 40 * w; s = 0.0
    for k in range(N):
        r = (k + 0.5) * Rm / N; Q = math.erf(r / (w * math.sqrt(2))) - math.sqrt(2 / math.pi) * (r / w) * math.exp(-r * r / (2 * w * w))
        s += Q * Q / (r * r) * Rm / N
    s += 1.0 / Rm                                                    # the tail, where Q = 1
    ok(abs(s - 1 / (w * math.sqrt(math.pi))) < 1e-6 / w, "9 the energy of a Gaussian charge grows as the inverse of its width")
# 10 the particle's force is what the field loses
for trial in range(6):
    r = [random.uniform(-0.8, 0.8) for _ in range(3)]; v = [random.uniform(-0.5, 0.5) for _ in range(3)]; t = random.uniform(0, 2)
    Ftot, E = force(r, v, t); p4 = r + [t]; X = vec(Xf, p4); Y = vec(Yf, p4); vY = cross(v, Y)
    loss = [-(gam * q_ * X[i] - gam * q_ * vY[i]) for i in range(3)]
    ok(max(abs(Ftot[i] - g_ * m_ * dsig[i](p4) - loss[i]) for i in range(3)) < 1e-12, "10 the force on the particle is the momentum the field loses")
    ok(abs(q_ * dot(v, E) + gam * q_ * dot(v, X)) < 1e-12 and abs(dot(v, X)) > 1e-6, "10 the power on the particle is the energy the field loses")
# 11 a point charge at rest in the background that answers
cc = gam ** 2 * q_ ** 2 / (16 * math.pi ** 2 * rho0); A_ = abs(mu) / 2 * math.sqrt(cc / K_)
phi = lambda s_: 2 * math.log(1 + A_ * s_)
for s_ in (0.3, 2.0, 15.0, 400.0):
    hh = 1e-3 * (1 + s_); d2 = (phi(s_ + hh) - 2 * phi(s_) + phi(s_ - hh)) / hh ** 2
    ok(abs(d2 + mu ** 2 * cc / (2 * K_) * math.exp(-phi(s_))) < 1e-4 * abs(d2), "11 the closed solution satisfies the scalar equation")
Nq = 200000; Ef = 0.0; Es = 0.0
for k in range(Nq):
    th = (k + 0.5) * (math.pi / 2) / Nq; s_ = math.tan(th); wq = (1 + s_ * s_) * (math.pi / 2) / Nq
    Ef += 2 * math.pi * cc * math.exp(-phi(s_)) * wq; Es += 2 * math.pi * K_ / mu ** 2 * (2 * A_ / (1 + A_ * s_)) ** 2 * wq
ok(abs(Ef + Es - 8 * math.pi * math.sqrt(cc * K_) / abs(mu)) < 1e-6 and abs(Ef - Es) < 1e-6, "11 the energy of field and scalar together is finite, in two equal parts")
ok(gam ** 2 * q_ ** 2 / (8 * math.pi ** 1.5 * rho0 * 1e-5) > 100 * (Ef + Es), "11 the formula for the background that does not answer is far above it at small width")
print("checks:", cnt[0])
print("OK")
