#!/usr/bin/env python3
"""SDGT-EM: the static solutions EM (46)-(57), checked in space.

These statements need analysis over space and are outside the Lean library.  Each check compares
the theory's closed form with a direct numerical computation (finite differences or
quadrature of the Green-function integral).  Pure Python.  What is NOT checked: the contact
terms at the position of a point source.

G1  EM (48): E = q r/(4 pi eps r^3) equals -grad of Phi = q/(4 pi eps r) (finite differences).
G2  EM (46), (48): the flux of E through a sphere not centred on the charge is q/eps;
    through a sphere that does not contain the charge it is zero.
G3  EM (47): the potential of a uniformly charged ball, by quadrature of the Green-function
    integral, equals Q/(4 pi eps r) outside.
G4  EM (53), (56): the field of a long straight line of transport from the kernel of EM (53):
    kappa I/(2 pi r), azimuthal.
G5  EM (57): the curl of A = (kappa/4 pi) mu x r/r^3 (finite differences) equals the dipole form.
G6  EM (53), (57): the field of a small loop far away equals the dipole form with mu = I * area.
G7  EM (17), (50): the dipole field has zero divergence and zero curl away from the source.
G8  EM (46), (47): the potential inside a uniformly charged ball (where rho is not zero).

NOT checked in space (by hand only): the contact terms; the moment term curl' M of EM (52),
(53) (not confirmed by this script); div A_s = 0
for EM (52); EM (53) for a general volume distribution; EM (55) for a general surface; EM (54);
and every time-dependent statement for fields that are not single modes.
"""
import math
PI = math.pi
results = []
def report(name, dev, tol, control=None):
    results.append((name, dev, tol, control, dev <= tol and (control is None or control > 100 * tol)))
def cross(u, v): return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
def dot(u, v): return sum(u[i]*v[i] for i in range(3))
def nrm(v): return math.sqrt(dot(v, v))
def sub(u, v): return [u[i]-v[i] for i in range(3)]
def grad(f, x, h=1e-4):
    g = []
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        g.append((f([x[j]+e[j] for j in range(3)]) - f([x[j]-e[j] for j in range(3)])) / (2*h))
    return g
def jac(F, x, h=1e-4):
    J = [[0.0]*3 for _ in range(3)]   # J[i][j] = d_i F_j
    for i in range(3):
        e = [0, 0, 0]; e[i] = h
        up = F([x[j]+e[j] for j in range(3)]); dn = F([x[j]-e[j] for j in range(3)])
        for j in range(3): J[i][j] = (up[j]-dn[j])/(2*h)
    return J
def curl(F, x):
    J = jac(F, x); return [J[1][2]-J[2][1], J[2][0]-J[0][2], J[0][1]-J[1][0]]
def div(F, x):
    J = jac(F, x); return J[0][0]+J[1][1]+J[2][2]

eps, kap, q = 0.7, 1.3, 2.1
Phi = lambda x: q/(4*PI*eps*nrm(x))
Efield = lambda x: [q*x[i]/(4*PI*eps*nrm(x)**3) for i in range(3)]
x0 = [0.6, -0.4, 0.9]
g = grad(Phi, x0); E0 = Efield(x0)
report('G1 EM (48): E = -grad Phi', nrm([E0[i]+g[i] for i in range(3)])/nrm(E0), 1e-6,
       nrm([E0[i]-g[i] for i in range(3)])/nrm(E0))

def sphere_flux(F, centre, R, n=120):
    tot = 0.0
    for a in range(n):
        th = (a+0.5)*PI/n
        for b in range(2*n):
            ph = (b+0.5)*PI/n
            nvec = [math.sin(th)*math.cos(ph), math.sin(th)*math.sin(ph), math.cos(th)]
            x = [centre[i]+R*nvec[i] for i in range(3)]
            tot += dot(F(x), nvec)*R*R*math.sin(th)*(PI/n)*(PI/n)
    return tot
fl_in = sphere_flux(Efield, [0.3, 0.2, -0.1], 1.0)
fl_out = sphere_flux(Efield, [2.5, 0.0, 0.0], 1.0)
report('G2 EM (46), (48): flux through an off-centre sphere = q/eps; zero if the charge is outside',
       abs(fl_in - q/eps)/(q/eps) + abs(fl_out)/(q/eps), 1e-3, abs(fl_in - 2*q/eps)/(q/eps))

# G3: uniformly charged ball of radius a, total charge Q: potential outside by quadrature
a_ball, Q = 0.5, 1.7
def phi_ball(r, n=40):
    rho = Q/(4/3*PI*a_ball**3); tot = 0.0
    for i in range(n):
        rr = (i+0.5)*a_ball/n
        for j in range(n):
            th = (j+0.5)*PI/n
            # integrate over phi analytically (axial symmetry about the direction of the field point)
            d = math.sqrt(r*r + rr*rr - 2*r*rr*math.cos(th))
            tot += rho/(4*PI*eps*d) * 2*PI*rr*rr*math.sin(th)*(a_ball/n)*(PI/n)
    return tot
r3 = 1.3
report('G3 EM (47): potential of a charged ball outside = Q/(4 pi eps r)', abs(phi_ball(r3) - Q/(4*PI*eps*r3))/(Q/(4*PI*eps*r3)), 1e-3,
       abs(phi_ball(r3) - Q/(4*PI*eps*r3*r3))/(Q/(4*PI*eps*r3)))
# G8: the same integral at a point inside the ball, against the solution of -lap Phi = rho/eps
# there: Phi = Q (3 a^2 - r^2)/(8 pi eps a^3)
r_in = 0.2
phi_in_exact = Q*(3*a_ball**2 - r_in**2)/(8*PI*eps*a_ball**3)
report('G8 EM (46), (47): potential inside a charged ball = Q(3a^2 - r^2)/(8 pi eps a^3)', abs(phi_ball(r_in, 400) - phi_in_exact)/phi_in_exact, 2e-3,
       abs(phi_ball(r_in, 400) - Q/(4*PI*eps*r_in))/phi_in_exact)

# G4: long straight line along z with current I: kernel of EM (53)
I_line = 0.9
def B_line_fast(x, L=200.0, n=20000):
    # the integral of EM (53) along the line, on a stretched variable z = rho * sinh(t) to resolve the peak
    rho = math.hypot(x[0], x[1]); T = math.asinh(L/rho); tot = [0.0]*3; dt = 2*T/n
    for i in range(n):
        t = -T + (i+0.5)*dt; z = rho*math.sinh(t); dz = rho*math.cosh(t)*dt
        d = [x[0], x[1], -z]; r3_ = nrm(d)**3
        c = cross([0, 0, I_line], d)
        for j in range(3): tot[j] += kap/(4*PI)*c[j]/r3_*dz
    return tot
xl = [0.8, 0.6, 0.0]; Bl = B_line_fast(xl); rl = 1.0
phi_hat = [-xl[1]/rl, xl[0]/rl, 0.0]; expect = [kap*I_line/(2*PI*rl)*p for p in phi_hat]
report('G4 EM (53), (56): long straight line: kappa I/(2 pi r), azimuthal', nrm(sub(Bl, expect))/nrm(expect), 1e-4,
       nrm(sub(Bl, [2*e for e in expect]))/nrm(expect))

# G5: dipole
mu = [0.3, -0.5, 0.8]
A_dip = lambda x: [kap/(4*PI)*c/nrm(x)**3 for c in cross(mu, x)]
def B_dip(x):
    r = nrm(x); rh = [xi/r for xi in x]; m = dot(mu, rh)
    return [kap/(4*PI*r**3)*(3*m*rh[i]-mu[i]) for i in range(3)]
def B_dip_wrong(x):   # the coefficient 2 in place of 3: not divergence-free
    r = nrm(x); rh = [xi/r for xi in x]; m = dot(mu, rh)
    return [kap/(4*PI*r**3)*(2*m*rh[i]-mu[i]) for i in range(3)]
xd = [0.7, 0.2, -0.6]
cB = curl(A_dip, xd); Bd = B_dip(xd)
report('G5 EM (57): curl of the moment potential = dipole form', nrm(sub(cB, Bd))/nrm(Bd), 1e-6,
       nrm(sub(cB, [-b for b in Bd]))/nrm(Bd))

# G6: small circular loop in the xy-plane, radius a, current I: far field by the kernel
a_loop, I_loop = 0.05, 1.4
def B_loop(x, n=2000):
    tot = [0.0]*3
    for i in range(n):
        ph = (i+0.5)*2*PI/n
        rp = [a_loop*math.cos(ph), a_loop*math.sin(ph), 0.0]
        dl = [-a_loop*math.sin(ph)*2*PI/n, a_loop*math.cos(ph)*2*PI/n, 0.0]
        d = sub(x, rp); c = cross(dl, d); r3_ = nrm(d)**3
        for j in range(3): tot[j] += kap*I_loop/(4*PI)*c[j]/r3_
    return tot
mu_loop = [0.0, 0.0, I_loop*PI*a_loop**2]
xf = [1.5, -0.8, 1.1]; rf = nrm(xf); rh = [v/rf for v in xf]; m = dot(mu_loop, rh)
Bf_expect = [kap/(4*PI*rf**3)*(3*m*rh[i]-mu_loop[i]) for i in range(3)]
report('G6 EM (53), (57): small loop far away = dipole with mu = I * area (relative order (a/r)^2)', nrm(sub(B_loop(xf), Bf_expect))/nrm(Bf_expect), 5e-3,
       nrm(sub(B_loop(xf), [2*b for b in Bf_expect]))/nrm(Bf_expect))

report('G7 EM (17), (50): dipole field: zero divergence and zero curl away from the source',
       (abs(div(B_dip, xd)) + nrm(curl(B_dip, xd))) * nrm(xd) / nrm(Bd), 1e-5,
       (abs(div(B_dip_wrong, xd)) + nrm(curl(B_dip_wrong, xd))) * nrm(xd) / nrm(Bd))

print('# Static solutions of SDGT-EM in space: numerical checks (generated)\n')
print('| Check | Deviation | Tolerance | Wrong variant deviates by | Outcome |'); print('|---|---|---|---|---|')
for name, dev, tol, control, ok in results:
    print('| %s | %.1e | %.0e | %s | %s |' % (name, dev, tol, '%.1e' % control if control is not None else '-', 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('\n%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
