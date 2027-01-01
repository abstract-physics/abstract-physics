#!/usr/bin/env python3
"""SDGT-EM: numerical checks of the theory's forms on random plane-wave amplitudes.

Plane-wave amplitudes: every field is (complex amplitude) * exp(i(k.r - w t)); grad -> i k, d/dt -> -i w.
Pure Python.  What each check does and does not show:
E1 defines rho and C from EM (38), (42) and tests EM (44): it shows that the dictionary EM (9), (10)
takes (38), (42) to the first and fourth equations, and the identities (17), (27); it does NOT show
that (38), (42) are the Euler-Lagrange equations -- that is check V1.  E9 tests E, B, eps_s, kappa
only.  P1 tests the coupling identity.  P3 solves the equations and tests k.a = 0 and EM (44).
Real two-route tests: V1, E2, E4-E8, P2, P4, P5.
"""
import cmath, math, random
random.seed(11)
results = []
def report(name, dev, tol, control=None):
    results.append((name, dev, tol, control, dev <= tol and (control is None or control > 100 * tol)))
def rc(): return complex(random.gauss(0, 1), random.gauss(0, 1))
def rv(): return [rc() for _ in range(3)]
def rr(): return [random.gauss(0, 1) for _ in range(3)]
def cross(u, v): return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
def dot(u, v): return sum(u[i]*v[i] for i in range(3))
def add(*vs): return [sum(v[i] for v in vs) for i in range(3)]
def sc(c, v): return [c*x for x in v]
def nrm(v): return math.sqrt(sum(abs(x)**2 for x in v))
def solve(A, b):
    n = len(b); M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c])); M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c:
                f = M[r][c] / M[c][c]
                for j in range(c, n + 1): M[r][j] -= f * M[c][j]
    return [M[i][n] / M[i][i] for i in range(n)]

w1 = w2 = w3 = w4 = w5 = w6 = w7 = w8 = w9 = w10 = w11 = w12 = w13 = wV = w14 = 0.0
cV = c14 = 1e9
c1 = c9 = 1e9
for trial in range(200):
    rho_s = 10**random.uniform(-2, 2); H = 10**random.uniform(-2, 2); g = random.choice([-1, 1]) * 10**random.uniform(-1, 1)
    eps = rho_s / g**2; kap = g**2 / H
    k = rr(); w = random.choice([-1, 1]) * random.uniform(0.3, 3.0); I = 1j
    a = rv(); psi = rc(); M = rv()
    X = add(sc(-I*w, a), sc(I*psi, k)); Y = cross(sc(I, k), a)
    E = sc(-g, X); B = sc(g, Y)
    # EM (38), (42) define the sources that this (a, psi) solves for, with M given
    rho = -rho_s * dot(sc(I, k), X) / g
    C = add(sc(1/g, add(sc(-I*w*rho_s, X), sc(H, cross(sc(I, k), Y)))), sc(-1, cross(sc(I, k), M)))
    Jeff = add(C, cross(sc(I, k), M))
    # E1: the four equations EM (44) in E, B, with eps_s, kappa of EM (10)
    r1 = abs(dot(sc(I, k), E) - rho/eps); r2 = abs(dot(sc(I, k), B))
    r3 = nrm(add(cross(sc(I, k), E), sc(-I*w, B)))               # curl E + dB/dt
    r4 = nrm(add(cross(sc(I, k), B), sc(-kap, Jeff), sc(I*w*eps*kap, E)))
    scale = nrm(E) + nrm(B) + abs(rho) + nrm(Jeff)
    w1 = max(w1, (r1 + r2 + r3 + r4) / scale)
    c1 = min(c1, nrm(add(cross(sc(I, k), B), sc(-kap, Jeff), sc(-I*w*eps*kap, E))) / (2*abs(w)*eps*kap*nrm(E)))   # = 1 exactly
    # V1: EM (38), (42) ARE the stationarity conditions of the action EM (7)+(8): the gradient of the
    # mode action, by finite differences in the eight real components of (psi, a), vanishes at this
    # (a, psi) for the sources defined above.  Pairing <f, g> = Re(conj(f) g).
    def action(av, ps, Hh):
        Xv = add(sc(-I*w, av), sc(I*ps, k)); Yv = cross(sc(I, k), av)
        cj = lambda v: [x.conjugate() for x in v]
        return (rho_s/2*nrm(Xv)**2 - Hh/2*nrm(Yv)**2
                + g*(-(rho.conjugate()*ps) + dot(cj(C), av) + dot(cj(M), Yv)).real)
    def grad_norm(Hh):
        hfd = 1e-5; tot = 0.0; base = abs(action(a, psi, Hh)) + 1e-30
        for comp in range(4):
            for d in (1, I):
                if comp == 0:
                    up = action(a, psi + hfd*d, Hh); dn = action(a, psi - hfd*d, Hh)
                else:
                    e = [0, 0, 0]; e[comp-1] = hfd*d
                    up = action(add(a, e), psi, Hh); dn = action(add(a, sc(-1, e)), psi, Hh)
                tot += ((up - dn)/(2*hfd))**2
        return math.sqrt(tot) / (rho_s*nrm(X)*(abs(w)+nrm(k)) + H*nrm(Y)*nrm(k) + abs(g)*(abs(rho)+nrm(C)+nrm(M)*nrm(k)) + 1e-30)
    wV = max(wV, grad_norm(H)); cV = min(cV, grad_norm(-H))
    # E2: continuity EM (45)
    w2 = max(w2, abs(-I*w*rho + dot(sc(I, k), C)) / (abs(w*rho) + 1e-30))
    # E3: representation invariance EM (25)-(26)
    z = rc(); a2 = add(a, sc(I*z, k)); psi2 = psi + I*w*z
    X2 = add(sc(-I*w, a2), sc(I*psi2, k)); Y2 = cross(sc(I, k), a2)
    w3 = max(w3, (nrm(add(X2, sc(-1, X))) + nrm(add(Y2, sc(-1, Y)))) / (nrm(X) + nrm(Y)))
    # E4: EM (15): generator from a transverse axial field; EM (16): axl skw grad a = curl a / 2
    b = rv(); k2 = dot(k, k); bT = add(b, sc(-dot(k, b)/k2, k))
    ag = sc(2*I/k2, cross(k, bT))
    w4 = max(w4, (nrm(add(cross(sc(I, k), ag), sc(-2, bT))) + abs(dot(k, ag))) / nrm(bT))
    grad = [[I*k[j]*a[i] for j in range(3)] for i in range(3)]
    skw = [[(grad[i][j]-grad[j][i])/2 for j in range(3)] for i in range(3)]
    axl = [skw[2][1], skw[0][2], skw[1][0]]
    w5 = max(w5, nrm(add(axl, sc(-0.5, Y))) / nrm(Y))
    # E5: EM (33) and EM (75) norm identities (transverse generator)
    fro = sum(abs(skw[i][j])**2 for i in range(3) for j in range(3))
    w6 = max(w6, abs(H*fro - H/2*nrm(Y)**2) / (H*fro) + abs(H/2*nrm(Y)**2 - nrm(B)**2/(2*kap)) / (H*fro))
    gT = [[I*k[j]*ag[i] for j in range(3)] for i in range(3)]
    froT = sum(abs((gT[i][j]-gT[j][i])/2)**2 for i in range(3) for j in range(3))
    w7 = max(w7, abs(froT - k2*nrm(ag)**2/2) / froT)
    # E6: free wave EM (63), (66), (67)
    wf = math.sqrt(H/rho_s*k2); at = ag
    Xf = sc(-I*wf, at); Yf = cross(sc(I, k), at)
    res = add(sc(-I*wf*rho_s, Xf), sc(H, cross(sc(I, k), Yf)))
    Ef = sc(-g, Xf); Bf = sc(g, Yf)
    w8 = max(w8, nrm(res)/(rho_s*wf*nrm(Xf)) + nrm(add(Bf, sc(-1/wf, cross(k, Ef))))/nrm(Bf) + abs(nrm(Bf) - nrm(Ef)/math.sqrt(1/(eps*kap)))/nrm(Bf))
    # E7: the scaling that leaves every electromagnetic quantity unchanged (a remark added here)
    lam = 10**random.uniform(-1, 1)
    g_, rs_, H_ = g/lam, rho_s/lam**2, H/lam**2
    E_ = sc(-g_, sc(lam, X)); B_ = sc(g_, sc(lam, Y))
    w9 = max(w9, abs(rs_/g_**2 - eps)/eps + abs(g_**2/H_ - kap)/kap + nrm(add(E_, sc(-1, E)))/nrm(E) + nrm(add(B_, sc(-1, B)))/nrm(B))
    # P1: candidate sources (P, M): rho = -div P, C = dP/dt; continuity an identity; coupling -P.X
    P = rv(); rhoP = -dot(sc(I, k), P); CP = sc(-I*w, P)
    lhs = -rhoP*psi.conjugate() + dot(CP, [x.conjugate() for x in a]); rhs = -dot(P, [x.conjugate() for x in X])
    w10 = max(w10, abs(lhs - rhs)/abs(rhs) + abs(-I*w*rhoP + dot(sc(I, k), CP))/(abs(w*rhoP)+1e-30))
    # P2: generator alone (psi = 0) with sources (P, M): solve the three equations, then check Gauss's law
    A3 = [[0j]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            A3[i][j] = (-rho_s*w*w + H*k2)*(1 if i == j else 0) - H*k[i]*k[j]
    rhs3 = sc(g, add(CP, cross(sc(I, k), M)))
    asol = solve(A3, rhs3)
    E3 = sc(-g, sc(-I*w, asol)); B3 = sc(g, cross(sc(I, k), asol))
    w11 = max(w11, (abs(dot(sc(I, k), E3) - rhoP/eps) + nrm(add(cross(sc(I, k), B3), sc(-kap, add(CP, cross(sc(I, k), M))), sc(I*w*eps*kap, E3)))) / (nrm(E3) + nrm(B3) + abs(rhoP)))
    # P4: generator alone with an arbitrary transport density C (no condition on it): the charge
    # density DEFINED as eps_s div E obeys continuity
    Carb = rv(); a4 = solve(A3, sc(g, add(Carb, cross(sc(I, k), M))))
    E4 = sc(-g, sc(-I*w, a4)); rho4 = eps * dot(sc(I, k), E4)
    w13 = max(w13, abs(-I*w*rho4 + dot(sc(I, k), Carb)) / (abs(w*rho4) + abs(dot(k, Carb)) + 1e-30))
    # P3: the energy of SDGT-S on a compatible distortion D = grad a (transverse modulus Ht = G + H,
    # longitudinal modulus Lam = K + 4G/3 > 0) with the scalar psi: the four unknowns are then
    # determined, the generator is transverse, and E, B obey EM (44) with kappa' = g^2/Ht
    Gm = 10**random.uniform(-2, 2); Hm = 10**random.uniform(-2, 2); Km = 10**random.uniform(-2, 2)
    Ht = Gm + Hm; Lam = Km + 4*Gm/3
    # P5: the energy MS (12) (eta = 0; D_s the symmetric TRACE-FREE part; Frobenius norms) of the
    # gradient distortion D_ij = i k_j a_i, per mode, against (G+H)/2 |k x a|^2 + (K+4G/3)/2 |k.a|^2
    Dg = [[I*k[j]*a[i] for j in range(3)] for i in range(3)]; tr = Dg[0][0] + Dg[1][1] + Dg[2][2]
    Ds2 = sum(abs((Dg[i][j]+Dg[j][i])/2 - (tr/3 if i == j else 0))**2 for i in range(3) for j in range(3))
    Da2 = sum(abs((Dg[i][j]-Dg[j][i])/2)**2 for i in range(3) for j in range(3))
    Wms = Km/2*abs(tr)**2 + Gm*Ds2 + Hm*Da2
    Wcl = Ht/2*nrm(cross(k, a))**2 + Lam/2*abs(dot(k, a))**2
    w14 = max(w14, abs(Wms - Wcl)/Wms)
    c14 = min(c14, abs(Wms - (Ht/2*nrm(cross(k, a))**2 + (Km + Gm/3)/2*abs(dot(k, a))**2))/Wms)
    # unknowns (psi, a1, a2, a3); scalar equation: -rho_s div X = g rho ; vector: rho_s dX/dt + Ht curl curl a - Lam grad div a = g (C + curl M)
    A4 = [[0j]*4 for _ in range(4)]
    # X = -i w a + i k psi ; div X = i k.X = w k.a - k2 psi   (times i*i = -1 handled below)
    A4[0][0] = -rho_s * (-(k2))            # -rho_s * (i k).(i k psi) = rho_s k2 psi  -> coefficient rho_s*k2 ... sign fixed next line
    A4[0][0] = rho_s * k2
    for j in range(3): A4[0][j+1] = -rho_s * (w * k[j])   # -rho_s * (i k_j)(-i w a_j) = -rho_s w k_j a_j
    for i in range(3):
        A4[i+1][0] = rho_s * (-I*w) * (I*k[i])            # rho_s d/dt (i k psi)
        for j in range(3):
            A4[i+1][j+1] = (rho_s*(-I*w)*(-I*w) + Ht*k2)*(1 if i == j else 0) - Ht*k[i]*k[j] + Lam*k[i]*k[j]
    Jc = add(CP, cross(sc(I, k), M))
    sol = solve(A4, [g*rhoP] + sc(g, Jc))
    ps, av = sol[0], sol[1:]
    Xc = add(sc(-I*w, av), sc(I*ps, k)); Ec = sc(-g, Xc); Bc = sc(g, cross(sc(I, k), av)); kapc = g*g/Ht
    w12 = max(w12, (abs(dot(k, av))/nrm(av)) + (abs(dot(sc(I, k), Ec) - rhoP/eps) + nrm(add(cross(sc(I, k), Bc), sc(-kapc, Jc), sc(I*w*eps*kapc, Ec)))) / (nrm(Ec) + nrm(Bc) + abs(rhoP)))
report('E1 EM (38), (42) with EM (9), (10) give the four equations EM (44)', w1, 1e-9, c1)
report('V1 EM (38), (42) are the stationarity conditions of the action EM (7)+(8) (finite-difference gradient)', wV, 1e-8, cV)
report('E2 continuity EM (45) follows', w2, 1e-9)
report('E3 representation invariance EM (25)-(26)', w3, 1e-10)
report('E4 EM (15): generator of a transverse axial field', w4, 1e-10)
report('E5 EM (16): axl skw grad a = curl a / 2', w5, 1e-12)
report('E6 EM (33): H |D_a|^2 = H/2 |curl a|^2 = |B|^2/(2 kappa)', w6, 1e-10)
report('E7 EM (75): |D_a|^2 = k^2 |a|^2 / 2 for a transverse generator', w7, 1e-10)
report('E8 free wave: EM (63), (66), (67)', w8, 1e-9)
report('E9 the scaling of the constants that leaves the electromagnetic quantities unchanged', w9, 1e-9)
report('P1 sources (P, M): continuity an identity; the coupling is -P.X', w10, 1e-9)
report('P2 generator alone with sources (P, M): the law of Gauss follows from the three equations', w11, 1e-8)
report('P3 the generator in a compatible gauge with sources: transversality and the four equations', w12, 1e-8)
report('P4 generator alone with an arbitrary transport density: the charge obeys continuity', w13, 1e-9)
report('P5 the energy of a transverse generator by two routes', w14, 1e-9)
print('| Check | Deviation | Tolerance | Wrong variant deviates by | Outcome |'); print('|---|---|---|---|---|')
for name, dev, tol, control, ok in results:
    print('| %s | %.1e | %.0e | %s | %s |' % (name, dev, tol, '%.1e' % control if control is not None else '-', 'pass' if ok else 'FAIL'))
allok = all(r[4] for r in results)
print('%d checks: %s' % (len(results), 'ALL PASSED' if allok else 'SOME FAILED'))
raise SystemExit(0 if allok else 1)
