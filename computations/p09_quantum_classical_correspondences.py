#!/usr/bin/env python3
"""P09: correspondences between the quantum and the classical descriptions.  Standard library only.
 (a) A wave on the line (hbar = m = 1), evolved by the Crank-Nicolson scheme (a test in one dimension of
     statements that hold in any dimension), in V = x^2/2 and in V = -cos x:
     1. the rate of the mean momentum is the mean of the force;
     2. for the force of first degree the mean follows the classical trajectory;
     3. for F = -sin x (|F''| <= 1): |<F> - F(<x>)| <= variance/2 at every time, and the distance of the mean from
        the classical trajectory with the same initial data is at most (eps/L)(cosh(sqrt(L) t) - 1), L = 1,
        eps the largest force error so far; the distance is not nought;
     4. for a cubic force term the error is 3 a sigma^2 + mu_3 exactly (a quadrature identity on the evolved wave).
 (b) One mode of a field in a truncated space of quanta:
     5. for the eigenvector of the lowering operator with value alpha: mean amplitude alpha, mean number |alpha|^2,
        variance of the number |alpha|^2, variance of a quadrature 1/2; under the free evolution the mean
        amplitude turns as the classical amplitude; energy = classical energy of the mean amplitude + omega/2;
     6. for random states |<a>|^2 <= <N> with the Pythagoras identity; for a state of exactly three quanta and for
        a thermal mixture the mean amplitude is nought while the energy is not: the mean field does not carry it;
     7. with a force f(t)(a + a^+): the mean amplitude obeys i d(alpha)/dt = omega alpha + f for every initial state
        (an eigenvector and a state of two quanta), while the mean numbers of the two states differ.
 (c) Occupations and entropies of a mode:
     8. the three occupations are ordered and the differences are products; the entropy of the geometric weights
        is (1+n) log(1+n) - n log n and of the two-valued weights -n log n - (1-n) log(1-n); at equal n they are
        ordered around n - n log n and both differ from it by n^2/2 to leading order; variances n(1+n), n, n(1-n);
     9. an oscillator: the mean energy omega(1/2 + 1/(e^{beta omega} - 1)) minus 1/beta tends to nought as
        beta omega^2/12, and the ratio of the variances of the energy tends to one.
"""
import math, cmath, random
random.seed(409)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
# Assertions that confirm a definition, an algebraic identity or a constructed case. They are asserted,
# counted apart from the checks, and their number is printed at the end.
import atexit
CONSTRUCTED = [0]


def okc(a, b):
    cond, name = (a, b) if isinstance(b, str) else (b, a)
    if not cond:
        raise SystemExit("FAILED " + name)
    CONSTRUCTED[0] += 1


atexit.register(lambda: print("besides, assertions that confirm a definition, an identity or a constructed case: %d" % CONSTRUCTED[0]))

# (a)
Ng = 500; Lx = 14.0; dx = 2 * Lx / Ng; xs = [-Lx + (i + 0.5) * dx for i in range(Ng)]
def evolve(psi, V, dt):
    r = 1j * dt / (4 * dx * dx)
    diag = [1 + 2 * r + 1j * dt / 2 * V[i] for i in range(Ng)]
    rhs = [(1 - 2 * r - 1j * dt / 2 * V[i]) * psi[i] + r * ((psi[i - 1] if i > 0 else 0) + (psi[i + 1] if i < Ng - 1 else 0)) for i in range(Ng)]
    cp = [0j] * Ng; dp = [0j] * Ng; cp[0] = -r / diag[0]; dp[0] = rhs[0] / diag[0]
    for i in range(1, Ng):
        den = diag[i] + r * cp[i - 1]; cp[i] = -r / den; dp[i] = (rhs[i] + r * dp[i - 1]) / den
    out = [0j] * Ng; out[-1] = dp[-1]
    for i in range(Ng - 2, -1, -1): out[i] = dp[i] - cp[i] * out[i + 1]
    return out
def mean(psi, f): return sum(abs(psi[i]) ** 2 * f(xs[i]) for i in range(Ng)) * dx
def pmean(psi): return sum((psi[i].conjugate() * (psi[i + 1] - psi[i - 1]) / (2 * dx)).imag for i in range(1, Ng - 1)) * dx
def packet(x0, p0, s): 
    psi = [cmath.exp(-(x - x0) ** 2 / (4 * s * s) + 1j * p0 * x) for x in xs]; n = math.sqrt(sum(abs(v) ** 2 for v in psi) * dx); return [v / n for v in psi]
dt = 0.004
for name, Vf, Ff in (("first degree", lambda x: x * x / 2, lambda x: -x), ("sine", lambda x: -math.cos(x), lambda x: -math.sin(x))):
    V = [Vf(x) for x in xs]; psi = packet(1.2, 0.3, 0.7); xc, pc = mean(psi, lambda x: x), pmean(psi); eps = 0.0; worst = 0.0; t = 0.0
    for step in range(1, 501):
        p_before = pmean(psi); F_mid_a = mean(psi, Ff)
        psi = evolve(psi, V, dt); t += dt
        # classical trajectory with the same initial data (velocity Verlet in the same force)
        ph = pc + dt / 2 * Ff(xc); xc += dt * ph; pc = ph + dt / 2 * Ff(xc)
        if step % 50 == 0:
            F_mid = (F_mid_a + mean(psi, Ff)) / 2
            ok(abs((pmean(psi) - p_before) / dt - F_mid) < 2e-3, "1 the rate of the mean momentum is the mean of the force, " + name)
            a = mean(psi, lambda x: x); var = mean(psi, lambda x: (x - a) ** 2); err = abs(mean(psi, Ff) - Ff(a))
            if name == "first degree":
                ok(err < 1e-9 and abs(a - xc) < 2e-3, "2 the mean follows the classical trajectory")
            else:
                ok(err <= var / 2 + 1e-9, "3 the error of the mean force is at most half the variance")
                eps = max(eps, err); worst = max(worst, abs(a - xc))
                ok(abs(a - xc) <= eps * (math.cosh(t) - 1) + 2e-3, "3 the distance from the classical trajectory is within the bound")
            mu3 = mean(psi, lambda x: (x - a) ** 3)
            ok(abs(mean(psi, lambda x: x ** 3) - a ** 3 - (3 * a * var + mu3)) < 1e-9, "4 the error of a cubic term")
    if name == "sine": ok(worst > 1e-2 and eps > 1e-2, "3 the mean does leave the classical trajectory")
# (b)
Nf = 70; om = 1.3
def coherent(al):
    c = [cmath.exp(-abs(al) ** 2 / 2)]
    for n in range(1, Nf): c.append(c[-1] * al / math.sqrt(n))
    return c
lower = lambda c: [math.sqrt(n + 1) * c[n + 1] for n in range(Nf - 1)] + [0j]
inner = lambda u, v: sum(a.conjugate() * b for a, b in zip(u, v))
amp = lambda c: inner(c, lower(c)); num = lambda c: sum(n * abs(c[n]) ** 2 for n in range(Nf)); num2 = lambda c: sum(n * n * abs(c[n]) ** 2 for n in range(Nf))
al = 1.3 + 0.4j; c = coherent(al)
ok(abs(amp(c) - al) < 1e-10 and abs(num(c) - abs(al) ** 2) < 1e-10 and abs(num2(c) - num(c) ** 2 - abs(al) ** 2) < 1e-9, "5 mean amplitude, mean number and variance of the number")
a2 = inner(c, lower(lower(c))); quad_var = (a2 + a2.conjugate() + 2 * num(c) + 1).real / 2 - (math.sqrt(2) * al.real) ** 2
ok(abs(quad_var - 0.5) < 1e-9, "5 the variance of a quadrature is one half")
for t in (0.4, 1.9):
    ct = [c[n] * cmath.exp(-1j * om * (n + 0.5) * t) for n in range(Nf)]
    ok(abs(amp(ct) - al * cmath.exp(-1j * om * t)) < 1e-10, "5 the mean amplitude turns as the classical amplitude")
ok(abs(om * (num(c) + 0.5) - (om * abs(amp(c)) ** 2 + om / 2)) < 1e-9, "5 energy = classical energy of the mean amplitude + omega/2")
for _ in range(20):
    v = [complex(random.gauss(0, 1), random.gauss(0, 1)) * math.exp(-0.3 * n) for n in range(Nf)]; nv = math.sqrt(inner(v, v).real); v = [z / nv for z in v]
    lv = lower(v); a_ = amp(v); rest = [lv[n] - a_ * v[n] for n in range(Nf)]
    ok(abs(a_) ** 2 <= num(v) + 1e-12 and abs(num(v) - abs(a_) ** 2 - inner(rest, rest).real) < 1e-10, "6 |<a>|^2 <= <N>, with the Pythagoras identity")
    ok(num(v) - abs(a_) ** 2 > 1e-4, "6 strict for a state that is not an eigenvector")
three = [0j] * Nf; three[3] = 1.0
ok(abs(amp(three)) < 1e-15 and abs(om * (num(three) + 0.5) - 3.5 * om) < 1e-12, "6 three quanta: no mean amplitude, energy 3.5 omega")
beta = 0.8; w = [math.exp(-beta * om * n) for n in range(Nf)]; Z = sum(w)
th_amp = sum(w[n] / Z * amp([1.0 if k == n else 0j for k in range(Nf)]) for n in range(0, Nf, 7)); th_num = sum(w[n] / Z * n for n in range(Nf))
ok(th_amp == 0 and abs(th_num - 1 / (math.exp(beta * om) - 1)) < 1e-9, "6 a thermal mixture: no mean amplitude, the Bose mean number")
# 7 driven mode
f = lambda t: 0.6 * math.cos(0.9 * t) + 0.2
def H(c, t):
    lo = lower(c); up = [0j] + [math.sqrt(n) * c[n - 1] for n in range(1, Nf)]
    return [om * n * c[n] + f(t) * (lo[n] + up[n]) for n in range(Nf)]
def run(c, T, n):
    dt = T / n; t = 0.0
    for _ in range(n):
        k1 = [-1j * z for z in H(c, t)]; k2 = [-1j * z for z in H([c[i] + dt / 2 * k1[i] for i in range(Nf)], t + dt / 2)]
        k3 = [-1j * z for z in H([c[i] + dt / 2 * k2[i] for i in range(Nf)], t + dt / 2)]; k4 = [-1j * z for z in H([c[i] + dt * k3[i] for i in range(Nf)], t + dt)]
        c = [c[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(Nf)]; t += dt
    return c
def classical(a0, T, n):
    dt = T / n; t = 0.0; a = a0; g = lambda a, t: -1j * (om * a + f(t))
    for _ in range(n):
        k1 = g(a, t); k2 = g(a + dt / 2 * k1, t + dt / 2); k3 = g(a + dt / 2 * k2, t + dt / 2); k4 = g(a + dt * k3, t + dt); a += dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4); t += dt
    return a
two = [0j] * Nf; two[2] = 1.0; T = 2.0
c1 = run(coherent(0.5 - 0.3j), T, 800); c2 = run(two, T, 800)
ok(abs(amp(c1) - classical(0.5 - 0.3j, T, 800)) < 1e-7, "7 driven: the mean amplitude of an eigenvector obeys the classical equation")
ok(abs(amp(c2) - classical(0j, T, 800)) < 1e-7 and abs(amp(c2)) > 0.1, "7 driven: so does that of a state of two quanta")
ok(abs(num(c2) - abs(amp(c2)) ** 2 - 2) < 1e-6 and abs(num(c1) - abs(amp(c1)) ** 2) < 1e-6, "7 the number beyond the mean field stays: two quanta against none")
# (c)
for x in (0.05, 0.3, 1.0, 2.5, 6.0):
    nb, nc, nf = 1 / (math.exp(x) - 1), math.exp(-x), 1 / (math.exp(x) + 1)
    ok(nf < nc < nb and abs(nb - nc - nb * nc) < 1e-12 * (1 + nb) and abs(nc - nf - nf * nc) < 1e-14, "8 the occupations are ordered; the differences are products")
    q = nb / (1 + nb); sB = -sum((1 - q) * q ** k * math.log((1 - q) * q ** k) for k in range(4000) if (1 - q) * q ** k > 0)
    ok(abs(sB - ((1 + nb) * math.log(1 + nb) - nb * math.log(nb))) < 1e-8 * (1 + sB), "8 the entropy of the geometric weights")
    vB = sum((1 - q) * q ** k * k * k for k in range(4000)) - nb ** 2
    ok(abs(vB - nb * (1 + nb)) < 1e-7 * (1 + vB), "8 the variance of the geometric weights")
for n in (0.3, 0.1, 0.01, 0.001):
    sB = (1 + n) * math.log(1 + n) - n * math.log(n); sF = -n * math.log(n) - (1 - n) * math.log(1 - n); sC = n - n * math.log(n)
    ok(sF < sC < sB, "8 the entropies at equal mean occupation are ordered")
    ok(abs((sB - sC) / (n * n / 2) - 1) < n and abs((sC - sF) / (n * n / 2) - 1) < n, "8 both differ from the dilute form by n^2/2 to leading order")
    okc(n * (1 - n) < n < n * (1 + n), "8 the variances are ordered")
prev = None
for bo in (1.0, 0.3, 0.1, 0.03):          # beta omega, with omega = 1
    U = 0.5 + 1 / (math.exp(bo) - 1); nb = 1 / (math.exp(bo) - 1)
    ok(abs((U - 1 / bo) / (bo / 12) - 1) < bo * bo, "9 the mean energy minus 1/beta is beta omega^2/12 to leading order")
    ratio = nb * (nb + 1) * bo * bo
    ok(abs(ratio - 1) < bo * bo and (prev is None or abs(ratio - 1) < prev), "9 the ratio of the variances of the energy tends to one")
    prev = abs(ratio - 1)
print("checks:", cnt[0])
print("OK")
