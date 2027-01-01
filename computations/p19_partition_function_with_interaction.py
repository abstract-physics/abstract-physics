#!/usr/bin/env python3
"""P19: the partition function of an interacting model in a box.  Standard library only.
Three modes of a ring, with frequencies k = -1, 0, 1 and one-particle energies eps + kappa k^2; N bosons; the
contact interaction of the field restricted to these modes, (g/2) times the sum over k1 + k2 = k3 + k4 of
a*(k1) a*(k2) a(k3) a(k4), which does not commute with the free energy.  Matrices in the basis of occupations,
eigenvalues by rotations (Jacobi).
 1. For g >= 0 the interaction is nonnegative; every eigenvalue of the whole energy is at least the free one
    of the same rank; the sum of exp(-beta E) is at most the free one, at least the sum over the diagonal
    (in the basis of occupations), and at least the free one times exp(-beta <V>) with the mean of the
    interaction in the free weights.  Controls: with g < 0 the sum is larger than the free one; the
    interaction does not commute with the free energy.
 2. Finite form of the inequality used: for weights w(a, b) >= 0 with all row and column sums one,
    the sum over a of exp(-beta sum_b w(a, b) E_b) is at most the sum over b of exp(-beta E_b).
 4. Summed over the number of particles with a chemical potential, the mean occupations n_k of the interacting
    model are not of the form 1/(exp(x_k) - 1) with x_k = beta (eps_k - mu): the difference of log(1 + 1/n_k)/beta
    between the outer and the middle mode, which is the difference of the levels for free modes (checked from
    the closed formula), is another number, and it depends on mu; the sums are the same with at most six and at
    most seven particles to the accuracy used.
 3. The sum over the number of particles: for the free modes the terms exp(beta mu N) Z_N grow without bound
    when mu is above the lowest level, and tend to nought when it is below; with a term gamma N (N - 1)/2 added
    in each sector they tend to nought for every mu.
"""
import math, random, itertools
random.seed(419)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
def jacobi(A):
    n = len(A); A = [r[:] for r in A]; V = [[float(i == j) for j in range(n)] for i in range(n)]
    for sweep in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-22: break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300: continue
                th = (A[q][q] - A[p][p]) / (2 * A[p][q]); t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(n):
                    a, b = A[k][p], A[k][q]; A[k][p], A[k][q] = c * a - s * b, s * a + c * b
                for k in range(n):
                    a, b = A[p][k], A[q][k]; A[p][k], A[q][k] = c * a - s * b, s * a + c * b
                for k in range(n):
                    a, b = V[k][p], V[k][q]; V[k][p], V[k][q] = c * a - s * b, s * a + c * b
    return [A[i][i] for i in range(n)], V
ks = (-1, 0, 1); eps, kappa = 0.5, 1.0; e1 = [eps + kappa * k * k for k in ks]
def sector(N, g):
    basis = [o for o in itertools.product(range(N + 1), repeat=3) if sum(o) == N]; pos = {o: i for i, o in enumerate(basis)}
    d = len(basis); H0 = [[0.0] * d for _ in range(d)]; V = [[0.0] * d for _ in range(d)]
    for i, o in enumerate(basis): H0[i][i] = sum(o[m] * e1[m] for m in range(3))
    for i, o in enumerate(basis):
        for m3 in range(3):
            for m4 in range(3):
                o1 = list(o); amp = 1.0
                if o1[m4] == 0: continue
                amp *= math.sqrt(o1[m4]); o1[m4] -= 1
                if o1[m3] == 0: continue
                amp *= math.sqrt(o1[m3]); o1[m3] -= 1
                for m1 in range(3):
                    m2 = None
                    for c in range(3):
                        if ks[m1] + ks[c] == ks[m3] + ks[m4]: m2 = c
                    if m2 is None: continue
                    o2 = o1[:]; a2 = amp * math.sqrt(o2[m2] + 1); o2[m2] += 1; a2 *= math.sqrt(o2[m1] + 1); o2[m1] += 1
                    V[pos[tuple(o2)]][i] += g / 2 * a2
    return basis, H0, V
beta = 0.9
for N in (2, 3, 4):
    for g in (0.3, 1.5):
        basis, H0, V = sector(N, g); d = len(basis)
        ok(all(abs(V[i][j] - V[j][i]) < 1e-12 for i in range(d) for j in range(d)), "1 the interaction is symmetric")
        ok(min(jacobi(V)[0]) > -1e-10, "1 the interaction is nonnegative")
        H = [[H0[i][j] + V[i][j] for j in range(d)] for i in range(d)]; ev, U = jacobi(H)
        e0 = sorted(H0[i][i] for i in range(d)); es = sorted(ev)
        ok(all(es[k] >= e0[k] - 1e-10 for k in range(d)), "1 every eigenvalue is at least the free one of the same rank")
        Z = sum(math.exp(-beta * x) for x in ev); Z0 = sum(math.exp(-beta * x) for x in e0)
        ok(Z < Z0, "1 the sum is at most the free one")
        ok(sum(math.exp(-beta * H[i][i]) for i in range(d)) <= Z + 1e-12, "1 the sum over the diagonal is at most the sum")
        mV = sum(math.exp(-beta * H0[i][i]) * V[i][i] for i in range(d)) / Z0
        ok(Z >= Z0 * math.exp(-beta * mV) - 1e-12, "1 the bound from the mean of the interaction")
        comm = max(abs(sum(H0[i][k] * V[k][j] - V[i][k] * H0[k][j] for k in range(d))) for i in range(d) for j in range(d))
        ok(comm > 0.1, "1 control: the interaction does not commute with the free energy")
    basis, H0, V = sector(N, -0.3); d = len(basis)
    ev, _ = jacobi([[H0[i][j] + V[i][j] for j in range(d)] for i in range(d)])
    ok(sum(math.exp(-beta * x) for x in ev) > sum(math.exp(-beta * H0[i][i]) for i in range(d)), "1 control: with g < 0 the sum is larger than the free one")
for _ in range(40):
    d = 5; w = [[0.0] * d for _ in range(d)]; c = [random.random() for _ in range(4)]; t = sum(c)
    for x in c:
        s = list(range(d)); random.shuffle(s)
        for a in range(d): w[a][s[a]] += x / t
    E = [random.uniform(-1, 3) for _ in range(d)]
    ok(sum(math.exp(-beta * sum(w[a][b] * E[b] for b in range(d))) for a in range(d)) <= sum(math.exp(-beta * e) for e in E) + 1e-12, "2 the finite inequality")
def ZN(N):
    return sum(math.exp(-beta * sum(o[m] * e1[m] for m in range(3))) for o in itertools.product(range(N + 1), repeat=3) if sum(o) == N)
def grand_gap(g, mu, Nmax):
    Xi = 1.0; nk = [0.0, 0.0, 0.0]
    for N in range(1, Nmax + 1):
        basis, H0, V = sector(N, g); d = len(basis)
        ev, U = jacobi([[H0[i][j] + V[i][j] for j in range(d)] for i in range(d)])
        for a in range(d):
            wgt = math.exp(beta * mu * N - beta * ev[a]); Xi += wgt
            for m in range(3): nk[m] += wgt * sum(U[i][a] ** 2 * basis[i][m] for i in range(d))
    nk = [x / Xi for x in nk]
    return (math.log(1 + 1 / nk[0]) - math.log(1 + 1 / nk[1])) / beta
for mu in (0.3, 0.45):
    n_mid = 1 / (math.exp(beta * (e1[1] - mu)) - 1); n_out = 1 / (math.exp(beta * (e1[0] - mu)) - 1)
    ok(abs((math.log(1 + 1 / n_out) - math.log(1 + 1 / n_mid)) / beta - kappa) < 1e-12, "4 for free modes the difference is that of the levels")
ok(abs(grand_gap(0.0, -1.0, 9) - kappa) < 1e-4, "4 the same routine without interaction returns the difference of the levels (chemical potential -1, numbers up to 9)")
gaps = {mu: (grand_gap(1.5, mu, 6), grand_gap(1.5, mu, 7)) for mu in (0.3, 1.0)}
for mu, (a6, a7) in gaps.items():
    ok(abs(a6 - a7) < 2e-3, "4 the sum over the number has converged")
    ok(abs(a7 - kappa) > 0.02, "4 with the interaction the occupations are not of the free form")
ok(abs(gaps[0.3][1] - gaps[1.0][1]) > 0.02, "4 and the difference depends on the chemical potential")
z = {N: ZN(N) for N in (10, 20, 40)}
term = lambda mu, N, gam=0.0: math.exp(beta * mu * N - beta * gam * N * (N - 1) / 2) * z[N]
ok(term(eps + 0.2, 40) > term(eps + 0.2, 20) > term(eps + 0.2, 10), "3 above the lowest level the free terms grow")
ok(term(eps - 0.2, 40) < term(eps - 0.2, 20) < term(eps - 0.2, 10) and term(eps - 0.2, 40) < 1e-2, "3 below it they tend to nought")
ok(term(eps + 2.0, 40, 0.5) < term(eps + 2.0, 20, 0.5) < 1e-6, "3 with the term in N (N - 1) they tend to nought for a potential above the level")
print("checks:", cnt[0])
print("OK")
