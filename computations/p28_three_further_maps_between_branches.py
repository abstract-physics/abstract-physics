"""P28: three further maps between branches, examined by the criterion for maps (domain, what is
preserved, inverse, loss): a state of two levels and a vector of three components; points and weights on a
finite set; a wave on the line sampled on a chain.  Standard library only; floating point.
"""
import cmath
import math
import random

random.seed(20261225)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def mm(*ms):
    r = ms[0]
    for m in ms[1:]:
        r = [[sum(r[i][k] * m[k][j] for k in range(len(m))) for j in range(len(m[0]))] for i in range(len(r))]
    return r


def dag(m):
    return [[m[j][i].conjugate() for j in range(len(m))] for i in range(len(m[0]))]


def tr(m):
    return sum(m[i][i] for i in range(len(m)))


def lin(*terms):                                           # sum of (coefficient, matrix)
    n = len(terms[0][1])
    return [[sum(c * m[i][j] for c, m in terms) for j in range(n)] for i in range(n)]


def kron(a, b):
    return [[a[i][j] * b[k][l] for j in range(2) for l in range(2)] for i in range(2) for k in range(2)]


I2 = [[1, 0], [0, 1]]
SX = [[0, 1], [1, 0]]
SY = [[0, -1j], [1j, 0]]
SZ = [[1, 0], [0, -1]]
SIG = [SX, SY, SZ]
sdot = lambda v: lin((v[0], SX), (v[1], SY), (v[2], SZ))
state = lambda r: lin((0.5, I2), (0.5, sdot(r)))
vector = lambda rho: [tr(mm(rho, s)).real for s in SIG]
cross = lambda a, b: [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
norm = lambda v: math.sqrt(sum(x * x for x in v))


def expm_spin(b, t):                                       # exp(-i t b.sigma / 2), exactly
    n = norm(b)
    c, s = math.cos(n * t / 2), math.sin(n * t / 2)
    return lin((c, I2), (-1j * s / n, sdot(b)))


def rotate(b, t, r):                                       # the turning of r about b by the angle |b| t
    n = norm(b)
    u = [x / n for x in b]
    c, s = math.cos(n * t), math.sin(n * t)
    d = sum(u[i] * r[i] for i in range(3))
    cr = cross(u, r)
    return [r[i] * c + cr[i] * s + u[i] * d * (1 - c) for i in range(3)]


# ------------------------------------------------------------------ 1. a state of two levels and a vector
good = True
for _ in range(200):
    a, b_, c = random.gauss(0, 1), random.gauss(0, 1), complex(random.gauss(0, 1), random.gauss(0, 1))
    herm = [[a, c], [c.conjugate(), 1 - a]]               # any Hermitian matrix of trace one
    back = state(vector(herm))
    good &= max(abs(back[i][j] - herm[i][j]) for i in range(2) for j in range(2)) < 1e-12
    r = [random.gauss(0, 1) for _ in range(3)]
    good &= max(abs(vector(state(r))[i] - r[i]) for i in range(3)) < 1e-12
ok("200 random Hermitian matrices of trace one and 200 random vectors: matrix to vector to matrix, and vector to matrix to vector, return the start", good)
good = True
for _ in range(200):
    r = [random.gauss(0, 0.7) for _ in range(3)]
    rho = state(r)
    det = (rho[0][0] * rho[1][1] - rho[0][1] * rho[1][0]).real
    low = (1 - norm(r)) / 2                                # the lower eigenvalue
    disc = math.sqrt(max(0.0, 0.25 - det))
    good &= abs((0.5 - disc) - low) < 1e-12 and abs(det - (1 - norm(r) ** 2) / 4) < 1e-12
    good &= abs(tr(mm(rho, rho)) - (1 + norm(r) ** 2) / 2) < 1e-12
    good &= (low >= 0) == (norm(r) <= 1)
    m_ = [random.gauss(0, 1) for _ in range(3)]
    good &= abs(tr(mm(rho, sdot(m_))) - sum(r[i] * m_[i] for i in range(3))) < 1e-12
ok("200 random vectors, inside and outside the unit ball: the determinant, the trace of the square, the lower eigenvalue (1 - |r|)/2 (not negative exactly for |r| <= 1), and a reading along a random direction as the scalar product", good)
good = True
for _ in range(200):
    b, r, t = [random.gauss(0, 1) for _ in range(3)], [random.gauss(0, 0.5) for _ in range(3)], random.uniform(0, 5)
    U = expm_spin(b, t)
    evolved = vector(mm(U, state(r), dag(U)))
    turned = rotate(b, t, r)
    good &= max(abs(evolved[i] - turned[i]) for i in range(3)) < 1e-11
    rate = lin((-1j, mm(lin((0.5, sdot(b))), state(r))), (1j, mm(state(r), lin((0.5, sdot(b))))))
    want = lin((0.5, sdot(cross(b, r))))
    good &= max(abs(rate[i][j] - want[i][j]) for i in range(2) for j in range(2)) < 1e-12
    e = 1e-6                                               # the rate of the vector by differences of the evolved state
    Up, Um = expm_spin(b, e), expm_spin(b, -e)
    vp, vm = vector(mm(Up, state(r), dag(Up))), vector(mm(Um, state(r), dag(Um)))
    br = cross(b, r)
    good &= max(abs((vp[i] - vm[i]) / (2 * e) - br[i]) for i in range(3)) < 1e-8
ok("200 random generators, states and times: the vector of the evolved state is the vector turned about b by the angle |b| t, the rate of the state is the matrix of the vector product, and the rate of the vector of the evolved state, by differences, is b x r", good)
ok("control: with the turning taken in the opposite sense the same comparison fails",
   max(abs(vector(mm(expm_spin([0, 0, 1], 1.0), state([1, 0, 0]), dag(expm_spin([0, 0, 1], 1.0))))[i] - rotate([0, 0, 1], -1.0, [1, 0, 0])[i]) for i in range(3)) > 0.5)

# the loss for a pair: two states with the same pair of vectors and different futures of those vectors
loc = lambda rho4: ([tr(mm(rho4, kron(s, I2))).real for s in SIG], [tr(mm(rho4, kron(I2, s))).real for s in SIG])
mixed = [[0.25 if i == j else 0 for j in range(4)] for i in range(4)]
anti = [[0, 0, 0, 0], [0, 0.5, -0.5, 0], [0, -0.5, 0.5, 0], [0, 0, 0, 0]]
corr = [[0, 0, 0, 0], [0, 0.5, 0, 0], [0, 0, 0.5, 0], [0, 0, 0, 0]]     # an equal mixture of the two opposite arrangements
zz, xx = kron(SZ, SZ), kron(SX, SX)
ok("three states of a pair with one pair of vectors (both nought): the uniform state, the antisymmetric state and a mixture of the two opposite arrangements; two readings of both members together tell them apart: (0, -1, -1) in the product of the third components and (0, -1, 0) in the product of the first",
   all(norm(v) < 1e-15 for st in (mixed, anti, corr) for v in loc(st))
   and [round(tr(mm(st, zz)).real, 12) for st in (mixed, anti, corr)] == [0.0, -1.0, -1.0]
   and [round(tr(mm(st, xx)).real, 12) for st in (mixed, anti, corr)] == [0.0, -1.0, 0.0])
Hc = kron(SZ, SX)                                          # a coupling of the two members; its square is one
t = 0.6
Uc = lin((math.cos(t), kron(I2, I2)), (-1j * math.sin(t), Hc))
after_mixed, after_corr, after_anti = loc(mm(Uc, mixed, dag(Uc))), loc(mm(Uc, corr, dag(Uc))), loc(mm(Uc, anti, dag(Uc)))
ok("under a coupling of the two members the uniform state keeps its vectors, the mixture acquires one on the second member (length %.3f) and the antisymmetric state one on each member (lengths %.3f, %.3f): the pair of vectors does not evolve by itself" % (norm(after_corr[1]), norm(after_anti[0]), norm(after_anti[1])),
   norm(after_mixed[0]) + norm(after_mixed[1]) < 1e-14 and norm(after_corr[1]) > 0.5 and norm(after_corr[0]) < 1e-14
   and norm(after_anti[0]) > 0.5 and norm(after_anti[1]) > 0.5)
Ul = kron(expm_spin([0.3, -1.0, 0.4], 0.8), expm_spin([1.1, 0.2, -0.5], 0.8))      # no coupling: each member by itself
ok("without a coupling all three states keep both vectors nought: the pair of vectors then evolves by itself and only the correlations are lost",
   all(norm(v) < 1e-14 for st in (mixed, anti, corr) for v in loc(mm(Ul, st, dag(Ul)))))

# ------------------------------------------------------------------ 2. points and weights on a finite set
good, drops = True, 0
for _ in range(200):
    n = random.randint(2, 9)
    f = [random.randrange(n) for _ in range(n)]            # any step, one to one or not
    w = [random.random() for _ in range(n)]
    tot = sum(w)
    w = [x / tot for x in w]
    g = [random.gauss(0, 1) for _ in range(n)]
    pushed = [sum(w[x] for x in range(n) if f[x] == y) for y in range(n)]
    good &= abs(sum(pushed) - 1) < 1e-12
    good &= abs(sum(pushed[y] * g[y] for y in range(n)) - sum(w[x] * g[f[x]] for x in range(n))) < 1e-12
    x0 = random.randrange(n)
    point = [1.0 if y == x0 else 0.0 for y in range(n)]
    pp = [sum(point[x] for x in range(n) if f[x] == y) for y in range(n)]
    good &= pp == [1.0 if y == f[x0] else 0.0 for y in range(n)]
    ent = lambda v: -sum(x * math.log(x) for x in v if x > 0)
    good &= ent(pushed) <= ent(w) + 1e-12
    if len(set(f)) == n:
        good &= abs(ent(pushed) - ent(w)) < 1e-12
    elif ent(pushed) < ent(w) - 1e-9:
        drops += 1
ok("200 random steps of finite sets (most of them not one to one) with random weights: the carried weights are normalized, the mean of a reading after the step is the mean before of the reading composed with the step, a point goes to the point of its image, and the entropy does not rise (it falls in %d cases, and is kept where the step is one to one)" % drops,
   good and drops > 50)
good = True
for _ in range(200):
    n = random.randint(2, 9)
    a_, b_ = random.sample(range(n), 2)
    mix = [(1.0 if y == a_ else 0.0) / 2 + (1.0 if y == b_ else 0.0) / 2 for y in range(n)]
    good &= abs(sum(mix) - 1) < 1e-15 and all(mix != [1.0 if y == x else 0.0 for y in range(n)] for x in range(n))
ok("200 random pairs of different points: their equal mixture is normalized and is the weights of no point", good)

# ------------------------------------------------------------------ 3. a wave on the line sampled on a chain
good, largest_ratio = True, 0.0
for _ in range(2000):
    a = random.uniform(0.01, 0.5)
    k = random.uniform(-50, 50) / a                        # no restriction on k a
    x = random.uniform(-3, 3)
    lhs = math.cos(k * (x + a)) + math.cos(k * (x - a)) - 2 * math.cos(k * x)
    good &= abs(lhs + 2 * (1 - math.cos(k * a)) * math.cos(k * x)) < 1e-9
    err = abs(2 * (1 - math.cos(k * a)) / a ** 2 - k ** 2)
    good &= err <= k ** 4 * a ** 2 / 12 * (1 + 1e-9)
    if 0.01 < abs(k * a) < 0.3:
        largest_ratio = max(largest_ratio, err / (k ** 4 * a ** 2))
    good &= (k == 0) or err > 0                            # never exact for k != 0
ok("2000 random spacings and wave numbers, with k a up to 50 in size: the second difference of the sampled wave is the wave times -2(1 - cos(k a)); the factor of the chain differs from k^2 by at most k^4 a^2 / 12 and never by nought (largest ratio found for small k a: %.5f, against 1/12 = 0.08333)" % largest_ratio,
   good and 0.0832 < largest_ratio <= 1 / 12 + 1e-9)
good = True
for _ in range(400):
    a = random.uniform(0.01, 0.5)
    k = random.uniform(0, math.pi) / a                     # the first band
    good &= abs(math.acos(math.cos(k * a)) / a - k) < 1e-6 / a
ok("400 random wave numbers of the first band (0 <= k a <= pi): the sample next to the origin gives the wave number back", good)
a, k = 0.3, 1.7
ok("the loss: wave numbers k and k + 2 pi / a have the same samples at 41 points of the chain, and different values between them",
   all(abs(math.cos((k + 2 * math.pi / a) * n * a) - math.cos(k * n * a)) < 1e-9 for n in range(-20, 21))
   and abs(math.cos((k + 2 * math.pi / a) * 0.5 * a) - math.cos(k * 0.5 * a)) > 0.5)

# evolution: the chain started from the samples of a standing wave, against the samples of the wave on the line
N_SITES, c = 64, 1.0
a = 2 * math.pi / N_SITES
good, worst = True, 0.0
for mode in (1, 2, 3, 5):
    k = float(mode)
    u = [math.cos(k * n * a) for n in range(N_SITES)]
    v = [0.0] * N_SITES
    acc = lambda u_: [c * c * (u_[(n + 1) % N_SITES] + u_[n - 1] - 2 * u_[n]) / a ** 2 for n in range(N_SITES)]
    dt, t, ratio, chain_err = 0.001, 0.0, 0.0, 0.0
    for step in range(5000):                               # velocity Verlet
        ac = acc(u)
        v = [v[n] + dt / 2 * ac[n] for n in range(N_SITES)]
        u = [u[n] + dt * v[n] for n in range(N_SITES)]
        ac = acc(u)
        v = [v[n] + dt / 2 * ac[n] for n in range(N_SITES)]
        t += dt
        if step % 50 == 49:
            diff = max(abs(u[n] - math.cos(k * n * a) * math.cos(c * k * t)) for n in range(N_SITES))
            bound = t * c * abs(k) ** 3 * a ** 2 / 24         # |c k - (2 c / a) sin(k a / 2)| <= c k^3 a^2 / 24
            now = max(abs(u[n] - math.cos(k * n * a) * math.cos(2 * c / a * math.sin(k * a / 2) * t)) for n in range(N_SITES))
            good &= diff <= bound + now + 1e-12       # the allowance is the measured error of the integration
            ratio = max(ratio, diff / bound)
            chain_err = max(chain_err, now)
    good &= chain_err < 5e-5
    if mode == 5:
        worst = ratio
ok("a chain of 64 sites started from the samples of four standing waves and integrated to time 5: it follows the chain's own frequency (2c/a) sin(k a/2), and differs from the samples of the wave on the line by at most t c k^3 a^2 / 24 (for the fifth wave the difference reaches %.2f of the bound)" % worst,
   good and worst > 0.5)

print("CHECKS PASSED: %d" % N_OK)
