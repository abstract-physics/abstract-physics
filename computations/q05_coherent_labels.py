"""Q05: superconductivity, the common label of a coherent state.
Topical paper on arithmetic tensor geometry, chapter 12.  Standard library only.
"""
import cmath
import itertools
import math
import random

random.seed(512)
N_OK = 0


def ok(name, cond):
    global N_OK
    if not cond:
        raise SystemExit("FAILED " + name)
    N_OK += 1
    print("ok  " + name)


def gcd(xs):
    g = 0
    for x in xs:
        g = math.gcd(g, abs(x))
    return g


def Omega(n):
    k, p = 0, 2
    while n > 1:
        while n % p == 0:
            n, k = n // p, k + 1
        p += 1
    return k


# ---- 1. ATG.05.T01: a state given by its mean values at the labels; which turnings leave it unchanged
bad = 0
for _ in range(300):
    S = random.sample(range(-24, 25), random.randint(1, 4))
    val = {n: complex(random.gauss(0, 1), random.gauss(0, 1)) for n in S}
    g = gcd(S)
    M = 5040
    same = [j for j in range(M) if all((j * n) % M == 0 for n in S)]
    direct = [j for j in range(0, M, 7) if all(abs(cmath.exp(2j * math.pi * j * n / M) * v - v) < 1e-9 for n, v in val.items())]
    want = [j for j in range(M) if (j * g) % M == 0]
    bad += same != want or direct != [j for j in want if j % 7 == 0]
ok("300 states: the turnings that leave the state unchanged are the roots of unity of the common label", bad == 0)

# ---- 2. ATG.05.C01: two sites with exchange-odd quantities; the mean of the odd quantity in independent states
# matrices of two modes with the sign (Jordan and Wigner): c1 = s x 1, c2 = z x s
s = [[0, 1], [0, 0]]
z = [[1, 0], [0, -1]]
one = [[1, 0], [0, 1]]
kron = lambda A, B: [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]
mul = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B))] for i in range(len(A))]
c1, c2 = kron(s, one), kron(z, s)
ab, ba = mul(c1, c2), mul(c2, c1)
ok("two quantities of odd label at different places change the sign on exchange", all(ab[i][j] == -ba[i][j] for i in range(4) for j in range(4)) and any(any(r) for r in ab))
A2 = mul(c1, c2)
n4 = lambda A, B: [[A[i // 4][j // 4] * B[i % 4][j % 4] for j in range(16)] for i in range(16)]
I4 = [[int(i == j) for j in range(4)] for i in range(4)]
P1, P2 = n4(A2, I4), n4(I4, A2)
ok("two pairs at different places do not change the sign", mul(P1, P2) == mul(P2, P1))

# ---- 3. ATG.05.T02, X01: sets of labels with inclusion
bad = 0
for _ in range(3000):
    S = [2 * random.randint(1, 40) for _ in range(random.randint(1, 5))]
    T = random.sample(S, random.randint(1, len(S)))
    g, h = gcd(S), gcd(T)
    bad += h % g != 0 or g % 2 != 0 or Omega(h) < Omega(g)
ok("3000 losses of coherence among even labels: the common label is multiplied and stays even", bad == 0)
ok("2 divides 4, 4 does not divide 6, and 4 and 6 together have the common label 2", 4 % 2 == 0 and 6 % 4 != 0 and gcd([4, 6]) == 2)
ok("a sequence of losses through 4 that ends with a factor 3 ends at a multiple of 12", all(m % 12 == 0 for m in range(4, 400, 4) if m % 3 == 0))


# ---- 4. ATG.05.T03: longest sequences of proper multiples
def longest(a, b):
    if a == b:
        return 0
    return 1 + max(longest(a * k, b) for k in range(2, b // a + 1) if b % (a * k) == 0)


ok("the longest sequences from 2 have the length given by the prime factors, for all even labels up to 240",
   all(longest(2, b) == Omega(b) - Omega(2) for b in range(2, 241, 2)))

# ---- 5. ATG.05.C03: energy of the least vortex on a grid of rings; the relation without the label
for g in (1, 2, 4, 6):
    J, size, core, n = 1.3, 1e4, 1.0, 20000
    e = 0.0
    for i in range(n):                       # logarithmic rings; gradient from the phase differences on a circle
        r = core * (size / core) ** ((i + 0.5) / n)
        dr = r * math.log(size / core) / n
        m = 400
        grad = (2 * math.pi / g / m) / (2 * r * math.sin(math.pi / m))
        e += 0.5 * J * grad ** 2 * 2 * math.pi * r * dr
    T = e / (2 * math.log(size / core))
    ok("common label %d: transition temperature %.5f, relation with the flux period %.5f" % (g, T, math.pi / 2 * J / g ** 2), abs(T / (math.pi / 2 * J / g ** 2) - 1) < 1e-4)
    loss = sum(math.log(p) for p in itertools.chain([2] * {1: 0, 2: 1, 4: 2, 6: 1}[g], [3] * (g == 6)))
    ok("    twice the sum of the losses is the logarithm of pi J / 2 T", abs(math.log(math.pi * J / (2 * T)) - 2 * loss) < 1e-4)
print("%d checks passed" % N_OK)
