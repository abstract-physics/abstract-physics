"""Two conversion lines of an ordered material cannot be both close and strong.
Golden order (lengths tau, 1): 1/F1 + 1/F2 >= N * 2 pi^2 tau / (5 delta); silver order (lengths 1 + sqrt 2, 1):
1/F1 + 1/F2 >= N * pi^2 / (2 sqrt 2 delta); N = size of the norm of the difference of the labels (losses at the primes).
Strengths from the formula F = |sin z / z| checked against chains in scale_step_cascade.py. Standard library only."""
import math
def run(name, root, tr, det, W, R=40):
    # label y = a + b * root, root^2 = tr * root + det; conjugate root' = tr - root; c = 2 pi / (root - root')
    rc = tr - root
    c = 2 * math.pi / (root - rc)
    const = c * c * W / 2                   # 1/F1 + 1/F2 >= const * N / delta
    lines = []
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            y, yc = a + b * root, a + b * rc
            if 0 < y < 40 and abs(yc) < 4:
                z = c * W * yc / 2
                F = abs(math.sin(z) / z) if z else 1.0
                if F > 1e-6:
                    lines.append((a, b, y, F))
    worst = {}
    for i in range(len(lines)):
        for j in range(i):
            a, b = lines[i][0] - lines[j][0], lines[i][1] - lines[j][1]
            N = abs(a * a + tr * a * b - det * b * b)
            delta = c * abs(lines[i][2] - lines[j][2])
            ratio = (1 / lines[i][3] + 1 / lines[j][3]) * delta / (const * N)
            if N not in worst or ratio < worst[N]:
                worst[N] = ratio
    print("%s order: %d lines; constant %.3f; least value of (1/F1 + 1/F2) * delta / (constant * N), by N:" % (name, len(lines), const))
    print("   " + ", ".join("N=%d: %.4f" % (N, worst[N]) for N in sorted(worst)[:9]))
    print("   over all %d values of N: least ratio %.4f, greatest of the least ratios %.3f" % (len(worst), min(worst.values()), max(worst.values())))
    return min(worst.values())
tau = (1 + 5 ** .5) / 2
m1 = run("golden", tau, 1, 1, tau)
m2 = run("silver", 1 + 2 ** .5, 2, 1, 2 ** .5)
import cmath
w3 = cmath.exp(2j * math.pi / 3)
tri = []
for a, b in ((3, 1), (4, 1), (5, 2)):
    ang = math.degrees(2 * cmath.phase(a + b * w3)) % 60
    tri.append("norm %d: %.2f" % (a * a - a * b + b * b, min(ang, 60 - ang)))
sq = []
for a, b in ((2, 1), (3, 2), (4, 1)):
    ang = math.degrees(2 * cmath.phase(complex(a, b))) % 90
    sq.append("norm %d: %.2f" % (a * a + b * b, min(ang, 90 - ang)))
print("turned lattices, angles in degrees: triangular " + ", ".join(tri) + "; square " + ", ".join(sq))
print("ALL CHECKS PASSED" if min(m1, m2) >= 1 else "A CHECK FAILED")
