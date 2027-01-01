"""Q14: the radius of the blocks, the open scale and the closed scale direction (ATG.09.T04 and the remarks after it).

Standard library only.

Sections
 A  blocks = balls (centre, radius): the weight d^3x d rho / (pi rho^5) gives 1/r; the inversion formula
    w(rho) = -(4/pi) (V''/r)'(2 rho) on a second law (finite reach).
 B  blocks = half-spaces of (place, scale): two carriers at the scale z0 give arctan(2 z0/r)/(2 z0);
    unequal scales.
 C  blocks of another shape (a shell): the law is C_K / r.
 D  the count N(x, rho) of a smooth density: N_rr - (2/rho) N_r - Lap N = 0; the same with + Lap N is not zero.
 E  the set of balls under an inversion: the form (-d rho^2 + dx^2)/rho^2 and the measure d^3x d rho/rho^4.
 F  an order on (place, open scale) with the invariant weight z^-2 on z >= zm, no flux through zm:
    response zm (1 + k zm)/k^2, i.e. 1/r + (2 zm/pi)/r^2.  Weights z^a without smallest scale.
 G  a closed scale with unequal weights: the far coefficient is 1/(total weight), for every distribution.
 H  radii restricted to the powers of one prime: 1/r times a factor periodic in log r.
 I  the three near laws side by side.
"""
import math

PI = math.pi


def simpson(f, a, b, n):
    """Composite Gauss-Legendre rule with three points in each of n cells (open: the ends are not evaluated)."""
    h = (b - a) / n
    c = math.sqrt(0.6) / 2
    s = 0.0
    for i in range(n):
        m = a + (i + 0.5) * h
        s += 5 * f(m - c * h) + 8 * f(m) + 5 * f(m + c * h)
    return s * h / 18


def simpson_closed(f, a, b, n):
    if n % 2:
        n += 1
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def lens(R1, R2, d):
    """Common volume of two balls of the radii R1, R2 with centres d apart."""
    if d >= R1 + R2:
        return 0.0
    if d <= abs(R1 - R2):
        return 4 * PI / 3 * min(R1, R2) ** 3
    return PI * (R1 + R2 - d) ** 2 * (d * d + 2 * d * (R1 + R2) - 3 * (R1 - R2) ** 2) / (12 * d)


def ball_sum(r, w, n=4000):
    """V(r) = int_{r/2}^inf w(rho) * lens(rho, rho, r) d rho, with rho = r/(2u), 0 < u <= 1."""
    def g(u):
        if u <= 0:
            return 0.0
        rho = r / (2 * u)
        return w(rho) * lens(rho, rho, r) * r / (2 * u * u)
    return simpson(g, 0.0, 1.0, n)


def section_A():
    print("A. Balls with the weight 1/(pi rho^5): r, V(r), r V(r)")
    for r in (0.3, 1.0, 2.5, 7.0):
        v = ball_sum(r, lambda p: 1 / (PI * p ** 5))
        print("   %.2f  %.10f  %.10f" % (r, v, r * v))
    print("   Inversion formula on V = exp(-m r)/r, m = 0.7: the weight is")
    print("   w(rho) = exp(-2 m rho) (1 + 2 m rho + 2 m^2 rho^2 + m^3 rho^3)/(pi rho^5) >= 0; r, ball sum, exp(-m r)/r")
    m = 0.7
    w = lambda p: math.exp(-2 * m * p) * (1 + 2 * m * p + 2 * (m * p) ** 2 + (m * p) ** 3) / (PI * p ** 5)
    for r in (0.3, 1.0, 2.5, 7.0):
        print("   %.2f  %.10f  %.10f" % (r, ball_sum(r, w, 20000), math.exp(-m * r) / r))


def half_space_sum(r, z1, z2, n=20000):
    """Blocks {(y, z): |y - x|^2 + z^2 < rho^2}, weight d^3x d rho/(pi rho^5); carriers at (0, z1) and (r, z2)."""
    zm = max(z1, z2)
    lo = zm
    # substitute rho = lo / u
    def g(u):
        if u <= 0:
            return 0.0
        rho = lo / u
        R1 = math.sqrt(max(rho * rho - z1 * z1, 0.0))
        R2 = math.sqrt(max(rho * rho - z2 * z2, 0.0))
        return lens(R1, R2, r) / (PI * rho ** 5) * lo / (u * u)
    return simpson(g, 0.0, 1.0, n)


def section_B():
    print("B. Half-spaces of (place, scale); two carriers at the scale z0 = 1: r, sum, arctan(2 z0/r)/(2 z0), 1/r")
    for r in (0.0, 0.2, 1.0, 3.0, 10.0, 40.0):
        v = half_space_sum(r, 1.0, 1.0)
        ex = PI / 4 if r == 0 else math.atan(2 / r) / 2
        print("   %5.1f  %.8f  %.8f  %s" % (r, v, ex, "inf" if r == 0 else "%.8f" % (1 / r)))
    print("   Unequal scales z1 = 1, z2 = 3: r, sum, [A arctan(A/r) - B arctan(B/r)]/(4 z1 z2) with A = z1+z2, B = |z1-z2|, 1/r")
    A, Bb = 4.0, 2.0
    for r in (0.0, 1.0, 3.0, 10.0, 40.0):
        v = half_space_sum(r, 1.0, 3.0)
        ex = PI / 12 if r == 0 else (A * math.atan(A / r) - Bb * math.atan(Bb / r)) / 12
        print("   %5.1f  %.8f  %.8f  %s" % (r, v, ex, "inf" if r == 0 else "%.8f" % (1 / r)))
    print("   -dV/dr at r = 2 by difference: %.7f ; r^2/((r^2+A^2)(r^2+B^2)) = %.7f ; 1/(r^2+A^2) = %.7f (not the law)"
          % (-(half_space_sum(2.01, 1, 3) - half_space_sum(1.99, 1, 3)) / 0.02, 4 / (20.0 * 8.0), 1 / 20.0))
    print("   energy of one unit with itself at the scale z0: V(0)/2 = pi/(8 z0)")


def section_C():
    a = 0.6
    g = lambda t: lens(1, 1, t) - 2 * lens(1, a, t) + lens(a, a, t)
    CK = simpson(g, 0.0, 2.0, 4000)
    print("C. Blocks x + z K, K the shell %.1f < |y| < 1, weight c d^3x dz / z^5: int_0^inf g(t) dt = %.8f" % (a, CK))
    print("   r, r * int z^-2 g(r/z) dz   (computed without the substitution)")
    for r in (0.5, 2.0, 9.0):
        # z from r/2 to infinity; z = r/(2u)
        f = lambda u: 0.0 if u <= 0 else (2 * u / r) ** 2 * g(2 * u) * r / (2 * u * u)
        print("   %.1f  %.8f" % (r, r * simpson(f, 0.0, 1.0, 4000)))
    print("   for the unit ball the constant is pi: %.8f" % simpson(lambda t: lens(1, 1, t), 0.0, 2.0, 2000))


def count_gauss(R, rho, n=400):
    """N(x, rho) for the density exp(-|y|^2), |x| = R."""
    def f(s):
        if s == 0:
            return 0.0
        return 4 * PI * s * s * math.exp(-(R * R + s * s)) * (math.sinh(2 * R * s) / (2 * R * s) if R * s > 1e-12 else 1.0)
    return simpson_closed(f, 0.0, rho, n)


def section_D():
    print("D. Count of the density exp(-|y|^2): R = |x|, rho, N, N_rr - (2/rho) N_r - Lap N, N_rr - (2/rho) N_r + Lap N")
    h = 2e-2
    for R, rho in ((0.5, 0.8), (1.0, 1.5), (2.0, 1.0)):
        N = lambda a, b: count_gauss(a, b)
        n0 = N(R, rho)
        nr = (N(R, rho + h) - N(R, rho - h)) / (2 * h)
        nrr = (N(R, rho + h) - 2 * n0 + N(R, rho - h)) / h ** 2
        nR = (N(R + h, rho) - N(R - h, rho)) / (2 * h)
        nRR = (N(R + h, rho) - 2 * n0 + N(R - h, rho)) / h ** 2
        lap = nRR + 2 * nR / R
        print("   %.1f %.1f  %.6f  %+.2e  %+.4f" % (R, rho, n0, nrr - 2 * nr / rho - lap, nrr - 2 * nr / rho + lap))


def inv_sphere(p):
    c1, c2, c3, rho = p
    q = c1 * c1 + c2 * c2 + c3 * c3 - rho * rho
    return (c1 / q, c2 / q, c3 / q, rho / abs(q))


def section_E():
    print("E. Inversion y -> y/|y|^2 on the set of spheres (centre c, radius rho): the image sphere has the centre")
    print("   c/(|c|^2 - rho^2) and the radius rho/||c|^2 - rho^2|.  J^T G' J - G for G = diag(1,1,1,-1)/rho^2, and")
    print("   |det J| (rho/rho')^4:")
    for p in ((0.7, -0.4, 1.3, 0.5), (0.2, 0.1, -0.3, 1.1)):
        h = 1e-5
        q = inv_sphere(p)
        J = [[0.0] * 4 for _ in range(4)]
        for j in range(4):
            a = list(p); b = list(p)
            a[j] += h; b[j] -= h
            fa, fb = inv_sphere(a), inv_sphere(b)
            for i in range(4):
                J[i][j] = (fa[i] - fb[i]) / (2 * h)
        sg = (1, 1, 1, -1)
        worst = 0.0
        for i in range(4):
            for j in range(4):
                s = sum(J[k][i] * sg[k] * J[k][j] for k in range(4)) / q[3] ** 2
                s -= (sg[i] / p[3] ** 2) if i == j else 0.0
                worst = max(worst, abs(s))
        det = det4(J)
        print("   sphere %s: largest entry of the difference %.1e ; measure factor %.8f ; %s"
              % (p, worst, abs(det) * (p[3] / q[3]) ** 4,
                 "inside of the ball goes to the inside" if p[0]**2+p[1]**2+p[2]**2 > p[3]**2 else "inside of the ball goes to the OUTSIDE"))


def det4(A):
    A = [row[:] for row in A]
    d = 1.0
    n = len(A)
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(A[r][i]))
        if abs(A[p][i]) < 1e-300:
            return 0.0
        if p != i:
            A[i], A[p] = A[p], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d


def tridiag_response(k, a, zlo, zhi, n, src, wall):
    """-(z^a u')' + k^2 z^a u = delta(z - z_src) on [zlo, zhi], cells of width h; no flux at both ends
    (wall = True) ; returns u at the source cell."""
    h = (zhi - zlo) / n
    zc = [zlo + (i + 0.5) * h for i in range(n)]
    zf = [zlo + i * h for i in range(n + 1)]
    lower = [0.0] * n; diag = [0.0] * n; upper = [0.0] * n; rhs = [0.0] * n
    for i in range(n):
        wl = zf[i] ** a / h if i > 0 else 0.0
        wr = zf[i + 1] ** a / h if i < n - 1 else 0.0
        diag[i] = wl + wr + k * k * zc[i] ** a * h
        lower[i] = -wl
        upper[i] = -wr
    j = min(range(n), key=lambda i: abs(zc[i] - src))
    rhs[j] = 1.0
    # Thomas
    for i in range(1, n):
        f = lower[i] / diag[i - 1]
        diag[i] -= f * upper[i - 1]
        rhs[i] -= f * rhs[i - 1]
    u = [0.0] * n
    u[-1] = rhs[-1] / diag[-1]
    for i in range(n - 2, -1, -1):
        u[i] = (rhs[i] - upper[i] * u[i + 1]) / diag[i]
    return u[j], zc[j]


def section_F():
    print("F. Order on (place, open scale), energy int z^a (|grad u|^2 + u_z^2) d^3x dz.")
    print("   a = -2 (the invariant form of the model), scales z >= zm = 1, no flux through zm, carrier at zm:")
    print("   k, response by differences, zm (1 + k zm)/k^2, k^2 * response -> zm = 1/(total weight)")
    for k in (0.05, 0.1, 0.3, 1.0):
        n = 60000
        zhi = 1.0 + 40.0 / k
        u, zs = tridiag_response(k, -2.0, 1.0, zhi, n, 1.0, True)
        print("   %.2f  %.5f  %.5f  %.5f" % (k, u, (1 + k) / k ** 2, k * k * u))
    print("   in space: zm/(4 pi r) + zm^2/(2 pi^2 r^2) = (zm/(4 pi r)) (1 + 2 zm/(pi r))")
    print("   No smallest scale (z > 0, no flux at 0), carrier at z0 = 1, weights z^a with total weight infinite:")
    print("   a, local exponent p of the response ~ k^-p between k = 0.08, 0.04, 0.02, 0.01; predicted limit 1 - a; far law r^-(2+a)")
    for a in (0.0, 0.5, -0.5):
        res = []
        for k in (0.08, 0.04, 0.02, 0.01):
            u, zs = tridiag_response(k, a, 0.0, 20.0 / k, 200000, 1.0, True)
            res.append(u)
        ps = [math.log(res[i + 1] / res[i]) / math.log(2.0) for i in range(3)]
        print("   %+.1f  %s  -> %.1f" % (a, "  ".join("%.3f" % p for p in ps), 1 - a))


def solve(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i:
                f = M[r][i] / M[i][i]
                for c in range(i, n + 1):
                    M[r][c] -= f * M[i][c]
    return [M[i][n] / M[i][i] for i in range(n)]


def section_G():
    print("G. Closed scale of 5 steps with unequal weights: place links e = (1, 2, 0.5, 3, 1.5) (total 8),")
    print("   scale links b = (1, 0.3, 2, 0.7, 1.2); k^2 * w.(k^2 E + B)^-1 w for two distributions w, to compare with 1/8 = 0.125")
    e = [1, 2, 0.5, 3, 1.5]; b = [1, 0.3, 2, 0.7, 1.2]; M = 5
    for w in ([1, 0, 0, 0, 0], [0.1, 0.2, 0.3, 0.4, 0.0]):
        row = []
        for k in (0.3, 0.1, 0.03, 0.01):
            A = [[0.0] * M for _ in range(M)]
            for i in range(M):
                A[i][i] += k * k * e[i]
                j = (i + 1) % M
                A[i][i] += b[i]; A[j][j] += b[i]; A[i][j] -= b[i]; A[j][i] -= b[i]
            x = solve(A, w)
            row.append(k * k * sum(w[i] * x[i] for i in range(M)))
        print("   w = %s : %s" % (w, "  ".join("%.6f" % v for v in row)))
    print("   the same with the sign of one scale link reversed in the matching (odd kind): k^2 * response -> 0")
    w = [1, 0, 0, 0, 0]
    row = []
    for k in (0.3, 0.1, 0.03, 0.01):
        A = [[0.0] * M for _ in range(M)]
        for i in range(M):
            A[i][i] += k * k * e[i]
            j = (i + 1) % M
            sgn = -1.0 if i == M - 1 else 1.0
            A[i][i] += b[i]; A[j][j] += b[i]; A[i][j] -= sgn * b[i]; A[j][i] -= sgn * b[i]
        x = solve(A, w)
        row.append(k * k * sum(w[i] * x[i] for i in range(M)))
    print("   w = %s : %s" % (w, "  ".join("%.6f" % v for v in row)))


def section_H():
    print("H. Radii p^j only (j all integers), weight log(p) rho^-4/pi at each: r V(r) over one period of log r")
    for p in (2, 3, 5, 10):
        vals = []
        for i in range(24):
            r = p ** (i / 24.0)
            s = 0.0
            j0 = math.floor(math.log(r / 2) / math.log(p))
            for j in range(j0, j0 + 60):
                rho = float(p) ** j
                if rho <= r / 2:
                    continue
                s += math.log(p) * lens(rho, rho, r) / (PI * rho ** 4)
            vals.append(r * s)
        mean = sum(vals) / len(vals)
        print("   p = %2d : mean %.6f, least %.6f, largest %.6f, relative swing %.2e"
              % (p, mean, min(vals), max(vals), (max(vals) - min(vals)) / 2 / mean))


def section_I():
    print("I. r V(r) for three structures, each with far law 1/r and the length 1:")
    print("   r | closed scale, L = 1: coth(pi r) | open scale with smallest scale zm = 1: 1 + 2/(pi r) | blocks, carriers at z0 = 1: r arctan(2/r)/2")
    for r in (0.1, 0.3, 1.0, 3.0, 10.0, 30.0):
        print("   %5.1f | %.6f | %.6f | %.6f" % (r, 1 / math.tanh(PI * r), 1 + 2 / (PI * r), r * math.atan(2 / r) / 2))


if __name__ == "__main__":
    for sec in (section_A, section_B, section_C, section_D, section_E, section_F, section_G, section_H, section_I):
        sec()
