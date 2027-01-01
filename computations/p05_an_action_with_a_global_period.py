#!/usr/bin/env python3
"""P05: an action with a nonzero global period.  Standard library only.
 1. The planar one-form alpha = (-y dx + x dy)/(x^2 + y^2): its two mixed derivatives agree at random points
    (differences); its integral round a closed curve is 2 pi times the winding number round the origin (ellipses
    traversed w times, off-centre loops that do not enclose the origin give nought); control: the form
    -y dx + x dy, which is not closed, has loop integrals that depend on the area.
 2. On the plane cut along the negative x-axis the angle is a single-valued primitive: integrals of alpha between two points along different paths inside the cut plane
    agree; across the cut they differ by 2 pi.
 3. A particle on a circle with Lagrangian (m/2) q'^2 - V(q) + a(q) q': the variation of the action in a direction
    that vanishes at the ends does not depend on a (the response is the same), for random periodic a; the action
    itself changes by the integral of a(q) dq, which for a closed path of winding w is w times the period of a;
    for a = dA/dq with periodic A the period is nought; control: a term b(q) q'^2 does change the response.
 5. A particle on a circle with a periodic force f, closed histories of duration T: the response
    alpha_q(v) = integral of (f(q) - m q'') v dt is closed (its derivative is symmetric); the local action
    integral of (m/2 q'^2 + F(q)), F a primitive of f on the line, has this response (control: the other sign of
    the kinetic term has not); round the loop of histories q + s, 0 <= s <= 2 pi, the response integrates to
    T times the integral of f over the circle, and the local action jumps by the same: a nonzero period of the
    response of a variational problem, nought exactly when f has no mean; a solution of m q'' = f(q) is a
    stationary point all the same.
 4. The phase exp(i P / hbar) of the added action is the same for all windings exactly when P is an integer
    multiple of 2 pi hbar.
"""
import math, cmath, random
random.seed(405)
cnt = [0]
def ok(c, m):
    cnt[0] += 1
    assert c, m
P = lambda x, y: -y / (x * x + y * y); Q = lambda x, y: x / (x * x + y * y)
for _ in range(20):
    x, y = random.uniform(-2, 2), random.uniform(-2, 2)
    if x * x + y * y < 0.05: continue
    h = 1e-5
    dQdx = (Q(x + h, y) - Q(x - h, y)) / (2 * h); dPdy = (P(x, y + h) - P(x, y - h)) / (2 * h)
    ok(abs(dQdx - dPdy) < 1e-6 * (1 + abs(dQdx)), "1 the form is closed")
    ok(abs(dQdx - (y * y - x * x) / (x * x + y * y) ** 2) < 1e-6 * (1 + abs(dQdx)), "1 the value of the mixed derivative")
def loop(fP, fQ, cx, cy, a, b, w, n=20000):
    s = 0.0
    for k in range(n):
        t0 = 2 * math.pi * w * k / n; t1 = 2 * math.pi * w * (k + 1) / n; tm = (t0 + t1) / 2
        x, y = cx + a * math.cos(tm), cy + b * math.sin(tm)
        dx = cx + a * math.cos(t1) - (cx + a * math.cos(t0)); dy = cy + b * math.sin(t1) - (cy + b * math.sin(t0))
        s += fP(x, y) * dx + fQ(x, y) * dy
    return s
for w in (1, 2, -1, 3):
    for (a, b) in ((1.0, 1.0), (2.0, 0.5), (0.3, 1.7)):
        ok(abs(loop(P, Q, 0.1, -0.05, a, b, w) - 2 * math.pi * w) < 1e-6, "1 the period is 2 pi times the winding")
for (cx, cy) in ((3.0, 0.0), (-2.0, 2.5), (0.0, 4.0)):
    ok(abs(loop(P, Q, cx, cy, 1.0, 0.7, 1)) < 1e-7, "1 a loop that does not enclose the origin")
nc = [loop(lambda x, y: -y, lambda x, y: x, 3.0, 0.0, a, a, 1) for a in (0.5, 1.0)]
ok(abs(nc[0] - 2 * math.pi * 0.25) < 1e-6 and abs(nc[1] - 2 * math.pi) < 1e-6, "1 control: a form that is not closed gives twice the area")
# 2
def seg(p0, p1, n=4000):
    s = 0.0
    for k in range(n):
        xm = p0[0] + (p1[0] - p0[0]) * (k + 0.5) / n; ym = p0[1] + (p1[1] - p0[1]) * (k + 0.5) / n
        s += P(xm, ym) * (p1[0] - p0[0]) / n + Q(xm, ym) * (p1[1] - p0[1]) / n
    return s
A_, B_ = (1.0, -1.0), (0.5, 2.0)
direct = seg(A_, B_); via = seg(A_, (3.0, 0.5)) + seg((3.0, 0.5), B_)
ok(abs(direct - via) < 1e-6 and abs(direct - (math.atan2(B_[1], B_[0]) - math.atan2(A_[1], A_[0]))) < 1e-6, "2 inside the cut plane the angle is a primitive")
other = seg(A_, (-3.0, -1.0)) + seg((-3.0, -1.0), (-3.0, 2.0)) + seg((-3.0, 2.0), B_)
ok(abs((direct - other) - 2 * math.pi) < 1e-6, "2 round the other side the integral differs by the period")
# 3
m = 1.3; V = lambda q: 0.7 * math.cos(q) + 0.2 * math.sin(2 * q)
N = 4000
def action(path, a, T=1.0, extra=None):
    dt = T / N; s = 0.0
    for k in range(N):
        qm = (path[k] + path[k + 1]) / 2; v = (path[k + 1] - path[k]) / dt
        s += (0.5 * m * v * v - V(qm) + a(qm) * v + (extra(qm) * v * v if extra else 0.0)) * dt
    return s
def mkpath(w, amp):
    return [2 * math.pi * w * k / N + amp * math.sin(math.pi * k / N) ** 2 + 0.3 * math.sin(2 * math.pi * k / N) for k in range(N + 1)]
eta = [math.sin(math.pi * k / N) ** 2 * math.cos(3 * math.pi * k / N) for k in range(N + 1)]
for _ in range(4):
    c0, c1, c2 = random.uniform(-2, 2), random.uniform(-2, 2), random.uniform(-2, 2)
    a = lambda q: c0 + c1 * math.cos(q) + c2 * math.sin(2 * q)
    zero = lambda q: 0.0
    for w in (0, 1, 2, -1):
        path = mkpath(w, 0.4); e = 1e-5
        plus = [x + e * y for x, y in zip(path, eta)]; minus = [x - e * y for x, y in zip(path, eta)]
        d_a = (action(plus, a) - action(minus, a)) / (2 * e); d_0 = (action(plus, zero) - action(minus, zero)) / (2 * e)
        ok(abs(d_a - d_0) < 1e-5 * (1 + abs(d_0)), "3 the response does not depend on the closed term")
        dtt = 1.0 / N; Vp = lambda q: -0.7 * math.sin(q) + 0.4 * math.cos(2 * q)
        el = sum((-m * (path[k + 1] - 2 * path[k] + path[k - 1]) / dtt ** 2 - Vp(path[k])) * eta[k] * dtt for k in range(1, N))
        ok(abs(d_a - el) < 2e-4 * (1 + abs(el)), "3 the variation with the closed term is the integral of the Euler-Lagrange expression without it")
        diff = action(path, a) - action(path, zero)
        ok(abs(diff - w * 2 * math.pi * c0) < 1e-5 * (1 + abs(diff)), "3 the action changes by the winding times the period")
        ex = lambda q: 0.5 * math.cos(q)
        d_b = (action(plus, zero, extra=ex) - action(minus, zero, extra=ex)) / (2 * e)
        ok(abs(d_b - d_0) > 1e-3, "3 control: a term in the square of the velocity changes the response")
    exact = lambda q: c1 * math.cos(q) + c2 * math.sin(2 * q)
    ok(abs(action(mkpath(2, 0.4), exact) - action(mkpath(2, 0.4), zero)) < 1e-5, "3 an exact term has no period")
# 4
hb = 0.7
for n in (-2, 0, 1, 5):
    Pn = 2 * math.pi * hb * n
    ok(all(abs(cmath.exp(1j * w * Pn / hb) - 1) < 1e-9 for w in range(-3, 4)), "4 a period 2 pi hbar n: one phase for all windings")
ok(abs(cmath.exp(1j * 1 * (math.pi * hb) / hb) - 1) > 1, "4 control: half of it gives the phase -1")
# 5 a particle on a circle with a periodic force: a response with a nonzero period
mm = 0.9; Tt = 1.7; M = 3000; dt5 = Tt / M
def resp(q, v, f):      # closed histories: q(t + T) = q(t) + 2 pi w, v periodic; index mod M with the winding added
    w2 = q[M] - q[0]; tot = 0.0
    for k in range(M):
        qm, qp = (q[k - 1] if k > 0 else q[M - 1] - w2), q[k + 1]
        tot += (f(q[k]) - mm * (qp - 2 * q[k] + qm) / dt5 ** 2) * v[k] * dt5
    return tot
for (f0, f1, f2) in ((0.6, 0.8, -0.5), (0.0, 0.8, -0.5), (-1.1, 0.3, 0.4)):
    f = lambda q: f0 + f1 * math.cos(q) + f2 * math.sin(2 * q)
    Fp = lambda q: f0 * q + f1 * math.sin(q) - f2 * math.cos(2 * q) / 2          # a primitive on the line
    per = 2 * math.pi * f0
    for w in (0, 1, -2):
        q = [2 * math.pi * w * k / M + 0.5 * math.sin(2 * math.pi * k / M) + 0.2 * math.cos(4 * math.pi * k / M) for k in range(M + 1)]
        u = [math.cos(2 * math.pi * k / M) + 0.3 for k in range(M + 1)]; v = [math.sin(2 * math.pi * k / M) + 0.5 * math.cos(4 * math.pi * k / M) + 0.1 for k in range(M + 1)]
        e = 1e-4; sh = lambda q, z, c: [x + c * y for x, y in zip(q, z)]
        Duv = (resp(sh(q, u, e), v, f) - resp(sh(q, u, -e), v, f)) / (2 * e); Dvu = (resp(sh(q, v, e), u, f) - resp(sh(q, v, -e), u, f)) / (2 * e)
        ok(abs(Duv - Dvu) < 1e-6 * (1 + abs(Duv)) and abs(Duv) > 1e-3, "5 the response is closed (its derivative is symmetric)")
        Sact = lambda q: sum((mm / 2 * ((q[k + 1] - q[k]) / dt5) ** 2 + Fp((q[k] + q[k + 1]) / 2)) * dt5 for k in range(M))
        dS = (Sact(sh(q, v, e)) - Sact(sh(q, v, -e))) / (2 * e)
        ok(abs(dS - resp(q, v, f)) < 2e-4 * (1 + abs(dS)), "5 the local action has this response")
        Swrong = lambda q: sum((-mm / 2 * ((q[k + 1] - q[k]) / dt5) ** 2 + Fp((q[k] + q[k + 1]) / 2)) * dt5 for k in range(M))
        ok(abs((Swrong(sh(q, v, e)) - Swrong(sh(q, v, -e))) / (2 * e) - resp(q, v, f)) > 1e-2, "5 control: with the other sign of the kinetic term the response is another")
        one = [1.0] * (M + 1)
        jump = Sact([x + 2 * math.pi for x in q]) - Sact(q)
        loop5 = sum(resp([x + 2 * math.pi * (j + 0.5) / 40 for x in q], one, f) for j in range(40)) * 2 * math.pi / 40
        ok(abs(jump - Tt * per) < 1e-9 * (1 + abs(jump)) and abs(loop5 - Tt * per) < 1e-6 * (1 + abs(Tt * per)), "5 the period of the response is the duration times the integral of the force")
        ok((abs(jump) > 1.0) == (f0 != 0.0), "5 the period is nought exactly when the force has no mean")
# stationarity is meaningful with a period: a solution of m q'' = f(q) has no response in any direction
f = lambda q: 0.6 + 0.8 * math.cos(q) - 0.5 * math.sin(2 * q)
dts = Tt / M; q = [0.3, 0.3 + 1.1 * dts]
for k in range(M + 1): q.append(2 * q[-1] - q[-2] + dts ** 2 * f(q[-1]) / mm)        # the discrete equation m q'' = f(q)
bumpv = [math.sin(math.pi * k / M) ** 4 * math.cos(5 * math.pi * k / M) for k in range(M + 1)]
r_sol = sum((f(q[k]) - mm * (q[k + 1] - 2 * q[k] + q[k - 1]) / dts ** 2) * bumpv[k] * dts for k in range(1, M))
qn = [x + 0.1 * (bumpv[k] if k <= M else 0.0) for k, x in enumerate(q)]
r_non = sum((f(qn[k]) - mm * (qn[k + 1] - 2 * qn[k] + qn[k - 1]) / dts ** 2) * bumpv[k] * dts for k in range(1, M))
ok(abs(r_sol) < 1e-5 and abs(r_non) > 1e-3, "5 a solution is a stationary point although no single-valued action exists; a history that is not a solution is not")
print("checks:", cnt[0])
print("OK")
