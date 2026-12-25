#!/usr/bin/env python3
"""Exact checks for the heavy-ball study. Standard library only, rational arithmetic, L = 1.

1. For many rational q the function f' is rebuilt from the points of the run alone, by solving the
   heavy-ball recursion for f'(x_t). Then every slope between neighbouring points is compared with mu and L.
2. The worked example (condition number 25) is recomputed from its table of values of f'.
3. The identity behind inequality (5) of part (b) is tested at random rational points.
"""
from fractions import Fraction as Fr
import random

def params(q):
    s = (1 - q) / (1 + q)                                  # sqrt(mu), with sqrt(L) = 1
    return s * s, 4 / (1 + s) ** 2, ((1 - s) / (1 + s)) ** 2

def run(q, n=7):
    th, R, d = q ** 3 / 2, q * (q + 2), 1 - q * q
    xs = [R + 12, R + 12]                                  # x_{-1}, x_0
    for k in range(n):
        xs += [-d - (6 * q + d) * th ** k, -(q * d / 2) * th ** k, R + 12 * th ** (k + 1)]
    mu, gam, bet = params(q)
    pts = {}
    for t in range(1, len(xs) - 1):
        g = (xs[t] + bet * (xs[t] - xs[t - 1]) - xs[t + 1]) / gam
        assert pts.setdefault(xs[t], g) == g
    for x, nxt, prev in ((R, -d, Fr(0)), (-d, Fr(0), R), (Fr(0), R, -d)):     # the limit cycle
        g = (x + bet * (x - prev) - nxt) / gam
        assert pts.setdefault(x, g) == g
    P = sorted(pts.items())
    slopes = [(b2 - a2) / (b1 - a1) for (a1, a2), (b1, b2) in zip(P, P[1:])]
    return 1 / mu, min(slopes) / mu, max(slopes)

bad = 0
for i in range(619, 1000):
    q = Fr(i, 1000)
    assert q + q * q > 1
    kappa, lo, hi = run(q)
    bad += lo < 1 or hi > 1
print("1. q = 0.619, 0.620, ..., 0.999: slopes outside [mu, L] found for", bad, "values of q")
for q in (Fr(987, 1597), Fr(3, 5)):
    kappa, lo, hi = run(q)
    assert q + q * q < 1
    print("   q =", q, " kappa = %.6f" % kappa, " below the threshold, largest slope - L = %.3e" % (hi - 1))

T = [(-5, Fr(-129, 25)), (0, Fr(-124, 25)), (16, Fr(253, 25)), (32, Fr(1567, 75)), (124, Fr(306, 5))]
sl = [(b2 - a2) / (b1 - a1) for (a1, a2), (b1, b2) in zip(T, T[1:])]
def fp(x):
    if x <= -5: return T[0][1] + Fr(38, 41) * (x + 5)
    for (a1, a2), m in zip(T, sl):
        last = a2 + m * (x - a1)
        if x <= a1 + (T[T.index((a1, a2)) + 1][0] - a1): return last
    return last
assert [str(m) for m in sl] == ["1/25", "377/400", "101/150", "3023/6900"] and fp(Fr(1984, 377)) == 0
xs = [Fr(124), Fr(124)]
for t in range(60): xs.append(xs[-1] - Fr(25, 9) * fp(xs[-1]) + Fr(4, 9) * (xs[-1] - xs[-2]))
xs = xs[1:]; r = Fr(4, 27)
for k in range(20):
    assert xs[3 * k] == 16 + 108 * r ** k and xs[3 * k + 1] == -5 - 41 * r ** k and xs[3 * k + 2] == -Fr(5, 3) * r ** k
print("2. worked example, x_0, x_1, ...:", ", ".join(str(x) for x in xs[:7]), "; formula holds for 60 points")

random.seed(1)
def rnd(): return Fr(random.randint(-50, 50), random.randint(1, 20))
def S(q, u, v, s):
    return ((q**2/2 - q**4)*u*u + (q**4 - q**3 - q**2 + q)*u*v - (q**3 + q**2 + q)*u*s
            + (-q**4/2 + q**3 + 2*q**2 + q + Fr(1, 2))*v*v + (q**3 + q**2 - q - 1)*v*s - q**2/2*s*s)
for _ in range(2000):
    q = Fr(random.randint(1, 99), 100); y = [rnd() for _ in range(4)]          # y_{t-1}, ..., y_{t+2}
    w1, w2 = (y[2] + q*q*y[0]) / (2*q), (y[3] + q*q*y[1]) / (2*q)
    e1, e2 = q*y[2] + (1 - q*q)*y[1] + q*y[0], q*y[3] + (1 - q*q)*y[2] + q*y[1]
    left = S(q, *y[:3]) - S(q, *y[1:]) - 4*q*q*(y[1] + w1)*((y[1] - w1) - (y[2] - w2))
    assert left == (e1 - e2)**2 / 2 + 2*q*(1 - q - q*q)*(y[2] - y[1])**2
    form = S(q, *y[:3]) - (2*q*y[1])**2 + (y[2] + q*q*y[0])**2
    assert form > 0 or not any(y[:3])
print("3. identity behind (5) and positivity of the quadratic form: 2000 random rational points, no failure")
