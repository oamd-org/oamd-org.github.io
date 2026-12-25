"""Independent checks. Standard library only; it does not use the Lean files.

Part 1 searches complex l_1^2 for a quotient larger than the claimed value.
Part 2 evaluates the extremal pair and the worked example with d = 3/4.
Part 3 tests the interpolation step of the proof on random data.
Part 4 checks the l_1^3 example: exact arithmetic for the certificate, a fine grid for the value.
"""
import cmath
import random
from fractions import Fraction as F
from math import acos, cos, pi, sin, sqrt

random.seed(17)
D = (sqrt(17) - 1) / 4
VALUE = (1 + D) * sqrt(2 - D * D)


def far(u, v, r, n=48):
    """max over |z|=1 of ||u + r z v||_1: grid, then golden-section search near every grid maximum."""
    def f(t):
        z = cmath.exp(1j * t)
        return sum(abs(a + r * z * b) for a, b in zip(u, v))
    g = [f(2 * pi * i / n) for i in range(n)]
    best = max(g)
    for i in range(n):
        if g[i] >= g[i - 1] and g[i] >= g[(i + 1) % n]:
            lo, hi = 2 * pi * (i - 1) / n, 2 * pi * (i + 1) / n
            for _ in range(30):
                p, q = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
                if f(p) > f(q):
                    hi = q
                else:
                    lo = p
            best = max(best, f((lo + hi) / 2))
    return best


def quotient(u, v, r):
    return (1 + r) * far(u, v, 1) / far(u, v, r)


print("1. Search on l_1^2")


def pair(p):
    a, t, phase, r = p
    if not (0 <= a <= 1 and 0 <= t <= 1 and 0 <= r <= 1):
        return 0.0
    return quotient((a, 1 - a), (t, (1 - t) * cmath.exp(1j * phase)), r)


worst = max(pair((random.random(), random.random(), 2 * pi * random.random(), random.random()))
            for _ in range(4000))
print("   largest of 4000 random quotients: %.6f" % worst)
top = 0.0
for _ in range(6):
    x = [random.random(), random.random(), 2 * pi * random.random(), random.random()]
    q, step = pair(x), 0.3
    while step > 1e-5:
        improved = False
        for _ in range(25):
            y = [c + random.gauss(0, step) for c in x]
            w = pair(y)
            if w > q:
                x, q, improved = y, w, True
        if not improved:
            step /= 2
    top = max(top, q)
print("   best after hill climbing:         %.6f" % top)
print("   claimed value:                    %.6f" % VALUE)
assert worst <= VALUE + 1e-9 and top <= VALUE + 1e-9
assert abs(VALUE - sqrt((71 + 17 * sqrt(17)) / 32)) < 1e-12

print("2. Explicit pairs on l_1^2")
for name, d in (("d = (sqrt17-1)/4", D), ("d = 3/4", 0.75)):
    u, v, r = ((1 + d) / 2, -(1 - d) / 2), (0.5, 0.5), 1 - d * d
    m1, mr = far(u, v, 1), far(u, v, r)
    assert abs(m1 - (1 + d)) < 1e-9 and abs(mr - sqrt(2 - d * d)) < 1e-9
    print("   %s: r = %.6f, M(1) = %.6f, M(r) = %.6f, quotient = %.6f" % (name, r, m1, mr, quotient(u, v, r)))

print("3. Interpolation step")
bad = 0
for _ in range(20000):
    a, t, s = random.random(), random.random(), random.random()
    b = 1 - a
    v1, v2 = t, (1 - t) * cmath.exp(2j * pi * random.random())
    y = pi * (random.random() - 0.5)
    C, S = cos(y), sin(y)
    w = complex(C, S) ** 2
    P, R = abs(a + w * b), abs(v1 + w * v2)
    G = sqrt(1 - s * s * S * S)
    ok = False
    for sign in (1, -1):
        q1, q2 = complex(G, -sign * s * S), complex(G, sign * s * S)
        ok |= (abs(q1 * a + q2 * b) ** 2 >= 1 - (1 - P * P) * s * s - 1e-12
               and abs(q1 * v1 + q2 * v2) >= s * R - 1e-9)
    bad += not ok
print("   failures in 20000 random cases:", bad)
assert bad == 0

print("4. The example on l_1^3")
e = complex(-15 / 17, 8 / 17)
u = (6 / 7, 1 / 14, 1 / 14)
v = (4 / 9, 5 / 18 * e, 5 / 18 * e.conjugate())
print("   M(1) = %.6f, M(2/5) = %.6f, quotient = %.6f" % (far(u, v, 1), far(u, v, 0.4), quotient(u, v, 0.4)))
m = F(1157, 1000)
SQ = ((F(36, 49) + F(64, 2025), F(32, 105), F(0)),
      (F(1, 196) + F(1, 81), F(-5, 357), F(-8, 1071)),
      (F(1, 196) + F(1, 81), F(-5, 357), F(8, 1071)))
cases = (((F(103, 100), F(1, 20), F(7, 100)), (F(15, 17), F(1)), lambda x: 4 * (1 - x)),
         ((F(99, 100), F(1, 20), F(23, 200)), (F(3, 5), F(15, 17)), lambda x: F(3, 2) - F(7, 6) * x),
         ((F(47, 50), F(9, 125), F(69, 500)), (F(-1), F(3, 5)), lambda x: (x + 1) / 2))
for c, ends, line in cases:
    A = sum(q[0] / k + k for q, k in zip(SQ, c)) / 2
    B = sum(q[1] / k for q, k in zip(SQ, c)) / 2
    Q = sum(q[2] / k for q, k in zip(SQ, c)) / 2
    assert Q < 0
    slack = [m - A - B * x - Q * line(x) for x in ends]
    # the chord lies below the circle at the ends, hence between them (the arc is concave)
    assert all(0 <= line(x) and line(x) ** 2 <= 1 - x * x for x in ends)
    assert min(slack) > 0
    print("   x from %s to %s: smallest slack %.6f (exact arithmetic, positive)" % (ends[0], ends[1], float(min(slack))))
assert F(5, 18) ** 2 == F(25, 102) ** 2 + F(20, 153) ** 2
assert F(2173, 10000) ** 2 < (F(1, 14) - F(25, 102)) ** 2 + F(20, 153) ** 2
assert F(82, 63) + 2 * F(2173, 10000) > F(1736, 1000)
assert F(7, 5) * F(1736, 1000) / m > F(21, 10) and F(11, 4) + F(17, 8) * F(781, 1000) < F(441, 100)
print("All checks passed.")
