"""Numerical checks for OAMD-2026-0066. Standard library only; it does not use the Lean files.

Part 1 prints the formula V_n next to the quotient of the pair (1,...,1), (roots of unity).
Part 2 searches for pairs in complex l_1^n with a smaller quotient.
Part 3 tests the inequality of Step 1 and the arc inequality of Step 2 on random data.
Part 4 checks the concavity of F, the formula for F' and the expansion of V_n.
Part 5 compares random centrally symmetric polygons with the regular one of the same perimeter (Section 4).
Part 6 evaluates the worked example and the comparison with U(l_infinity^n).
"""
import cmath
import random
from math import cos, floor, pi, sin, sqrt

random.seed(66)


def V(n):
    return (pi + n * sin(pi / n)) / (pi * n * n * sin(pi / (2 * n)) ** 2)


def F(d):
    return 4 * (1 - cos(d)) / (d + sin(d)) if d > 0 else 0.0


def quotient(x, y, m):
    """mean of ||x + e^{it} y||^2 over m equally spaced angles, divided by ||x||^2 + ||y||^2"""
    s = 0.0
    for k in range(m):
        z = cmath.exp(2j * pi * (k + 0.5) / m)
        s += sum(abs(a + z * b) for a, b in zip(x, y)) ** 2
    return s / m / (sum(map(abs, x)) ** 2 + sum(map(abs, y)) ** 2)


def roots(n):
    return [1] * n, [cmath.exp(2j * pi * k / n) for k in range(n)]


def gauss():
    return complex(random.gauss(0, 1), random.gauss(0, 1))


print("Part 1: n, V_n, quotient of the pair, 1/U(l_inf^n) from (7.5a), 1/2 + 1/pi from (7.5b)")
for n in (1, 2, 3, 4, 5, 6, 8, 20):
    q = quotient(*roots(n), 20000)
    assert abs(q - V(n)) < 1e-6
    print(f"  {n:<3} {V(n):.6f} {q:.6f} {1 / (1 + n / pi * sin(pi / n)):.6f} {0.5 + 1 / pi:.6f}")
print(f"  limit 8/pi^2 = {8 / pi ** 2:.6f}")

print("Part 2: n, smallest quotient found by random hill climbing, V_n")
for n in (2, 3, 4):
    best = 9.0
    for start in range(4):
        x, y = [gauss() for _ in range(n)], [gauss() for _ in range(n)]
        v, step = quotient(x, y, 64), 0.4
        for k in range(1, 2500):
            x2 = [a + step * gauss() for a in x]
            y2 = [a + step * gauss() for a in y]
            u = quotient(x2, y2, 64)
            if u < v:
                v, x, y = u, x2, y2
            elif k % 15 == 0:
                step = max(step * 0.93, 1e-4)
        best = min(best, quotient(x, y, 4000))
    assert best > V(n) - 1e-6
    print(f"  {n}   {best:.6f}  {V(n):.6f}")

worst1 = worst2 = 9.0
for _ in range(20000):
    a, b = gauss(), gauss()
    S, h = abs(a) ** 2 + abs(b) ** 2, 2 * abs(a * b) / (abs(a) ** 2 + abs(b) ** 2)
    c, r, t, A = cmath.phase(a) - cmath.phase(b), (1 + h) / 2, random.uniform(0, 2 * pi), random.expovariate(1)
    f = abs(a + cmath.exp(1j * t) * b)
    p, q = sqrt(2 * S) * abs(cos((t - c) / 2)), sqrt(2 * S) * abs(sin((t - c) / 2))
    assert abs(f * f - r * p * p - (1 - r) * q * q) < 1e-9 * (1 + S)
    worst1 = min(worst1, (A + f) ** 2 - r * (A + p) ** 2 - (1 - r) * (A + q) ** 2)
    P, R, d = random.gauss(0, 1), random.gauss(0, 1), random.uniform(1e-3, pi)
    whole = 2 * P * sin(d / 2)
    square = P * P / 2 * (d + sin(d)) + R * R / 2 * (d - sin(d))
    worst2 = min(worst2, F(d) * square - whole ** 2)
assert worst1 > -1e-9 and worst2 > -1e-9
print(f"Part 3: smallest margins (never below zero up to rounding): Step 1 {worst1:.1e}, Step 2 {worst2:.1e}")

grid = [pi * k / 2000 for k in range(1, 2000)]
e = pi / 2000
assert all(F(d - e) + F(d + e) - 2 * F(d) < 0 for d in grid if d > 0.05)
assert all(abs((F(d + 1e-5) - F(d - 1e-5)) / 2e-5 - 4 * d * sin(d) / (d + sin(d)) ** 2) < 1e-6 for d in grid if d > 0.05)
print("Part 4: F is concave on a grid and F' has the stated form")
for n in (10, 20, 40):
    print(f"  n = {n}: 720 n^4 / pi^4 * (pi^2 V_n / 8 - 1) = {(pi ** 2 * V(n) / 8 - 1) * 720 * n ** 4 / pi ** 4:.4f}")


def pair_integral(d):
    """integral over [0, pi] of |sin u| |sin(u - d)|"""
    d = abs(d - pi * floor(d / pi + 0.5))
    return sin(d) + (pi / 2 - d) * cos(d)


def mean_square(w, th):
    """mean of H^2 for H = sum w_j |sin(u - th_j)|, scaled to w_1 + ... + w_n = 1"""
    s = sum(a * b * pair_integral(p - q) for a, p in zip(w, th) for b, q in zip(w, th))
    return s / pi / sum(w) ** 2


print("Part 5: n, regular 2n-gon, smallest of 4000 random polygons (mean of H^2, equal perimeter)")
for n in (2, 3, 4, 5):
    regular = mean_square([1] * n, [pi * k / n for k in range(n)])
    other = min(mean_square([random.random() for _ in range(n)], [random.uniform(0, pi) for _ in range(n)])
                for _ in range(4000))
    assert abs(regular - V(n) / 2) < 1e-12 and other >= regular
    print(f"  {n}  {regular:.6f}  {other:.6f}")

assert abs(V(3) - (4 / 9 + 2 * sqrt(3) / (3 * pi))) < 1e-14
for n in range(2, 50):
    assert abs(V(n) - 2 * (1 + n / pi * sin(pi / n)) / (n * n * (1 - cos(pi / n)))) < 1e-10
    assert V(n) < V(n - 1)
print(f"Part 6: M = {8 + 12 * sqrt(3) / pi:.4f} for n = 3, M/18 = {(8 + 12 * sqrt(3) / pi) / 18:.6f} = V_3; "
      "the comparison with U(l_inf^n) and the decrease hold for n < 50")
