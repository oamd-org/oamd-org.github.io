"""Numerical checks. Standard library only; it does not use the Lean files.

Part 1 compares B_p with the best pair found by random search in complex l_p^2.
Part 2 checks the case p = 1 of Section 5: every step of the bound 1 + 2/pi on random unit vectors.
Part 3 prints the table of quotients in l_1^n of Section 5.
Part 4 compares the two formulas for K_p and prints the table of Section 6.
Part 5 evaluates the worked example and the pairs that attain K_p for even p.
Part 6 tests Step 3 of the proof on random data.
"""
import cmath
import random
from math import cos, gamma, pi, sin, sqrt

random.seed(34)


def phases(m):
    return [cmath.exp(2j * pi * (k + 0.5) / m) for k in range(m)]


def quotient(x, y, p, ph):
    def sq(v):
        return sum(abs(c) ** p for c in v) ** (2 / p)
    return sum(sq([a + z * b for a, b in zip(x, y)]) for z in ph) / len(ph) / (sq(x) + sq(y))


def b_const(p, m=20000):
    s = sum((cos(t) ** p + sin(t) ** p) ** (2 / p) for t in ((k + 0.5) * pi / 2 / m for k in range(m)))
    return 2 ** (1 - 2 / p) * s / m


def roots(n):
    return [1] * n, [cmath.exp(2j * pi * j / n) for j in range(n)]


def k_gamma(p):
    return 2 * (gamma((p + 1) / 2) / (sqrt(pi) * gamma(p / 2 + 1))) ** (2 / p)


def k_integral(p, m=20000):
    return (sum((1 + cos(2 * pi * (k + 0.5) / m)) ** (p / 2) for k in range(m)) / m) ** (2 / p)


def search(p, sign, starts, m=96):
    """largest (sign=1) or smallest (sign=-1) quotient in l_p^2 found by random hill climbing;
    the best pair is evaluated again on a fine grid"""
    ph, best, arg = phases(m), None, None

    def split(v):
        c = [complex(v[2 * i], v[2 * i + 1]) for i in range(4)]
        return c[:2], c[2:]
    for _ in range(starts):
        v = [random.gauss(0, 1) for _ in range(8)]
        f, h = sign * quotient(*split(v), p, ph), 0.5
        while h > 1e-4:
            w = [a + h * random.gauss(0, 1) for a in v]
            g = sign * quotient(*split(w), p, ph)
            if g > f:
                v, f, h = w, g, h * 1.3
            else:
                h *= 0.95
        if best is None or f > best:
            best, arg = f, v
    return quotient(*split(arg), p, phases(4000))


print("Part 1: l_p^2.  p, B_p, quotient of the Hadamard pair, best quotient found")
for p in (1, 1.2, 1.5, 1.8, 2.5, 3, 4, 6, 10):
    side = 1 if p > 2 else -1
    b, h, s = b_const(p), quotient((1, 1), (1, -1), p, phases(20000)), search(p, side, 3)
    print(f"  {p:<4} {b:.7f} {h:.7f} {s:.7f}")
    assert abs(b - h) < 1e-6
    assert side * (b - s) > -2e-6

print("Part 2: p = 1, unit vectors in l_1^2")
ph, low = phases(1000), 9.0
for _ in range(3000):
    v = [cmath.rect(random.random() ** 2, random.uniform(0, 2 * pi)) for _ in range(4)]
    if random.random() < 0.5:
        v[2:] = [cmath.rect(abs(c), random.uniform(0, 2 * pi)) for c in v[:2]]
    nx, ny = abs(v[0]) + abs(v[1]), abs(v[2]) + abs(v[3])
    x, y = [c / nx for c in v[:2]], [c / ny for c in v[2:]]
    mean = sum((abs(x[0] + z * y[0]) + abs(x[1] + z * y[1])) ** 2 for z in ph) / len(ph)
    s1, s2 = (sqrt(abs(x[j]) ** 2 + abs(y[j]) ** 2) for j in (0, 1))
    first = s1 ** 2 + s2 ** 2 + 4 / pi * s1 * s2
    second = (0.5 + 1 / pi) * (s1 + s2) ** 2
    assert mean > first - 1e-5 and first > second - 1e-12 and second > 1 + 2 / pi - 1e-12
    low = min(low, mean)
exact = sum(1 + abs(sin(2 * pi * (k + 0.5) / 20000)) for k in range(20000)) / 20000
print(f"  smallest mean on 3000 random pairs {low:.5f}")
print(f"  pair (1/2,1/2), (1/2,-1/2): {exact:.5f};  1+2/pi = {1 + 2 / pi:.5f};  16/pi^2 = {16 / pi ** 2:.5f}")
for th in (0, 0.4, 1.0, pi / 2):
    num = sum(abs(cos(pi * (k + 0.5) / 5000) * cos(pi * (k + 0.5) / 5000 - th)) for k in range(5000)) / 5000
    assert abs(num - (sin(th) + (pi / 2 - th) * cos(th)) / pi) < 1e-5

print("Part 3: l_1^n, x = (1,...,1), y = roots of unity.  n, quotient")
for n in (2, 3, 4, 8, 20):
    print(f"  {n:<3} {quotient(*roots(n), 1, phases(20000)):.6f}")
print(f"  K_1 = 8/pi^2 = {8 / pi ** 2:.6f}")

print("Part 4: p, B_p, K_p (Gamma), K_p (integral)")
for p in (1, 1.5, 3, 4, 6, 10):
    print(f"  {p:<4} {b_const(p):.6f} {k_gamma(p):.6f} {k_integral(p):.6f}")
    assert abs(k_gamma(p) - k_integral(p)) < 1e-6
    assert (b_const(p) < k_gamma(p)) == (p > 2)

print("Part 5: examples")
mean = sum(sqrt(1 + cos(2 * pi * k / 20000) ** 2) for k in range(20000)) / 20000
print(f"  p=4, n=2: B_4 = {b_const(4):.7f}, mean of sqrt(1+cos^2) = {mean:.7f}")
print(f"  earlier upper bounds {sqrt(2):.4f} and {sqrt(1 + 2 / pi):.4f}")
for p, n in ((4, 3), (6, 4), (8, 5)):
    q = quotient(*roots(n), p, phases(1000))
    print(f"  p={p}, n={n}: {q:.9f}, K_p = {k_gamma(p):.9f}")
    assert abs(q - k_gamma(p)) < 1e-9
print(f"  sqrt(3/2) = {sqrt(1.5):.9f}")

worst = 0.0
for _ in range(200000):
    r, a, b = random.uniform(0.5, 8), random.uniform(-1, 1), random.uniform(-1, 1)

    def g(s, t):
        return ((1 + s) ** r + (1 + t) ** r) ** (1 / r)
    d = g(a, -a) + g(b, -b) - g(a, b) - g(-a, -b)
    worst = min(worst, d if r >= 1 else -d)
print(f"Part 6: Step 3 on 200000 random triples (r, a, b), worst violation {worst:.1e}")
assert worst > -1e-12
print("all checks passed")
