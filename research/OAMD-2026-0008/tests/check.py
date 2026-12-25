"""Numeric checks for the one-split criterion. Standard library only.

Exact rational arithmetic is used except for the square root in the test, whose
value is rounded to a nearby fraction before a counterexample is evaluated.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod, sqrt
from random import Random

rng = Random(8)


def gap(x, a, b):
    """24 h4 - (3 + 6/n) U^2 - a D - b A, straight from the definitions."""
    n, s, U = len(x), sum(x), sum(v * v for v in x)
    h4 = sum(prod(c) for c in combinations_with_replacement(x, 4))
    D = sum((v * v - Q(U) / n) ** 2 for v in x)
    return 24 * h4 - (3 + Q(6, n)) * U * U - a * D - b * s * s * U


def fast(x, a, b):
    """The same number from power sums."""
    n = len(x)
    s, U, p3, p4 = (sum(v ** k for v in x) for k in (1, 2, 3, 4))
    return s**4 + (6 - b) * s * s * U + (6 - a) * (p4 - Q(U * U) / n) + 8 * s * p3


def setup(n):
    d = 1 if n % 2 else 2
    u = (n - d) // 2
    return u, n - u, Q(n * u * (n - u), d * d)


def split(n, y):
    """The vector with sum 1 and r + z = -y on the prescribed split."""
    u, v, _ = setup(n)
    r = (1 + v * y) / Q(u - v)
    return [r] * u + [-y - r] * v


def test(n, a, b):
    """Return (accepted, y), where y gives a counterexample if rejected."""
    _, _, K = setup(n)
    al, be = 6 - a, 6 - b
    B = be + Q(8, n)
    c = 1 + B / n
    if al <= 0:
        return False, 1 + abs(B) + abs(c) / K
    if B >= 16 / al:
        return True, None
    m = float(6 - al / n)
    t = (m + sqrt(m * m - 2 * float(al * be))) / (2 * float(al))
    t = Q(t).limit_denominator(10**7)
    return c >= K * (al * t - 4) * (t + Q(2, n)) ** 3, t


# 1. The two formulas for the gap agree.
for n in range(3, 9):
    for _ in range(20):
        x = [Q(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(n)]
        a, b = Q(rng.randint(-20, 20), 3), Q(rng.randint(-20, 20), 3)
        assert gap(x, a, b) == fast(x, a, b)
print("power sum formula for the gap: 120 exact comparisons")

# 2. The criterion against all splits and random vectors.
yes = no = vectors = 0
grid = [Q(k, 2) for k in range(-12, 15)]
for n in range(3, 11):
    for a in grid:
        for b in grid:
            ok, y = test(n, a, b)
            if not ok:
                no += 1
                assert fast(split(n, y), a, b) < 0, (n, a, b)
                continue
            yes += 1
            for i in range(1, n):
                r, z = Q(rng.randint(-12, 12)), Q(rng.randint(-12, 12))
                assert fast([r] * i + [z] * (n - i), a, b) >= 0, (n, a, b, i)
                vectors += 1
            for _ in range(5):
                x = [rng.randint(-6, 6) for _ in range(n)]
                assert fast(x, a, b) >= 0, (n, a, b, x)
                vectors += 1
print(f"criterion for n = 3 to 10: {yes} pairs accepted, {vectors} vectors, no violation")
print(f"                           {no} pairs rejected, each with an explicit counterexample")

# 3. The sharp family.
cases = 0
for n in range(3, 15):
    u, v, K = setup(n)
    for t in (Q(1, 10), Q(1, 2), Q(1), Q(2), Q(8)):
        L = 2 * t * (t + Q(1, n)) / n + K * t * (t + Q(2, n)) ** 3
        al = 4 / t + (1 + 4 * t / n) / L
        be = 12 * t - 2 * al * t / n - 2 * al * t * t
        a, b, x, e = 6 - al, 6 - be, split(n, t), Q(1, 1000)
        assert sum(x) == 1 and fast(x, a, b) == 0
        assert fast(x, a + e, b) < 0 and fast(x, a, b + e) < 0
        for _ in range(20):
            assert fast([rng.randint(-5, 5) for _ in range(n)], a, b) >= 0
        cases += 1
print(f"sharp weights: equality, and failure if one weight grows by 1/1000 and the other is kept, in {cases} cases")

# 4. The worked example.
a, b = Q(78, 43), Q(192, 43)
x4, x5 = [-2, 1, 1, 1], [-4, -4, 3, 3, 3]
assert gap(x4, a, b) == 0 and gap(x5, a, b) == Q(-1647, 43)
assert split(4, Q(1)) == x4
_, _, K4 = setup(4)
al, be = 6 - a, 6 - b
root = sqrt((6 - al / 4) ** 2 - 2 * al * be)
t = (6 - al / 4 + root) / (2 * al)
print(f"example n = 4: alpha = {al}, beta = {be}, K = {K4}, t = {float(t):.6f}")
print(f"  both sides of the test: {float(1 + (be + 2) / 4):.6f} and "
      f"{float(K4 * (al * t - 4) * (t + 0.5) ** 3):.6f}")
print(f"  gap at (-2,1,1,1): {gap(x4, a, b)}, gap at (-4,-4,3,3,3): {gap(x5, a, b)}")
print("all checks passed")
