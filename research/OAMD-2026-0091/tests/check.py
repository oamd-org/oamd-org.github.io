"""Independent checks for OAMD-2026-0091 (Python standard library only, a few seconds). Not a proof.

1. The four grains of Section 3, with integers.
2. The cycle of Section 5 for many (rho, r) below the threshold, and its failure above.
3. The formulas: maximum over q of the lower bound (2) = values in Theorems 1 and 2.
4. Inequality (3) of Section 6 for random finite unions of sets T(a, h), by numerical integration.
"""
import math
import random
from fractions import Fraction as Fr


def grains():
    pts = [(0, 507), (0, 195), (388, 75), (388, 387)]
    start = [(x, Fr(12, 13) * x + Fr(5, 13) * z) for x, z in pts]
    assert start == [(0, 195), (0, 75), (388, 387), (388, 507)]
    dist = lambda p, q: abs(p[0] - q[0]) + abs(p[1] - q[1])
    vertical = sum(dist(p, q) for p, q in zip(start, pts))
    better = sum(dist(p, pts[(i + 1) % 4]) for i, p in enumerate(start))
    print("1. vertical plan", vertical, " cyclic shift", better)
    assert (vertical, better) == (864, 776)


def constants(rho):
    s = math.sqrt(1 - rho * rho)
    return s, (1 + s) / rho


def cycle(rho, r):
    s, k = constants(rho)
    n = 1
    while s ** n >= (k - r) / (k + r):
        n += 1
    h = k / (1 + s ** n)
    pts = [(0, s ** i * h) for i in range(n)] + [(1, k - s ** i * h) for i in range(n)]
    start = [(r * x, rho * x + s * z) for x, z in pts]
    end = [(r * x, z) for x, z in pts]
    dist = lambda p, q: abs(p[0] - q[0]) + abs(p[1] - q[1])
    old = sum(map(dist, start, end))
    new = sum(dist(start[i], end[(i + 1) % (2 * n)]) for i in range(2 * n))
    assert abs(new - 2 * r) < 1e-9 and new < old
    return n


def cycles():
    count, longest = 0, 0
    for i in range(1, 20):
        rho = i / 20
        s, k = constants(rho)
        for j in range(20):
            r = 1 + (k - 1) * j / 20
            assert rho < 2 * r / (1 + r * r)
            longest = max(longest, cycle(rho, r))
            count += 1
    print("2. cycles checked:", count, " largest n:", longest)


def lower(rho, q):
    return (math.sqrt(1 + q * q) - math.sqrt(1 + q * q - 2 * q * rho)) / math.sqrt(2)


def formulas():
    worst = 0
    for i in range(1, 100):
        rho = i / 100
        s, k = constants(rho)
        for r in (1, 1.1, 1.5, 2, 3, 5, 10):
            conjecture = math.sqrt(1 - s)
            best = max(lower(rho, r * j / 4000) for j in range(4001))
            value = lower(rho, r) if rho <= 2 * r / (1 + r * r) else conjecture
            assert value <= conjecture + 1e-12
            worst = max(worst, abs(best - value))
    print("3. largest difference between max over q and the stated value: %.1e" % worst)
    assert worst < 1e-6
    print("   rho = 1/2, r = 1: conjecture %.4f, Theorem 2 %.4f" % (math.sqrt(1 - math.sqrt(.75)), lower(.5, 1)))


PHI = lambda t: 0.5 * math.erfc(-t / math.sqrt(2))
DENS = lambda t: math.exp(-t * t / 2) / math.sqrt(2 * math.pi)


def union_measure(rho, r, sets, steps=1500):
    """D of the union of the sets T(a, h): integral over x of F(x, top(x)) - F(x, r x)."""
    s = math.sqrt(1 - rho * rho)
    f = lambda x, y: DENS(x) * (PHI((y - rho * x) / s) - PHI(y))
    sets = sorted(sets)
    cuts = [max(a, -8) for a, _ in sets] + [8]
    total, top = 0.0, -math.inf
    for (_, h), left, right in zip(sets, cuts, cuts[1:]):
        top = max(top, h)
        right = min(right, top / r)
        if right <= left:
            continue
        w = (right - left) / steps
        total += w * sum(f(x, top) - f(x, r * x) for x in (left + (j + .5) * w for j in range(steps)))
    return total


def unions():
    rng = random.Random(91)
    least = math.inf
    for _ in range(3000):
        rho = rng.uniform(.05, .98)
        _, k = constants(rho)
        r = k ** rng.uniform(-1, 1)
        sets = [(a, r * a + rng.expovariate(1)) for a in (rng.gauss(0, 1.5) for _ in range(rng.randint(1, 4)))]
        least = min(least, union_measure(rho, r, sets, 150))
    print("4. least D(A) over 3000 random unions: %.1e" % least)
    assert least > -1e-6
    # outside [1/k, k] the inequality fails, as it must
    bad = min(union_measure(.8, 3.0, [(a / 10, 3 * a / 10 + .3)]) for a in range(-30, 31))
    print("   rho = .8, k = 2, r = 3: least D of one triangle %.4f" % bad)
    assert bad < 0


if __name__ == "__main__":
    grains()
    cycles()
    formulas()
    unions()
    print("all checks passed")
