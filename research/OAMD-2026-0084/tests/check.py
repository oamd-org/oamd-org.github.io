"""Numerical checks for the note on Linhart's conjecture. Python standard library only, a few seconds.

1. The mean square of the width for four random segments in dimension 3, computed by integration over the sphere, against formula (1).
2. The bound of the theorem on random systems of vectors, with equal and with very unequal lengths.
3. Equality for regular systems in dimensions 2, 3 and 7.
4. The numbers of the worked examples.
"""
import itertools
import math
import random

random.seed(84)
PI = math.pi


def f(s):
    s = min(1.0, max(0.0, s))
    return math.sqrt(1 - s) + math.sqrt(s) * math.asin(math.sqrt(s))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def norm(a):
    return math.sqrt(dot(a, a))


def mean_square(u):
    """E(b^2) by the formula of Step 1"""
    d, total = len(u[0]), 0.0
    for a in u:
        for b in u:
            m = norm(a) * norm(b)
            if m > 0:
                total += m * f(dot(a, b) ** 2 / m**2)
    return 2 * total / (PI * d)


def bound(n, d, S):
    sigma = (n - d) / (d * (n - 1))
    return 2 * S * S / (PI * d) * ((1 - 1 / n) * f(sigma) + PI / (2 * n))


def gauss(d):
    return [random.gauss(0, 1) for _ in range(d)]


# 1. integration over the sphere in R^3 (midpoint rule in height and angle)
def sphere_mean(F, k=700):
    total = 0.0
    for i in range(k):
        z = -1 + (2 * i + 1) / k
        r = math.sqrt(1 - z * z)
        for j in range(k):
            t = 2 * PI * (j + 0.5) / k
            total += F((r * math.cos(t), r * math.sin(t), z))
    return total / k**2


u = [gauss(3) for _ in range(4)]
direct = sphere_mean(lambda x: sum(abs(dot(a, x)) for a in u) ** 2)
print(f"1. mean square of the width, 4 random segments in space: integral {direct:.5f}, formula {mean_square(u):.5f}")
assert abs(direct - mean_square(u)) < 1e-4 * direct

# 2. random systems
trials, worst = 0, 9.0
for d in range(2, 7):
    for n in range(d, d + 6):
        for _ in range(150):
            spread = random.choice([0.0, 0.2, 1.0, 3.0])
            u = []
            for _ in range(n):
                a = gauss(d)
                c = math.exp(random.gauss(0, spread)) / norm(a)
                u.append([c * x for x in a])
            S = sum(map(norm, u))
            worst = min(worst, mean_square(u) / bound(n, d, S))
            trials += 1
print(f"2. {trials} random systems: smallest ratio of mean square to bound {worst:.5f}")
assert worst >= 1

# 3. regular systems
phi = (1 + math.sqrt(5)) / 2
regular = {
    "square, n=2, d=2": [(1, 0), (0, 1)],
    "hexagon, n=3, d=2": [(math.cos(k * PI / 3), math.sin(k * PI / 3)) for k in range(3)],
    "cube, n=3, d=3": [(1, 0, 0), (0, 1, 0), (0, 0, 1)],
    "diagonals of the cube, n=4, d=3": [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)],
    "diagonals of the icosahedron, n=6, d=3": [(0, 1, phi), (0, 1, -phi), (1, phi, 0), (1, -phi, 0), (phi, 0, 1), (-phi, 0, 1)],
}
lines = []
for i, j in itertools.combinations(range(8), 2):      # 28 lines in the space of vectors with sum 0
    v = [-1.0] * 8
    v[i] = v[j] = 3.0
    lines.append(v)
basis = []
for k in range(1, 8):
    b = [1.0] * k + [-float(k)] + [0.0] * (7 - k)
    basis.append([x / norm(b) for x in b])
regular["28 lines, n=28, d=7"] = [tuple(dot(v, b) for b in basis) for v in lines]
for name, u in regular.items():
    n, d, S = len(u), len(u[0]), sum(map(norm, u))
    ratio = mean_square(u) / bound(n, d, S)
    line = f"3. {name}: ratio {ratio:.12f}"
    if d == 3:
        line += f", variance / mean^2 = {mean_square(u) / (S / 2) ** 2 - 1:.5f}"
    print(line)
    assert abs(ratio - 1) < 1e-12

# 4. the worked example: two segments in the plane with lengths adding to 2; the mean width is 4/pi
for name, u in [("lengths 1, 1, right angle", [(1, 0), (0, 1)]), ("lengths 3/2, 1/2, right angle", [(1.5, 0), (0, 0.5)]),
                ("lengths 1, 1, angle 60 degrees", [(1, 0), (0.5, math.sqrt(3) / 2)]), ("lengths 2, 0", [(2, 0), (0, 0)])]:
    k = 200000
    b = [sum(abs(a[0] * math.cos(t) + a[1] * math.sin(t)) for a in u) for t in (PI * (i + 0.5) / k for i in range(k))]
    m = sum(b) / k
    print(f"4. {name}: mean {m:.5f}, variance by integration {sum((x - m) ** 2 for x in b) / k:.5f}, by formula {mean_square(u) - 16 / PI**2:.5f}")
