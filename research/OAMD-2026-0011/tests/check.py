"""Independent checks in exact rational arithmetic. Standard library only, no Lean output used.

Part 1 compares four descriptions of the finite-memory constant.
Part 2 enumerates all paths and all copies of the sliding-sign chain with the optimal filter.
Part 3 enumerates paths and copies of random three-state chains and tests the bound.
Parts 4 and 5 show that the bound fails for a filtration that starts at time 1.
"""
import random
from fractions import Fraction as F
from itertools import product


def closed(n, m):
    """R in the factor 1 + sqrt(1 - R/n), closed form with p = ceil(m/n)."""
    p = -(-m // n)
    return 1 + F(p * (2 * n - 1) - m, p * (2 * p * n - m + 1))


def counts(n, m):
    """The same number from the residue counts L_1, ..., L_n."""
    size = [sum(1 for j in range(1, n + m) if (j - r) % n == 0) for r in range(1, n + 1)]
    h = sum(F(1, size[r - 1]) for r in range(1, n))
    return 1 + h / (1 + size[-1] * h)


def solve(a, b):
    """Gauss elimination over the rationals."""
    k = len(b)
    a = [row[:] + [y] for row, y in zip(a, b)]
    for i in range(k):
        q = next(r for r in range(i, k) if a[r][i] != 0)
        a[i], a[q] = a[q], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for r in range(k):
            if r != i and a[r][i] != 0:
                a[r] = [x - a[r][i] * y for x, y in zip(a[r], a[i])]
    return [row[-1] for row in a]


def least_squares(n, m):
    """The same number as a squared distance: windows of n ones, shifted by 0 and by 1..m."""
    def overlap(i, j):
        return F(max(0, n - abs(i - j)))
    gram = [[overlap(i, j) for j in range(1, m + 1)] for i in range(1, m + 1)]
    right = [overlap(i, 0) for i in range(1, m + 1)]
    a = solve(gram, right)
    return n - sum(x * y for x, y in zip(a, right)), a


print("1. Four descriptions of the constant 1 + sqrt(1 - R/n)")
cases = 0
for n in range(1, 40):
    for m in range(1, 200):
        assert closed(n, m) == counts(n, m)
        cases += 1
print("   closed form = residue counts for", cases, "pairs (n, m)")
cases = 0
for n in range(1, 9):
    for m in range(1, 21):
        assert closed(n, m) == least_squares(n, m)[0]
        cases += 1
print("   closed form = least squares for", cases, "pairs (n, m)")
for n in range(2, 40):
    assert 1 - closed(n, 1) / n == (1 - F(1, n)) ** 2
    for q in range(1, 6):
        assert 1 - closed(n, q * n) / n == (1 - F(1, n)) * F(q * n, q * n + 1)
    values = [closed(n, m) for m in range(1, 200)]
    assert all(x >= y > 1 for x, y in zip(values, values[1:]))


def determinant(a):
    """Exact determinant of a positive definite rational matrix."""
    a, value = [row[:] for row in a], F(1)
    for i in range(len(a)):
        value *= a[i][i]
        for r in range(i + 1, len(a)):
            q = a[r][i] / a[i][i]
            a[r] = [x - q * y for x, y in zip(a[r], a[i])]
    return value


def toeplitz(n, k):
    return [[F(max(n - abs(i - j), 0)) for j in range(k)] for i in range(k)]


cases = 0
for n in range(1, 10):
    for m in range(1, 20):
        assert closed(n, m) == determinant(toeplitz(n, m + 1)) / determinant(toeplitz(n, m))
        cases += 1
print("   closed form = ratio of Toeplitz determinants for", cases, "pairs (n, m)")
print("   special cases m = 1 and n | m, and monotonicity in m: agree")


def variances(law, step, f, n):
    """Var of the original sum and of the tangent-copy sum by full enumeration."""
    k = len(law)
    x1 = x2 = y1 = y2 = F(0)
    for path in product(range(k), repeat=n + 1):
        w = law[path[0]]
        for i in range(n):
            w *= step[path[i]][path[i + 1]]
            if w == 0:
                break
        if w == 0:
            continue
        x = sum(f[s] for s in path[1:])
        x1 += w * x
        x2 += w * x * x
        rows = [[(t, step[path[i]][t]) for t in range(k) if step[path[i]][t]] for i in range(n)]
        for copy in product(*rows):
            v, y = w, F(0)
            for t, q in copy:
                v *= q
                y += f[t]
            y1 += v * y
            y2 += v * y * y
    return x2 - x1 * x1, y2 - y1 * y1


print("2. Sliding-sign chain with the optimal filter, all paths and copies")
print("    n  m  states  (ratio - 1)^2")
for n, m in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2)]:
    a = least_squares(n, m)[1]
    states = list(product((1, -1), repeat=m + 1))
    index = {s: i for i, s in enumerate(states)}
    step = [[F(0)] * len(states) for _ in states]
    for s in states:
        for new in (1, -1):
            step[index[s]][index[(new,) + s[:-1]]] += F(1, 2)
    law = [F(1, len(states))] * len(states)
    f = [s[0] + sum(a[i] * s[i + 1] for i in range(m)) for s in states]
    vx, vy = variances(law, step, f, n)
    forecast, cross = vy - n, (vx - vy) / 2
    # rescaling the filter to forecast variance n gives the ratio 1 + cross / sqrt(n forecast)
    square = cross ** 2 / (n * forecast)
    assert cross > 0 and square == 1 - closed(n, m) / n
    print(f"    {n}  {m}  {len(states):6}  {square}")

print("3. Random three-state chains")
random.seed(2026)
largest = 0.0
for _ in range(120):
    n = random.choice([2, 2, 3])
    step = []
    for _ in range(3):
        row = [F(random.choice([0, 1, 1, 2, 5, 20])) for _ in range(3)]
        row[random.randrange(3)] += 1
        step.append([x / sum(row) for x in row])
    # stationary law: solve law * step = law with total mass one
    try:
        law = solve([[step[j][i] - (i == j) for j in range(3)] for i in range(2)] + [[F(1)] * 3],
                    [F(0), F(0), F(1)])
    except StopIteration:
        continue
    f = [F(random.randint(-9, 9)) for _ in range(3)]
    vx, vy = variances(law, step, f, n)
    if vy == 0:
        assert vx == 0
        continue
    excess = vx / vy - 1
    assert excess <= 0 or excess ** 2 < 1 - F(1, n)
    largest = max(largest, float(excess) / (1 - 1 / n) ** 0.5)
print(f"   strict bound holds; largest (ratio - 1) / sqrt(1 - 1/n) = {largest:.4f}")

print("4. A filtration that starts at time 1 with no past")
# X1 = X2 = z with z = +1 or -1. Forecasts: A1 = 0 and A2 = z. Copies: Y1 fresh, Y2 = z.
vx = sum(F(1, 2) * (z + z) ** 2 for z in (1, -1))
vy = sum(F(1, 4) * (fresh + z) ** 2 for z in (1, -1) for fresh in (1, -1))
assert (vx, vy) == (4, 2)
print("   Var X =", vx, " Var Y =", vy, " ratio =", vx / vy, "> 1 + sqrt(1/2)")

print("5. A chain on {1, -1} that changes its sign with probability d in each step, two terms")
for d in (F(1, 10), F(1, 100)):
    law, step, f, a = [F(1, 2)] * 2, [[1 - d, d], [d, 1 - d]], [F(1), F(-1)], 1 - 2 * d
    vx, known = variances(law, step, f, 2)
    # the same with Y1 drawn from the stationary law, and Y2 from the row of the state at time 1
    vy = sum(law[y] * law[s] * step[s][z] * (f[y] + f[z]) ** 2 for y, s, z in product((0, 1), repeat=3))
    assert (vx, vy) == (4 - 4 * d, 2) and vx / known == 1 / (1 - a + a * a)
    assert (vx / vy - 1) ** 2 > F(1, 2) > (vx / known - 1) ** 2
    print(f"   d = {d}: ratio {float(vx / vy):.4f} if the state at time 0 is ignored, "
          f"{float(vx / known):.4f} if it is used")
