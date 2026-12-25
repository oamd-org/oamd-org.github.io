"""Independent checks for the study (Python standard library, exact fractions where possible).

1. The two polynomial inequalities (2) and (3) of Step 1, at random rational points.
2. The distance between two solutions, step by step, for random admissible coefficients.
3. Without the order condition the distance does increase for some pairs.
4. The worked example of Section 3.
5. Convergence for the five equations settled for all parameters, at random parameters.
"""
import math
import random
from fractions import Fraction as Q

random.seed(20261225)


def rational(low=1, high=12):
    return Q(random.randint(low, high), random.randint(1, 12))


def coefficients():
    return [random.choice([Q(0), rational()]) for _ in range(6)]


def admissible(c):
    a, b, g, A, B, C = c
    return b * A <= a * B and b * C <= g * B and a * C <= g * A and a * A + b * B + g * C > 0


def value(p, q, r, u, v):
    return p + q * u * v + r * v


def f(c, u, v):
    return value(*c[:3], u, v) / value(*c[3:], u, v)


def spread(s, t):
    """exp of the distance: the largest of s, t, st and their reciprocals."""
    return max(max(z, 1 / z) for z in (s, t, s * t))


# 1 and 2
count = strict = 0
while count < 20000:
    c = coefficients()
    if not admissible(c):
        continue
    count += 1
    a, b, g, A, B, C = c
    u, v, s, t = (rational() for _ in range(4))
    M = spread(s, t) + random.choice([Q(0), Q(1, 7)])
    W = u * v
    K = a * A + b * B * s * t * W * W + g * C * t * v * v
    left = value(a, b, g, s * u, t * v) * value(A, B, C, u, v)
    right = M * value(a, b, g, u, v) * value(A, B, C, s * u, t * v)
    assert K > 0
    assert left - right <= -(M - 1) * K
    assert s * left - right <= -(M - s) * K
    x, y = [t * v, s * u], [v, u]
    N = [spread(s, t)]
    for _ in range(2):
        x = [x[1], f(c, x[1], x[0])]
        y = [y[1], f(c, y[1], y[0])]
        N.append(spread(x[1] / y[1], x[0] / y[0]))
    assert N[0] >= N[1] >= N[2]
    if N[0] > 1:
        assert N[2] < N[0]
        strict += 1
print(f"1, 2: {count} random admissible cases hold, {strict} of them with a strict decrease in two steps")

# 3
grow = tried = 0
while tried < 20000:
    c = coefficients()
    if admissible(c) or not any(c[:3]) or not any(c[3:]):
        continue
    a, b, g, A, B, C = c
    if b * A <= a * B and b * C <= g * B and a * C <= g * A:
        continue                                      # only the last condition fails
    tried += 1
    u, v, s, t = (rational() for _ in range(4))
    r = f(c, s * u, t * v) / f(c, u, v)
    grow += spread(r, s) > spread(s, t)
assert grow > 0
print(f"3: order condition violated: the distance grew in {grow} of {tried} random cases")

# 4
c = [Q(8), Q(0), Q(1), Q(1), Q(1), Q(0)]
x = [Q(1), Q(8)]
for _ in range(7):
    x.append(f(c, x[-1], x[-2]))
assert x[2:5] == [1, Q(16, 9), Q(81, 25)] and f(c, Q(2), Q(2)) == 2
M = [spread(x[k + 1] / 2, x[k] / 2) for k in range(8)]
assert M[:4] == [4, 4, Q(9, 4), Q(81, 50)]
print("4: terms", [f"{float(z):.4f}" for z in x])
print("   M_n  ", [f"{float(z):.4f}" for z in M])

# 5
families = {
    "#1": lambda a, b, A: [a, 0, 0, 1, 1, 0],
    "#7": lambda a, b, A: [1, b, 0, 0, 1, 0],
    "#11": lambda a, b, A: [A + a, 1, 0, A, 1, 0],
    "#14": lambda a, b, A: [a, 0, 1, A, 1, 0],
    "#22": lambda a, b, A: [a, b, 1, 0, 1, 0],
}
for name, make in families.items():
    longest = 0
    for _ in range(100):
        c = make(*(math.exp(random.uniform(-3, 3)) for _ in range(3)))
        x, y = (math.exp(random.uniform(-3, 3)) for _ in range(2))
        steps = 0
        while max(abs(y / x - 1), abs(f(c, y, x) / y - 1)) > 1e-10:
            x, y = y, f(c, y, x)
            steps += 1
            assert steps < 10**5
        longest = max(longest, steps)
    print(f"5: {name}: 100 random runs settle to ten digits, the slowest after {longest} steps")
