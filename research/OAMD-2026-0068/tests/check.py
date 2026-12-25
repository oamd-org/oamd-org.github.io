"""Exact checks for OAMD-2026-0068. Python standard library only, a few seconds.

Everything is computed from the definition of the mechanism with fractions, not from the formulas of the proof.
For fixed positions the distance |x - out(T, z)| is linear in T between the break points 0, x/2, z, 1/2, (1+x)/2, 1,
so the midpoint rule on each piece gives the exact integral.
"""
from fractions import Fraction as F
import random

HALF = F(1, 2)


def out(T, z):
    return min(F(1), 2 * T) if z <= T else max(F(0), 2 * T - 1)


def kernel(lam, x, z):
    """Expected utility of an agent at x when the selected agent reports z."""
    cuts = sorted({F(0), x / 2, z, HALF, (1 + x) / 2, F(1)})
    uniform = sum((b - a) * abs(x - out((a + b) / 2, z)) for a, b in zip(cuts, cuts[1:]))
    return lam * uniform + (1 - lam) * abs(x - out(HALF, z))


def formula(lam, x, z):
    p = lambda t: max(t, F(0))
    k = 2 * x * z - x - z * z + F(3, 4) + p(x - 2 * z) ** 2 / 2 + p(2 * z - 1 - x) ** 2 / 2
    return lam * k + (1 - lam) * (1 - x if z <= HALF else x)


def ratio(lam, groups):
    """OPT / expected welfare for a profile given as [(position, number of agents), ...]."""
    n = sum(c for _, c in groups)
    s = sum(c * x for x, c in groups)
    welfare = sum(c * d * kernel(lam, x, z) for x, c in groups for z, d in groups) / n
    return max(s, n - s) / welfare


rng = random.Random(68)
rat = lambda: F(rng.randint(0, 60), 60)

for _ in range(4000):
    lam, x, z = rat(), rat(), rat()
    assert kernel(lam, x, z) == formula(lam, x, z)
    assert kernel(lam, x, z) <= kernel(lam, x, x)          # a false report z does not help an agent at x
print("kernel formula and strategyproofness: 4000 random rational cases, exact")

pairs = [(F(21, 25), F(6989, 10000)), (F(93, 100), F(6967, 10000))]
for lam, beta in pairs:
    G = lambda x, z: (kernel(lam, x, z) + kernel(lam, z, x)) / 2 - beta * (x + z) / 2
    N = 120
    grid = [F(i, N) for i in range(N + 1)] + [HALF + F(1, 10 ** 6)]
    row = {x: G(x, F(1)) for x in grid}
    gamma = G(F(1), F(1))
    low = min((gamma * G(x, z) - row[x] * row[z], x, z) for x in grid for z in grid if x <= z)
    assert low[0] >= 0
    inner = min((gamma * G(x, z) - row[x] * row[z], x, z) for x in grid for z in grid if x <= z < 1)
    print(f"lambda={lam}: key inequality holds on the grid; smallest value with z<1: {float(inner[0]):.2e} at x={inner[1]}, z={inner[2]}")

worst = {lam: 0 for lam, _ in pairs}
for _ in range(3000):
    groups = [(rng.choice([rat(), rat(), F(0), F(1), HALF]), rng.randint(1, 9)) for _ in range(rng.randint(1, 5))]
    for lam, beta in pairs:
        r = ratio(lam, groups)
        assert r <= 1 / beta
        worst[lam] = max(worst[lam], r)
print("random profiles, largest ratio:", ", ".join(f"lambda={l}: {float(r):.4f}" for l, r in worst.items()))

seven = [(F(13, 28), 3), (F(1), 4)]
print("3 agents at 13/28 and 4 at 1:")
for lam in (F(0), F(21, 25), F(93, 100), F(1)):
    print(f"  lambda={float(lam):.2f}: ratio {ratio(lam, seven)} = {float(ratio(lam, seven)):.6f}")
assert min(ratio(F(0), seven), ratio(F(1), seven)) >= F(14303, 10000)

fifty = [(F(19, 40), 21), (F(1), 29)]
lo = min(ratio(F(0), fifty), ratio(F(1), fifty))
print(f"21 agents at 19/40 and 29 at 1: at least {float(lo):.6f} for every lambda")
assert lo >= F(143065, 100000)
own = ratio(F(93, 100), [(F(103, 250), 18), (F(1), 32)])
print(f"lambda=0.93, 18 agents at 0.412 and 32 at 1: {float(own):.6f}")
assert own >= F(143529, 100000)
print("guarantees:", *(f"lambda={l}: {float(1 / b):.6f}" for l, b in pairs))
print("all checks passed")
