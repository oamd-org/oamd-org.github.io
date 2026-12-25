"""Exact checks for the reversible tangent-copy factor. Standard library only."""
from fractions import Fraction as F
from itertools import product
import random

def V(n, x): return n + 2 * sum((n - k) * x**k for k in range(1, n))
def D(n, x): return n * (1 - x * x) + x * x * V(n, x)

def variances(pi, P, f, n):
    """Both variances from the definition: sums over all paths and all copies."""
    m = len(pi); E1 = E2 = G1 = G2 = F(0)
    for w in product(range(m), repeat=n + 1):
        p = pi[w[0]]
        for i in range(n): p *= P[w[i]][w[i + 1]]
        if p == 0: continue
        s = sum(f[w[i + 1]] for i in range(n)); E1 += p * s; E2 += p * s * s
        for y in product(range(m), repeat=n):
            q = p
            for i in range(n): q *= P[w[i]][y[i]]
            if q == 0: continue
            u = sum(f[j] for j in y); G1 += q * u; G2 += q * u * u
    return E2 - E1**2, G2 - G1**2

def reversible(m, rng):
    c = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i, m): c[i][j] = c[j][i] = rng.randint(0, 5)
        if sum(c[i]) == 0: c[i][i] = 1
    for i in range(m):
        if sum(c[i]) == 0: c[i][i] = 1
    tot = sum(map(sum, c))
    return [F(sum(r), tot) for r in c], [[F(a, sum(r)) for a in r] for r in c]

rng = random.Random(64)
# 1. two-state chains: the variances are V and D, for all signs of the eigenvalue
for n in (1, 2, 3, 4, 5):
    for x in (F(-1), F(-1, 2), F(0), F(1, 2), F(2, 3), F(1)):
        a = (1 + x) / 2; P = [[a, 1 - a], [1 - a, a]]
        assert variances([F(1, 2)] * 2, P, [1, -1], n) == (V(n, x), D(n, x))
print("two-state chains: Var X = V_n(x), Var Y = D_n(x) for n = 1..5: ok")
# 2. random reversible chains stay below the grid maximum of V/D; two-term identity
worst = {}
for n, trials in ((2, 150), (3, 60)):
    top = max(V(n, F(i, 400)) / D(n, F(i, 400)) for i in range(401))
    for _ in range(trials):
        m = rng.choice((2, 3)); pi, P = reversible(m, rng); f = [rng.randint(-4, 4) for _ in range(m)]
        vx, vy = variances(pi, P, f, n)
        assert vx <= (top + F(1, 1000)) * vy
        if vy: worst[n] = max(worst.get(n, F(0)), vx / vy)
        if n == 2:
            mu = sum(p * a for p, a in zip(pi, f)); f0 = [a - mu for a in f]
            g = [f0[s] - 2 * sum(P[s][t] * f0[t] for t in range(m)) for s in range(m)]
            gap = sum(pi[s] * P[s][t] * (g[s] + g[t])**2 for s in range(m) for t in range(m)) / 3
            assert F(4, 3) * vy - vx == gap
print("random reversible chains: bound ok; largest ratios", {n: round(float(r), 4) for n, r in worst.items()})
print("two-term gap identity: ok on 150 chains")
# 3. equality with a component of eigenvalue -1, for n = 2
B = [[F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)]]; A = [[0, 1], [1, 0]]
P4 = [[F(0)] * 4 for _ in range(4)]
for i in range(2):
    for j in range(2): P4[i][j] = B[i][j]; P4[2 + i][2 + j] = F(A[i][j])
vx, vy = variances([F(1, 4)] * 4, P4, [1, -1, 5, -5], 2)
assert vx == F(4, 3) * vy and vy > 0
print("n = 2, one component with eigenvalue -1: equality", vx, vy)
# 4. the maximiser by bisection on the sign of the derivative, increasing factors, value at x = 1/2
def best(n):
    lo, hi = F(0), F(1)
    P = [n] + [2 * (n - k) for k in range(1, n)]
    def h(x):
        v = V(n, x); dv = sum(k * P[k] * x**(k - 1) for k in range(1, n))
        return n * (1 - x * x) * dv + 2 * x * v * (n - v)
    for _ in range(34):
        mid = (lo + hi) / 2
        if h(mid) > 0: lo = mid
        else: hi = mid
    x = float(lo); return x, V(n, x) / D(n, x)
prev = 1.0
for n in (2, 3, 4, 5, 10, 20, 50):
    x, c = best(n); half = F(2 * (3 * n - 4) * 2**n + 8, (3 * n - 2) * 2**n + 2)
    assert half == V(n, F(1, 2)) / D(n, F(1, 2)) and prev < c < 1 + (1 - 1 / n)**.5
    prev = c
    print(f"n={n:3d}  x_n={x:.6f}  C_n={c:.6f}  value at 1/2={float(half):.6f}  general factor={1+(1-1/n)**.5:.6f}")
