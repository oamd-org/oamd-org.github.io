"""Exact checks that need no input files (standard library only, well under a minute).
1. Every labelled connected graph with 4 or 5 vertices: exact variance in both versions; the least value, who attains it,
   the lower bound of Lemma 4, and the bounds on the number of bad pairs.
2. Random connected graphs with 6 to 11 vertices: the same bounds.
3. Paths and cycles with 4 to 14 vertices: the closed formulas, in both versions.
4. The table of Section 3 and the sign of 3(n-2)^3 - 2n(n-1)^2."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import random

def distances(n, edges):
    d = [[0 if i == j else 99 for j in range(n)] for i in range(n)]
    for i, j in edges: d[i][j] = d[j][i] = 1
    for l in range(n):
        for i in range(n):
            for j in range(n): d[i][j] = min(d[i][j], d[i][l] + d[l][j])
    return d

def profile(n, objects):
    """number of k-sets of vertices that do not tell the objects apart, k = 0..n"""
    bad = bytearray(1 << n)
    for p, q in combinations(objects, 2): bad[sum(1 << s for s in range(n) if p[s] == q[s])] = 1
    for i in range(n):
        for t in range(1 << n):
            if not t >> i & 1 and bad[t | 1 << i]: bad[t] = 1
    cnt = [0] * (n + 1)
    for t in range(1 << n):
        if bad[t]: cnt[bin(t).count('1')] += 1
    return cnt

def variance(n, cnt):
    e1 = e2 = before = F(0)
    for k in range(n):
        p, mean, var = F(cnt[k], comb(n, k)), F(n, n - k), F(n * k, (n - k) ** 2)
        e1 += p * mean; e2 += p * (var + mean ** 2 + 2 * mean * before); before += mean
    return e2 - e1 ** 2

def both(n, edges):
    d = distances(n, edges)
    return profile(n, d), profile(n, [[min(d[x][s], d[y][s]) for s in range(n)] for x, y in edges])

path = lambda n: F(3 * (n - 2), (n - 1) ** 2)
cycle = lambda n: F(n, (n - 1) ** 2) if n % 2 else F(2 * n, (n - 2) ** 2)
def g(n, N): p = F(N, comb(n, 2)); return p * n * (n + 2 - p * n) / (n - 2) ** 2

def examine(n, edges):
    deg = [sum(v in e for e in edges) for v in range(n)]; out = []
    for version, cnt in enumerate(both(n, edges)):
        x = variance(n, cnt); out.append(x)
        if max(deg) >= 3:
            assert cnt[2] >= (n - 1 if version else n - 3)
            assert cnt[1] == n and x >= F(n, (n - 1) ** 2) + g(n, cnt[2])
            assert x > min(path(n), cycle(n))
        else: assert x == (cycle(n) if len(edges) == n else path(n))
    return out, max(deg)

for n in (4, 5):
    slots = list(combinations(range(n), 2)); count = 0; least = [[], []]
    for m in range(n - 1, len(slots) + 1):
        for edges in combinations(slots, m):
            if max(map(max, distances(n, edges))) == 99: continue
            count += 1; x, top = examine(n, edges)
            for v in (0, 1): least[v].append((x[v], 'other' if top > 2 else 'cycle' if m == n else 'path'))
    for v in (0, 1):
        lo = min(least[v])[0]
        print(f"n={n} {'edges' if v else 'vertices'}: {count} labelled connected graphs, least variance {lo}, attained by",
              sorted({k for x, k in least[v] if x == lo}))
random.seed(47); tried = 0
for n in range(6, 12):
    for _ in range(150 if n < 9 else 30):
        edges = {tuple(sorted((v, random.choice(range(max(0, v - 3), v))))) for v in range(1, n)}
        for _ in range(random.choice([0, 0, 1, 2, n])): edges.add(tuple(sorted(random.sample(range(n), 2))))
        examine(n, sorted(edges)); tried += 1
print(tried, "random connected graphs with 6 to 11 vertices satisfy all bounds")
for n in range(4, 15):
    p = [(i, i + 1) for i in range(n - 1)]; c = p + [(0, n - 1)]
    for e, value in ((p, path(n)), (c, cycle(n))):
        a, b = both(n, e); assert variance(n, a) == variance(n, b) == value and a[:3] == b[:3]
print("closed formulas for paths and cycles confirmed in both versions for n = 4..14")
print("n     ", *(f"{n:6d}" for n in range(4, 14)))
print("path  ", *(f"{float(path(n)) + 1e-9:6.3f}" for n in range(4, 14)))
print("cycle ", *(f"{float(cycle(n)) + 1e-9:6.3f}" for n in range(4, 14)))
print("3(n-2)^3-2n(n-1)^2 for n=4,6,...,14:", [3 * (n - 2) ** 3 - 2 * n * (n - 1) ** 2 for n in range(4, 15, 2)])
assert all((path(n) < cycle(n)) == (n in (4, 6, 8, 10)) for n in range(4, 2000))
print("the path beats the cycle exactly for n = 4, 6, 8, 10 (checked for 4 <= n < 2000)")
