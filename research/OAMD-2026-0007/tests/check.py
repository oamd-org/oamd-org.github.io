"""Numeric checks for the local clique bound. Standard library only.

Every graph with at most six vertices is tested (all labelled edge sets up to
five vertices, one graph per isomorphism class at six), then random larger graphs.
Run: python3 check.py
"""
import random
from itertools import combinations, permutations

random.seed(20261225)
TOL = 1e-7


def cliques(n, adj):
    """All cliques of size at least 2, grouped by size."""
    found = {j: [] for j in range(2, n + 1)}

    def grow(clique, candidates):
        if len(clique) >= 2:
            found[len(clique)].append(clique)
        for i, v in enumerate(candidates):
            grow(clique + (v,), [w for w in candidates[i + 1:] if w in adj[v]])

    grow((), list(range(n)))
    return found


def radius(n, adj):
    """Largest adjacency eigenvalue, by power iteration on A + I."""
    z = [1.0 + 0.01 * i for i in range(n)]
    for _ in range(6000):
        y = [z[i] + sum(z[j] for j in adj[i]) for i in range(n)]
        s = max(y)
        y = [v / s for v in y]
        if max(abs(a - b) for a, b in zip(y, z)) < 1e-15:
            z = y
            break
        z = y
    top = sum(z[i] * z[j] for i in range(n) for j in adj[i])
    return top / sum(v * v for v in z)


def root(coefficients):
    """Positive x with x^s = sum of c_j x^(s-j), given {j: c_j}, c_2 > 0 or a single term."""
    f = lambda x: sum(c * x ** -j for j, c in coefficients.items()) - 1
    lo, hi = 1e-9, 1.0
    while f(hi) > 0:
        hi *= 2
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return hi


def bounds(n, adj):
    """Return radius, full clique bound, and for each s the local, common-neighbour and earlier bounds."""
    k = cliques(n, adj)
    everything = [frozenset(c) for group in k.values() for c in group]
    full = root({j: (j - 1) * len(k[j]) for j in k if k[j]})
    rows = {}
    for s in range(2, n + 1):
        head = {j: (j - 1) * len(k[j]) for j in range(2, s) if k[j]}
        local = near = 0.0
        for c in k[s]:
            c = frozenset(c)
            size = max(len(t) for t in everything if c <= t)
            common = len(set.intersection(*(adj[v] for v in c)))
            assert size <= s + common
            local += s * (1 - 1 / size)
            near += s * (1 - 1 / (s + common))
        rows[s] = tuple(root({**head, s: t}) if t else root(head)
                        for t in (local, near, s * len(k[s])))
    return radius(n, adj), full, rows


tested = strict = 0


def test(n, edges):
    global tested, strict
    adj = {i: set() for i in range(n)}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    rho, full, rows = bounds(n, adj)
    assert rho <= full + TOL, edges
    for s, (local, near, earlier) in rows.items():
        assert full <= local + TOL and local <= near + TOL and near <= earlier + TOL, (edges, s)
        tested += 1
        strict += full < local - 1e-6


for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    for mask in range(1, 1 << len(pairs)):
        test(n, [e for b, e in enumerate(pairs) if mask >> b & 1])
print("all labelled graphs with 2 to 5 vertices and an edge:", tested, "pairs (graph, s)")

pairs = list(combinations(range(6), 2))
place = {e: b for b, e in enumerate(pairs)}
maps = [[place[tuple(sorted((p[i], p[j])))] for i, j in pairs] for p in permutations(range(6))]
seen, classes = bytearray(1 << 15), 0
for mask in range(1, 1 << 15):
    if not seen[mask]:
        classes += 1
        bits = [b for b in range(15) if mask >> b & 1]
        for m in maps:
            seen[sum(1 << m[b] for b in bits)] = 1
        test(6, [pairs[b] for b in bits])
assert classes == 155
print("one graph from each of the", classes, "classes with 6 vertices and an edge")

for _ in range(150):
    n = random.randint(7, 12)
    p = random.choice((0.3, 0.5, 0.7, 0.85))
    edges = [e for e in combinations(range(n), 2) if random.random() < p]
    if edges:
        test(n, edges)
print("with random graphs up to 12 vertices:", tested, "pairs in total")
print("radius <= full bound <= local bound <= common-neighbour bound <= earlier bound: always")
print("full bound strictly below the local bound in", strict, "pairs")

# Equality on complete graphs.
for r in range(2, 9):
    rho, full, rows = bounds(r, {i: set(range(r)) - {i} for i in range(r)})
    assert abs(rho - (r - 1)) < TOL and abs(full - (r - 1)) < TOL
    assert all(abs(rows[s][0] - (r - 1)) < TOL for s in rows)
print("complete graphs with 2 to 8 vertices: local bound equals the radius for every s")

# The worked example: K4 plus a vertex joined to two of its vertices.
edges = list(combinations(range(4), 2)) + [(0, 4), (1, 4)]
adj = {i: {j for e in edges if i in e for j in e if j != i} for i in range(5)}
rho, full, rows = bounds(5, adj)
print("example: radius %.4f" % rho)
print("  all cliques counted   %.4f" % full)
print("  local bound, s = 3    %.4f" % rows[3][0])
print("  one label 4 for all   %.4f" % root({2: 8, 3: 45 / 4}))
print("  local bound, s = 2    %.4f" % rows[2][0])
print("  earlier bound, s = 3  %.4f" % rows[3][2])
assert abs(rows[3][0] - root({2: 8, 3: 11})) < TOL and abs(rows[3][1] - rows[3][0]) < TOL

# The earlier bound one size higher uses k4. Neither it nor the local bound with s = 3 always wins.
print("local bound with s = 3 against the earlier bound with s = 4:")
print("  the example above                   %.4f  %.4f" % (rows[3][0], rows[4][2]))
assert abs(rows[4][2] - root({2: 8, 3: 10, 4: 4})) < TOL and rows[3][0] < rows[4][2]
# Two joined vertices 0, 1 with six common neighbours, two of which are joined.
edges = [(0, 1), (2, 3)] + [(i, j) for i in (0, 1) for j in range(2, 8)]
adj = {i: {j for e in edges if i in e for j in e if j != i} for i in range(8)}
assert [len(cliques(8, adj)[j]) for j in (2, 3, 4)] == [14, 8, 1]
rho, full, rows = bounds(8, adj)
print("  two vertices, six common neighbours %.4f  %.4f" % (rows[3][0], rows[4][2]))
assert abs(rows[3][0] - root({2: 14, 3: 17})) < TOL and abs(rows[4][2] - root({2: 14, 3: 16, 4: 4})) < TOL
assert rho <= full + TOL and rows[4][2] < rows[3][0]
print("all checks passed")
