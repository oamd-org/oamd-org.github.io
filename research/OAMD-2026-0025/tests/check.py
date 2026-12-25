"""Exact checks for this study. Distances by breadth-first search, ranks over the rationals.

Run: python3 check.py        (well under a minute, standard library only)
"""
from fractions import Fraction
from itertools import combinations
import random


def distances(adj):
    out = []
    for s in range(len(adj)):
        d = {s: 0}
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if v not in d:
                    d[v] = d[u] + 1
                    queue.append(v)
        if len(d) < len(adj):
            return None
        out.append([d[v] for v in range(len(adj))])
    return out


def ecc_matrix(adj):
    d = distances(adj)
    if d is None:
        return None
    e = [max(row) for row in d]
    n = len(adj)
    return [[d[u][v] if d[u][v] == min(e[u], e[v]) else 0 for v in range(n)] for u in range(n)], e


def rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                q = rows[i][c] / rows[r][c]
                rows[i] = [a - q * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def mult(E, x):
    n = len(E)
    return n - rank([[E[i][j] - (x if i == j else 0) for j in range(n)] for i in range(n)])


def complete(m):
    return [[v for v in range(m) if v != u] for u in range(m)]


def bipartite(m):
    return [[v for v in range(2 * m) if v // m != u // m] for u in range(2 * m)]


def path(n):
    return [[v for v in (u - 1, u + 1) if 0 <= v < n] for u in range(n)]


def box(A, B):
    b = len(B)
    return [[v * b + j for v in A[i]] + [i * b + w for w in B[j]]
            for i in range(len(A)) for j in range(b)]


def disjoint_edges(n):
    """Edges of K_(v-1) plus one vertex, n edges in all; two are adjacent when disjoint."""
    v = next(v for v in range(2, n + 2) if v * (v - 1) // 2 >= n)
    edges = list(combinations(range(v - 1), 2))
    edges += [(j, v - 1) for j in range(n - len(edges))]
    return v, [[b for b in range(n) if not set(edges[a]) & set(edges[b])] for a in range(n)]


def report(name, adj, x, expected):
    E, e = ecc_matrix(adj)
    m, n = mult(E, x), len(adj)
    assert expected is None or m == expected, (name, m, expected)
    print(f"{name}: n = {n}, eccentricities {sorted(set(e))}, eigenvalue {x} has multiplicity {m}"
          f" ({'more' if 2 * m > n else 'not more'} than n/2)")


print("Rook's graphs")
# for m = 2 the eigenvalue 2(m-1)^2 is also 2, so the multiplicity is 2 and not (m-1)^2 = 1
report("  2 x 2", box(complete(2), complete(2)), 2, 2)
for m in range(3, 8):
    report(f"  {m} x {m}", box(complete(m), complete(m)), 2, (m - 1) ** 2)
report("  3 x 5", box(complete(3), complete(5)), 2, 8)
E, _ = ecc_matrix(box(complete(4), complete(4)))
print("  4 x 4, all eigenvalues:", {x: mult(E, x) for x in (18, 2, -6)})
assert [mult(E, x) for x in (18, 2, -6)] == [1, 9, 6]

print("Other products")
report("  K5 x K5 x K5", box(box(complete(5), complete(5)), complete(5)), -3, 64)
report("  K_(6,6) x K6", box(bipartite(6), complete(6)), 3, 50)
report("  K_(6,6)", bipartite(6), -2, 10)

print("Paths")
for n in range(6, 13):
    E, _ = ecc_matrix(path(n))
    assert mult(E, 0) >= n - 4
print("  eigenvalue 0 has multiplicity at least n - 4 for n = 6, ..., 12")

print("Triangular graphs")
for m in range(5, 11):
    P = list(combinations(range(m), 2))
    report(f"  T_{m}", [[b for b in range(len(P)) if len(set(P[a]) & set(P[b])) == 1]
                        for a in range(len(P))], 2, len(P) - m)

print("Examples that follow from theorems of Ashokan and Chithra")


def build(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


# subdivide the edges of K_8, then join the eight old vertices to one new vertex
P = list(combinations(range(8), 2))
edges = [(a, 8 + k) for k, p in enumerate(P) for a in p] + [(a, 36) for a in range(8)]
report("  from K_8 and one vertex", build(37, edges), 4, 20)
# subdivide the edges of K_(7,7), then join old vertices that were not adjacent
P = [(a, 7 + b) for a in range(7) for b in range(7)]
edges = [(a, 14 + k) for k, p in enumerate(P) for a in p]
edges += [p for p in combinations(range(14), 2) if p not in P]
report("  from K_(7,7)", build(63, edges), 3, None)

print("Disjoint edges")
for n in range(13, 41):
    v, adj = disjoint_edges(n)
    E, e = ecc_matrix(adj)
    m = mult(E, -4)
    assert set(e) == {2} and m == n - v and 2 * m > n
    if n in (13, 16, 40):
        print(f"  n = {n}: v = {v}, eigenvalue -4 has multiplicity {m}")
print("  multiplicity n - v, more than n/2, for every n = 13, ..., 40")

random.seed(1)
graphs = tested = 0
least = {}


def test(n, chosen):
    global graphs, tested
    adj = [[] for _ in range(n)]
    for a, b in chosen:
        adj[a].append(b)
        adj[b].append(a)
    got = ecc_matrix(adj)
    if got is None:
        return
    graphs += 1
    E, e = got
    for x in range(-10, 11):
        if x in (-2, -1, 0):
            continue
        m = mult(E, x)
        if m == 0:
            continue
        i = n - m
        tested += 1
        assert n <= (i + 1) ** 4
        if x > -3:
            assert n <= i * (i + 3) // 2, (n, x, m)
        assert 2 * m <= n or n > 9


for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        test(n, [p for k, p in enumerate(pairs) if mask >> k & 1])
for n in (6, 7, 8, 9):
    pairs = list(combinations(range(n), 2))
    for _ in range(900):
        q = random.random()
        test(n, [p for p in pairs if random.random() < q])
print("Bounds")
print(f"  {graphs} connected graphs (all labelled graphs with 2 to 5 vertices, random ones with 6 to 9)")
print(f"  {tested} pairs of a graph and an integer eigenvalue from -10 to 10 outside -2, -1, 0")
print("  n <= (i+1)^4 always, and n <= i(i+3)/2 whenever the eigenvalue is above -3")
