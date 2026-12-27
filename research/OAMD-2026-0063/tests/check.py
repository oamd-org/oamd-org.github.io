"""Checks for the note on triangles in graphs without induced four-cycles.
Standard library only. (1) the numbers quoted in the text; (2) Lemmas 1, 2 and 3, inequality (2) and Theorem 1 on several graphs.
Theorem 1 and the comparison at the threshold use exact integers. Some other checks use floating point."""
from itertools import combinations
from math import sqrt

def graph(n, adj):
    N = [set() for _ in range(n)]
    for x, y in combinations(range(n), 2):
        if adj(x, y): N[x].add(y); N[y].add(x)
    return N

def c4_free(N):
    n = len(N)
    return all(q in N[p] for x, y in combinations(range(n), 2) if y not in N[x]
               for p, q in combinations(N[x] & N[y], 2))

def clique_number(N):
    best = 0
    def grow(size, cand):
        nonlocal best
        best = max(best, size)
        cand = set(cand)
        while cand and size + len(cand) > best:
            v = cand.pop(); grow(size + 1, cand & N[v])
    grow(0, set(range(len(N)))); return best

def edges(N, S): return sum(len(N[x] & S) for x in S) // 2
def triangles(N, S): return sum(len(N[x] & N[y] & S) for x in S for y in N[x] & S) // 6

def blow_up(N, s):
    n = len(N)
    return graph(n * s, lambda a, b: a // s == b // s or b // s in N[a // s])

def icosahedron():
    N = graph(12, lambda x, y: False)
    def e(a, b): N[a].add(b); N[b].add(a)
    for i in range(5):
        j = (i + 1) % 5
        e(0, 1 + i); e(11, 6 + i); e(1 + i, 1 + j); e(6 + i, 6 + j); e(1 + i, 6 + i); e(1 + i, 6 + j)
    return N

def family(p):
    """the graph with 3p^5 vertices of study OAMD-2026-0015"""
    lam = (1, 1, -2); N = [set() for _ in range(3 * p ** 5)]
    def code(i, a, b, c, h, k): return i * p ** 5 + (((a % p * p + b % p) * p + c % p) * p + h % p) * p + k % p
    R = range(p)
    for i in range(3):
        l0, l1 = lam[i], lam[(i + 1) % 3]
        for a in R:
            for b in R:
                for c in R:
                    for A in R:
                        for C in R:
                            dh = l0 * a * C + l1 * A * b
                            dk = b * (C + a * A - A * A) + c * C - a * a * C
                            for h in R:
                                for k in R:
                                    u = code(i, a, b, c, h, k)
                                    v = code((i + 1) % 3, A, a * A - c, C, h + dh, k + dk)
                                    N[u].add(v); N[v].add(u)
    return N

def check(name, N, w=None, free=None):
    n = len(N); V = set(range(n))
    assert c4_free(N) if free is None else free
    w = clique_number(N) if w is None else w
    assert all(len(N[x] & N[y]) <= w for x, y in combinations(range(min(n, 300)), 2) if y not in N[x])   # Fact (F)
    E, T = edges(N, V), triangles(N, V)
    H = {x for x in V if len(N[x]) > 4 * sqrt(w * n)}
    for S in [V, H, set(range(n // 2))]:
        m, e, t = len(S), edges(N, S), triangles(N, S)
        sq = sum(len(N[x] & S) ** 2 for x in S)
        link = sum(edges(N, N[x] & S) for x in S)
        assert link == 3 * t
        assert e <= 1.5 * sqrt(w) * m ** 1.5 + 1e-9                          # Lemma 1
        assert sq <= 2 * e + 6 * t + w * m * m                               # Lemma 2
        assert 2 * t * t <= w * e * (2 * e + 6 * t + w * m * m)              # inequality (2)
        assert t <= 6 * w ** 1.25 * m ** 1.75 + 1e-9                         # Lemma 3
        assert all(edges(N, N[x] & S) <= 1.5 * sqrt(w) * len(N[x] & S) ** 1.5 + 1e-9 for x in S)
    assert T ** 4 <= 6561 * w ** 3 * n * E ** 4                              # Theorem 1, exact integers
    ratio = f"{T / (w ** .75 * n ** .25 * E):.4f}" if E else "undefined (no edges)"
    print(f"{name}: n={n} E={E} T={T} clique number {w}, high-degree vertices {len(H)}, "
          f"T / (w^(3/4) n^(1/4) E) = {ratio}")
    return E, T

# the worked example
I = icosahedron()
assert check("icosahedron", I) == (30, 20) and clique_number(I) == 3
assert sum(len(a) ** 2 for a in I) == 300 == 60 + 120 + 120
far = [len(I[y] & I[z]) for y in range(12) for z in range(12) if y != z and z not in I[y]]
assert sorted(set(far)) == [0, 2] and far.count(2) == 60 and sum(far) == 120
assert 9 * 3 ** .75 * 12 ** .25 * 30 > 1000

# other graphs without induced four-cycles
assert check("three isolated vertices", graph(3, lambda x, y: False)) == (0, 0)
for s in (2, 5): check(f"icosahedron, every vertex replaced by {s} adjacent copies", blow_up(I, s))
for k in (3, 10, 20): check(f"power {k} of the cycle on {4 * k + 1} vertices", graph(4 * k + 1, lambda x, y, k=k: min((x - y) % (4 * k + 1), (y - x) % (4 * k + 1)) <= k))
check("complete graph", graph(40, lambda x, y: True))
# a clique of 20 vertices joined to 700 vertices without edges between them; clique number 21. Of two non-adjacent vertices
# both are among the 700, and their common neighbours lie in the clique, so there is no induced four-cycle.
check("clique of 20 joined to 700 separate vertices", graph(720, lambda x, y: x < 20), 21, True)
G = family(3)
assert check("graph of OAMD-2026-0015 with q = 3", G, 3) == (3 ** 8, 3 ** 8)

# numbers in Section 2 and Section 3
n = 3 * 11 ** 5
assert n == 483153
print("q = 11: Theorem 1 allows", round(27 * 3 ** .75 * n ** .25, 1), "triangles on an average edge, the older bound", round(2 * sqrt(3 * n), 1))
assert round(27 * 3 ** .75 * n ** .25) == 1623 and round(2 * sqrt(3 * n)) == 2408
assert 81 ** 3 == 27 ** 4                      # 27 k^(3/4) = 1 at k = 1/81
assert abs((2 / 27) ** 4 - 3.01e-5) < 1e-7
# A clique of size w and n-w isolated vertices has no induced four-cycle.
# Raise the two nonnegative density bounds to the fourth power and multiply
# both by (binom(n,2) * (n-2) / n)^4 * n^3, keeping the edge-count factor.
def compare(n, w):
    assert n >= 3 and 1 <= w <= n
    E = w * (w - 1) // 2
    new = 27 ** 4 * w ** 3 * E ** 4
    old = 2 ** 4 * w ** 2 * n * E ** 4
    assert (new < old) == (E > 0 and 27 ** 4 * w < 2 ** 4 * n)
    return (new > old) - (new < old)

assert 27 ** 4 < 2 ** 4 * 40000 and compare(40000, 1) == 0
assert compare(27 ** 4 - 1, 16) == 1
assert compare(27 ** 4, 16) == 0
assert compare(27 ** 4 + 1, 16) == -1
print("density comparison passed with no edges and on both sides of the threshold, including equality")
print("all checks passed")
