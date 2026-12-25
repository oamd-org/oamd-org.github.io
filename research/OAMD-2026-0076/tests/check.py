"""Exact zero forcing numbers of powers of H x P_l for small graphs H. Python standard library only.

If u_1 -> w_1, ..., u_m -> w_m are the forces of a complete run in order, then each u_i has a neighbour (its w_i) outside the
closed neighbourhoods of u_1, ..., u_{i-1}. Conversely, read such a sequence backwards and let w_i force u_i. This is a run that starts
from the vertices other than u_1, ..., u_m. So Z = N - (length of a longest such sequence), and the search only
has to remember the union of the closed neighbourhoods used so far.
"""
from itertools import combinations, permutations

FAR = 10 ** 6


def distances(n, edges):
    d = [[0 if i == j else FAR for j in range(n)] for i in range(n)]
    for a, b in edges:
        d[a][b] = d[b][a] = 1
    for m in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][m] + d[m][j])
    return d


def zero_forcing(n, edges, l, k):
    d = distances(n, edges)
    V = [(u, t) for u in range(n) for t in range(l)]
    nb = [sum(1 << j for j, w in enumerate(V) if w != v and d[v[0]][w[0]] + abs(v[1] - w[1]) <= k) for v in V]
    layer, m = {0}, 0
    while True:
        nxt = {C | nb[i] | 1 << i for C in layer for i in range(len(V)) if nb[i] & ~C}
        if not nxt:
            return len(V) - m
        layer, m = nxt, m + 1


def graphs(n):
    """One graph for each isomorphism class on n vertices."""
    pairs, seen, out = list(combinations(range(n), 2)), set(), []
    for bits in range(1 << len(pairs)):
        E = [p for i, p in enumerate(pairs) if bits >> i & 1]
        key = min(tuple(sorted(tuple(sorted((q[a], q[b]))) for a, b in E)) for q in permutations(range(n)))
        if key not in seen:
            seen.add(key)
            out.append(E)
    return out


total = 0
for n in range(1, 5):
    G = graphs(n)
    for l in range(max(n, 2), 6):
        for E in G:
            for k in range(1, l):
                z = zero_forcing(n, E, l, k)
                assert z == k * n, (n, E, l, k, z)
                total += 1
    print(f"n={n}: all {len(G)} graphs, {max(n, 2)} <= l <= 5, 1 <= k < l: Z = kn", flush=True)
five = {"star": [(0, i) for i in range(1, 5)], "cycle": [(i, (i + 1) % 5) for i in range(5)],
        "bull": [(0, 1), (1, 2), (2, 0), (1, 3), (2, 4)], "path": [(i, i + 1) for i in range(4)]}
for name, E in five.items():
    for k in range(1, 5):
        z = zero_forcing(5, E, 5, k)
        assert z == 5 * k, (name, k, z)
        total += 1
    print(f"n=5, l=5, {name}: Z = 5k for k = 1, 2, 3, 4", flush=True)
print(f"{total} cases with l >= n, no exception")
print("below the bound, path with n vertices and l = n-1:",
      [(n, k, zero_forcing(n, [(i, i + 1) for i in range(n - 1)], n - 1, k)) for n in (3, 4) for k in range(1, n - 1)],
      "(n, k, Z), always Z = k(n-1) < kn")
boxes = {"2x2x3": (4, [(0, 1), (2, 3), (0, 2), (1, 3)], 3),
         "2x3x4": (6, [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)], 4)}
for name, (n, E, l) in boxes.items():      # Theorem 2: here l = 1 + (largest distance in H) < n
    assert all(zero_forcing(n, E, l, k) == k * n for k in range(1, l)), name
    print(f"box {name}: Z = {n}k for 1 <= k < {l}", flush=True)
cube = [(a, a | b) for a in range(8) for b in (1, 2, 4) if not a & b]
shorter = {"2x2x2": (4, boxes["2x2x3"][1], 2), "2x3x3": (6, boxes["2x3x4"][1], 3), "2x2x2x3": (8, cube, 3)}
for name, (n, E, l) in shorter.items():    # one layer less than Theorem 2 asks for
    assert all(zero_forcing(n, E, l, k) == k * n for k in range(1, l)), name
    print(f"box {name}, not covered by Theorem 2: Z = {n}k for 1 <= k < {l}", flush=True)
fan = [(i, i + 1) for i in range(5)] + [(6, i) for i in range(6)]
print("path on 6 vertices with one more vertex joined to all, l = 3, k = 1: Z =", zero_forcing(7, fan, 3, 1), "< n = 7")
