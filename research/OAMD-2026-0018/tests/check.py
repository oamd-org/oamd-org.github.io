"""Numeric checks for the paper, by brute force and exact integer arithmetic. Standard library only."""
from itertools import combinations


def bound(n, g, printed=False):
    """The conjectured bound. printed=True uses the displayed formula for the number of summands."""
    c, f = -(-g // 2), g // 2
    k = 2 * c - f + 1
    phi = max(0, n - 3 * g - 2 * c - f + 1) if printed else max(0, n - 3 * g - k)
    return 2 * g + 2 * c * f + min(n - 3 * g, k) * (2 * c + 1) \
        + sum(2 * c + 1 + -(-i // 2) for i in range(1, phi + 1))


def ours(q, s, t):
    """The graph B(q,s,t) of Section 3."""
    a = [("a", i) for i in range(s)]
    z = [("z", k) for k in range(t)]
    y = [("y", j) for j in range(q)]
    e = [("x", v) for v in z] + [(a[i], y[i % q]) for i in range(s)] + [(u, v) for u in a for v in z[1:]]
    return ["x"] + a + y + z, e


def source(n, g):
    """The graph built in the proof of Theorem 4 of arXiv:2511.01719v1."""
    c, f = -(-g // 2), g // 2
    dx = [("x", i) for i in range(f)]
    dy = [("y", j) for j in range(c)]
    x1 = [("b1", i) for i in range(f)]
    x2 = [("b2", i) for i in range(f)]
    yy = [("a", j, h) for j in range(c) for h in (1, 2)]
    extra = min(n - 3 * g, 2 * c - f + 1)
    cc = [("c", i) for i in range(extra)]
    r = [("r", i) for i in range(1, n - 3 * g - extra + 1)]
    r1, r2 = r[0::2], r[1::2]
    e = [(x1[i], dx[i]) for i in range(f)] + [(x2[i], dx[i]) for i in range(f)]
    e += [(v, dy[v[1]]) for v in yy] + [(b, a) for b in x1 for a in yy]
    e += [(dx[0], v) for v in cc] + [(v, a) for v in cc for a in yy]
    e += [(u, v) for u in r1 for v in cc + x1 + [dy[0]]]
    e += [(u, v) for u in r2 for v in yy + [dx[0]]] + [(u, v) for u in r1 for v in r2]
    return dx + dy + x1 + x2 + yy + cc + r, e


def minimum_dominating_sets(vertices, edges):
    index = {v: i for i, v in enumerate(vertices)}
    closed = [1 << i for i in range(len(vertices))]
    for u, v in edges:
        closed[index[u]] |= 1 << index[v]
        closed[index[v]] |= 1 << index[u]
    everything = (1 << len(vertices)) - 1
    for size in range(1, len(vertices) + 1):
        found = []
        for chosen in combinations(range(len(vertices)), size):
            reached = 0
            for i in chosen:
                reached |= closed[i]
            if reached == everything:
                found.append([vertices[i] for i in chosen])
        if found:
            return found


print("Graphs B(q,s,t): one minimum dominating set, (s+1)t edges")
for q, s, t in [(1, 2, 2), (1, 3, 3), (2, 4, 5), (3, 6, 4), (3, 6, 6), (4, 8, 5)]:
    v, e = ours(q, s, t)
    n, g = len(v), q + 1
    sets = minimum_dominating_sets(v, e)
    assert len(sets) == 1 and set(sets[0]) == {"x"} | {("y", j) for j in range(q)}
    assert len(set(e)) == len(e) == (s + 1) * t
    print(f"  n={n:2} gamma={g} edges={len(e):2} conjectured {bound(n, g):2} "
          f"(as displayed {bound(n, g, True):2}) bound of Theorem 1 {(n - g + 1) ** 2 // 4}")

print("Graphs of the source: one minimum dominating set, edge number = second reading")
for g, top in [(2, 12), (3, 15), (4, 18), (5, 18)]:
    for n in range(3 * g, top + 1):
        v, e = source(n, g)
        assert len(v) == n and len(set(e)) == len(e) == bound(n, g)
        assert len(minimum_dominating_sets(v, e)) == 1
    print(f"  gamma={g}: n={3 * g}..{top} confirmed")

print("The bounds for gamma = 2 and 3")
assert all(bound(n, 2) == bound(n, 2, True) == (n - 1) ** 2 // 4 for n in range(6, 300))
assert all(bound(n, 3) == bound(n, 3, True) == (n - 2) ** 2 // 4 for n in range(11, 300))
print("  equal to the bound of Theorem 1 for gamma=2, 6<=n<300 and gamma=3, 11<=n<300;",
      "gamma=3, n=9,10:", bound(9, 3), bound(10, 3))

print("The gap formula of Section 6 for 2<=gamma<=40 and up to 200 further vertices")
for g in range(2, 41):
    c, f = -(-g // 2), g // 2
    for phi in range(200):
        n = 3 * g + 2 * c - f + 1 + phi
        gap = (n - g + 1) ** 2 - 4 * bound(n, g)
        assert gap - (f * f - 1 + 8 * c * (f - 1) + (2 * f - 2) * phi) in (0, 1)
        assert bound(n, g, True) <= bound(n, g)
        if g >= 4:
            assert bound(n, g) < (n - g + 1) ** 2 // 4
print("  confirmed")

print("Table: gamma, n, displayed formula, second reading, exact maximum")
for g, n in [(3, 11), (4, 16), (4, 20), (4, 40), (5, 21), (6, 26), (10, 46), (10, 100)]:
    assert n >= 5 * g - 4
    print(f"  {g:2} {n:3} {bound(n, g, True):5} {bound(n, g):5} {(n - g + 1) ** 2 // 4:5}")
print("n=12, gamma=4:", bound(12, 4), "bound of Theorem 1", 81 // 4)


def all_orders(n, g):
    """Exact maximum for all n >= 3g as posted by FlareZ123/sniper on 2 December 2026."""
    t = n - 3 * g
    if t <= 2 * g - 2:
        return 2 * g + g * t + (2 * g + t) ** 2 // 8
    return 4 * g - 2 + (2 * g - 1) * t + (t - 2 * g + 3) ** 2 // 4


print("The posted formula for all n >= 3 gamma, compared for 2<=gamma<60 and n<9 gamma+20")
for g in range(2, 60):
    for n in range(3 * g, 9 * g + 20):
        ours_, new = (n - g + 1) ** 2 // 4, all_orders(n, g)
        assert new <= ours_ and (new == ours_) == (n >= 5 * g - 4)
        if g <= 3:
            assert new == bound(n, g)
        elif n > 3 * g:
            assert new > bound(n, g) >= bound(n, g, True)
        else:
            assert new == bound(n, g)
print("  never above the bound of Theorem 1, equal to it exactly for n >= 5 gamma - 4;")
print("  equal to the conjectured bound for gamma=2,3 and n=3 gamma, larger for gamma>=4 and n>3 gamma")
print("  gamma=3, n=9..12:", [all_orders(n, 3) for n in range(9, 13)],
      " gamma=4, n=12..16:", [all_orders(n, 4) for n in range(12, 17)])

print("The 13-vertex graph of Demonstrandum Research, June 2026")
e = [(0, 6), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (0, 10), (2, 10), (3, 10), (4, 10), (5, 10),
     (1, 11), (2, 11), (3, 11), (4, 11), (5, 11), (0, 12), (1, 12), (2, 12), (3, 12), (4, 12), (5, 12)]
sets = minimum_dominating_sets(list(range(13)), e)
assert sets == [[0, 1, 8, 9]] and all(u < 6 <= v for u, v in e)
print(f"  n=13 gamma=4 edges={len(e)} conjectured {bound(13, 4)} unique minimum dominating set {sets[0]}")
