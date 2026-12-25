"""Exact checks for the study (Python standard library only, a few seconds).

1. The example of Section 3: ballots, metrics, medians, both averages.
2. The elections of Section 5 for m = 4, ..., 14: every metric is checked from the definitions, medians by sorting.
3. The rules of Section 6: four candidates, and the two lotteries for the exceptional tournament with six candidates.
4. The table of Section 2 and the bounds for e_m.
5. The elections of Section 9 for m = 6, 10, 14, 18.
"""
from fractions import Fraction as F
from itertools import permutations


def e(m):
    return F(4 * (2 ** (m - 1) + 1), 5 * 2 ** (m - 1) + 2)


def L(m):
    return 4 - 3 / (m - 1 + e(m))


def metric(rankings, near, h):
    """The metric of the lower tool in Section 4."""
    far = 1 + 2 * sum(h)
    return [[min(2 * h[x] + 1 for x in r[r.index(c):]) if v in near else far for c in range(len(h))]
            for v, r in enumerate(rankings)]


def medians(rankings, d):
    """Checks the definition of a consistent metric and returns the median costs."""
    n, C = len(rankings), range(len(d[0]))
    for v, r in enumerate(rankings):
        assert sorted(r) == list(C) and all(d[v][a] <= d[v][b] for a, b in zip(r, r[1:]))
    assert all(x >= 0 for row in d for x in row)
    assert all(d[v][a] <= d[v][b] + d[w][b] + d[w][a] for v in range(n) for w in range(n) for a in C for b in C)
    return [sorted(row[c] for row in d)[n // 2] for c in C]


def distances(beats, m, o):
    dist = {o: 0}
    layer = [o]
    while layer:
        layer = [a for a in range(m) if a not in dist and any(beats(a, b) for b in layer)]
        step = max(dist.values()) + 1
        dist.update((a, step) for a in layer)
    return [dist.get(c) for c in range(m)]


def majority(rankings):
    return lambda a, b: a != b and 2 * sum(r.index(a) < r.index(b) for r in rankings) > len(rankings)


# 5. The election with 4k+1 voters and 2k+2 candidates; s = 2k+1 is the shadow of 0.
def cyclic(g, x):
    out = []
    for i in range(g):
        c = (x + i) % g
        out += [0, g] if c == 0 else [c]
    return out


def family(k):
    g, s = 2 * k + 1, 2 * k + 1
    voters = [("C", 0)] + [("C", x) for x in range(1, g)] + [("X", k + 1)] * k + [("E", 0)] * k
    rank = [[s] + list(range(g))] + [cyclic(g, x) for x in range(1, g)] + [cyclic(g, k + 1)] * k + [list(range(g)) + [s]] * k
    pos = lambda x, c: (c - x) % g

    def layer(o, c):
        if o == s:
            return 0 if c == s else 1 if c == 0 or c > k else 2
        if o == 0:
            return 0 if c == 0 else 3 if c == s else 2 if c <= k else 1
        if c == s:
            return layer(o, 0)
        return 0 if c == o else 2 if pos(o, c) <= k else 1

    def near(o):
        out = set()
        for v, (kind, x) in enumerate(voters):
            if o == 0:
                ok = kind in "XE" or x == k + 1
            elif o == s:
                ok = kind != "E" and (x == 0 or x > k)
            else:
                ok = kind == "C" and pos(x, o) <= k or kind == ("E" if o <= k else "X")
            if ok:
                out.add(v)
        return out
    A = 4 ** k
    a = 2 * (5 * A + 1)
    w = [2 * (2 * A + 1)] + [a + 3 * 4 ** i for i in range(1, k + 1)] + [a - 6 * 4 ** t for t in range(k)] + [6 * (2 * A + 1)]
    return rank, layer, near, w


print("Section 3")
ballots = [[1, 0, 2, 3], [2, 3, 0, 1], [3, 0, 1, 2], [3, 0, 1, 2], [0, 2, 3, 1]]        # A = 0, A' = 1, B = 2, C = 3
beats = majority(ballots)
assert {(a, b) for a, b in permutations(range(4), 2) if beats(a, b)} == {(0, 1), (0, 2), (1, 2), (2, 3), (3, 0), (3, 1)}
table = {0: [1, 7, 5, 3], 1: [3, 1, 5, 3], 2: [3, 3, 1, 5], 3: [5, 5, 3, 1]}
assert all([1 + 2 * x for x in distances(beats, 4, o)] == table[o] for o in table)
assert {sum(F(w, 9) * table[o][c] for o, w in enumerate((1, 3, 3, 2))) for c in range(4)} == {F(29, 9)}
assert {sum(F(p, 9) * x for p, x in zip((3, 1, 2, 3), table[o])) for o in table} == {F(29, 9)}
shown = [[13] * 4, [13] * 4, [1, 5, 5, 1], [1, 5, 5, 1], [1, 7, 3, 3]]
assert medians(ballots, shown) == table[0]
rename = [0, 2, 3, 1]                                                                    # family: 0, 1, 2, s
rank, layer, near, w = family(1)
assert sorted([rename[c] for c in r] for r in rank) == sorted(ballots)
assert [F(x, sum(w)) for x in w] == [F(1, 9), F(3, 9), F(2, 9), F(3, 9)]
print("  ballots, table, weights, lottery and metric: ok, both averages are 29/9")

print("Section 5")
for k in range(1, 7):
    m = 2 * k + 2
    rank, layer, near, w = family(k)
    n = len(rank)
    assert n == 4 * k + 1 and min(w) > 0
    A = 4 ** k
    assert sum(w) == 2 * (2 * k + 1) * (5 * A + 1) + 4 * (2 * A + 1)
    beats = majority(rank)
    cost = []
    for o in range(m):
        h = [layer(o, c) for c in range(m)]
        Q = near(o)
        assert len(Q) == 2 * k + 1 == n // 2 + 1 and h == distances(beats, m, o)
        assert all(rank[v].index(b) < rank[v].index(c) for v in Q for b in range(m) for c in range(m) if h[c] >= h[b] + 2)
        cost.append(medians(rank, metric(rank, Q, h)))
        assert cost[o] == [1 + 2 * x for x in h]
    sums = {sum(w[o] * cost[o][c] for o in range(m)) for c in range(m)}
    assert sums == {4 * sum(w) - 6 * (5 * A + 1)} and F(sums.pop(), sum(w)) == L(m)
    print(f"  m = {m:2}: {n:2} voters, every weighted average is L(m) = {L(m)} = {float(L(m)):.6f}")

print("Section 6")
found = set()
for code in range(64):                                                                   # all tournaments with 4 vertices
    arcs = {(a, b) if code >> i & 1 else (b, a) for i, (a, b) in enumerate([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])}
    wins = sorted(sum((a, b) in arcs for b in range(4)) for a in range(4))
    found.add(tuple(wins))
    if wins == [1, 1, 2, 2]:
        assert any({(p[a], p[b]) for a, b in [(0, 1), (0, 2), (1, 2), (2, 3), (3, 0), (3, 1)]} == arcs for p in permutations(range(4)))
assert found == {(0, 1, 2, 3), (1, 1, 1, 3), (0, 2, 2, 2), (1, 1, 2, 2)}
six = lambda a, b: (b // 2 - a // 2) % 3 == 1 or a + 1 == b and a % 2 == 0               # u_x = 2x, a_x = 2x+1
conditions = {o: [(b, c) for b in range(6) for c in range(6) if distances(six, 6, o)[c] >= distances(six, 6, o)[b] + 2] for o in range(6)}
most = max(sum(all(r.index(b) < r.index(c) for b, c in conditions[o]) for o in range(6)) for r in permutations(range(6)))
assert most == 3
for bad, p, claim in ((0, (42, 21, 51, 17, 48, 16), F(679, 195)), (1, (19, 4, 21, 7, 18, 6), F(259, 75))):
    worst = 0
    for b, c in conditions[bad]:                                                         # some voter near o ranks c above b
        more = lambda x, y, b=b, c=c: six(x, y) or (x, y) == (c, b)
        for o in range(6):
            d = distances(more if o == bad else six, 6, o)
            worst = max(worst, sum(F(q * (1 + 2 * x), sum(p)) for q, x in zip(p, d)))
    assert worst == claim < L(6)
    print(f"  condition for {'ua'[bad]}_0 fails: worst expected cost {worst} = {float(worst):.5f} < 547/157")
print("  one ranking satisfies at most", most, "of the six conditions; four tournaments with four candidates: ok")

print("Section 2")
for m in range(4, 200, 2):
    assert F(4, 5) < e(m) <= F(6, 7) and 4 - F(3, m - 1) < L(m) < 4 - F(3, m) < L(m) + F(3, 5 * (m - 1) ** 2)
assert (L(4), L(6), L(8), L(10)) == (F(29, 9), F(547, 157), F(3019, 835), F(5153, 1395)) and 4 - F(3, 4) - L(4) == F(1, 36)
for m in (4, 6, 8, 10, 12):
    print(f"  m = {m:2}: {float(4 - F(3, m - 1)):.5f}  {float(L(m)):.5f}  {float(4 - F(3, m)):.5f}")

print("Section 9")
for k in range(1, 5):
    g, m = 2 * k + 1, 4 * k + 2
    rule = lambda a, b: (b // 2 - a // 2) % g in range(1, k + 1) if a // 2 != b // 2 else a < b
    cost = []
    for o in range(m):
        x, partner = o // 2, 2 * (o // 2) + 1
        rank = [[c for j in range(g) for c in (2 * ((i + j) % g), 2 * ((i + j) % g) + 1)] for i in range(g)]
        Q = [(x - j) % g for j in range(k + 1)]
        if o % 2:
            rank[x].remove(partner)
            rank[x].insert(0, partner)
        else:
            for i in range(g):
                if i != (x - k) % g:
                    rank[i].remove(partner)
                    rank[i].insert(len(rank[i]) if i in Q else 0, partner)
        beats = majority(rank)
        assert all(beats(a, b) == rule(a, b) for a in range(m) for b in range(m) if a != b)
        h = distances(rule, m, o)
        assert all(rank[v].index(b) < rank[v].index(c) for v in Q for b in range(m) for c in range(m) if h[c] >= h[b] + 2)
        cost.append(medians(rank, metric(rank, set(Q), h)))
        assert cost[o] == [1 + 2 * y for y in h]
    assert {sum(F(3 if o % 2 else 1, 4 * g) * cost[o][c] for o in range(m)) for c in range(m)} == {4 - F(3, m)}
    print(f"  m = {m:2}: one lottery for all {m} elections costs at least {4 - F(3, m)} on average")
print("All checks passed.")
