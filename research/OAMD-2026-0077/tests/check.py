"""Exact checks for the study (Python standard library only, some seconds).

1. The example of Section 3.
2. The numbers of Sections 5.3 and 5.4 for all m <= 22 that are not divisible by four, with distances computed by a search.
3. The table and the lottery of Section 5.5.
4. The elections of Sections 4.3 and 4.4: for all tournaments with 3 and 4 candidates and for random ones with 5, 6 and 7,
   and for every candidate o, the majority relation, the metric and the costs are checked from the definitions.
"""
import random
from fractions import Fraction as F
from itertools import combinations, product


def dist(beats, m, o):
    """Lengths of shortest paths to o; None if there is no path."""
    d = [None] * m
    d[o], layer, k = 0, [o], 0
    while layer:
        k += 1
        layer = [a for a in range(m) if d[a] is None and any(beats[a][b] for b in layer)]
        for a in layer:
            d[a] = k
    return d


def tournament(m, arrow):
    b = [[a != c and bool(arrow(a, c)) for c in range(m)] for a in range(m)]
    assert all(b[a][c] != b[c][a] for a, c in combinations(range(m), 2))
    return b


def cyclic(m):
    return tournament(m, lambda a, b: 1 <= (b - a) % m <= (m - 1) // 2)


def pairs(g):
    """Candidate 2x is u_x and 2x+1 is a_x."""
    k = (g - 1) // 2
    return tournament(2 * g, lambda a, b: 1 <= (b // 2 - a // 2) % g <= k or (a // 2 == b // 2 and a < b))


def averages(beats, m, w):
    """For each candidate c the weighted average over o of 1 + 2 dist(c, o)."""
    assert sum(w) == 1 and min(w) >= 0
    d = [dist(beats, m, o) for o in range(m)]
    return [sum(w[o] * (1 + 2 * d[o][c]) for o in range(m)) for c in range(m)]


def sums(beats, m, p):
    """For each o the sum in part (c) of Theorem 1."""
    assert sum(p) == 1 and min(p) >= 0
    return [sum(p[c] * (1 + 2 * dist(beats, m, o)[c]) for c in range(m)) for o in range(m)]


def surplus(rankings, a, b):
    return sum(1 if r.index(a) < r.index(b) else -1 for r in rankings)


def metric_ok(rankings, d, m):
    C = range(m)
    rows = list({(tuple(r), tuple(x)) for r, x in zip(rankings, d)})         # equal voters need one check
    assert all(x[a] >= 0 for _, x in rows for a in C)
    assert all(x[a] <= x[b] for r, x in rows for a, b in zip(r, r[1:]))
    vecs = {x for _, x in rows}
    # d(v,a) - d(w,a) <= d(v,b) + d(w,b) for all a, b
    assert all(max(x[a] - y[a] for a in C) <= min(x[b] + y[b] for b in C) for x in vecs for y in vecs)


def elections(beats, m, o, H_extra, K):
    dd = dist(beats, m, o)
    H = max(x for x in dd if x is not None) + 2 + H_extra
    h = [H if x is None else x for x in dd]
    C = range(m)
    assert all(h[a] <= h[b] + 1 for a in C for b in C if beats[a][b])
    base = sorted(C, key=lambda c: (h[c], c))
    first, second = [], []
    for a in C:
        for b in C:
            if beats[a][b] and h[b] <= h[a] + 1:
                i = min(h[a], h[b])
                P = [c for c in base if h[c] < i]
                Q = [c for c in base if h[c] >= i and c not in (a, b)]
                first.append(P + [a, b] + Q)
                second.append(Q[::-1] + [a, b] + P[::-1])
    # the median, Section 4.3
    near = first + [base]
    votes = near + second
    assert all((surplus(votes, a, b) > 0) == beats[a][b] for a in C for b in C if a != b)
    R = 1 + 2 * max(h)
    d = [[1 + 2 * min(h[b] for b in r[r.index(c):]) for c in C] for r in near] + [[R] * m for _ in second]
    metric_ok(votes, d, m)
    n = len(votes)
    assert [sorted(row[c] for row in d)[n // 2] for c in C] == [1 + 2 * x for x in h]
    # the total distance, Section 4.4
    order1 = sorted(C, key=lambda c: (0 if h[c] == 0 else h[c] + 1 if h[c] % 2 else h[c] - 1, c))
    order2 = sorted(C, key=lambda c: (h[c] - 1 if h[c] % 2 else h[c] + 1, -c))
    votes = first + second + [order1] * K + [order2] * K
    assert all((surplus(votes, a, b) > 0) == beats[a][b] for a in C for b in C if a != b)
    M, e = 2 + 2 * max(h), len(first) + len(second)
    d = [[M] * m for _ in range(e)] + [[2 * ((x + 1) // 2) for x in h]] * K + [[1 + 2 * (x // 2) for x in h]] * K
    metric_ok(votes, d, m)
    assert [sum(row[c] for row in d) for c in C] == [K * (1 + 2 * x) + M * e for x in h]


# 1
B = pairs(3)
ballots = [[0, 1, 2, 3, 4, 5], [2, 3, 4, 5, 0, 1], [4, 5, 0, 1, 2, 3]]
assert all((surplus(ballots, a, b) > 0) == B[a][b] for a in range(6) for b in range(6) if a != b)
assert [1 + 2 * x for x in dist(B, 6, 0)] == [1, 7, 5, 5, 3, 3] and [1 + 2 * x for x in dist(B, 6, 1)] == [3, 1, 5, 5, 3, 3]
assert set(sums(B, 6, [F(1, 4), F(1, 12)] * 3)) == {F(7, 2)} == set(averages(B, 6, [F(1, 12), F(1, 4)] * 3))
print("1. six candidates: the lottery and the weights both give 7/2")

# 2
for m in range(3, 23):
    if m % 2:
        got = set(averages(cyclic(m), m, [F(1, m)] * m))
    elif m % 4 == 2:
        got = set(averages(pairs(m // 2), m, [F(1, 2 * m), F(3, 2 * m)] * (m // 2)))
    else:
        continue
    assert got == {4 - F(3, m)}, m
print("2. all averages are 4 - 3/m for m <= 22 not divisible by four")

# 3
ARROWS = {(0, 3), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)}
B = tournament(4, lambda a, b: (a, b) in ARROWS)
assert [[1 + 2 * x for x in dist(B, 4, o)] for o in range(4)] == [[1, 3, 3, 5], [5, 1, 3, 3], [5, 7, 1, 3], [3, 5, 5, 1]]
assert set(sums(B, 4, [F(x, 9) for x in (2, 1, 3, 3)])) == {F(29, 9)} == set(averages(B, 4, [F(x, 9) for x in (3, 3, 1, 2)]))
print("3. four candidates: the lottery and the weights both give 29/9")

# 4
random.seed(77)
count = {}
for m in range(3, 8):
    edges = list(combinations(range(m), 2))
    if m <= 4:
        choices = list(product((0, 1), repeat=len(edges)))
    else:
        choices = [[random.randint(0, 1) for _ in edges] for _ in range({5: 60, 6: 40, 7: 25}[m])]
        choices += [[int(random.random() < .1) for _ in edges] for _ in range(20)]      # long paths, unreachable candidates
    for bits in choices:
        up = {e for e, x in zip(edges, bits) if x}
        B = tournament(m, lambda a, b: ((a, b) in up) if a < b else ((b, a) not in up))
        for o in range(m):
            elections(B, m, o, random.randint(0, 3), random.randint(1, 4))
            count[m] = count.get(m, 0) + 1
print("4. elections checked, pairs (tournament, best candidate) for each number of candidates:", count)
print("all checks passed")
