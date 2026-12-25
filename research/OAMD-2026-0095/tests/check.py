#!/usr/bin/env python3
"""Checks the examples of the study from the definitions (standard library only, a few seconds).

For every finite field with q = 2, 3, 4, 5, 7, 8, 9 elements it builds the blocks of Section 5 and tests Theorem 3 (a), (b),
Theorem 2 for every d from 0 to 2r - 7, and for even q the larger example of Section 7. It also tests the worked example, the examples for r = 3
and Construction 31 of the source, and Theorem 1's integer inequality for small r by trying all cases.
"""
from itertools import combinations


def field(q):
    """Addition and multiplication tables of the field with q elements; elements are 0, ..., q-1."""
    if all(q % i for i in range(2, q)):
        return (lambda a, b: (a + b) % q), (lambda a, b: a * b % q)
    p, k, low = {4: (2, 2, (1, 1)), 8: (2, 3, (1, 1, 0)), 9: (3, 2, (2, 0))}[q]  # x^k = low[0] + low[1] x + ...
    digits = lambda a: [a // p ** i % p for i in range(k)]
    number = lambda d: sum(x * p ** i for i, x in enumerate(d))

    def add(a, b):
        return number([(x + y) % p for x, y in zip(digits(a), digits(b))])

    def mul(a, b):
        c = [0] * (2 * k - 1)
        for i, x in enumerate(digits(a)):
            for j, y in enumerate(digits(b)):
                c[i + j] += x * y
        for i in range(2 * k - 2, k - 1, -1):
            for j in range(k):
                c[i - k + j] += c[i] * low[j]
        return number([x % p for x in c[:k]])
    assert all(any(mul(a, b) == 1 for b in range(q)) for a in range(1, q))
    return add, mul


def plane(q):
    add, mul = field(q)
    F = range(q)
    points = [(x, y) for x in F for y in F] + [("P", m) for m in F] + ["V"]
    lines = [{(x, add(mul(m, x), b)) for x in F} | {("P", m)} for m in F for b in F]
    lines += [{(c, y) for y in F} | {"V"} for c in F] + [{("P", m) for m in F} | {"V"}]
    return points, lines, [(s, mul(s, s)) for s in F]


def twins(points, lines, S):
    A = [(p, 0) for p in points] + [(p, 1) for p in S]
    return A, {frozenset([(p, 0) for p in l] + [(p, 1) for p in l if p in S]) for l in lines}


def glue(A, blocks, c):
    name = lambda a: a if a in shared else ("copy", a)
    shared = set(A[::max(1, len(A) // c)][:c])
    assert len(shared) == c
    return A + [("copy", a) for a in A if a not in shared], blocks | {frozenset(map(name, b)) for b in blocks}


def data(V, H):
    """Number of vertices, edges, largest edge, least degree, least sum over non-adjacent pairs (None if there are none)."""
    near = {v: set() for v in V}
    for e in H:
        for v in e:
            near[v] |= e - {v}
    sums = [len(near[u]) + len(near[v]) for u, v in combinations(V, 2) if v not in near[u]]
    return len(V), len(H), max(map(len, H)), min(map(len, near.values())), min(sums, default=None)


for q in (2, 3, 4, 5, 7, 8, 9):
    points, lines, parabola = plane(q)
    assert len(points) == len(lines) == q * q + q + 1 and all(len(l) == q + 1 for l in lines)
    r = q + 2
    n, m, big, _, low = data(*twins(points, lines, ["V"]))
    assert (n, m, low) == (r * r - 3 * r + 4, n - 1, None) and big <= r
    r = q + 3
    A, blocks = twins(points, lines, ["V"] + parabola)
    n, m, big, _, low = data(A, blocks)
    assert (n, m, low) == ((r - 2) ** 2 + 1, q * q + q + 1, None) and big <= r and m < n
    for d in range(2 * r - 6):
        n, m, big, least, low = data(*glue(A, blocks, d + 2))
        assert n == 2 * (r - 2) ** 2 - d and big <= r and m <= 2 * (q * q + q + 1) < n
        assert 2 * least >= n + d and low >= n + d
    print(f"q = {q}: Theorem 3 (a), (b) and Theorem 2 for r = {r}, d = 0..{2 * r - 7}, n = {n}..{n + d}, at most {2 * (q * q + q + 1)} edges: ok")
    if q % 2 == 0:
        A, blocks = twins(points, lines, ["V", ("P", 0)] + parabola)
        for d in range(2 * r - 4):
            n, m, big, least, low = data(*glue(A, blocks, d + 2))
            assert n == 2 * (r - 2) ** 2 + 2 - d and big <= r and m <= 2 * (q * q + q + 1) < n and low >= n + d
        print(f"       Section 7 for even q, d = 0..{2 * r - 5}: ok")

ten = [frozenset(b.split()) for b in ("1 1' 2 2' 4", "2 2' 3 3' 5", "1 1' 3 3' 7", "3 3' 4 6", "1 1' 5 6", "2 2' 6 7", "4 5 7")]
V = sorted(set().union(*ten))
assert data(V, ten)[4] is None
copy = lambda v: v if v in "456" else v + "*"
H = set(ten) | {frozenset(map(copy, e)) for e in ten}
n, m, big, least, low = data(sorted(set().union(*H)), H)
assert (n, m, big, least) == (17, 14, 5, 9) and low >= 18
print("worked example: 17 vertices, 14 edges, least degree 9, least sum of a non-adjacent pair", low)

for d, words in ((0, "024 019 035 136 157 237 256 489 678"), (1, "012 034 156 278 357 368 458 467")):
    H = [frozenset(w) for w in words.split()]
    n, m, big, least, low = data(sorted(set().union(*H)), H)
    assert n == 10 - d and m == n - 1 and big == 3 and low >= n + d
    print(f"r = 3, d = {d}: {n} vertices, {m} edges, least sum {low}")

for r in range(4, 21, 2):       # Construction 31 of the source with k = r
    groups = [[(i, j) for j in range(r // 2)] for i in range(r)]
    H = {frozenset(a + b) for a, b in combinations(groups, 2)}
    n, m, big, _, low = data(sum(groups, []), H)
    assert (n, m, big, low) == (r * r // 2, r * (r - 1) // 2, r, None) and m < n
print("Construction 31 with k = r = 4, 6, ..., 20: r^2/2 vertices, r(r-1)/2 edges, all pairs adjacent")

up = lambda a, b: -(-a // b)
for r in range(2, 16):
    for d in range(2 * r - 2):
        for n in range(max(1, (r - 1) * (2 * r - 1) - d + 1), 2 * r * r + 5):
            for x in range(n):
                a, b = up(x, r - 1), up(n + d - x, r - 1)
                assert max(n * a, (x + 1) * a + (n - 1 - x) * b) > r * (n - 1)
print("inequality of Section 4 for r = 2..15, d = 0..2r-3, n up to 2r^2 + 4 and all x: ok")
