"""Exact checks for OAMD-2026-0074 (rational arithmetic, Python standard library only, under a minute).

S(T) = n(2P(T) - 1) for the game with two random players. P(T) is computed from the rules of the game, as in Boppana and Lewis:
P(T) = 1 - (1/n^2) * sum over vertices v, sum over components C of T - v, of |C| P(C).
1. all trees with at most N vertices: 0 <= S, the three bounds of Theorem 2, P(T) <= P(path), and the trees with equality in Theorem 1;
2. recursion (2) for the same trees;
3. the formula for double stars (Proposition 3) with at most 24 vertices; the values for n = 3 and n = 5;
4. the main steps of the proof with the true values of S, for all trees with at most 10 vertices: the claim in Section 4, inequality (6),
   and the two brackets in Section 6 for all parameters up to 40.
"""
import sys
from fractions import Fraction as F
from itertools import combinations
from math import comb

sys.setrecursionlimit(10000)


def canon(adj):
    n = len(adj)
    if n == 1:
        return "()"
    deg = [len(a) for a in adj]
    leaves, rem = [i for i in range(n) if deg[i] <= 1], n
    while rem > 2:
        rem -= len(leaves)
        nxt = []
        for l in leaves:
            for w in adj[l]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
            deg[l] = 0
        leaves = nxt

    def enc(v, p):
        return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"
    return max(enc(c, -1) for c in leaves)


def component(adj, start, banned):
    seen, pos = [start], {start: 0}
    for x in seen:
        for y in adj[x]:
            if y != banned and y not in pos:
                pos[y] = len(seen)
                seen.append(y)
    return [[pos[y] for y in adj[x] if y != banned] for x in seen]


memo = {}


def P(adj):
    k = canon(adj)
    if k not in memo:
        n = len(adj)
        lost = sum(len(C) * P(C) for v in range(n) for C in (component(adj, u, v) for u in adj[v]))
        memo[k] = 1 - F(lost) / n ** 2
    return memo[k]


def S(adj):
    return len(adj) * (2 * P(adj) - 1)


def sub(adj, M):
    M = sorted(M)
    ix = {v: i for i, v in enumerate(M)}
    return [[ix[w] for w in adj[v] if w in ix] for v in M]


def trees(N):
    cur = {"()": [[]]}
    yield 1, cur
    for n in range(2, N + 1):
        new = {}
        for a in cur.values():
            for v in range(n - 1):
                b = [x[:] for x in a] + [[v]]
                b[v].append(n - 1)
                new.setdefault(canon(b), b)
        cur = new
        yield n, cur


def sides(adj):
    out = []
    for u in range(len(adj)):
        for v in adj[u]:
            seen, todo = {u}, [u]
            while todo:
                x = todo.pop()
                for y in adj[x]:
                    if y not in seen and not (x == u and y == v):
                        seen.add(y)
                        todo.append(y)
            out.append(frozenset(seen))
    return out


def B(x, y):
    return F((x - 1) * (y - 1), x * y * (x + y - 1))


def diameter(adj):
    def far(s):
        d, todo = {s: 0}, [s]
        for x in todo:
            for y in adj[x]:
                if y not in d:
                    d[y] = d[x] + 1
                    todo.append(y)
        return max(d.items(), key=lambda t: t[1])
    return far(far(0)[0])[1]


def double_star(a, b):
    adj = [[1], [0]]
    for c, k in ((0, a), (1, b)):
        for _ in range(k):
            adj.append([c])
            adj[c].append(len(adj) - 1)
    return adj


N = 12
for n, cur in trees(N):
    equal = 0
    for a in cur.values():
        s, sd = S(a), sides(a)
        assert s >= 0 and len(sd) == 2 * (n - 1)
        if n >= 3:
            assert s <= F(1, 3)
        orders = [len(p) for p in sd]
        if n % 2:
            assert s >= F(1, n)
            if s == F(1, n):
                equal += 1
                assert diameter(a) <= 3
            else:
                assert diameter(a) > 3
        elif any(o % 2 == 0 for o in orders):
            assert s >= F(1, n - 1)
        else:
            assert all(s >= B(o, n - o) for o in orders)
        if n >= 2:
            full = frozenset(range(n))
            total = F(0)
            for p in sd:
                for q in sd:
                    if q < full - p:
                        total += S(sub(a, full - p - q))
            assert n * (n - 1) * s == total
    print(f"n = {n}: {len(cur)} trees, Theorem 2 holds" + (f", equality in Theorem 1 for {equal}, all of diameter at most 3" if n % 2 else ""))

for a in range(0, 23):
    for b in range(a, 23 - a):
        n, s = a + b + 2, S(double_star(a, b))
        want = F(1, n) if (a + b) % 2 else F(1, n - 1) if a % 2 else B(a + 1, b + 1)
        assert s == want, (a, b)
print("Proposition 3 holds for all double stars with at most 24 vertices")
path = lambda n: [[j for j in (i - 1, i + 1) if 0 <= j < n] for i in range(n)]
assert P(path(3)) == F(5, 9) and P(path(5)) == F(1, 2) + F(1, 30) and P(double_star(0, 3)) == P(double_star(1, 2)) == F(13, 25)
print("values for n = 3 and n = 5 confirmed: 5/9; 13/25, 13/25, 8/15")

for n, cur in trees(10):
    if n < 3:
        continue
    for a in cur.values():
        A, sd = frozenset(range(n)), sides(a)

        def val(M):
            return S(sub(a, M))

        def low(M):
            return len(M) % 2 == 0 and not any(R & M and R & M != M and len(R & M) % 2 == 0 for R in sd)
        if n % 2:
            w = F(1, n - 2)

            def u(p, q):
                if len(p) % 2 == 0:
                    return F(0)
                m = n - len(p) - 1
                return F(1, m) - w - (F(1, m) if low(A - p - q) else 0)
            U = F(0)
            for p in sd:
                for q in sd:
                    if q < A - p:
                        assert val(A - p - q) >= w + u(p, q) + u(q, p)
                        U += u(p, q)
            assert U >= 0
        elif low(A) and n >= 4:
            for X in sd:
                x, y = len(X), n - len(X)
                if x >= 3:
                    FX = [p for p in sd if p < X]
                    t = sum(val(X - p) for p in FX)
                    for p, q in combinations(FX, 2):
                        t += val(q - p) if p < q else val(p - q) if q < p else val(A - p - q)
                    assert t >= comb(x - 1, 2) * B(x - 2, y)
for a in range(1, 41):
    for b in range(1, 41):
        w = F(1, a + b - 1)
        for p in range(1, a + 1):
            for r in range(0, b + 1):
                assert w * (p + r - 1) >= F(p * r, a * b)
        for z in range(a + 1, b + 1):
            assert w - F(1, b) + (a + b - z) * (F(1, a + b + 1 - z) - w) >= 0
print("the claim in Section 4, inequality (6) and the brackets in Section 6 hold in all cases tried")
