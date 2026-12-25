"""Exact checks for the study. Integers and fractions only; standard library only."""
import random
from fractions import Fraction as F
from itertools import combinations
from math import comb

def counts(n, edges):
    """edges, triangles, clique number, m, b of a graph on range(n), counted directly."""
    adj = [set() for _ in range(n)]
    for u, v in edges: adj[u].add(v); adj[v].add(u)
    best = 0
    def grow(size, cand):
        nonlocal best
        if size > best: best = size
        while cand and size + len(cand) > best:
            v = cand.pop(); grow(size + 1, [w for w in cand if w in adj[v]])
    grow(0, list(range(n)))
    t = b = 0
    for x, y, z in combinations(range(n), 3):
        k = 3 - (y in adj[x]) - (z in adj[x]) - (z in adj[y])
        t += k == 0; b += max(k - 1, 0)
    e = len(edges)
    return e, t, best, comb(n, 2) - e, b

def sign(n, e, t, w):
    """Right side minus left side of (1), from the densities themselves."""
    k, eps, tau = F(w, n), F(e, comb(n, 2)), F(t, comb(n, 3))
    return (3 - k*k)*k*eps/(1 + 2*k - k*k) - tau

def joined(n, e, t, w, r):
    """Counts after adding r universal vertices."""
    return (n + r, e + n*r + comb(r, 2), t + r*e + comb(r, 2)*n + comb(r, 3), w + r)

def complement(parts):
    """Complement of a disjoint union of graphs given as (vertices, edge list)."""
    n, miss = 0, set()
    for k, es in parts:
        miss |= {(n + min(u, v), n + max(u, v)) for u, v in es}; n += k
    return n, [p for p in combinations(range(n), 2) if p not in miss]

star = lambda s: (s + 1, [(0, i) for i in range(1, s + 1)])
edge = star(1)
triangle = (3, [(0, 1), (1, 2), (0, 2)])
pentagon = (5, [(i, (i + 1) % 5) for i in range(5)])

def study(name, n, edges, last):
    e, t, w, m, b = counts(n, edges); h = n - w
    R = [r for r in range(last + 1) if sign(*joined(n, e, t, w, r)) >= 0]
    print(f"{name}: n={n} omega={w} h={h} m={m} b={b} g={4*m-h*h} 12b={12*b} h^2(h+2)={h*h*(h+2)} edges={e} triangles={t}")
    print(f"   R within 0..{last}: {R if len(R) < 40 else (R[0], '...', R[-1], len(R))}")
    # direct recount for a few joins, no formula
    for r in (1, 2):
        N = n + r
        E = edges + [(u, v) for v in range(n, N) for u in range(v)]
        assert counts(N, E)[:3] == joined(n, e, t, w, r)[1:4]
        assert counts(N, E)[3:] == (m, b)
    return R

if __name__ == "__main__":
    n, E = complement([star(16)] + [edge]*9)
    assert study("star K_{1,16} + 9 edges", n, E, 3000) == []
    n, E = complement([edge, star(15), triangle, triangle, triangle, pentagon])
    # r beyond h^2(h+2)/2 - n is excluded by the proof; h = 11 gives 754
    assert study("edge + K_{1,15} + 3 triangles + C5", n, E, 800) == list(range(9, 17))
    n, E = complement([edge]*5)
    assert study("5 edges", n, E, 200) == list(range(0, 7))

    def theorems(n, e, t, w, m, b):
        """Theorems 1 to 3 for one graph, from the densities of its joins; returns the sign of 4m-h^2."""
        h = n - w; g = 4*m - h*h; end = h*h*(h + 2)//2 - n
        last = max(60, end + 5)
        s = [sign(*joined(n, e, t, w, r)) for r in range(last + 1)]
        R = [r for r, v in enumerate(s) if v >= 0]
        if R:
            assert R == list(range(R[0], R[-1] + 1)) and all(s[r] > 0 for r in R[1:-1])
        if g < 0: assert all(2*(n + r) <= h*h*(h + 2) for r in R)
        if g == 0 and 12*b >= h*h*(h + 2): assert not R
        if g >= 0 and R: assert R[-1] == last and all(v > 0 for v in s[R[0] + 1:])
        # formula (3) agrees with the densities, and the X_i have no valley
        X = [h**3 + 3*g*h - 6*g - 4*h, h**3 + 3*g*h - F(24*g, 5) - F(12*h, 5),
             h**3 + h*h + 4*g*h - 4*g - F(4*h, 3), h**3 + 2*h*h + 8*g*h - 4*g]
        d = [X[i + 1] - X[i] for i in range(3)]
        assert all(d[j] < 0 for i in range(3) if d[i] <= 0 for j in range(i + 1, 3))
        c = [h**3*(X[0] - 12*b), 5*h*h*(X[1] - 12*b), 6*h*(X[2] - 12*b), 2*(X[3] - 12*b), 4*g]
        for r in (0, 1, 2, last):
            N, T = n + r, w + r; k = F(T, N)
            assert sum(c[i]*T**i for i in range(5)) == 2*N**4*(N - 1)*(N - 2)*(1 + 2*k - k*k)*s[r]
        return (g > 0) - (g < 0), R

    n, E = complement([edge]*7 + [star(15), triangle])
    assert study("7 edges + K_{1,15} + triangle", n, E, 3000) == []

    # every labelled graph with 3 to 6 vertices: 4m > h^2 for all of them, so only that case is tested
    total = 0; seen = {}
    for n in range(3, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            E = [p for i, p in enumerate(pairs) if mask >> i & 1]
            if len(E) == len(pairs): continue
            e, t, w, m, b = counts(n, E); total += 1
            if (n, e, t, w) in seen: assert seen[n, e, t, w] == (m, b); continue
            seen[n, e, t, w] = (m, b)
            assert theorems(n, e, t, w, m, b)[0] == 1
    print(f"all {total} noncomplete labelled graphs on 3 to 6 vertices ({len(seen)} sets of counts): 4m > h^2 always, no failure")

    # missing edges in random disjoint pieces: these reach the cases 4m = h^2 and 4m < h^2
    random.seed(100)
    def clique(p): return p, list(combinations(range(p), 2))
    pool = [edge]*6 + [star(2), star(3), triangle, triangle, clique(4), pentagon]
    tally = {1: 0, 0: 0, -1: 0}; empty = late = 0
    for _ in range(500):
        parts = [random.choice(pool) for _ in range(random.randint(2, 9))]
        if random.random() < .5: parts.append(star(random.randint(4, 16)))
        n, E = complement(parts)
        if n > 40: continue
        c = counts(n, E)
        if n - c[2] > 12: continue
        kind, R = theorems(n, *c); tally[kind] += 1
        empty += kind == 0 and not R; late += bool(R) and R[0] > 0
    print(f"random pieces: 4m > h^2 {tally[1]} times, 4m = h^2 {tally[0]} times (R empty {empty}), 4m < h^2 {tally[-1]} times; "
          f"R starts after 0 in {late}; no failure")

    # the graph with 483153 vertices, from the counts given in OAMD-2026-0015
    q = 11; n, w, e, t = 3*q**5, 3, 3*q**7, q**8
    print("483153 vertices: the bound holds for r in 0..30 exactly when", [r for r in range(31) if sign(*joined(n, e, t, w, r)) >= 0])

    # the values of P in the examples
    P = lambda t: -20*t**4 - 10*t**3 + 1900*t*t + 7750*t + 7500
    assert P(5) > 0 and (P(11), P(12)) == (16520, -57900)
    P = lambda t: -4*t**4 + 194*t**3 + 352*t*t - 69938*t - 175692
    assert [P(29), P(30), P(37), P(38)] == [-5520, 40968, 48528, -20424]
    # Step 3: the order of g_1, g_2, g_3
    for h in range(1, 2000): assert F(-4*h, 3) < F(-h*(15*h + 16), 15*h + 12) < F(-(3*h + 4), 12) < 0

    # second proof: the turning number M(n) = L/S is strictly increasing and below h^2/4, exact arithmetic
    def M(n, h):
        al = 4*(h**5 + 2*h**3*n**3 - 3*h**3*n**2 - 5*h**3*n - 2*h**3 - 6*h**2*n**4 - 4*h**2*n**3 + 4*h**2*n**2 + 2*h**2*n + 4*n**6 + 12*n**5 + 12*n**4 + 4*n**3)
        be = 2*h*h*n*(n*n - 1)*(h**3 - 3*h*h*n - 3*h*n - 2*h + 2*n**3 + 6*n*n + 4*n)
        assert al > 0; return F(be, al)
    def B(n, h, m): return F(n - 2, 3)*(2*m - F(h*h*(2*n - h), n*(2*n*n - h*h))*(F(n*(n - 1), 2) - m))
    for h in range(1, 31):
        old = None
        for n in range(max(3, h + 1), 200):
            v = M(n, h); assert v < F(h*h, 4) and (old is None or v > old); old = v
            for m in (h, h*h//4, h*h//4 + 1): assert (B(n + 1, h, m) > B(n, h, m)) == (m > v)
    print("second proof: L/S increases and stays below h^2/4 for h = 1..30 and n < 200 (the proof is for all h, n)")
    print("all checks passed")
