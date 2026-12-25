"""Exact checks for "Adding universal vertices preserves a triangle-density bound".

Only the Python standard library is used and every comparison is between integers or
fractions. Clique number, edges and triangles are recounted on each enlarged graph from
its adjacency lists; the invariance used in the proof is tested, never assumed.
Part 6 is the exception: its graph is too large, so its counts are taken from study
OAMD-2026-0015 and updated by formula.
Run: python3 check.py
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

# A graph is a tuple of bit masks: bit v of g[u] is set when u and v are adjacent.


def build(n, edges):
    g = [0] * n
    for u, v in edges:
        g[u] |= 1 << v
        g[v] |= 1 << u
    return tuple(g)


def add_universal(g, r=1):
    for _ in range(r):
        n = len(g)
        g = tuple(a | 1 << n for a in g) + ((1 << n) - 1,)
    return g


def clique_number(g):
    best = 0

    def grow(candidates, size):
        nonlocal best
        best = max(best, size)
        while candidates and size + candidates.bit_count() > best:
            v = candidates.bit_length() - 1
            candidates ^= 1 << v
            grow(candidates & g[v], size + 1)

    grow((1 << len(g)) - 1, 0)
    return best


def square_free(g):
    """No induced four-cycle: common neighbours of a nonadjacent pair form a clique."""
    for u, v in combinations(range(len(g)), 2):
        if not g[u] >> v & 1:
            common = g[u] & g[v]
            rest = common
            while rest:
                x = rest.bit_length() - 1
                rest ^= 1 << x
                if common & ~g[x] & ~(1 << x):
                    return False
    return True


def counts(g):
    """n, clique number, edges, triangles, h, missing edges m, weighted triple count b."""
    n = len(g)
    e = t = b = 0
    for u, v in combinations(range(n), 2):
        e += g[u] >> v & 1
    for u, v, w in combinations(range(n), 3):
        gaps = 3 - (g[u] >> v & 1) - (g[u] >> w & 1) - (g[v] >> w & 1)
        t += gaps == 0
        b += max(gaps - 1, 0)
    w = clique_number(g)
    return n, w, e, t, n - w, comb(n, 2) - e, b


def slack(c):
    """Right side minus left side of the bound, times a positive integer."""
    n, w, e, t = c[:4]
    return (3*n*n - w*w) * w * e * comb(n, 3) - n * (n*n + 2*n*w - w*w) * t * comb(n, 2)


def B(n, h, m):
    return Fraction(n - 2, 3) * (2*m - Fraction(h*h*(2*n - h), n*(2*n*n - h*h)) * (comb(n, 2) - m))


def formula2(n, h, m):
    x = Fraction(h, n)
    f = (2 - x) / (2 - x*x)
    return (1 - Fraction(2, n)) * ((4*m - h*h) * (2*n + h*x*f) + h*h*(h + 2*f))


def need(condition, what):
    if not condition:
        raise SystemExit("FAILED: " + what)


def key(g):
    """Canonical form: least edge list over orderings compatible with a vertex invariant."""
    n = len(g)
    deg = [a.bit_count() for a in g]
    nb = [[v for v in range(n) if g[u] >> v & 1] for u in range(n)]
    col = [(deg[u], tuple(sorted(deg[v] for v in nb[u])),
            sum((g[u] & g[v]).bit_count() for v in nb[u])) for u in range(n)]
    classes = [[u for u in range(n) if col[u] == c] for c in sorted(set(col))]
    best = None
    for parts in product(*(permutations(c) for c in classes)):
        order = [u for part in parts for u in part]
        code = 0
        for i in range(n):
            for j in range(i):
                code = code << 1 | (g[order[i]] >> order[j] & 1)
        if best is None or code < best:
            best = code
    return tuple(sorted(col)), best


def extensions(graphs):
    for g in graphs:
        n = len(g)
        for nb in range(1 << n):
            h = tuple(a | (nb >> i & 1) << n for i, a in enumerate(g)) + (nb,)
            if square_free(h):
                yield h


def examine(g, joins, stats, free):
    """All statements of the theorem for one graph."""
    c = counts(g)
    n, w, e, t, h, m, b = c
    s = slack(c)
    complete = h == 0
    if free:
        need(4*m >= h*(h + 2), "missing-edge lemma")
        stats["violations"] += s < 0
    if h:
        need((s >= 0) == (b <= B(n, h, m)) and (s > 0) == (b < B(n, h, m)), "threshold form")
        need(12*B(n, h, m) == formula2(n, h, m), "formula (3)")
    stats["equal"] += s == 0
    big = g
    for r in range(1, joins + 1):
        big = add_universal(big)
        d = counts(big)
        need(d[4:] == (h, m, b), "invariance of h, m, b")
        if free:
            need(square_free(big), "no induced four-cycle after the join")
        if s >= 0 and 4*m >= h*h:
            need(slack(d) > 0 or (complete and slack(d) == 0), "the bound after the join")
        if not complete and 4*m > h*h and 6*b <= (4*m - h*h) * (n + r - 2):
            need(slack(d) > 0, "explicit threshold")
    stats["graphs"] += 1


def main():
    print("1. Worked examples: path on three vertices, then one universal vertex")
    path = build(3, [(0, 1), (1, 2)])
    for name, g in (("path", path), ("with a universal vertex", add_universal(path))):
        n, w, e, t, h, m, b = counts(g)
        k, eps, tau = Fraction(w, n), Fraction(e, comb(n, 2)), Fraction(t, comb(n, 3))
        left, right = (1 + 2*k - k*k) * tau, (3 - k*k) * k * eps
        print(f"   {name}: n={n} omega={w} edges={e} triangles={t} h={h} m={m} b={b}")
        print(f"     kappa={k} eps={eps} tau={tau}  left={left} right={right}  B={B(n, h, m)}")
        need(left < right, "example")
    need((left, right) == (Fraction(31, 32), Fraction(195, 128)), "example values")
    print("   icosahedron, then one universal vertex")
    ico = build(12, [(0, i) for i in range(1, 6)] + [(11, i) for i in range(6, 11)]
                + [(1 + i, 1 + (i + 1) % 5) for i in range(5)]
                + [(6 + i, 6 + (i + 1) % 5) for i in range(5)]
                + [(1 + i, 6 + i) for i in range(5)] + [(1 + i, 6 + (i + 1) % 5) for i in range(5)])
    need(square_free(ico) and all(a.bit_count() == 5 for a in ico), "icosahedron")
    for g in (ico, add_universal(ico)):
        n, w, e, t, h, m, b = counts(g)
        k, eps, tau = Fraction(w, n), Fraction(e, comb(n, 2)), Fraction(t, comb(n, 3))
        left, right = (1 + 2*k - k*k) * tau, (3 - k*k) * k * eps
        print(f"   n={n} omega={w} edges={e} triangles={t} h={h} m={m} b={b}: "
              f"left={left} right={right}")
        need(left < right, "icosahedron bound")

    print("2. Every graph without an induced four-cycle, one per isomorphism class")
    level, least = [build(1, [])], {}
    for n in range(2, 9):
        level = list({key(g): g for g in extensions(level)}.values())
        if n >= 3:
            stats = dict(graphs=0, violations=0, equal=0)
            for g in level:
                examine(g, 4, stats, True)
                h, m = counts(g)[4:6]
                least[h] = min(m, least.get(h, m))
            print(f"   n={n}: {stats['graphs']} graphs, bound violated by {stats['violations']}, "
                  f"equality in {stats['equal']}")

    print("   least number m of missing edges for each h = n - omega, against floor((h+1)^2/4):")
    print("   " + "  ".join(f"h={h}: {m} >= {(h + 1)**2 // 4}" for h, m in sorted(least.items())))

    print("3. Every labelled graph on 3 to 6 vertices, induced four-cycles allowed")
    for n in range(3, 7):
        pairs = list(combinations(range(n), 2))
        stats = dict(graphs=0, violations=0, equal=0)
        for code in range(1 << len(pairs)):
            examine(build(n, [p for i, p in enumerate(pairs) if code >> i & 1]), 2, stats, False)
        print(f"   n={n}: {stats['graphs']} graphs")

    print("4. K_{2,2,2,2,2} joined with r universal vertices")
    g = build(10, [(u, v) for u, v in combinations(range(10), 2) if u // 2 != v // 2])
    need(not square_free(g), "K_{2,2,2,2,2} has an induced four-cycle")
    n, w, e, t, h, m, b = counts(g)
    print(f"   n={n} omega={w} edges={e} triangles={t} h={h} m={m} b={b}; 4m={4*m} < h^2={h*h}")
    signs = "".join("+" if slack(counts(add_universal(g, r))) >= 0 else "-" for r in range(31))
    print(f"   bound for r=0..30: {signs}")
    need(signs == "+" * 7 + "-" * 24, "holds exactly for r <= 6 in this range")
    cubic = [2*n**3 - 35*n*n + 25*n + 250 for n in range(10, 41)]
    need(all((c <= 0) == (s == "+") for c, s in zip(cubic, signs)), "cubic form")
    need((cubic[0], cubic[6], cubic[7]) == (-1000, -118, 386), "cubic values")
    n, w, e, t = counts(add_universal(g, 7))[:4]
    k, eps, tau = Fraction(w, n), Fraction(e, comb(n, 2)), Fraction(t, comb(n, 3))
    print(f"   r=7: n={n} omega={w} edges={e} triangles={t}: "
          f"left={(1 + 2*k - k*k) * tau} right={(3 - k*k) * k * eps}")

    print("5. Seeded local search for a violation without induced four-cycles, n = 8 to 13")
    rng = Random(20261225)
    seen = 0
    for n in range(8, 14):
        least = None
        for _ in range(6):
            g, score = build(n, []), None
            for _ in range(300):
                u, v = rng.sample(range(n), 2)
                new = list(g)
                new[u] ^= 1 << v
                new[v] ^= 1 << u
                new = tuple(new)
                if not square_free(new):
                    continue
                c = counts(new)
                seen += 1
                s = slack(c)
                need(s >= 0, "a violating graph was found (not an error in the theorem)")
                if c[4] == 0 or c[2] == 0:
                    g, score = new, None
                    continue
                value = Fraction(s, n**3 * comb(n, 2) * comb(n, 3))
                least = value if least is None else min(least, value)
                if score is None or value <= score or rng.random() < 0.3:
                    g, score = new, value
        print(f"   n={n}: least slack of the bound seen {float(least):.5f}")
    print(f"   {seen} graphs inspected, no violation")

    print("6. A violating graph without induced four-cycles, counts from study OAMD-2026-0015")
    n, w, e, t = 3 * 11**5, 3, 3 * 11**7, 11**8
    h, m = n - w, comb(n, 2) - e
    b = t + m*(n - 2) - comb(n, 3)
    # counts after adding r universal vertices, from the counts above
    after = [slack((n + r, w + r, e + r*n + comb(r, 2),
                    t + r*e + comb(r, 2)*n + comb(r, 3))) for r in range(41)]
    least = next(r for r in range(41) if after[r] > 0)
    need(least == 10 and all((s > 0) == (r >= 10) and s != 0 for r, s in enumerate(after)), "repair")
    need(B(n + 9, h, m) < b < B(n + 10, h, m), "repair, threshold form")
    enough = -(-6*b // (4*m - h*h)) - n + 2
    print(f"   n={n} omega={w} edges={e} triangles={t} b={b} 4m-h^2={4*m - h*h}")
    print(f"   bound fails for r <= {least - 1}, holds strictly from r = {least}; "
          f"Theorem 2, Part 3 guarantees r >= {enough}")

    print("7. Control: the false strengthening 4m >= h(h+4) must fail on the path")
    n, w, e, t, h, m, b = counts(path)
    need(4*m < h*(h + 4), "control")
    print("   it fails, as it should")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
