"""Numerical checks for "Laplacian energy of a tree from a connected core".

Floating-point evidence only (numpy, tolerance 1e-9). It does not replace the proof.
Run:  python check.py   (well under a minute)
"""
import math
import os
import random

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")   # small matrices: extra threads only slow it down
import numpy as np

PHI = (math.sqrt(5) - 1) / 2          # 0.618...
C0 = (1 + math.sqrt(5)) / 4           # 0.809... = (1 + PHI)/2
TOL = 1e-9


def degrees(n, edges):
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    return deg


def adjacency(n, edges):
    a = np.zeros((n, n))
    for x, y in edges:
        a[x, y] = a[y, x] = 1
    return a


def half_energy(n, edges):
    a = adjacency(n, edges)
    mu = np.linalg.eigvalsh(np.diag(a.sum(1)) - a)
    return abs(mu - 2 * len(edges) / n).sum() / 2


def nbr_masks(n, edges):
    nb = [0] * n
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    return nb


def spread(nb, s):
    out, x = s, s
    while x:
        low = x & -x
        out |= nb[low.bit_length() - 1]
        x ^= low
    return out


def core_data(n, edges, nb, core):
    """(t, k, p) for a valid core given as a bit mask, or None if it is not valid."""
    t = bin(core).count("1")
    if sum(core >> a & core >> b & 1 for a, b in edges) != t - 1:
        return None                    # not connected (a forest with t-1 edges is a tree)
    one = spread(nb, core)
    if spread(nb, one) != (1 << n) - 1:
        return None                    # some vertex is farther than two
    layer1, layer2 = one & ~core, ((1 << n) - 1) & ~one
    k = sum(1 for v in range(n) if layer1 >> v & 1 and nb[v] & layer2)
    return t, k, n - t - k


def bounds(n, t, k, p):
    d = 2 - 2 / n
    return (p * (d - 1) + PHI * k + 1 - PHI,          # Theorem 1, first bound
            (C0 - 1 / n) * (n - t) + 1 - PHI,         # Theorem 1, second bound
            (C0 - 1 / n) * (n - t))                   # weak form


def canon(n, edges):
    """Canonical string of a free tree, rooted at its centre(s)."""
    nb = [[] for _ in range(n)]
    for a, b in edges:
        nb[a].append(b)
        nb[b].append(a)
    deg, left, layer = [len(x) for x in nb], n, [v for v in range(n) if len(nb[v]) <= 1]
    while left > 2:
        left -= len(layer)
        nxt = []
        for v in layer:
            for w in nb[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt

    def code(v, up):
        return "(" + "".join(sorted(code(w, v) for w in nb[v] if w != up)) + ")"
    return max(code(v, -1) for v in layer)


def all_trees(nmax):
    level = {"()": []}
    yield 1, [[]]
    for n in range(2, nmax + 1):
        new = {}
        for edges in level.values():
            for v in range(n - 1):
                e = edges + [(v, n - 1)]
                new.setdefault(canon(n, e), e)
        level = new
        yield n, list(level.values())


def pruned(n, edges, nb):
    """Remove all leaves, then all leaves of what remains (None if nothing would be left)."""
    s = (1 << n) - 1
    for _ in range(2):
        s = sum(1 << v for v in range(n) if s >> v & 1 and bin(nb[v] & s).count("1") >= 2)
        if s == 0:
            return None
    return s


def leaf_form(n, edges):
    """Right side of (5), and l' = leaves of the tree left after removing all leaves."""
    deg = degrees(n, edges)
    left = [0] * n
    for a, b in edges:
        if deg[a] > 1 and deg[b] > 1:
            left[a] += 1
            left[b] += 1
    second = left.count(1)
    return (1 - 2 / n) * deg.count(1) + 1 + PHI * (second - 1), second


def sum_bound(n, edges, nb):
    """Right side of (6): (1-2/n)(l+s)+1, with s a maximum independent set in a forest."""
    deg = degrees(n, edges)
    free = sum(1 << v for v in range(n) if deg[v] > 1 and all(deg[u] > 1 for u in range(n) if nb[v] >> u & 1))
    s = 0
    while free:                        # take a vertex with at most one free neighbour, drop that neighbour
        v = next(v for v in range(n) if free >> v & 1 and bin(nb[v] & free).count("1") <= 1)
        free &= ~(nb[v] | 1 << v)
        s += 1
    return (1 - 2 / n) * (deg.count(1) + s) + 1


def compare(nmax, full):
    print(f"\n6. (5) against the bound (6) from sums of eigenvalues, trees of diameter at least 4, n <= {nmax}")
    five = six = 0
    for n, trees in all_trees(nmax):
        for edges in trees:
            if n < 3:
                continue
            nb, h = nbr_masks(n, edges), half_energy(n, edges)
            b6 = sum_bound(n, edges, nb)
            assert b6 <= h + TOL
            if n <= full:              # best vertex set U in the published inequality, by brute force
                deg, best = degrees(n, edges), -math.inf
                for u in range((1 << n) - 1):
                    inside = sum(1 for a, b in edges if u >> a & 1 and u >> b & 1)
                    size = bin(u).count("1")
                    total = sum(deg[v] for v in range(n) if u >> v & 1)
                    best = max(best, total + size - inside - size * (2 - 2 / n))
                assert abs(best - b6) < 1e-7
            if diameter(n, nb) >= 4:
                b5 = leaf_form(n, edges)[0]
                assert abs(b5 - b6) > 1e-7 and b5 <= h + TOL
                five, six = five + (b5 > b6), six + (b6 > b5)
    print(f"   {five + six} trees: (5) is stronger for {five}, (6) for {six}")
    print(f"   (6) equals the best choice of U in the published inequality for all trees with 3 <= n <= {full}")


def diameter(n, nb):
    best = 0
    for v in range(n):
        s, r = 1 << v, 0
        while s != (1 << n) - 1:
            s, r = spread(nb, s), r + 1
        best = max(best, r)
    return best


def exhaustive(nmax):
    print("1. Every tree and every valid core")
    print("   n  trees  pairs   min(H-B1)  min(H-B2)  min(H-weak)")
    low5, total = math.inf, 0
    for n, trees in all_trees(nmax):
        pairs, slack, deep = 0, [math.inf] * 3, 0
        for edges in trees:
            h, nb = half_energy(n, edges), nbr_masks(n, edges)
            if diameter(n, nb) >= 4:
                b5, second = leaf_form(n, edges)
                assert second >= 2 and h > b5 - TOL
                deep, low5 = deep + 1, min(low5, h - b5)
            for core in range(1, 1 << n):
                data = core_data(n, edges, nb, core)
                if data is None:
                    continue
                t, k, p = data
                assert k <= p
                pairs += 1
                slack = [min(s, h - b) for s, b in zip(slack, bounds(n, t, k, p))]
        if n >= 2:
            assert min(slack) > -TOL
        assert slack[2] > -TOL
        note = "   (B1, B2 fail at n = 1, as stated)" if n == 1 else ""
        print(f"  {n:2d} {len(trees):6d} {pairs:6d}   " + "   ".join(f"{s:8.4f}" for s in slack) + note)
        total += deep
    print(f"   (5) holds for all {total} trees of diameter at least 4; smallest H - B5: {low5:.4f}")


def random_tree(n, rng, short=False):
    """Random recursive tree, or (short) a random small core with depth-two branches."""
    if not short:
        return [(rng.randrange(v), v) for v in range(1, n)]
    t = rng.randint(1, max(1, n // 6))
    edges = [(rng.randrange(v), v) for v in range(1, t)]
    parents = []
    for v in range(t, n):
        if parents and rng.random() < 0.5:
            edges.append((rng.choice(parents), v))
        else:
            edges.append((rng.randrange(t), v))
            parents.append(v)
    return edges


def randomized(count, rng):
    print("\n2. Random trees, 6 <= n <= 90")
    low, gain, done = [math.inf] * 3, 0, 0
    for i in range(count):
        n = rng.randint(6, 90)
        edges = random_tree(n, rng, short=i % 2 == 0)
        nb, h = nbr_masks(n, edges), half_energy(n, edges)
        core = pruned(n, edges, nb)
        if core is None:
            continue
        t, k, p = core_data(n, edges, nb, core)
        deg = degrees(n, edges)
        leaves = deg.count(1)
        b = bounds(n, t, k, p)
        assert p == leaves             # the pruned core contains no leaf
        known = 1 + sum(abs(x - (2 - 2 / n)) for x in deg) / 2
        assert abs(known - (1 + (1 - 2 / n) * leaves)) < 1e-7
        if diameter(n, nb) >= 4:
            assert abs(b[0] - leaf_form(n, edges)[0]) < 1e-7      # (4) with this core is (5)
        assert abs(b[0] - known - PHI * (k - 1)) < 1e-7      # Corollary 3: exact gain
        gain = max(gain, b[0] - known)
        # grow the core at random, and test a second valid core as well
        for _ in range(rng.randint(1, 5)):
            rim = [v for v in range(n) if not core >> v & 1 and nb[v] & core]
            if rim:
                core |= 1 << rng.choice(rim)
        for bb in (b, bounds(n, *core_data(n, edges, nb, core))):
            low = [min(s, h - x) for s, x in zip(low, bb)]
        done += 1
    assert min(low) > -TOL
    print(f"   {done} trees, two cores each; smallest slack B1 {low[0]:.4f}, B2 {low[1]:.4f}")
    print(f"   largest gain over the degree bound: {gain:.3f}")


def spider(m):
    return [(0, i) for i in range(1, m + 1)] + [(i, i + m) for i in range(1, m + 1)]


def sharp():
    print("\n3. Subdivided stars: H - B1 = d - a_minus, between 0 and 1/(m-1)")
    for m in (3, 5, 10, 30, 100, 300):
        n = 2 * m + 1
        h, b = half_energy(n, spider(m)), bounds(n, 1, m, m)
        alpha = (m + 3 - math.sqrt((m - 1) ** 2 + 4)) / 2
        gap = h - b[0]
        assert abs(b[0] - b[1]) < 1e-8 and abs(gap - (2 - 2 / n - alpha)) < 1e-7
        assert 0 < gap < 1 / (m - 1)
        print(f"   m={m:3d} n={n:3d}  H={h:9.4f}  gap={gap:.6f}  H/(n-t)={h/(n-1):.5f}")


def path(n):
    return [(i, i + 1) for i in range(n - 1)]


def path_corollary(count, rng):
    print("\n4. Corollary 4: core of at most n/6 vertices and n >= 39 gives LE(T) >= LE(P_n)")
    for n in range(2, 400):
        assert half_energy(n, path(n)) <= 1 + 2 * n / math.pi + TOL
    assert all((C0 - 1 / n) * 5 * n / 6 + 1 - PHI >= 1 + 2 * n / math.pi for n in range(39, 5000))
    assert not (C0 - 1 / 38) * 5 * 38 / 6 + 1 - PHI >= 1 + 2 * 38 / math.pi
    low, many = math.inf, 0
    for _ in range(count):
        n = rng.randint(39, 100)
        edges = random_tree(n, rng, short=True)
        low = min(low, half_energy(n, edges) - half_energy(n, path(n)))
        s = sum(d > 1 for d in degrees(n, edges))
        many += s > 9 * n / 25 - 2
    assert low > 0
    print(f"   {count} random trees, smallest H(T)-H(P_n) = {low:.3f}")
    print(f"   {many} of them have more than 9n/25-2 internal vertices")


def table():
    print("\n5. Lower bounds for H = LE/2 on sample trees")
    print("   degree = 1 + sum|d_i-d|/2 (Das-Mojallal), energy = E(T)/2 (So et al.),")
    print("   (6) = bound from sums of eigenvalues (Abiad et al., Brouwer-Haemers),")
    print("   path = H(P_n) (conjectured minimum), new = Theorem 1 with the best core")
    broom = path(20) + [(19, v) for v in range(20, 30)]
    three = [(0, i) for i in range(1, 8)] + [(i, 7 + 3 * (i - 1) + j) for i in range(1, 8) for j in (1, 2, 3)]
    hairy = path(5) + [(i % 5, 5 + i) for i in range(20)] + [(5 + i, 25 + i) for i in range(20)]
    cater = path(10) + [(i, 10 + 2 * i + j) for i in range(10) for j in (0, 1)]
    rows = [("star K_{1,19}", 20, [(0, i) for i in range(1, 20)]), ("path P_30", 30, path(30)),
            ("subdivided star, 15 arms", 31, spider(15)), ("subdivided star, 50 arms", 101, spider(50)),
            ("path of 5 with 20 two-edge arms", 45, hairy), ("7 branches with 3 leaves", 29, three),
            ("caterpillar, 10 + 20 leaves", 30, cater), ("broom, path 20 + 10 leaves", 30, broom)]
    print(f"   {'tree':33s}{'H':>9s}{'new':>9s}{'degree':>9s}{'(6)':>9s}{'energy':>9s}{'path':>9s}")
    for name, n, edges in rows:
        assert len(edges) == n - 1
        nb, h = nbr_masks(n, edges), half_energy(n, edges)
        core = pruned(n, edges, nb)
        if core is None:               # star: the centre is a core
            core = 1
        new = bounds(n, *core_data(n, edges, nb, core))[0]
        deg = 1 + sum(abs(x - (2 - 2 / n)) for x in degrees(n, edges)) / 2
        en = abs(np.linalg.eigvalsh(adjacency(n, edges))).sum() / 2
        six = sum_bound(n, edges, nb)
        assert max(new, deg, six, en) <= h + TOL
        print(f"   {name:33s}{h:9.3f}{new:9.3f}{deg:9.3f}{six:9.3f}{en:9.3f}{half_energy(n, path(n)):9.3f}")


if __name__ == "__main__":
    rng = random.Random(2026)
    exhaustive(11)
    randomized(4000, rng)
    sharp()
    path_corollary(1500, rng)
    table()
    compare(14, 9)
    print("\nAll assertions passed.")
