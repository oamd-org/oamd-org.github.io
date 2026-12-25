"""Independent brute-force checks. Standard library only. Vertex sets are bit masks.

Part 1 tests every cut of the ten-vertex hypergraph.
Part 2 tests the statement about 1-bridges and plateau partitions on the same example.
Part 3 tests every vertex set of the general construction for r = 4, 5, 6 and 1 <= k <= r-2.
Part 4 builds saturated hosts greedily and tests whether they are connected.
"""
import random
from itertools import combinations


def mask(vertices):
    return sum(1 << v for v in vertices)


def show(m):
    return "{" + ",".join(str(v) for v in range(m.bit_length()) if m >> v & 1) + "}"


def size(m):
    return m.bit_count()


# ---------------------------------------------------------------- part 1
print("1. The ten-vertex hypergraph")
LEFT, RIGHT, LINK = mask(range(5)), mask(range(5, 10)), mask([0, 1, 5, 6])
TEN = [mask(c) for c in combinations(range(5), 4)]
TEN += [mask(c) for c in combinations(range(5, 10), 4)] + [LINK]
FULL = mask(range(10))
assert len(set(TEN)) == 11 and all(size(e) == 4 for e in TEN)
print("   edges:", len(TEN), "- all of size 4")


def crossing(edges, cut):
    return [e for e in edges if e & cut and e & ~cut]


# Each cut is counted once: keep the side that contains vertex 0.
cuts = [u for u in range(1, FULL) if u & 1]
counts = {u: crossing(TEN, u) for u in cuts}
assert len(cuts) == 2 ** 9 - 1
assert all(counts.values())
print("   nontrivial cuts:", len(cuts), "- each crossed by at least one edge, so connected")
single = [u for u in cuts if len(counts[u]) == 1]
assert single == [LEFT] and counts[LEFT] == [LINK]
print("   cuts crossed by exactly one edge:", len(single))
print("   that cut:", show(LEFT), "|", show(RIGHT), " crossing edge:", show(LINK))
split = (size(LINK & LEFT), size(LINK & RIGHT))
assert split == (2, 2)
print("   split of that edge:", split)
print("   least number of crossing edges over all other cuts:",
      min(len(counts[u]) for u in cuts if u != LEFT))

# ---------------------------------------------------------------- part 2
print("2. The 1-bridges and their plateau partitions")


def components(edges, n):
    parts = [1 << v for v in range(n)]
    for e in edges:
        hit = [p for p in parts if p & e]
        parts = [p for p in parts if not p & e] + [sum(hit)]
    return parts


def groupings(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for g in groupings(rest):
        yield [first] + g
        for i in range(len(g)):
            yield g[:i] + [g[i] | first] + g[i + 1:]


bridges = sorted({c[0] for c in counts.values() if len(c) == 1})
assert bridges == [LINK]
for e in bridges:
    parts = components([g for g in TEN if g != e], 10)
    found = set()
    for g in groupings(parts):
        sizes = [size(p & e) for p in g]
        if len(g) > 1:
            found.add(tuple(sorted(sizes, reverse=True)))
    print("   1-bridge", show(e), " components after deletion:", [show(p) for p in parts])
    print("   all nontrivial plateau partitions:", sorted(found))
    assert found == {(2, 2)}
print("   a partition with smallest part 1 occurs:", any(min(p) == 1 for p in found))

# ---------------------------------------------------------------- part 3
print("3. The general construction")
for r in (4, 5, 6):
    n = 2 * r + 2
    first = mask(range(r + 1))
    for k in range(1, r - 1):
        m = max(k, 2)
        link = mask(range(m)) | mask(range(r + 1, r + 1 + r - m))
        edges = [e for e in map(mask, combinations(range(n), r))
                 if size(e & first) == r or size(e & first) < k or e == link]
        connected = len(components(edges, n)) == 1
        type_k = [e for e in edges if k <= size(e & first) <= r - 1]
        bad = single_cuts = 0
        for a in range(1 << n):
            hit = None
            for e in edges:
                if k <= (e & a).bit_count() < r:
                    if hit is not None:
                        break
                    hit = e
            else:
                if hit is not None:
                    single_cuts += 1
                    bad += size(hit & a) == r - 1
        assert connected and type_k == [link] and bad == 0
        if (r, k) == (4, 1):
            assert sorted(edges) == sorted(TEN)
        print(f"   r={r} k={k}: {n} vertices, {len(edges)} edges, connected, bridge splits "
              f"{m}-{r - m}, sets with one relevant edge: {single_cuts}, "
              f"with r-1 vertices inside: {bad}")

# ---------------------------------------------------------------- part 4
print("4. Saturated hosts of the ten-vertex hypergraph")


def blocks(edges, n):
    have = set(edges)
    return [b for b in map(mask, combinations(range(n), 5))
            if all((b & ~(1 << v)) in have for v in range(n) if b >> v & 1)]


def contains_ten(edges, n):
    full = blocks(edges, n)
    return any(not a & b and any(size(e & a) == 2 == size(e & b) for e in edges)
               for a, b in combinations(full, 2))


two = [e for e in TEN if e != LINK]
missing = [e for e in map(mask, combinations(range(10), 4)) if e not in two]
tally = {}
for e in missing:
    key = tuple(sorted((size(e & LEFT), size(e & RIGHT)), reverse=True))
    tally.setdefault(key, []).append(contains_ten(two + [e], 10))
for key, results in sorted(tally.items()):
    print(f"   two disjoint complete blocks of five, new edge of type {key}: "
          f"{sum(results)} of {len(results)} create a copy")
assert all(tally[(2, 2)]) and not any(tally[(3, 1)])

rng = random.Random(10)
for name, start, n, runs in (("nothing", [], 10, 6), ("two blocks of five", two, 10, 6),
                             ("two blocks of five", two, 11, 3)):
    ok = 0
    for _ in range(runs):
        host = list(start)
        todo = [e for e in map(mask, combinations(range(n), 4)) if e not in host]
        rng.shuffle(todo)
        for e in todo:
            if not contains_ten(host + [e], n):
                host.append(e)
        left = [e for e in todo if e not in host]
        assert not contains_ten(host, n)
        assert all(contains_ten(host + [e], n) for e in left)
        ok += len(components(host, n)) == 1
    print(f"   greedy hosts on {n} vertices starting from {name}: {ok} of {runs} connected")
    assert ok == runs
print("all checks passed")
