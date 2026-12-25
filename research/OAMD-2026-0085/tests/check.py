"""Exact checks for the uniform oddtown question. Python standard library only.

1. The families of Theorem B: number of sets, sizes, number of odd pairs (pairs of sets with odd intersection).
2. The family of O'Neill with five odd pairs.
3. The least number of odd pairs of n+1 sets of size k on n points, for a few small n, by exhaustive search.
"""
from itertools import combinations


def odd_pairs(family):
    return sum(len(a & b) % 2 for a, b in combinations(family, 2))


def report(name, n, family, k):
    assert len(set(family)) == len(family) and {len(a) for a in family} == {k}
    assert len(frozenset().union(*family)) <= n
    print(f"{name}: k={k} n={n} sets={len(family)} odd pairs={odd_pairs(family)}")


def theorem_b(t):
    d = [("D", i) for i in range(4)]
    y = [("y", 0)]
    a1, a2 = ([(x, i) for i in range(2 * t)] for x in ("A1", "A2"))
    b1 = [("B1", i) for i in range(2 * t + 1)]
    b2 = [("B2", i) for i in range(2 * t - 1)]
    family = [frozenset(list(p) + a1 + b1) for p in combinations(d, 2)]
    family += [frozenset(d + a1 + a2) - {a} for a in a2]
    family += [frozenset(y + [a] + a2 + b1) for a in a1]
    family += [frozenset(d + b1 + b2) - {b} for b in b1]
    family += [frozenset(d + y + a1 + b2) - {b} for b in b2]
    return len(d + y + a1 + a2 + b1 + b2), family


def oneill(k):
    p, q = [(0, i) for i in range(k + 1)], [(1, i) for i in range(k + 1)]
    family = [frozenset(s) for block in (p, q) for s in combinations(block, k)]
    return 2 * k + 2, family + [frozenset(p[: k - 2] + q[:2])]


def least(n, k):
    """Least number of odd pairs among all families of n+1 sets of size k (first set fixed by symmetry)."""
    sets = [sum(1 << i for i in c) for c in combinations(range(n), k)]
    odd = [[(a & b).bit_count() & 1 for b in sets] for a in sets]
    size = n + 1

    def search(limit):
        def go(chosen, total, rest, count):
            if chosen == size:
                return True
            if len(rest) < size - chosen:
                return False
            for j, v in enumerate(rest):
                new = total + count[v]
                if new > limit:
                    continue
                row = odd[v]
                later = [w for w in rest[j + 1:] if new + count[w] + row[w] <= limit]
                if go(chosen + 1, new, later, [c + r for c, r in zip(count, row)]):
                    return True
            return False
        return go(1, 0, list(range(1, len(sets))), odd[0])

    limit = 0
    while not search(limit):
        limit += 1
    return limit


report("six triples", 5, [frozenset(p + (4,)) for p in combinations(range(4), 2)], 3)
for t in range(1, 9):
    n, family = theorem_b(t)
    assert n == 8 * t + 5 and len(family) == n + 1 and odd_pairs(family) == 3
    report("Theorem B", n, family, 4 * t + 3)
for k in range(5, 22, 2):
    n, family = oneill(k)
    assert len(family) == n + 1 and odd_pairs(family) == 5
    report("O'Neill", n, family, k)
singles = [frozenset([i]) for i in range(5)] + [frozenset(range(5))]
print("five singletons and the whole set: n=5 sets=6 odd pairs=" + str(odd_pairs(singles)))
for n, k in ((5, 3), (6, 3), (7, 3), (7, 5)):
    print(f"exhaustive: k={k} n={n} sets={n + 1} least number of odd pairs={least(n, k)}")
