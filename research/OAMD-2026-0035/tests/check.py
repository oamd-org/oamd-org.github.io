"""Exact check of the examples and of the small arithmetic step. Standard library only."""
from itertools import combinations

EXAMPLES = {
    6: "012 045 135 234",
    7: "034 056 135 146 236 245",
    8: "012 034 135 267 367 456 457",
    9: "012 034 156 278 357 368 458 467",
}

def berge(n, H):
    """Exhaustive search for a Hamiltonian Berge cycle."""
    def go(path, used):
        for i, e in enumerate(H):
            if i in used or path[-1] not in e:
                continue
            if len(path) == n:
                if path[0] in e:
                    return True
                continue
            if any(go(path + [w], used | {i}) for w in e if w not in path):
                return True
        return False
    return go([0], frozenset())

for n, text in EXAMPLES.items():
    H = [frozenset(map(int, e)) for e in text.split()]
    assert len(set(H)) == len(H) and all(len(e) == 3 and max(e) < n for e in H)
    adj = {(u, v) for e in H for u in e for v in e if u != v}
    d = [sum((u, v) in adj for v in range(n)) for u in range(n)]
    non = [(u, v) for u, v in combinations(range(n), 2) if (u, v) not in adj]
    least = min(d[u] + d[v] for u, v in non)
    assert least >= n + 1 and len(H) < n and not berge(n, H)
    print(f"n={n}: {len(H)} edges, shadow degrees {d}, {len(non)} non-adjacent pairs, "
          f"least sum {least}, required {n+1}, Hamiltonian Berge cycle: no")

# control: the search does find a cycle in the hypergraph of all triples on six vertices
assert berge(6, [frozenset(c) for c in combinations(range(6), 3)])
print("control: all triples on 6 vertices: Hamiltonian Berge cycle found")

# Section 5, Step 3: p(p-5)+r(r-4) <= 0 and p+r >= 9 leave only p=5, r=4
sols = [(p, r) for p in range(60) for r in range(60) if p + r >= 9 and p*(p-5) + r*(r-4) <= 0]
assert sols == [(5, 4)]
print("arithmetic step: solutions", sols)
