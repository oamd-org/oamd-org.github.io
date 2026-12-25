"""Runs bounds.c for all connected graphs H with at most four vertices (l up to 5) and with five vertices (l = 5).

Needs a C compiler (cc). It prints the cases in which one of the two bounds is smaller than kn.
"""
import subprocess
import sys
import tempfile
from itertools import combinations, permutations
from pathlib import Path


def connected(n, E):
    seen, new = {0}, {0}
    while new:
        new = {y for a, b in E for x, y in ((a, b), (b, a)) if x in new} - seen
        seen |= new
    return len(seen) == n


def graphs(n):
    """One connected graph for each isomorphism class on n vertices."""
    out = []
    seen = set()
    for r in range(n - 1, n * (n - 1) // 2 + 1):
        for E in combinations(combinations(range(n), 2), r):
            if connected(n, E):
                key = min(tuple(sorted(tuple(sorted((q[a], q[b]))) for a, b in E)) for q in permutations(range(n)))
                if key not in seen:
                    seen.add(key)
                    out.append(key)
    return out


with tempfile.TemporaryDirectory() as tmp:
    prog = str(Path(tmp) / "bounds")
    subprocess.run(["cc", "-O2", "-o", prog, str(Path(__file__).with_name("bounds.c"))], check=True)
    total = counting = pathwidth = 0
    for n in range(1, 6):
        G = graphs(n)
        print(f"n={n}: {len(G)} connected graphs", flush=True)
        for l in range(max(n, 2), 6):
            for E in G:
                text = subprocess.run([prog, str(n), str(l)] + [str(x) for e in E for x in e],
                                      check=True, capture_output=True, text=True).stdout
                for line in text.splitlines():
                    v = dict(w.split("=") for w in line.split() if "=" in w)
                    c, p, kn = int(v["counting"]), int(v["pathwidth"]), int(v["kn"])
                    assert c <= p <= kn == int(v["k"]) * n
                    total += 1
                    counting += c == kn
                    pathwidth += p == kn
                    if c < kn:
                        print("  edges", " ".join(f"{a}{b}" for a, b in E), f"l={l} k={v['k']}: counting {c}, pathwidth {p}, kn {kn}")
    print(f"{total} cases: counting gives kn in {counting}, pathwidth in {pathwidth}")
