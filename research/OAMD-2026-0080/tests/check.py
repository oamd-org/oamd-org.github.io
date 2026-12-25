#!/usr/bin/env python3
"""Checks of the worked examples of Section 3 and of the inequalities of Steps 2 to 4. Finite tests, not a proof."""
from fractions import Fraction as F
import math, random

def arith(v): return sum(v) / len(v)
def harm(v): return len(v) / sum(1 / x for x in v)
def geo(v): return math.exp(math.fsum(map(math.log, v)) / len(v))
def f(x): return math.log(x) if x <= 1 else x - 1          # the source's Example 3.4
def finv(y): return math.exp(y) if y <= 0 else y + 1
def mixed(v): return finv(math.fsum(map(f, v)) / len(v))
def total(M, v): return sum(M(v[:n]) for n in range(1, len(v) + 1))

# Section 3, exact arithmetic
b = [F(4), F(2), F(1)]
d = [x for x in b for _ in range(2)]
print("b =", *b, " means:", *[arith(b[:n]) for n in (1, 2, 3)], " total:", total(arith, b))
print("d =", *d, " means:", *[arith(d[:n]) for n in range(1, 7)], " total:", total(arith, d))
assert total(arith, b) == F(28, 3) and total(arith, d) == F(289, 15) and total(arith, d) >= 2 * total(arith, b)

# Section 3: p terms 1/p give a total of at least H_N over the first pN means (tail left out)
for p, N in ((1, 10), (10, 100), (100, 100)):
    t = sum(F(min(n, p), p * n) for n in range(1, p * N + 1))
    H = sum(F(1, m) for m in range(1, N + 1))
    print(f"p = {p}, N = {N}: total {float(t):.4f}, H_N = {float(H):.4f}")
    assert t >= H

# Example 3.4 of the source: N^2/n^2, n <= N, ratio of the totals to the sum of the sequence
for N in (10, 100, 1000):
    a = [N * N / n**2 for n in range(1, N + 1)]
    s = 0.0; tot = 0.0
    for n, x in enumerate(a, 1):
        s += f(x); tot += finv(s / n)
    print(f"Example 3.4, N = {N}: total of the first N means / (N^2 pi^2/6) = {tot / (N * N * math.pi**2 / 6):.3f}")

# Steps 2 to 4 on random decreasing sequences
random.seed(80); cases = 0
for M, exact in ((arith, True), (harm, True), (geo, False), (mixed, False)):
    tol = 0 if exact else 1e-9
    for _ in range(150):
        N = random.randint(1, 7); p = random.randint(1, 5); L = random.randint(1, 5)
        a = [F(random.randint(1, 60), 20) for _ in range(N)]
        if not exact: a = [float(x) for x in a]
        b = sorted(a, reverse=True)
        for n in range(1, N + 1): assert M(a[:n]) <= M(b[:n]) + tol                        # Step 4
        longer = b + [b[-1] / 2**(j + 1) for j in range((N * p + 1) * L)]                   # with the tail
        d = [longer[i // p] for i in range((N * p + 1) * L)]
        assert total(M, d[:p * N]) >= p * total(M, b) - tol                                # Step 2
        c = [d[i * L] for i in range(N * p)]
        assert L * total(M, c) >= total(M, d[:p * N]) - L * d[0] - tol                      # Step 3
        assert L * sum(c) <= L * b[0] + p * sum(longer) + tol                              # Step 3, first inequality
        cases += 1
print("random cases passed:", cases)
