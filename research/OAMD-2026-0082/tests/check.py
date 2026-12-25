#!/usr/bin/env python3
"""Numerical test of the inequalities of Theorem 2, which contain those of Theorem 1, and exact check of the examples. Standard library only, a few seconds.

Random functions in S*(alpha): f(z)/z = prod (1 - x_j z)^(-lam m_j), lam = 2 - 2 alpha, |x_j| = 1, sum m_j = 1.
Random functions in K(alpha): integrate zf' in S*(alpha), that is, divide the n-th coefficient by n."""
import cmath
import random
from fractions import Fraction as Q


def coefficients(lam, m, x, count):
    """a_1, ..., a_count from n g_n = lam * sum_k s_k g_(n-k), s_k = sum_j m_j x_j^k."""
    g = [1]
    s = [0] + [sum(a * b**k for a, b in zip(m, x)) for k in range(1, count)]
    for n in range(1, count):
        g.append(lam * sum(s[k] * g[n - k] for k in range(1, n + 1)) / n)
    return g


def det(a):
    """Determinant of the Hermitian Toeplitz matrix with first row a, by elimination."""
    q, d = len(a), 1
    t = [[a[k - j] if k >= j else a[j - k].conjugate() for k in range(q)] for j in range(q)]
    for c in range(q):
        p = max(range(c, q), key=lambda r: abs(t[r][c]))
        if t[p][c] == 0:
            return 0
        if p != c:
            t[p], t[c] = t[c], t[p]
            d = -d
        d *= t[c][c]
        for r in range(c + 1, q):
            f = t[r][c] / t[c][c]
            for k in range(c, q):
                t[r][k] -= f * t[c][k]
    return d


# exact examples
for t in (Q(0), Q(1, 2), Q(2, 3), Q(1)):
    for q in range(2, 8):
        assert det([t**n for n in range(q)]) == (1 - t * t) ** (q - 1)
assert det([Q(1), Q(1, 2), Q(1, 3)]) == Q(5, 9)
assert det([Q(1), Q(2)]) == -3 and det([Q(1), Q(2), Q(3)]) == 8
for lam in (Q(1, 3), Q(1, 2), Q(3, 4), Q(1)):
    s = coefficients(lam, [Q(1)], [Q(1)], 3)
    assert det(s) == (1 - lam) ** 2 * (2 + lam) * (2 + 3 * lam) / 4
print("examples: exact, as stated")

# random test of the inequalities
random.seed(82)
for name in ("S*(alpha), 1/2 <= alpha < 1", "K(alpha), 0 <= alpha < 1"):
    convex = name[0] == "K"
    low, high, runs = 9.0, -9.0, 3000
    for i in range(runs):
        start = 0.0 if convex else 0.5
        alpha = start if i % 4 == 0 else random.uniform(start, 1)
        lam, size, c = 2 - 2 * alpha, random.randint(1, 5), random.choice((0.1, 1))
        m = [random.gammavariate(c, 1) + 1e-9 for _ in range(size)]
        m = [v / sum(m) for v in m]
        centre, width = random.uniform(0, 6.283), random.choice((0.1, 1, 3))
        x = [cmath.exp(1j * (centre + random.gauss(0, width))) for _ in m]
        f, e = coefficients(lam, m, x, 7), coefficients(lam, [1.0], [1.0], 7)
        if convex:
            f, e = ([a / n for n, a in enumerate(v, 1)] for v in (f, e))
        for q in range(2, 8):
            value = complex(det(f[:q])).real
            low, high = min(low, value - complex(det(e[:q])).real), max(high, value)
    assert low > -1e-12 and high < 1 + 1e-12
    print(f"{name}: {runs} functions, q = 2..7, no violation (tolerance 1e-12)")
