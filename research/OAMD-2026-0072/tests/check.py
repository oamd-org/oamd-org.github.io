"""Numerical checks. Standard library only; it does not use the Lean files.

Part 1 prints the table of Section 2 and checks the comparison of H(p,q) with k(q).
Part 2 evaluates the worked example of Section 3.
Part 3 tests Lemmas A and B on random numbers.
Part 4 searches for pairs of vectors in complex l_p^2 that beat Theorem 1.
Part 5 evaluates the pairs with roots of unity of Proposition 2(ii).
Part 6 checks Corollaries 3 and 4 on examples.
"""
import cmath
import random
from math import cos, pi

random.seed(72)
M = 20000
C = [cos(2 * pi * (j + 0.5) / M) for j in range(M)]


def h_val(p, q):
    return 2 ** (-q / p) * sum(((1 + c) ** (p / 2) + (1 - c) ** (p / 2)) ** (q / p) for c in C) / M


def k_val(q):
    return sum((1 + c) ** (q / 2) for c in C) / M


def phases(m):
    return [cmath.exp(2j * pi * (j + 0.5) / m) for j in range(m)]


def mean(x, y, p, q, ph):
    return sum(sum(abs(a + z * b) ** p for a, b in zip(x, y)) ** (q / p) for z in ph) / len(ph)


def norm(x, p):
    return sum(abs(a) ** p for a in x) ** (1 / p)


def quotient(x, y, p, q, ph):
    return mean(x, y, p, q, ph) / (norm(x, p) ** 2 + norm(y, p) ** 2) ** (q / 2)


print("Part 1: q, H(1,q), H(4,q), k(q)")
for q in (1, 2, 3, 4, 6, 8):
    print(f"  {q}  {h_val(1, q):.4f}  {h_val(4, q):.4f}  {k_val(q):.4f}")
for p in (1, 1.5, 2.5, 4, 7):
    assert abs(h_val(p, p) - k_val(p)) < 1e-9
    for q in (0.3, 1, 1.9, 3, 5, 9):
        if q != p:
            assert (h_val(p, q) > k_val(q)) == (q < p)

print("Part 2: p = 4, pair (1,1), (1,-1), then pair (1,0), (1,0)")
ph = phases(4000)
for q, first, second in ((2, None, 1), (4, 1.5, 1.5), (8, 2.375, 4.375)):
    v, w = quotient((1, 1), (1, -1), 4, q, ph), quotient((1, 0), (1, 0), 4, q, ph)
    print(f"  q = {q}: {v:.6f}  {w:.6f}")
    assert abs(w - second) < 1e-9 and (first is None or abs(v - first) < 1e-9)

worst_a = worst_b = 0.0
for _ in range(200000):
    up = random.random() < 0.5
    r = random.uniform(1, 8) if up else random.uniform(0.1, 1)
    s = random.uniform(0.02, 1) if up else random.uniform(1, 8)
    sign = 1 if up else -1
    A, B, h, k = 3 * random.random(), 3 * random.random(), random.random(), random.random()
    a, b = random.uniform(-1, 1), random.uniform(-1, 1)

    def g(v):
        return (1 + v) ** r + (1 - v) ** r

    def w(v1, v2):
        return (A * (1 + h * v1) ** r + B * (1 + k * v2) ** r) ** s
    left = w(a, b) + w(-b, -a) + w(b, a) + w(-a, -b)
    right = 2 * ((A + B) / 2) ** s * (g(a) ** s + g(b) ** s)
    worst_a = min(worst_a, sign * (g(a) - g(h * a)) / g(a))
    worst_b = min(worst_b, sign * (right - left) / (right + left))
print(f"Part 3: worst relative violation, Lemma A {worst_a:.1e}, Lemma B {worst_b:.1e}")
assert worst_a > -1e-12 and worst_b > -1e-12

print("Part 4: p, q, value of Theorem 1, best quotient found by random hill climbing")
coarse, fine = phases(64), phases(4000)
for p, q in ((4, 0.5), (4, 2), (4, 3), (12, 1.9), (3, 5), (2, 3), (2, 1), (1, 1.5), (1, 3), (1.5, 4), (1.7, 1)):
    sign = 1 if p > 2 or (p == 2 and q >= 2) else -1
    target = (max if sign == 1 else min)(h_val(p, q), k_val(q))
    best = None
    for _ in range(4):
        v = [random.gauss(0, 1) for _ in range(8)]

        def f(v, grid=coarse):
            c = [complex(v[2 * i], v[2 * i + 1]) for i in range(4)]
            return sign * quotient(c[:2], c[2:], p, q, grid)
        now, step = f(v), 0.5
        while step > 1e-3:
            new = [a + step * random.gauss(0, 1) for a in v]
            val = f(new)
            if val > now:
                v, now, step = new, val, step * 1.4
            else:
                step *= 0.95
        val = f(v, fine)
        best = val if best is None or val > best else best
    print(f"  {p:<4} {q:<4} {target:.6f} {sign * best:.6f}")
    assert best < sign * target + 1e-6

print("Part 5: n, V_q for all-ones and n-th roots of unity, limit k(p)^(q/p)")
for p, q in ((3, 1), (1, 2)):
    row = [quotient([1] * n, [cmath.exp(2j * pi * j / n) for j in range(n)], p, q, phases(4000)) for n in (2, 3, 5, 9)]
    lim = k_val(p) ** (q / p)
    print(f"  p = {p}, q = {q}: " + " ".join(f"{v:.6f}" for v in row) + f"  limit {lim:.6f}")
    assert abs(row[-1] - lim) < 1e-4

print("Part 6: Corollary 3 at p = 1: (1+H_q(1))^q is at least the first number, (1+F_p(1))^q is the second")
for q in (1.2, 1.5, 2):
    lo, lit = 2 ** (q / 2) * h_val(1, q), (sum(abs(1 + z) for z in fine) / len(fine)) ** q
    print(f"  q = {q}: {lo:.6f} {lit:.6f}")
    assert lo > lit + 1e-4
for p, q in ((4, 3), (3, 5), (1, 1.5), (1.5, 1)):
    x, y = ((1, 1), (1, -1)) if (q < p) == (p > 2) else ((1, 0), (1, 0))
    c = 2 ** (q / 2 - 1)
    sign = 1 if p > 2 else -1
    top = mean(x, y, p, q, fine) / (norm(x, p) ** q + norm(y, p) ** q)
    assert abs(top - c * (max if p > 2 else min)(h_val(p, q), k_val(q))) < 1e-4
    for _ in range(300):
        z = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(4)]
        v = mean(z[:2], z[2:], p, q, coarse) / (norm(z[:2], p) ** q + norm(z[2:], p) ** q)
        assert sign * v < sign * top + 1e-3
print("  Corollary 4: agrees on the examples tried")
print("all checks passed")
