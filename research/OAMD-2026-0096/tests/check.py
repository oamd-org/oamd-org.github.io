"""Independent checks for OAMD-2026-0096 (Python standard library only, under a minute).

1. For all A, C <= 40 a critical list is computed where the theorem says that one exists, and it is tested
   directly against the definition: h_5(z, x) = L z at the three values. Where the theorem says that there is none,
   the function kappa of the text is seen to keep one sign on a grid.
2. The polynomial identities of the proof, in exact arithmetic at random rational points.
3. The numbers of the worked examples and of the remark on real multiplicities.
"""
import random
from fractions import Fraction as Q

random.seed(96)


def complete(pairs, top):
    """h_0, ..., h_top of a list given as (value, multiplicity) pairs."""
    one = Q(1) if any(isinstance(v, Q) or isinstance(m, Q) for v, m in pairs) else 1
    p = [None] + [sum(m * v**j for v, m in pairs) for j in range(1, top + 1)]
    h = [one]
    for j in range(1, top + 1):
        h.append(sum(p[i] * h[j - i] for i in range(1, j + 1)) / j)
    return h


def level_a(A, C, b):
    """The unique zero a of H_3 for given b, with c = 1."""
    lo, hi = -(C + 3.0), 0.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if complete([(mid, A + 1), (b, 2), (1.0, C + 1)], 3)[3] > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def kappa(A, C, b):
    a = level_a(A, C, b)
    h = complete([(a, A + 1), (b, 2), (1.0, C + 1)], 5)
    return h[5] - (a + b + 1) * h[4]


def point(A, C):
    """A critical list (a, b, 1) for A < C, or None if kappa(0) and kappa(1) have the same sign."""
    lo, hi = 0.0, 1.0
    if not kappa(A, C, lo) > 0 > kappa(A, C, hi):
        return None
    for _ in range(60):
        mid = (lo + hi) / 2
        if kappa(A, C, mid) > 0:
            lo = mid
        else:
            hi = mid
    b = (lo + hi) / 2
    return level_a(A, C, b), b


def is_critical(A, C, a, b, c):
    """h_5(z, x) = L z at z = a, b, c, with L = 6 h_6(x) / |x|^2."""
    x = [(a, A), (b, 1), (c, C)]
    L = 6 * complete(x, 6)[6] / (A * a * a + b * b + C * c * c)
    size = (A * abs(a) + abs(b) + C * abs(c)) ** 5 / 120              # size of the terms of h_5
    return all(abs(complete(x + [(z, 1)], 5)[5] - L * z) < 1e-9 * size for z in (a, b, c))


found = none = 0
for A in range(1, 41):
    for C in range(A, 41):
        allowed = C <= 4 * A + 3 and A <= 4 * C + 3
        if A == C:
            assert is_critical(A, A, -1.0, 0.0, 1.0)
            found += 1
            continue
        got = point(A, C)
        assert (got is not None) == allowed, (A, C)
        if got:
            a, b = got
            sigma = A * a + b + C
            assert a < 0 < b < 1 < -a and 4 * b < sigma < 4        # the position of the levels
            assert is_critical(A, C, a, b, 1.0) and is_critical(C, A, -1.0, -b, -a)
            found += 2
        else:
            assert all(kappa(A, C, i / 200) > 0 for i in range(201)), (A, C)
            none += 2
print(f"pairs (A,C) up to 40: {found} have a critical list, {none} have none, as the theorem says")

for n in range(3, 200):
    types = [A for A in range(1, n - 1) if (n - 1 - A) <= 4 * A + 3 and A <= 4 * (n - 1 - A) + 3]
    assert (len(types) == n - 2) == (n <= 9)
print("all splits occur exactly for n <= 9; the first missing ones are (1,1,8) and (8,1,1)")


def r(lo=-9, hi=9):
    return Q(random.randint(lo * 20, hi * 20), random.randint(1, 20))


for _ in range(300):
    A, C, t, b, th = r(), r(), r(), r(), r()
    if A * t == 0:
        continue
    # (1) two values a, 1 and possibly 0: 5 H_5 = (u + 4(a+1)) H_4 modulo H_3
    a = r()
    if a not in (0, 1):
        # choose the weights so that H_3 = 0 holds exactly: weights m at a and k at 1 with m a + k = u
        h = complete([(a, A), (Q(1), C), (Q(0), 2)], 5)
        u, p2, p3 = A * a + C, A * a * a + C, A * a**3 + C
        assert 5 * h[5] - (u + 4 * (a + 1)) * h[4] == (p2 - (a + 1) * u) * h[3] - 3 * a * h[3]
    # (2) the value of 6 H_3 at b = 1, C = At + 3, a = -t
    h = complete([(-t, A + 1), (Q(1), A * t + 6)], 3)
    assert 6 * h[3] == 5 * A * t * (4 - t) * (t + 1) + 6 * (56 - 21 * t + 6 * t**2 - t**3)
    # (3) the identity behind the upper bound
    s = th
    C = A * t + s - b
    h = complete([(-t, A + 1), (b, 2), (Q(1), C + 1)], 3)
    G = lambda s: (s + 1 + b - t) ** 3 + 3 * (s + 1 + b - t) * (t * t + 2 * b * b + s - b + 1) \
        + 2 * (s - b + 1 - t**3 + 2 * b**3)
    assert 6 * h[3] == G(s) - A * t * (t + 1) * (5 * t - 5 - 3 * b - 3 * s)
    v, w0 = 5 + b - t, s + 1 + b - t
    assert G(4) - G(s) == (4 - s) * (v * v + v * w0 + w0 * w0 + 3 * (t * t + 2 * b * b + 5 - b) + 3 * w0 + 2)
    w = t - 4
    assert 5 * t * (t + 1) * b - G(4) == 6 * w**3 + (42 - b) * w**2 + 3 * w * (3 * b * b + 8 * b + 46) \
        + 54 + 39 * b - 6 * b * b - 11 * b**3
print("polynomial identities: exact at 300 random rational points")

for A, C in ((1, 2), (1, 7), (2, 11)):
    a, b = point(A, C)
    print(f"(A,C)=({A},{C}): c=1, a={a:.7f}, b={b:.7f}, Aa+b+C={A*a+b+C:.7f}")
print("(A,C)=(1,8): smallest kappa/H_4 on the grid:",
      round(min(kappa(1, 8, i / 1000) / complete([(level_a(1, 8, i / 1000), 2), (i / 1000, 2), (1.0, 9)], 4)[4]
                for i in range(1001)), 5))


def merge(A):
    """The real C at which b and c merge: C = At + 3 with 5At(t-4)(t+1) = 6(56-21t+6t^2-t^3)."""
    lo, hi = 4.0, 5.0
    for _ in range(100):
        t = (lo + hi) / 2
        if 5 * A * t * (t - 4) * (t + 1) < 6 * (56 - 21 * t + 6 * t * t - t**3):
            lo = t
        else:
            hi = t
    return A * lo + 3


for A in (1, 2, 5, 100, 10000):
    C = merge(A)
    assert 4 * A + 3 < C < 4 * A + 4 and abs(kappa(A, C, 1.0)) < 1e-6 * (A + C) ** 3
    print(f"A={A}: b and c merge at C = 4A + {C - 4 * A:.4f}")


def merge_degree(k, A):
    """Degree 2k: the real C at which b and c merge (H_{2k-3} = 0 and H_{2k-1} = s H_{2k-2} at b = c = 1)."""
    def sign(C):
        lo, hi = -12.0, 0.0
        for _ in range(80):
            a = (lo + hi) / 2
            if complete([(a, A + 1), (1.0, C + 3)], 2 * k - 3)[-1] > 0:
                hi = a
            else:
                lo = a
        h = complete([(a, A + 1), (1.0, C + 3)], 2 * k - 1)
        return h[-1] - (a + 2) * h[-2]
    lo, hi = 4.0 * A, 4.0 * A + 40
    assert sign(lo) < 0 < sign(hi)
    for _ in range(60):
        C = (lo + hi) / 2
        if sign(C) < 0:
            lo = C
        else:
            hi = C
    return lo


print("other degrees, C - 4A at the merger for A = 1, 10, 200:")
for k in (2, 3, 4, 5, 8):
    print(f"  degree {2 * k}:", ", ".join(f"{merge_degree(k, A) - 4 * A:.3f}" for A in (1, 10, 200)))
