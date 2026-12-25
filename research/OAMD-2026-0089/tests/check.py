#!/usr/bin/env python3
"""Numerical checks for OAMD-2026-0089 (standard library only, under a minute).

1. The worked example: b = 10, a = 4, c = 3, multipliers n_r = 3 T_r + 1.
2. The warning example for two iterations: a = 9, c = 18, b = 10.
3. A search for m = 1: pairs a < c <= 60 in bases 2, 3, 10 whose digit sums agree for all n <= 2000
   are exactly the pairs with c/a a power of b.
"""


def S(x, b=10):
    s = 0
    while x:
        s += x % b
        x //= b
    return s


def is_power_ratio(a, c, b):
    """True when c/a is b**k for some k >= 0 (a <= c)."""
    if c % a:
        return False
    r = c // a
    while r % b == 0:
        r //= b
    return r == 1


print("1. Worked example, b = 10, a = 4, c = 3")
for r in range(5):
    T = sum(10 ** (t) for t in range(r + 1))
    N = 3 * T + 1
    print(f"   r = {r}: n = {N}, 3n = {3 * N}, S(3n) = {S(3 * N)}, 4n = {4 * N}, S(4n) = {S(4 * N)}")
    assert S(3 * N) == 3 and S(4 * N) == 7 + 3 * r

print("2. Two iterations, a = 9, c = 18, b = 10")
first = next((n for n in range(1, 20001) if S(S(9 * n)) != S(S(18 * n))), None)
print(f"   first n <= 20000 with S(S(9n)) != S(S(18n)): {first}")
n = 1111111074074
print(f"   n = {n}: 9n = {9 * n}, S = {S(9 * n)}, S(S) = {S(S(9 * n))}; "
      f"18n = {18 * n}, S = {S(18 * n)}, S(S) = {S(S(18 * n))}")
assert first is None
assert S(S(9 * n)) != S(S(18 * n))

print("3. One digit sum, pairs a < c <= 60, n <= 2000")
for b in (2, 3, 10):
    found = [(a, c) for a in range(1, 61) for c in range(a + 1, 61)
             if all(S(a * n, b) == S(c * n, b) for n in range(1, 2001))]
    ok = all(is_power_ratio(a, c, b) for a, c in found)
    expected = [(a, c) for a in range(1, 61) for c in range(a + 1, 61) if is_power_ratio(a, c, b)]
    print(f"   base {b}: {len(found)} pairs, all with c/a a power of {b}: {ok}; equal to that list: {found == expected}")
    assert ok and found == expected
print("all checks passed")
