"""Exact checks for the slowest fair coupon collector. Standard library only, rational arithmetic.

E[T] is computed here from the Markov chain of the set of unseen points. The proof and the Lean file
use moments instead, so this is an independent route to the same numbers.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, exp
import random


def bound_tail(n, l, t):
    k = n - l
    return n * F(k, n) ** t - (k - 1) * F(k * (k - 1), n * (n - 1)) ** (t - 1)


def bound(n, l):
    k = n - l
    return 1 + F(n * k, l) - F(k - 1) / (1 - F(k * (k - 1), n * (n - 1)))


def masks(blocks):
    return [sum(1 << i for i in b) for b in blocks]


def expected(n, law):
    """law: list of (mask, probability)"""
    @lru_cache(None)
    def go(unseen):
        if not unseen:
            return F(0)
        stay, rest = F(0), F(1)
        for m, p in law:
            new = unseen & ~m
            if new == unseen:
                stay += p
            else:
                rest += p * go(new)
        return rest / (1 - stay)
    return go((1 << n) - 1)


def tails(n, law, upto):
    dist = {(1 << n) - 1: F(1)}
    out = []
    for _ in range(upto):
        new = {}
        for s, q in dist.items():
            for m, p in law:
                new[s & ~m] = new.get(s & ~m, 0) + p * q
        dist = new
        out.append(sum(q for s, q in dist.items() if s))
    return out


def uniform(blocks):
    return [(m, F(1, len(blocks))) for m in masks(blocks)]


def complements(n, blocks):
    return [tuple(sorted(set(range(n)) - set(b))) for b in blocks]


def co_steiner(n, blocks):
    return all(sum(u not in b and v not in b for b in blocks) == 1 for u, v in combinations(range(n), 2))


def full(n, l):
    """model of all l-subsets, by inclusion-exclusion"""
    N = comb(n, l)
    return sum((-1) ** (j + 1) * comb(n, j) * F(N, N - comb(n - j, l)) for j in range(1, n + 1))


print("1. Every fair family with n <= 5")
for n in range(2, 6):
    for l in range(1, n):
        sets = list(combinations(range(n), l))
        best, count, bad = F(0), 0, 0
        for m in range(1, 1 << len(sets)):
            fam = [sets[i] for i in range(len(sets)) if m >> i & 1]
            deg = [sum(v in b for b in fam) for v in range(n)]
            if min(deg) != max(deg):
                continue
            count += 1
            law = uniform(fam)
            e = expected(n, law)
            best = max(best, e)
            bad += e > bound(n, l)
            bad += any(x > bound_tail(n, l, t + 1) for t, x in enumerate(tails(n, law, 4)))
            if n - l >= 2:
                bad += (e == bound(n, l)) != co_steiner(n, fam)
        assert not bad
        print(f"   n={n} l={l}: {count} families, max E[T] = {best}, bound = {bound(n, l)}")

print("2. Complements of Steiner systems attain the bound")
fano = [tuple(sorted((i + d) % 7 for d in (0, 1, 3))) for i in range(7)]
pg3 = [tuple(sorted((i + d) % 13 for d in (0, 1, 3, 9))) for i in range(13)]
pts = [(a, b) for a in range(3) for b in range(3)]
ag3 = sorted({tuple(sorted(pts.index(((p[0] + s * d[0]) % 3, (p[1] + s * d[1]) % 3)) for s in range(3)))
              for p in pts for d in ((0, 1), (1, 0), (1, 1), (1, 2))})
for name, n, sys in (("Fano plane", 7, fano), ("affine plane of order 3", 9, ag3),
                     ("projective plane of order 3", 13, pg3)):
    fam = complements(n, sys)
    l = len(fam[0])
    assert co_steiner(n, fam)
    e, f = expected(n, uniform(fam)), full(n, l)
    assert e == bound(n, l) > f
    assert tails(n, uniform(fam), 5) == [bound_tail(n, l, t) for t in range(1, 6)]
    print(f"   {name}: n={n} l={l}  E[T] = {e} = {float(e):.4f}, all l-subsets {f if n < 10 else ''} {float(f):.4f}")

print("3. The Fano lines themselves (l=3), example of Barak-Pelleg and Berend")
e, f = expected(7, uniform(fano)), full(7, 3)
print(f"   E[T] = {e} = {float(e):.4f}, all 3-subsets {f} = {float(f):.4f}, bound {bound(7, 3)} = {float(bound(7, 3)):.4f}")

print("4. Random nonuniform laws with equal marginals (n=6)")
rng = random.Random(1)
for l in range(1, 6):
    worst = F(10)
    for _ in range(25):
        law = {}
        for _ in range(2):
            b = set(rng.sample(range(6), l))
            w = F(rng.randint(1, 9))
            for s in range(6):          # a cyclic orbit has equal marginals
                m = sum(1 << ((x + s) % 6) for x in b)
                law[m] = law.get(m, 0) + w
        tot = sum(law.values())
        law = [(m, w / tot) for m, w in law.items()]
        worst = min(worst, bound(6, l) - expected(6, law))
        assert all(x <= bound_tail(6, l, t + 1) for t, x in enumerate(tails(6, law, 4)))
    assert worst >= 0
    print(f"   l={l}: smallest slack in 25 laws {float(worst):.4f}")

print("5. Complements of projective planes against all l-subsets")
for q in (2, 3, 4, 5, 7, 8, 9, 16, 32):
    n, l = q * q + q + 1, q * q
    b = bound(n, l)
    assert b == 3 + F(2, q) + F(1, q * q) - F(1, q + 1)
    f = full(n, l)
    print(f"   q={q:2d}: {float(b):.4f} - {float(f):.4f} = {float(b - f):.4f}")
print(f"   limit 1/e = {exp(-1):.4f}")
print("all checks passed")
