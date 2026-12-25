"""Exact checks for the set-tuple inequality of O'Neill and Verstraete (integers and fractions only).

A Bollobas (t,t)-tuple of size m is described by its points. A point x is a list of sets S_1(x), ..., S_t(x), where
S_j(x) = {i : x in A_{j,i}}. The script checks the defining property directly, computes the left side of (2) from the
definition of the blocks, and compares it with m / ((m-1)^2 + 2). These are tests and not proofs.
"""
import random
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def families(points, t, m):
    return [[frozenset(n for n, x in enumerate(points) if i in x[j]) for i in range(m)] for j in range(t)]


def is_tuple(A, t, m):
    """A_{1,i1}, ..., A_{t,it} have a common point exactly when i1, ..., it are distinct."""
    return all(bool(frozenset.intersection(*(A[j][i[j]] for j in range(t)))) == (len(set(i)) == t)
               for i in product(range(m), repeat=t))


def left_side(A, t, m):
    total = Fraction(0)
    for s in permutations(range(m), t - 1):
        index, used, top = list(s) + [s[0]], frozenset(), 1
        for j in range(t):
            block = A[j][index[j]] - used
            used |= block
            top *= factorial(len(block))
        total += Fraction(top, factorial(len(used)))
    return total


def bound(m):
    return Fraction(m, (m - 1) ** 2 + 2)


def one_point_each(t, m):
    return [[{i} for i in p] for p in permutations(range(m), t)]


def random_tuple(t, m, dice):
    """Take random points until every sequence of distinct indices is covered."""
    need, points = set(permutations(range(m), t)), []
    while need:
        first = dice.choice(sorted(need))
        x, rest = [{i} for i in first], [i for i in range(m) if i not in first]
        for i in rest:
            j = dice.randrange(t + 1)
            if j < t:
                x[j].add(i)
        points.append(x)
        need -= set(product(*x))
    return points


def show(name, points, t, m):
    A = families(points, t, m)
    assert is_tuple(A, t, m)
    value = left_side(A, t, m)
    assert value <= bound(m) <= Fraction(1, 2)
    print(f"{name}: t={t} m={m} points={len(points)} sum={value} = {float(value):.6g}, bound {bound(m)}")
    return value


six = one_point_each(3, 3)
assert show("six permutations", six, 3, 3) == Fraction(1, 2)
assert show("six permutations and a point only in A_{1,1}", six + [[{0}, set(), set()]], 3, 3) == Fraction(13, 30)
show("one point per sequence", one_point_each(3, 4), 3, 4)
show("one point per sequence", one_point_each(4, 4), 4, 4)

# One further point of any kind that keeps the defining property makes the sum of the six permutations smaller.
subsets = [{i for i in range(3) if b >> i & 1} for b in range(8)]
kinds = 0
for x in product(subsets, repeat=3):
    if any(x) and is_tuple(families(six + [list(x)], 3, 3), 3, 3):
        kinds += 1
        assert left_side(families(six + [list(x)], 3, 3), 3, 3) < Fraction(1, 2)
print(f"one further point, {kinds} kinds: always below 1/2")



def covered(order, A, t, m):
    """The number of sequences s for which the ordering lists the blocks of s one after the other."""
    place, count = {x: n for n, x in enumerate(order)}, 0
    for s in permutations(range(m), t - 1):
        index, used, last, good = list(s) + [s[0]], frozenset(), -1, True
        for j in range(t):
            block = A[j][index[j]] - used
            used |= block
            good = good and last < min(place[x] for x in block)
            last = max(place[x] for x in block)
        count += good
    return count


def uncovered_order(points, m):
    """The ordering at the end of Section 4 of the text, for the index e = 0: u first, the points v_a last."""
    full = [n for n, x in enumerate(points) if all(x)]
    u = next(n for n in full if 0 in points[n][-1])
    v = {next(n for n in full if a in points[n][0] and 0 in points[n][1]) for a in range(1, m)}
    assert u not in v
    return [u] + [n for n in range(len(points)) if n != u and n not in v] + sorted(v)


counts = [covered(order, families(six, 3, 3), 3, 3) for order in permutations(range(6))]
assert set(counts) == {0, 1}
print(f"six permutations: {sum(counts)} of {len(counts)} orderings are covered, none twice")

dice = random.Random(71)
for t, m, runs in ((3, 3, 20), (3, 4, 300), (3, 5, 200), (4, 4, 5), (4, 5, 30)):
    best = Fraction(0)
    for _ in range(runs):
        points = random_tuple(t, m, dice)
        A = families(points, t, m)
        assert is_tuple(A, t, m)
        assert covered(uncovered_order(points, m), A, t, m) == 0
        value = left_side(A, t, m)
        assert value <= bound(m)
        assert m > t or value <= left_side(families(one_point_each(t, t), t, t), t, t)
        best = max(best, value)
    print(f"random: t={t} m={m} runs={runs} largest sum {float(best):.4g}, bound {float(bound(m)):.4g}")
