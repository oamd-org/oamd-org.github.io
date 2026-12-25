#!/usr/bin/env python3
"""Exact check of the bound 1.1115 in Section 8 (standard library only, integers and fractions, a few seconds).

Two agents want facility 1, two want facility 2, all places are multiples of 1/10. A rule may be replaced by its average
over reflection, exchange of the facilities, and exchange of two agents who want the same facility: this keeps it
strategyproof and does not raise its ratio. So only the places matter, not the names of the agents.
Between neighbouring multiples of 1/10 all utilities are linear, so facilities may be assumed to stand at such multiples.
grid10.json lists weights: w >= 0 for a profile and s >= 0 for a lie (facility wanted, true place, reported place).
If every expected welfare is at least t * OPT, then, because no lie pays,
    t * sum w OPT  <=  sum w E[welfare] + sum s (E_truth[utility] - E_lie[utility]).
The right side is linear in the probabilities of the rule. For each class of profiles it is at most the largest coefficient.
"""
import json
from fractions import Fraction
from pathlib import Path

M = 10
flip = lambda pair: tuple(sorted(M - x for x in pair))

def images(p, j, y):
    """The outcome (j, y) at the profile p = (places for facility 1, places for facility 2), under the four symmetries."""
    a, b = p
    return [((a, b), j, y), ((flip(a), flip(b)), j, M - y), ((b, a), 1 - j, y), ((flip(b), flip(a)), 1 - j, M - y)]

name = lambda p, j, y: min(images(p, j, y))          # one name for outcomes that the averaged rule treats alike
use = lambda x, y: M - abs(x - y)                    # utility times 10
OUT = [(j, y) for j in (0, 1) for y in range(M + 1)]

coeff, left, classes = {}, 0, set()
def add(p, j, y, value):
    key = name(p, j, y); coeff[key] = coeff.get(key, 0) + value; classes.add(key[0])

rows = json.loads((Path(__file__).resolve().parent / "grid10.json").read_text())
for places, w, lies in rows:
    p = (tuple(places[:2]), tuple(places[2:]))
    assert w >= 0 and len(places) == 4 and all(0 <= x <= M for x in places) and all(q == tuple(sorted(q)) for q in p)
    welfare = {(j, y): sum(use(x, y) for x in p[j]) for j, y in OUT}
    left += w * max(welfare.values())
    for (j, y), value in welfare.items(): add(p, j, y, w * value)
    for j, x, z, s in lies:
        assert s >= 0 and x in p[j] and 0 <= z <= M
        rest = list(p[j]); rest.remove(x)
        q = list(p); q[j] = tuple(sorted(rest + [z]))
        for y in range(M + 1):
            add(p, j, y, s * use(x, y)); add(tuple(q), j, y, -s * use(x, y))

right = Fraction(0)
for p in classes:
    size = {}
    for j, y in OUT: size[name(p, j, y)] = size.get(name(p, j, y), 0) + 1      # probabilities: sum of size * value = 1
    assert all(key[0] == p for key in size)
    right += max(Fraction(coeff.get(key, 0), n) for key, n in size.items())

ratio = left / right
assert ratio > Fraction(11115, 10000) > Fraction(10, 9)
print("two agents of each kind, multiples of 1/10: every strategyproof rule has ratio at least", f"{int(ratio * 10**5) / 10**5:.5f}", "> 10/9")
