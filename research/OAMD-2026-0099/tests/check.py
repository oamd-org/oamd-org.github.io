#!/usr/bin/env python3
"""Exact checks for the note (standard library only, about a second)."""
from fractions import Fraction as F

H = F(1, 2)
GRID = [F(k, 1000) for k in range(1001)]          # contains the break points 0, 1/2, 1
u = lambda x, y: 1 - abs(x - y)
W = lambda places, y: sum(u(x, y) for x in places)
THREE = [F(0), H, F(1)]                            # both groups in instance I, facility 2 in I'
MOVED = [H, H, F(1)]                               # facility 1 in I'

print("1. Instance I: best welfare", max(W(THREE, y) for y in GRID))
assert all(u(F(0), y) + u(F(1), y) == 1 for y in GRID)
print("   the two agents at the ends who want the built facility have total utility 1 at every grid point")

print("2. Instance I': best welfare", max(max(W(MOVED, y), W(THREE, y)) for y in GRID))
assert all(W(MOVED, y) <= 2 + u(F(0), y) for y in GRID)
assert all(W(THREE, y) <= 2 for y in GRID)
print("   welfare <= 2 + utility at 0 (facility 1) and <= 2 (facility 2) at every grid point")
print("   ratio (5/2)/(9/4) =", F(5, 2) / F(9, 4))

print("3. Optimal rule with a fair coin: truth", H * u(F(0), H), " lie", u(F(0), H))

draws = [W(MOVED, x) for x in MOVED] + [W(THREE, x) for x in THREE]
mean = sum(draws) / 6
print("4. Random agent in I': welfare", [str(d) for d in draws], "mean", mean, "ratio", F(5, 2) / mean)
