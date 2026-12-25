"""Exact elimination: four pairs (A,C) without a critical point of the kind in the theorem.

Scale to c = 1. By Step 3 a critical list then has a < 0 and a < b < 1, and by Step 2 it solves
H3 = 0 and H5 = (a+b+1) H4 for the enlarged list with weights A+1, 2, C+1 at a, b, 1.

1. The resultant of the two equations in b vanishes at a. It has exactly one root a0 <= 0, and a0 <= r.
2. H3 increases strictly in a and in b, because its derivatives are (A+1) h2(a,y) > 0 and 2 h2(b,y) > 0.
3. H3(r,1) < 0. So H3(a0,b) < 0 for every b <= 1, and there is no critical list.

All numbers are rational. Needs SymPy.
"""

from sympy import Integer, Poly, Rational, diff, expand, resultant, symbols

a, b = symbols("a b")


def sums(A, C):
    """H0, ..., H5 of the enlarged list, by Newton's identities."""
    P = [None] + [expand((A + 1) * a**j + 2 * b**j + (C + 1)) for j in range(1, 6)]
    H = [Integer(1)]
    for j in range(1, 6):
        H.append(expand(sum(P[i] * H[j - i] for i in range(1, j + 1)) / Integer(j)))
    return H


for A, C, r in [(1, 8, "-4.59"), (1, 10, "-5.73"), (2, 20, "-7.2"), (10, 60, "-5.55")]:
    r = Rational(r)
    H = sums(A, C)
    first, second = H[3], expand(H[5] - (a + b + 1) * H[4])
    assert expand(diff(first, a) - (A + 1) * (a**2 + a * H[1] + H[2])) == 0
    assert expand(diff(first, b) - 2 * (b**2 + b * H[1] + H[2])) == 0
    R = Poly(resultant(first, second, b), a)
    assert not R.is_zero
    assert R.count_roots(None, 0) == R.count_roots(None, r) == 1
    value = first.subs({a: r, b: 1})
    assert value < 0
    print(f"({A},{C}): resultant of degree {R.degree()}, one root a <= 0, it is <= {r}; H3({r},1) = {value} < 0")
print("no critical point for these four pairs")
