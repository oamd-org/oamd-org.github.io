"""Exact rational checks of the interruption bound and the ten-line Gram matrix.

The pattern check multiplies the predicted bounds for completed stretches. It does
not test actual maps, and it proves nothing on its own. Run: python3 runs_check.py
"""
from fractions import Fraction as Q
from itertools import combinations, product
from answer import projector


def rate(m, d):
    return Q(d*(m-1), d*(m-1)+m-d) if m > d else Q(1)


def check_witness():
    labels = list(map(set, combinations(range(5), 2)))
    matrix = [[3 if i == j else 1 if i & j else -1 for j in labels] for i in labels]
    idx, p = projector(matrix)
    assert len(idx) == 5 and p == [[Q(x, 6) for x in row] for row in matrix]
    for i in range(10):
        for j in range(10):
            assert sum(matrix[i][k]*matrix[k][j] for k in range(10)) == 6*matrix[i][j]
            if i != j:
                assert rate(10,5)*(1 + Q(matrix[i][j], 3)**2) == 1
    assert rate(10,5)**6 > Q(1,2) > rate(10,5)**10


def check_words():
    count = 0
    for d,n in ((1,2),(2,3),(2,8),(3,6),(4,8),(5,10)):
        u = max(Q(1,2), rate(n,d)**(d+1))
        for pattern in product((False, True), repeat=12):
            good, bound = 0, Q(1)
            for bit in pattern:
                if bit:
                    good += 1
                    if good == n:
                        bound *= rate(n,d)**n
                        good = 0
                else:
                    bound *= rate(good,d)**good / 2
                    good = 0
            assert bound**(d+1) <= u**(len(pattern)-good)
            assert 0 <= good < n
            count += 1
    return count


def check_parameters():
    count = 0
    for d in range(1,41):
        for m in range(d+1,3*d+1):
            assert rate(m,d)**(m*(d+1)) <= Q(1,2)**(m-d)
            if d >= 4 and m <= 2*d:
                assert rate(m,d)**(d+1) >= Q(1,2)
            count += 1
    return count


if __name__ == "__main__":
    check_witness()
    print("Rank-five Gram witness and 90 off-diagonal equalities passed.")
    print(check_parameters(), "residual inequalities passed.")
    print(check_words(), "interruption patterns passed.")
