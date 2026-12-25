"""Exact rational checks for the two-matrix part. Standard library only.

Part 1: for the pair J, B of Section 6 the inequalities (5.1) hold with r^2 = 1.2961.
Part 2: the certificate of Step 5 for the family C_p, B at 1001 rational values of p, and the
        polynomial identity for its determinant (two cubics that agree at more than 3 points).
"""
from fractions import Fraction as F


def tr(a):
    return [[a[0][0], a[1][0]], [a[0][1], a[1][1]]]


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def gap(lam, p, a, q):
    """lam * p - a^T q a"""
    m = mul(mul(tr(a), q), a)
    return [[lam * p[i][j] - m[i][j] for j in range(2)] for i in range(2)]


def psd(m):
    return m[0][0] >= 0 and m[1][1] >= 0 and m[0][0] * m[1][1] - m[0][1] * m[1][0] >= 0


def pd(m):
    return m[0][0] > 0 and m[0][0] * m[1][1] - m[0][1] * m[1][0] > 0


def certificate(lam, mats, forms):
    return all(pd(p) for p in forms) and all(
        psd(gap(lam, forms[i], mats[i], forms[j])) for i in range(2) for j in range(2))


J = [[F(0), F(-1)], [F(1), F(0)]]
B = [[F(0), F(1)], [F(0), F(1)]]
PJ = [[F(77819, 100000), F(-3283, 50000)], [F(-3283, 50000), F(32461, 50000)]]
PB = [[F(1, 10**6), F(0)], [F(0), F(1)]]
print("Part 1: r^2 = 1.2961 certified for the pair J, B:", certificate(F(12961, 10000), [J, B], [PJ, PB]))

ok = identity = True
for k in range(1001):
    p = F(k, 1001)
    q = 1 - p
    C = [[-p, -q], [F(1), F(0)]]
    PC = [[F(3, 4), F(0)], [F(0), F(7, 12) * q]]
    m = gap(F(4, 3), PC, C, PC)
    det = m[0][0] * m[1][1] - m[0][1] ** 2
    identity &= det == q * (F(7, 36) - q / 27 - F(7, 48) * q * q)
    # any r^2 above 4/3 works, with a small multiple of the identity added to e2 e2^T
    d = q / 10**6
    ok &= certificate(F(4, 3) + F(1, 1000), [C, B], [PC, [[d, F(0)], [F(0), 1 + d]]])
print("Part 2: determinant identity at 1001 points:", identity)
print("Part 2: r^2 = 4/3 + 1/1000 certified at 1001 values of p:", ok)
