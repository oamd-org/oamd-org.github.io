"""Checks for the examples and theorems of this study. Needs mpmath. Not part of the proof."""
import random
from fractions import Fraction as F
from itertools import permutations
from mpmath import mp, mpf, sqrt


def table(yq, yp, zq, zp, qp, yz):
    d = {}
    for pair, x in (("yq", yq), ("yp", yp), ("zq", zq), ("zp", zp), ("qp", qp), ("yz", yz)):
        d[pair] = d[pair[::-1]] = x
    return d


def metric(d, tol=0):
    return all(d[a + b] <= d[a + c] + d[c + b] + tol for a, b, c in permutations("yzqp", 3))


def gap(d, y="y", z="z", q="q", p="p"):
    """right side minus left side of (Q)"""
    return 2*d[q+p]*d[y+z] - (d[y+q]**2 - d[y+p]**2 - d[z+q]**2 + d[z+p]**2)


def every_order(d, tol=0):
    return all(gap(d, *o) >= -tol for o in permutations("yzqp"))


def q_tau(d, tau):
    return tau(d["yq"]) - tau(d["yp"]) - tau(d["zq"]) + tau(d["zp"])


def huber(r):
    return lambda t: t*t if t <= r else 2*r*t - r*r


print("1. Worked example (exact)")
d = table(F(5), F(4), F(17, 3), F(5), F(1), F(1))
tau = huber(F(4))
assert metric(d) and gap(d) == F(1, 9)
assert d["yq"]*d["zp"] > d["yp"]*d["zq"] + d["qp"]*d["yz"] == F(71, 3)
assert q_tau(d, tau) == F(8, 3) and tau(F(1)) == 1
print("   metric space, (Q) holds with gap 1/9, Ptolemy fails (25 > 71/3), Q_tau = 8/3")
print("   power 3/2: Q_tau = %.4f <= 2" % q_tau(d, lambda t: float(t)**1.5))

print("2. Step 3 (exact): ratios 4R/(R+2) and 2R/(R+2)")
for R in (1, 4, 100, 10**6):
    R = F(R)
    d = table(R+1, R, R+1+R/(R+2), R+1, F(1), F(1))
    tau = huber(R)
    assert metric(d) and gap(d) == (2/(R+2))**2 and q_tau(d, tau) == 4*R/(R+2) and tau(F(1)) == 1
    print("   R = %-8s %.6f %.6f" % (R, float(4*R/(R+2)), float(2*R/(R+2))))

print("3. Distances from Table 1 of arXiv:2609.02284 (exact)")
d = table(F(3), F(2), F(4), F(4), F(1), F(3))
assert metric(d) and every_order(d) and d["yq"]*d["zp"] == 12 and d["yp"]*d["zq"] + d["qp"]*d["yz"] == 11
print("   metric space, (Q) holds in every order, Ptolemy fails (12 > 11)")

print("4. (Q) in every order: the ratio tends to 4(1-v)")
for v in (F(1, 100), F(1, 10), F(3, 10), F(49, 100)):          # the formulas of the remark in Section 5, exact
    for R in (F(1), F(3), F(30), F(3000)):
        a = R + 1 - 2*v; c2 = a*a + 2*R*v + v*v - 2*v           # yq and zq^2
        K = R + 1 - v - 2*v*(1 - v)/R
        s1, s2, s3 = a*a + (R + v)**2, R*R + c2, 1 + v*v
        assert a*a <= c2 <= (a + v)**2 and s1 - s2 == 2*v and s1 - s3 == 2*R*K and K >= 1
        assert c2 - K*K == 4*v*(1 - v)**2*(R - v)/R**2 > 0
        assert s2 - s3 == 2*a*(R + v) - 8*v*(1 - v) > 0
print("   (Q) in every order: formulas checked with exact fractions for 16 pairs v, R")
mp.dps = 60
for v in ("0.1", "0.01", "0.001"):
    v = mpf(v); R = mpf(10)**8/v
    a = R + 1 - 2*v
    d = table(a, R, sqrt(a*a + 2*R*v + v*v - 2*v), R + v, mpf(1), v)
    tol = mpf(10)**-35
    assert metric(d, tol) and every_order(d, tol)
    print("   v = %-6s ratio %.6f   4(1-v) = %.6f" % (mp.nstr(v, 4), q_tau(d, huber(R))/v, 4*(1-v)))

print("5. Theorem 1 and the class bounds on random numbers that satisfy (1), critical order")
random.seed(1); mp.dps = 30
powers = K = J = mpf(0)
for _ in range(30000):
    al = 1 + mpf(random.random())
    B, u, v = (mpf(10)**random.uniform(-2, 2) for _ in range(3))
    A = B + u*random.random()**.3
    D = B + min(v, A - B)*random.random()**.3
    C = sqrt(max(A*A, A*A + D*D - B*B - 2*u*v))
    d = table(A, B, C, D, u, v)
    powers = max(powers, q_tau(d, lambda t: t**al)/(u*v)**(al/2))
    h = huber(mpf(10)**random.uniform(-2, 2)); q = q_tau(d, h)
    K = max(K, q/h(sqrt(u*v))); J = max(J, q/(h(u) + h(v)))
assert powers <= 2 and K <= 4 and J <= 2
print("   largest ratios found: powers %.6f (bound 2), Huber %.4f (bound 4) and %.4f (bound 2)" % (powers, K, J))
