#!/usr/bin/env python3
"""How delicate is the failing start? Numerical only, no proof. Standard library, L = 1.

1. Worked example (condition number 25), from its table of values of f', in floating point and with 400 digits.
2. The construction for seven condition numbers with 500 digits, from h(x) = (1+q^2)x - gamma f'(x).
Each run starts at rest, at the failing start x_0 or near it.
"""
from decimal import Decimal as D, getcontext
import random

def example(T):
    k = [T(-5), T(0), T(16), T(32), T(124)]
    v = [T(-129)/T(25), T(-124)/T(25), T(253)/T(25), T(1567)/T(75), T(306)/T(5)]
    def g(x):
        if x <= k[0]: return v[0] + T(38)/T(41)*(x - k[0])
        for i in range(4):
            if x <= k[i+1] or i == 3: return v[i] + (v[i+1] - v[i])/(k[i+1] - k[i])*(x - k[i])
    return g
def run(T, g, x0, n):
    a = b = x0; out = [b]
    for _ in range(n): a, b = b, b - T(25)/T(9)*g(b) + T(4)/T(9)*(b - a); out.append(b)
    return out

g = example(float); r = run(float, g, 124.0, 600)
left = next(i for i in range(30, 600) if min(abs(r[i] - c) for c in (16, -5, 0)) > 1)
print("1. floating point, start 124: more than 1 away from the cycle at step", left, "; x_300 =", round(r[300], 6))
random.seed(5)
hit = sum(abs(run(float, g, random.uniform(-200, 200), 1500)[-1] - 1984/377) < 1e-6 for _ in range(3000))
print("   random starts in [-200, 200] that reach the minimiser:", hit, "of 3000")
getcontext().prec = 400; g = example(D); r = run(D, g, D(124), 900)
print("   400 digits, start 124, x_898, x_899, x_900:", *("%.4f" % float(x) for x in r[898:]))
for e in ("1e-20", "-1e-20", "1e-3", "-1e-3", "1", "-1"):
    print("   400 digits, start 124 +", e, ": distance to the minimiser after 3000 steps %.0e" % abs(run(D, g, D(124) + D(e), 3000)[-1] - D(1984)/D(377)))

getcontext().prec = 500
print("2. 500 digits: distance to the minimiser, exact start after 300 steps; starts moved by +-1e-20 and +-1e-2 after 3000 steps")
for name, k in (("9+4sqrt5", 9 + 4*D(5).sqrt()), ("18", D(18)), ("25", D(25)), ("49", D(49)), ("75", D(75)), ("100", D(100)), ("1000", D(1000))):
    r = k.sqrt(); q = (r - 1)/(r + 1); d = 1 - q*q; R = q*(q + 2); th = q**3/2
    s = [-(12*q*q - q*d/2)/(6*q + d), 2*q, -(1 + 2*q - q*q + q**4)/R, -(3*q + d)/6, (q*q*(R + 12) - (6*q + d) + 2*(3*q + d)*th)/(12*(1 - th))]
    kn = [-d, D(0), R, R + 12*th]; v = [q*q*R]
    for i in range(3): v.append(v[-1] + s[i+1]*(kn[i+1] - kn[i]))
    def h(x):
        if x <= kn[0]: return v[0] + s[0]*(x - kn[0])
        for i in range(3):
            if x <= kn[i+1]: return v[i] + s[i+1]*(x - kn[i])
        return v[3] + s[4]*(x - kn[3])
    z = v[1]/(1 + q*q - s[2]); res = []
    for e in ("0", "1e-20", "-1e-20", "1e-2", "-1e-2"):
        a = b = R + 12 + D(e)
        for _ in range(3000 if D(e) else 300): a, b = b, h(b) - q*q*a
        res.append("%.0e" % max(abs(a - z), abs(b - z)))
    print("   kappa =", name, ":", *res)
