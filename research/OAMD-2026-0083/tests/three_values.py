"""Floating-point check of the formula and the constants in Section 6, Part 3 (three values in Z)."""
from math import log, sqrt
import random
random.seed(83)
f = lambda x: x*log(x) if x > 0 else 0.0

def delta(a, b, c):
    """sum f(d) - sum f(s) for the weights a, b, c on three integers in arithmetic progression."""
    s = [a*a, 2*a*b, b*b + 2*a*c, 2*b*c, c*c]
    d = [a*a + b*b + c*c, a*b + b*c, a*b + b*c, a*c, a*c]
    return sum(map(f, d)) - sum(map(f, s))

def q(t): x = sqrt(t); return (f(1+x) + f(1-x))/t
def r(t): x = sqrt(t); return (f(1+x) - f(1-x))/x
def F(t, b):
    M = 2 + b*b
    return b/2*q(t) + r(t) - (f(M+2*t) - f(M-2*t))/(4*t)      # the last term is 1 + av log(M+s)

# Step 2: the formula, and the series for q and r
err = 0
for _ in range(20000):
    t, b = random.uniform(.01, 1), random.expovariate(.5); x = sqrt(t)
    err = max(err, abs(delta(1+x, b, 1-x) + 4*t*F(t, b)))
print(f"Step 2: largest error of Delta = -4 t F_t(b) on 20000 random points: {err:.1e}"); assert err < 1e-10
for t in (.1, .5, .9):
    assert abs(q(t) - sum(t**k/((k+1)*(2*k+1)) for k in range(2000))) < 1e-9
    assert abs(r(t) - 2 + sum(t**k/(k*(2*k+1)) for k in range(1, 2000))) < 1e-9
low = min(F(i/200, j/50) for i in range(1, 201) for j in range(1000))
print(f"Smallest value of F_t(b) on a grid, 0 < t <= 1, 0 <= b < 20: {low:.1e}"); assert low > -1e-12
# Step 3: F_t(b) does not increase with t for b <= 2
assert all(F((i+1)/200, j/50) <= F(i/200, j/50) + 1e-12 for i in range(1, 200) for j in range(101))
print("Step 3: F_t(b) does not increase with t on a grid with b <= 2")
# Step 4
print(f"Step 4: {2/3 + 7/4 - log(11):.5f} > 0.018 and {3 - log(18):.5f} > 0.1")
assert 2/3 + 7/4 - log(11) > .018 and 3 - log(18) > .1
# Step 5
c = 8/9*(2 - log(6)); print(f"Step 5: (8/9)(2 - log 6) = {c:.6f} > 0.1851"); assert c > .1851
g = lambda rho: 2*log(2) - (q(1-rho) if rho < 1 else 1)
dq = lambda t: (log((1+sqrt(t))/(1-sqrt(t)))/(2*sqrt(t)) - q(t))/t      # q'(t); the slope of g at rho is q'(1-rho)
print(f"  g(1/2) = {g(.5):.7f}, slope {dq(.5):.7f}; g(0.15) = {g(.15):.7f}, slope {dq(.85):.7f}")
L1 = lambda p: .2797*(p + .5)
L2 = lambda p: .14319 + .58165*(p - .15)
assert all(g(.5) + dq(.5)*(p-.5) <= L1(p) for p in (0, 1)) and all(g(.15) + dq(.85)*(p-.15) <= L2(p) for p in (0, 1))
# L^2 - 0.1851 rho is convex in rho, so the two ends of each range are enough
assert all(L1(p)**2 <= .1851*p for p in (.218, 1)) and all(L2(p)**2 <= .1851*p for p in (.029, .326))
S10 = sum(k/((k+1)*(2*k+1)) for k in range(1, 11))
print(f"  Sigma_10 = {S10:.6f}, (Sigma_10 + 1/2)/sqrt(10) = {(S10+.5)/sqrt(10):.6f} < 0.4235, 0.4235^2 = {.4235**2:.5f}")
assert S10 + .5 > 1.33 and (S10+.5)/sqrt(10) < .4235 and .4235**2 < .1794
assert max(g(i/1000)**2/(i/1000) for i in range(1, 1000)) < .1851
print("all checks passed")
