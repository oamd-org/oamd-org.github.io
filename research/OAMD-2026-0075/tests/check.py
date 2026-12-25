"""Independent checks. Standard library only; the Lean files are not used.

Part 1 tests the polynomial identities of the proof in exact arithmetic.
Part 2 checks the worked example (t = 1, r = 4/7) and the decimals.
Part 3 compares the formula of Theorem 1 with vectors of C^2 +_1 C^2: the pair of Step 8, and a search.
Part 4 tests the interpolation of Step 3 on random vectors of C^3 +_1 C^3.
"""
import cmath
import math
import random
from fractions import Fraction as F

random.seed(75)

print("1. Identities, exact, at 500 random rational points")
q = lambda: F(random.randint(-40, 40), random.randint(1, 30))
for _ in range(500):
    P, p, t, r, R = q(), q(), q(), q(), q()
    D, k = 2*p*p + t*p - 1, 1 - P*P
    assert (p+t)*(k*D + (1-p*p)**2) - p*(P+t)**2*k == (P-p)**2*(p*P*P + 2*p*(p+t)*P + t + t*p*p + p**3)
    assert ((P+t)**2*(k+r*r*R*R) - (P+t*R)**2*(k+r*r)
            == (1-R)*(k*t*(2*P+t*(1+R)) - r*r*P*(P*(1+R)+2*t*R)))
    assert (P+t)*(P+r*R) - (P+t*R)*(P+r) == P*(t-r)*(1-R)
    assert (1+k)*(k+r*r) - (1+r)**2*k == (r-k)**2
    d = p
    assert ((1+d)**2*(2-d*d) - (1+P)**2*(2-P*P)
            == (P-d)**2*(P*P+2*(1+d)*P+3*d*d+4*d-1) + 2*(P-d)*(1+d)*(2*d*d+d-2))
print("   five identities hold")

N = 90
Z = [cmath.exp(2j*math.pi*i/N) for i in range(N)]


def norm(w):
    return math.hypot(abs(w[0]), abs(w[1])) + math.hypot(abs(w[2]), abs(w[3]))


def far(u, v, r):
    """max over |z| = 1 of ||u + r z v||: a grid, then one parabola at every high grid maximum"""
    f = lambda z: norm([a + r*z*b for a, b in zip(u, v)])
    y = [f(z) for z in Z]
    best = m = max(y)
    for i in range(N):
        a, b, c = y[i-1], y[i], y[(i+1) % N]
        if b >= a and b >= c and b > m - .01:
            den = a - 2*b + c
            step = 0 if abs(den) < 1e-14 else .5*(a-c)/den
            best = max(best, f(cmath.exp(2j*math.pi*(i+step)/N)))
    return best


def solve(r, t):
    lo, hi = 0.0, 1.0
    for _ in range(80):
        p = (lo+hi)/2
        if (1-p*p)**2 > r*r*(2*p*p+t*p-1):
            lo = p
        else:
            hi = p
    return p


def formula(r, t):
    p = solve(r, t)
    return p, (1-p*p)/r*math.sqrt(1+t/p)


def pair(p):
    return [(1+p)/2, 0, 0, -(1-p)/2], [.5, 0, 0, .5]


print("2. Worked example and decimals")
p, phi = formula(4/7, 1)
u, v = pair(5/7)
assert abs(p - 5/7) < 1e-12 and abs(phi - 12/7*math.sqrt(3/5)) < 1e-12
assert abs(far(u, v, 1) - 12/7) < 1e-9 and abs(far(u, v, 4/7) - math.sqrt(5/3)) < 1e-6
z = complex(5/6, math.sqrt(11)/6)
assert abs(norm([a + 4/7*z*b for a, b in zip(u, v)]) - math.sqrt(5/3)) < 1e-12
print("   p = %.6f = 5/7, largest quotient %.6f; Hilbert space %.6f, maximum norm %.6f"
      % (p, phi, 14/11, 10/7))
d = (math.sqrt(17)-1)/4
value = (1+d)*math.sqrt(2-d*d)
assert abs(value - math.sqrt((71+17*math.sqrt(17))/32)) < 1e-12
print("   constant %.8f" % value)
grid = max((1+r)*formula(r, 1)[1] for r in (i/2000 for i in range(1, 2000)))
assert value - 1e-6 < grid <= value + 1e-12
print("   largest (1+r) Phi(r,1) on a grid of 1999 radii: %.8f" % grid)

print("3. Formula against vectors")


def unit():
    w = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(4)]
    return [c/norm(w) for c in w]


def move(w, s):
    y = [c + complex(random.gauss(0, s), random.gauss(0, s)) for c in w]
    n = norm(y)
    return [c/n for c in y]


for r, t in ((.390388203, 1), (.1, 1), (.8, 1), (.3, .6), (1, 3), (2, 2.5)):
    p, phi = formula(r, t)
    u, v = pair(p)
    exact = far(u, v, t)/far(u, v, r)
    top = 0
    for _ in range(3):
        u, v = unit(), unit()
        c, s = far(u, v, t)/far(u, v, r), .3
        while s > 3e-3:
            good = 0
            for _ in range(30):
                a, b = move(u, s), move(v, s)
                w = far(a, b, t)/far(a, b, r)
                if w > c:
                    u, v, c, good = a, b, w, good+1
            if good < 3:
                s /= 1.5
        top = max(top, c)
    assert abs(exact - phi) < 1e-6 and top <= phi + 1e-6
    print("   r = %.4f, t = %.1f: formula %.6f, pair of Step 8 %.6f, best of a search %.6f" % (r, t, phi, exact, top))

print("4. Interpolation")
ip = lambda x, y: sum(a*b.conjugate() for a, b in zip(x, y))
rnd = lambda: [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(3)]


def normal(x):
    n = math.sqrt(sum(abs(a)**2 for a in x))
    return [a/n for a in x]


for _ in range(5000):
    e, f, v = [normal(rnd()), normal(rnd())], [normal(rnd()), normal(rnd())], [rnd(), rnd()]
    a = random.random()
    a = (a, 1-a)
    z = [ip(f[j], e[j]) for j in (0, 1)]
    lam = 1j*abs(z[0]-z[1])/(z[0]-z[1])
    if (lam*z[0]).real < 0:
        lam = -lam
    f = [[lam*c for c in x] for x in f]
    c = ip(f[0], e[0]).real
    n = [[x - c*y for x, y in zip(f[j], e[j])] for j in (0, 1)]
    P = abs(sum(a[j]*ip(e[j], f[j]) for j in (0, 1)))
    R = abs(sum(ip(v[j], f[j]) for j in (0, 1)))
    s = random.random()
    g = math.sqrt(1 - s*s*(1-c*c))
    found = False
    for sign in (1, -1):
        qq = [[g*x + sign*s*y for x, y in zip(e[j], n[j])] for j in (0, 1)]
        assert all(abs(ip(x, x) - 1) < 1e-9 for x in qq)
        assert abs(abs(sum(a[j]*ip(e[j], qq[j]) for j in (0, 1)))**2 - 1 + (1-P*P)*s*s) < 1e-9
        found |= abs(sum(ip(v[j], qq[j]) for j in (0, 1))) >= s*R - 1e-9
    assert found
print("   5000 random cases, no failure")
print("All checks passed.")
