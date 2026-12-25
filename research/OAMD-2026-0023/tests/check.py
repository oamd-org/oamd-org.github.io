"""Independent checks for the study. Python standard library only, no file input.
Run: python3 check.py   (well under a minute)"""
import cmath, math, random
from fractions import Fraction as Q

# 1. Exact: the final inequality of Section 6 for k = 1..200, and its closed form.
for k in range(1, 201):
    c = 1 - Q(1, 2*k**3); m = k - 1
    P = Q(4*k*k - 1) / (k*(2*k + 1 + 2*k*(1 - c)))
    om = 2*(4*k*k*c*c - 4*k*c*(2*c - 1) - (k*k - 1)*P*P)
    gap = om - 2*(3 - Q(1, k))*(1 - Q(1, k))
    N = 8*m**6 + 52*m**5 + 136*m**4 + 190*m**3 + 147*m**2 + 59*m + 8
    assert gap == Q(2*N, (m+1)**5*(m+2)*(2*m*m+3*m+2)**2) and gap > 0
print("1. exact inequality and closed form: k = 1..200 ok")

# Gauss-Legendre nodes on [-1,1]
def legendre(n):
    out = []
    for i in range(n):
        x = math.cos(math.pi*(i + .75)/(n + .5))
        for _ in range(60):
            p0, p1 = 1.0, x
            for j in range(2, n+1): p0, p1 = p1, ((2*j-1)*x*p1 - (j-1)*p0)/j
            dp = n*(x*p1 - p0)/(x*x - 1); dx = p1/dp; x -= dx
            if abs(dx) < 1e-15: break
        out.append((x, 2/((1 - x*x)*dp*dp)))
    return out
GL = legendre(16); GS = legendre(6)
def panels(s, gl=GL):   # nodes on [0,1], refined near 1 at scale s
    e = [0.0]; x = s/2
    while x < 1: e.append(x); x *= 2
    e.append(1.0)
    return [(1 - (a+b)/2 - (b-a)/2*x, (b-a)/2*w) for a, b in zip(e, e[1:]) for x, w in gl]

# 2. The function itself: f^n = n * integral of xi^(n-1) D(xi)^(-n). The Schwarzian is taken from
#    f alone, by Cauchy integrals on a small circle, and compared with the formula of Section 5.
def f(z, n, g):
    v = n*sum(w*t**(n-1)/(1 - 2*g*t*z + (t*z)**2)**n for t, w in panels(max(1 - abs(z), 1e-6)))
    return z*cmath.exp(cmath.log(v)/n)
def schwarz(F, z, rad, M=48):
    v = [F(z + rad*cmath.exp(2j*math.pi*i/M)) for i in range(M)]
    a = [sum(v[i]*cmath.exp(-2j*math.pi*i*p/M) for i in range(M))/M/rad**p for p in range(4)]
    return 6*(a[3]/a[1] - (a[2]/a[1])**2)
def formula(n, g, r):
    D = 1 - 2*g*r + r*r; u = r/D; J = (1 - r*r)/D
    q = n*sum(w*t**(n-1)*(D/(1 - 2*g*t*r + (t*r)**2))**n for t, w in panels(1 - r))
    return (1 + 2*n*(2*g*u - 4*(1-g*g)*u*u) - n*n*J*J + (n*n-1)/q**2)/(2*r*r)
worst = 0
for n in (2, 3, 5):
    for g in (0.2, 0.7, 0.95):
        for r in (0.3, 0.6):
            worst = max(worst, abs(schwarz(lambda z: f(z, n, g), r, 0.12) - formula(n, g, r)))
print("2. Schwarzian of f against the formula: largest difference below 1e-7:", worst < 1e-7)
assert worst < 1e-7

# 3. The functions used in the proof exceed the conjectured value (r = 0.999).
def gamma(c, r): return (1 + r*r - (1-r)**2/c)/(2*r)
conj = lambda n: 2*(3 - 1/n)*(1 - 1/n)
print("3.  n   conjectured   |Sf(r)|(1-r^2)^2 at r = 0.999")
for n in (1, 2, 3, 4, 5, 6, 8, 10):
    r = .999; v = abs(formula(n, gamma(1 - 1/(2*n**3), r), r))*(1 - r*r)**2
    print("   %2d   %.6f      %.6f" % (n, conj(n), v)); assert v > conj(n)

# 4. The lower bound V(c) of Section 7 and its maximum over c.
def V(n, c):
    I = 0.0                                  # v = 1/x, integral over 0 < x < 1
    for i in range(12):
        for x, w in GL:
            y = (i + (x+1)/2)/12
            I += w/24*y**(2*n-2)/(c + (1-c)*y*y)**n
    I *= n
    return 2*n*n*(4*c*c - 4*c*(2*c-1)/n - (1 - 1/n**2)/I**2)
print("4.  n   conjectured   V(1)        max V(c)    at c")
for n in (2, 3, 4, 5, 10):
    lo, hi = .3, 1.0
    for _ in range(60):
        a, b = lo + (hi-lo)/3, hi - (hi-lo)/3
        if V(n, a) < V(n, b): lo = a
        else: hi = b
    print("   %2d   %.6f      %.6f    %.6f    %.4f" % (n, conj(n), V(n, 1), V(n, lo), lo))
    d = (V(n, 1) - V(n, 1 - 1e-5))/1e-5; a = 1/n
    assert abs(d + 8*a*(4-a)/(2+a)) < 1e-2 and abs(V(n, 1) - conj(n)) < 1e-9
pi = math.pi
closed = {2: 8 - 6/(pi-2)**2, 3: 18 - 256/(9*pi-24)**2, 4: 32 - 270/(15*pi-44)**2}
for n, x in closed.items(): assert abs(V(n, .5) - x) < 1e-9
print("    V(1/2) = %.4f, %.4f, %.4f for n = 2, 3, 4, equal to the closed forms in Section 7"
      % tuple(closed.values()))

# 5. The function g printed in the remark after Theorem 2 of the source, for lambda = 0, against
#    z/(1-z^2), in f^n = n * integral of g^n/xi.  Only the coefficient g3 of z^3 matters: a3 = n g3/(n+2).
for n in range(1, 8):
    a = Q(1, n)
    assert Q(n)*1/(n+2) == 1/(1+2*a) and Q(n)*Q(1, 3)/(n+2) == 1/(3*(1+2*a))
print("5. z/(1-z^2) gives a3 = 1/(1+2a); the printed function (g3 = 1/3) gives a third of that")

# 5b. The upper bound 2 + 4 beta (beta = 1 - alpha) at the origin: random coefficients of f' = phi' P^beta.
random.seed(2); worst = -9
unit = lambda: cmath.exp(2j*math.pi*random.random())*(1 if random.random() < .6 else random.random())
def positive():      # first coefficients of a function with positive real part and value 1 at 0
    c1 = 2*unit(); return c1, c1*c1/2 + unit()*(2 - abs(c1)**2/2)
for _ in range(200000):
    be = random.random() if random.random() < .8 else 1.0
    e = random.uniform(-math.pi/2, math.pi/2); ka = math.cos(e)*cmath.exp(-1j*e)
    (c1, c2), (d1, d2) = positive(), positive()
    B2, B3, p1, p2 = d1/2, (d2 + d1*d1)/6, ka*c1, ka*c2
    A2 = (2*B2 + be*p1)/2; A3 = (3*B3 + 2*be*B2*p1 + be*p2 + be*(be-1)/2*p1**2)/3
    x = (B3 - B2**2) - be/3*B2*p1 + be/3*(p2 - p1**2/2) - be**2/12*p1**2
    assert abs(A3 - A2**2 - x) < 1e-12
    worst = max(worst, 6*abs(x) - 2 - 4*be)
assert worst < 1e-9
print("5b. upper bound: 200000 random cases, none above 2 + 4 beta")

# 6. Random search over functions built from one, two or three boundary points. Evidence only.
def value(n, r, pts):    # pts: (point on the unit circle, weight), weights add to 1
    def G(s): return cmath.exp(-2*sum(m*cmath.log(1 - s*x) for x, m in pts))
    g0 = G(r)
    q = n*sum(w*t**(n-1)*(G(t*r)/g0)**n for t, w in panels(1 - r, GS))
    J = sum(m*(1 + x*r)/(1 - x*r) for x, m in pts)
    K = sum(m*2*x*r/(1 - x*r)**2 for x, m in pts)
    return abs(1 + 2*n*K - n*n*J*J + (n*n-1)/q**2)/(2*r*r)*(1 - r*r)**2
random.seed(1)
print("6.  n   largest value in a random search with up to three points")
for n in (2, 3, 4):
    best = (0, None)
    def trial(p):
        global best
        r = 1 - 10**(-p[0]); ms = [abs(x) + 1e-9 for x in p[4:]]; S = sum(ms)
        th = [2*math.atan((1-r)/(1+r)*math.tan(x/2)) for x in p[1:4]]
        v = value(n, r, [(cmath.exp(1j*t), m/S) for t, m in zip(th, ms)])
        if v > best[0]: best = (v, p)
    for _ in range(1500):
        trial([random.uniform(.01, 3)] + [random.uniform(-3, 3) for _ in range(3)] + [random.random() for _ in range(3)])
    step = .3
    for i in range(3000):
        p = [x + random.gauss(0, step) for x in best[1]]; p[0] = min(max(p[0], .01), 3); trial(p)
        if i % 300 == 299: step /= 2
    print("   %2d   %.4f" % (n, best[0]))
