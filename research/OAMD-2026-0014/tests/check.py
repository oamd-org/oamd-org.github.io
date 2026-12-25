"""Two independent checks. Plain Python, no extra packages, about ten seconds.

Part 1 checks the numbers of the worked example (Section 4) in exact rational arithmetic.

Part 2 tests Theorem B for mu = 1, L = 3 without using the proof. The data of a sharp step are value and gradient at the minimiser,
x0 and x1. For a further point z, a value and a gradient g at z come from a function of the class if and only if they satisfy the
interpolation conditions of Taylor, Hendrickx and Glineur with the three data points. These conditions have the form
    max_k A_k(g) <= f(z) <= min_k B_k(g)      with explicit quadratics A_k (convex) and B_k (concave).
The freedom left at z is measured by  S(z) = max over g of ( min_k B_k(g) - max_k A_k(g) ),  a concave problem in two variables.
S(z) = 0 means that f(z) is fixed, S(z) > 0 that it is not. Theorem B says that S(z) = 0 exactly on the rectangle.
"""
from fractions import Fraction as Fr

# ---------- Part 1 ----------
mu, L = Fr(1), Fr(3)
q = (L-mu)/(L+mu)
f = lambda u, v: (u*u+3*v*v)/2
h = lambda u, v: f(u, v)+max(u-1, Fr(0))**2
grad_f = lambda u, v: (u, 3*v)
grad_h = lambda u, v: (u+2*max(u-1, Fr(0)), 3*v)
for name, fun, grad in (('f', f, grad_f), ('h', h, grad_h)):
    x = (Fr(1), Fr(1, 3))
    path = [x]
    for k in range(6):
        g = grad(*x)
        y = (x[0]-g[0]/2, x[1]-g[1]/2)              # step length 2/(L+mu) = 1/2
        assert sum(a*b for a, b in zip(grad(*y), g)) == 0   # a convex function is smallest on the line where this holds
        assert fun(*y) == q*q*fun(*x)
        x = y
        path.append(x)
    assert path[1] == (Fr(1, 2), Fr(-1, 6)) and path[2] == (Fr(1, 4), Fr(1, 12))
    print(name, 'path:', ' '.join(f'({a},{b})' for a, b in path[:4]), ' every value is 1/4 of the one before')
for t in range(5):
    t = Fr(t, 4)
    assert f(1-t, Fr(1, 3)-t) == Fr(2, 3)-2*t+2*t*t
assert f(Fr(1), Fr(1, 3)) == Fr(2, 3) and f(Fr(1, 2), Fr(-1, 6)) == Fr(1, 6)
assert f(Fr(3, 2), Fr(0)) == Fr(9, 8) and h(Fr(3, 2), Fr(0)) == Fr(11, 8) and f(Fr(1), Fr(-1, 6)) == Fr(13, 24)
print('values at (3/2,0):', f(Fr(3, 2), Fr(0)), h(Fr(3, 2), Fr(0)), ' value at the corner (1,-1/6):', f(Fr(1), Fr(-1, 6)))

# ---------- Part 2 ----------
mu, L, q = 1.0, 3.0, 0.5
p, r = 1.0, 1/3                                   # p = (1,0), r = (0,1/3)
points = [(0.0, 0.0), (p, r), (q*p, -q*r)]
data = [((x, y), (mu*x, L*y), (mu*x*x+L*y*y)/2) for x, y in points]

def low(a, b):
    """Least value at a[0] allowed by b = (point, gradient, value) if the gradient at a[0] is a[1]."""
    (x, g), (y, k, e) = a, b
    d = (x[0]-y[0], x[1]-y[1])
    v = (g[0]-k[0], g[1]-k[1])
    dot = lambda s, t: s[0]*t[0]+s[1]*t[1]
    return e+dot(k, d)+(dot(v, v)/L+mu*dot(d, d)-2*mu/L*dot(v, d))/(2*(1-mu/L))

def slack(z, g):
    lower = max(low((z, g), k) for k in data)
    upper = min(k[2]-low((k[0], k[1]), (z, g, 0.0)) for k in data)
    return upper-lower

def largest(fun, a, b, n=70):
    for _ in range(n):
        c, d = a+(b-a)/3, b-(b-a)/3
        if fun(c) < fun(d):
            a = c
        else:
            b = d
    return fun((a+b)/2)

def freedom(z):
    c = (mu*z[0], L*z[1])
    return largest(lambda u: largest(lambda w: slack(z, (u, w)), c[1]-4, c[1]+4), c[0]-4, c[0]+4)

inside, outside, corner = [], [], []
for i in range(-2, 13, 2):
    for t in (-0.7, -0.55, -0.5, -0.45, -0.2, 0.0, 0.4, 0.9, 1.0, 1.1):
        s = i/10
        a, b = (s+t)/2, (s-t)/(2*q)               # z = a x0 + b x1
        triangle = a >= -1e-12 and b >= -1e-12 and a+b <= 1+1e-12
        value = freedom((s*p, t*r))
        if 0 <= s <= 1 and -q <= t <= 1:
            inside.append(value)
            if not triangle:
                corner.append(value)
        else:
            outside.append(value)
print(f'{len(inside)} points in the rectangle, {len(corner)} of them outside the triangle: largest freedom {max(inside):.1e}')
print(f'{len(outside)} points outside the rectangle: smallest freedom {min(outside):.1e}')
assert max(inside) < 1e-9 and min(outside) > 1e-5
print('all checks passed')
