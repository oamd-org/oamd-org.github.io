"""Independent numerical check of the four-node probability p(eps).

This does not use the coordinates of the proof. It uses the known density of the
skewness S of four points whose direction is uniform on the sphere (McKay 1933,
quoted from Lawford, arXiv:2609.29976, Corollary 2):
    g(S) = 2F1(1/3, 2/3; 1; 1 - 3 S^2/4) / (2 sqrt 3)   for 0 < |S| < 2/sqrt 3,
and g(S) = 0 for |S| > 2/sqrt 3. Only |S| < 0.31 occurs below, so the code uses the formula alone.
With mean a, second moment s, third moment t and v = s - a^2 this gives
    p(eps) = integral over the box of (2 pi / v) g((t - 3 a s + 2 a^3) / v^(3/2)).
The hypergeometric function is computed by the cubic arithmetic-geometric mean
of Borwein and Borwein: 2F1(1/3,2/3;1;1-x^3) = 1/M(1,x).
Floating-point arithmetic, no error bounds. Standard library only.
"""
from math import log, pi, sqrt, cos, exp, sinh, cosh

def hyp(z3):
    a, b = 1.0, z3 ** (1 / 3)
    while abs(a - b) > 1e-15 * a:
        a, b = (a + 2 * b) / 3, (b * (a * a + a * b + b * b) / 3) ** (1 / 3)
    return 1 / a

def g(S):
    return hyp(0.75 * S * S) / (2 * sqrt(3))

def legendre(n):
    out = []
    for i in range(1, n + 1):
        x = cos(pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            d = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / d; x -= dx
            if abs(dx) < 1e-15: break
        out.append((x, 2 / ((1 - x * x) * d * d)))
    return out

# double-exponential rule on (0,1); distance from 0 is kept accurately
DE = []
h = 0.16
for k in range(-26, 27):
    u = k * h
    y = 1 / (1 + exp(-pi * sinh(u)))
    w = h * pi * cosh(u) * y * (1 / (1 + exp(pi * sinh(u))))
    DE.append((y, w))
GL = legendre(10)

def p(eps):
    r = eps / 2; total = 0.0
    for y, wa in DE:                      # a and -a contribute equally
        a = r * y
        for x, ws in GL:
            s = 1 / 3 + r * x; v = s - a * a; q = v ** 1.5
            c = 3 * a * s - 2 * a ** 3    # location of the logarithmic singularity in t
            inner = 0.0
            for lo, hi in ((c, r), (-r, c)):
                L = hi - lo
                if L == 0: continue
                sg = 1 if L > 0 else -1; L = abs(L)
                inner += sg * L * sum(w * g(L * z / q) for z, w in DE)
            total += 2 * r * wa * r * ws * 2 * pi / v * inner
    return total

print(" eps      p(eps)          3 eps^3 Lam     ratio-1       lower        upper        (p-3e^3 Lam)/e^5 - (75/16) log(1/e)")
for eps in (0.01, 0.005, 0.002, 0.001, 0.0001):
    lam = log(1 / eps) + log(2 / sqrt(3)) + 1.5
    m = 3 * eps ** 3 * lam; v = p(eps)
    lo, hi = m * (1 - 25 * eps) ** 2, m * (1 + 25 * eps) ** 2
    assert lo < v < hi and abs(v - m) <= 170 * eps ** 4 * lam
    print(f"{eps:7.4f}  {v:.8e}  {m:.8e}  {v/m-1:.3e}  {lo:.5e}  {hi:.5e}  {(v-m)/eps**5 - 75/16*log(1/eps):.3f}")
print("All values lie between the two bounds of the theorem.")
print("For comparison with simulate.txt (eps above 1/100 is outside the theorem):")
for eps in (0.05, 0.02, 0.01):
    print(f"eps {eps:.2f}  p = {p(eps):.4e}")
