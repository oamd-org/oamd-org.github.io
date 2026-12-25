"""Numerical illustration for the theorems on alpha-convex functions with a gap. Not part of the proof.

F = 1 + F_p z^p + ... is a random function with positive real part, F = (1+w)/(1-w) with w = z^p times a
finite Blaschke product. The solution Q of
alpha z Q' = 1 - F Q, Q = 1 + q_p z^p + ..., is computed from its recursion, and its zeros in |z| < R are
counted with the argument principle. Python standard library only.
"""
import cmath
import math
import random

N, R, M = 260, 0.9, 1200
random.seed(98)
CIRCLE = [R * cmath.exp(2j * math.pi * j / M) for j in range(M)]


def schur(p, first=None):
    """Coefficients of F = (1+w)/(1-w), w = z^p * (finite Blaschke product of degree 1 to 3)."""
    while True:
        zeros = [cmath.rect(math.sqrt(random.random()) * 0.98, 2 * math.pi * random.random())
                 for _ in range(random.randint(1, 3))]
        if first is None:
            break
        rest = math.prod(abs(c) for c in zeros[1:])
        if first <= rest * 0.98:
            zeros[0] = cmath.rect(first / rest, 2 * math.pi * random.random())
            break
    b = [cmath.exp(2j * math.pi * random.random())] + [0j] * N
    for c in zeros:                                  # multiply by (z - c)/(1 - conj(c) z)
        t = [(b[n - 1] if n else 0) - c * b[n] for n in range(N + 1)]
        for n in range(1, N + 1):
            t[n] += c.conjugate() * t[n - 1]
        b = t
    w = [0j] * p + b[:N + 1 - p]
    F = [1 + 0j] + [0j] * N                          # F (1 - w) = 1 + w
    for n in range(1, N + 1):
        F[n] = w[n] + sum(w[k] * F[n - k] for k in range(p, n + 1))
    return F


def solve(F, p, al):
    q = [1 + 0j] + [0j] * N
    for n in range(p, N + 1):
        q[n] = -sum(F[k] * q[n - k] for k in range(p, n + 1)) / (1 + al * n)
    return q


def zeros(q):
    vals = []
    for z in CIRCLE:
        s = 0j
        for c in reversed(q):
            s = s * z + c
        vals.append(s)
    return round(sum(cmath.phase(vals[j] / vals[j - 1]) for j in range(M)) / (2 * math.pi))


def rho(p, al):
    A = -al
    return 2 * abs(1 + p * al) * ((p + 1) * A - 2) / (2 - (p - 1) * A)


def family(al, c, t, terms=400, radius=0.97, points=900):
    """True if Q has a zero in |z| < radius, for w = e^(it) z (z+c)/(1+cz)."""
    e = cmath.exp(1j * t)
    den, nu = [1, c - e * c, -e], [1, c + e * c, e]                # F = nu/den
    q = [1 + 0j]
    for n in range(1, terms + 1):                                  # den * al z Q' = den - nu * Q
        s = den[n] if n < 3 else 0
        for k in (1, 2):
            if n >= k:
                s -= (nu[k] + den[k] * al * (n - k)) * q[n - k]
        q.append(s / (1 + al * n))
    vals = []
    for j in range(points):
        z, s = radius * cmath.exp(2j * math.pi * j / points), 0j
        for x in reversed(q):
            s = s * z + x
        vals.append(s)
    return round(sum(cmath.phase(vals[j] / vals[j - 1]) for j in range(points)) / (2 * math.pi)) != 0


def edge(c, b, n=4000):
    """R(1) = 1 - b * integral over (0,1) of t^(-b-1) ((1+2ct+t^2)^b - 1) dt, Simpson's rule after t = u^3."""
    def g(u):
        t = u ** 3
        return 3 * u * u * t ** (-b - 1) * ((1 + 2 * c * t + t * t) ** b - 1)
    s = 6 * b * c + g(1)                              # for b = 2/3 the integrand tends to 6bc at u = 0
    s += sum((4 if k % 2 else 2) * g(k / n) for k in range(1, n))
    return 1 - b * s / (3 * n)


if __name__ == "__main__":
    print("1. Theorem A: random F with a gap of order p. How many of 8 solutions Q have a zero in |z| < 0.9")
    for p, als in ((2, (-1.3, -1, 0.7)), (3, (-1, -2 / 3, 0.4)), (4, (-0.8, -0.5, 1.5))):
        for al in als:
            bad = sum(zeros(solve(schur(p), p, al)) != 0 for _ in range(8))
            print(f"   p = {p}, alpha = {al:7.4f}: {bad}")
            assert bad == 0
    print("2. The function F = (1+z^p)/(1-z^p) for alpha = -c/p. Zeros of Q in |z| < 0.9")
    for p in (2, 3, 4):
        for c in (2.2, 2, 1.6, 0.7):
            F = [1 + 0j] + [2 + 0j if n % p == 0 else 0j for n in range(1, N + 1)]
            k = zeros(solve(F, p, -c / p))
            print(f"   p = {p}, alpha = {-c/p:7.4f}: {k}")
            assert (k == 0) == (c >= 2)
    print("3. Theorem B (b): random F with |F_p| equal to the bound. How many of 8 have a zero of Q")
    for p, al in ((1, -1.5), (1, -1.2), (2, -0.85), (3, -0.6)):
        r = rho(p, al)
        bad = 0
        for _ in range(8):
            F = schur(p, r / 2)
            assert abs(abs(F[p]) - r) < 1e-9
            bad += zeros(solve(F, p, al)) != 0
        print(f"   p = {p}, alpha = {al:7.4f}, bound {r:.4f}: {bad}")
        assert bad == 0
    print("4. How much room is left in Theorem B (b): p = 1, alpha = -1.5, bound 0.5, F = (1+w)/(1-w) with")
    print("   w = e^(it) z (z+c)/(1+cz), so |F_1| = 2c. Smallest |F_1| for which Q has a zero in |z| < 0.97,")
    print("   found by bisection (a zero closer to the circle would be missed)")
    for deg in (0, 60, 120, 150, 180):
        lo, hi = 0.0, 0.999
        for _ in range(10):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if family(-1.5, mid, math.radians(deg)) else (mid, hi)
        print(f"   t = {deg:3d} degrees: {2 * hi:.3f}")
        assert 2 * hi > 0.5
    print("5. The case t = 180 degrees of part 4 is F = (1-z^2)/(1+2cz+z^2). The limit R(1) of the function R in Step 3")
    for d in (0.5, 0.54, 0.541, 0.572):
        a = edge(d / 2, 2 / 3)
        assert abs(a - edge(d / 2, 2 / 3, 8000)) < 1e-6
        print(f"   |F_1| = {d:.3f}: R(1) = {a:8.5f}" + (", so Q has a zero in (0,1)" if a < 0 else ""))
        assert (a < 0) == (d > 0.5407)
    print("all checks passed")
