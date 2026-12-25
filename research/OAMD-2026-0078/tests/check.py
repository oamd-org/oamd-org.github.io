"""Numerical checks for OAMD-2026-0078. Standard library only, a few seconds.

1. Random polygonal norms: for vectors x, z with ||x|| = 1 and ||z - x|| = ||z + x||, the least value of ||z + t x||
   is never below phi(||z||).
2. The maximum norm attains phi(r), and so does the hexagonal norm named in Section 8.
3. The sharper Dunkl-Williams bound of Corollary 3 on random vectors, and its equality case.
"""
import math
import random

ROOT = math.sqrt(2)
K = 3 - 2 * ROOT


def phi(r):
    return r / (2 - r) if r <= 2 - ROOT else r - K


def add(p, q, t=1.0):
    return (p[0] + t * q[0], p[1] + t * q[1])


def argmin(f, lo, hi, steps=130):
    for _ in range(steps):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(a) < f(b):
            hi = b
        else:
            lo = a
    return (lo + hi) / 2


def polygon_norm(rng, k):
    fs = [(math.cos(a) * s, math.sin(a) * s)
          for a, s in ((rng.uniform(0, math.pi), rng.uniform(0.3, 1.5)) for _ in range(k))]
    return lambda p: max(abs(f[0] * p[0] + f[1] * p[1]) for f in fs)


def random_norms(rng, trials):
    worst, used = 9.0, 0
    for _ in range(trials):
        norm = polygon_norm(rng, rng.randint(2, 6))
        a = rng.uniform(0, 2 * math.pi)
        x = (math.cos(a), math.sin(a))
        if norm(x) < 1e-2:
            continue
        x = (x[0] / norm(x), x[1] / norm(x))
        p = (rng.uniform(-1, 1), rng.uniform(-1, 1))
        scale = rng.choice([0.05, 0.3, 1.0, 2.0]) / max(norm(p), 1e-6)
        p = (p[0] * scale, p[1] * scale)
        lo, hi = -9.0, 9.0          # ||p + (s+1)x|| - ||p + (s-1)x|| does not decrease in s
        for _ in range(70):
            mid = (lo + hi) / 2
            if norm(add(p, x, mid + 1)) < norm(add(p, x, mid - 1)):
                lo = mid
            else:
                hi = mid
        z = add(p, x, (lo + hi) / 2)
        r = norm(z)
        if r < 1e-3 or abs(norm(add(z, x)) - norm(add(z, x, -1))) > 1e-9:
            continue
        least = norm(add(z, x, argmin(lambda t: norm(add(z, x, t)), -9, 9)))
        assert least >= phi(r) - 1e-9, (least, phi(r), r)
        worst = min(worst, least / r)
        used += 1
    return used, worst


def equality(r):
    top = lambda p: max(abs(p[0]), abs(p[1]))
    if r <= 2 - ROOT:
        cases = [(top, (1, -(1 - r)), (0, r))]
    else:
        q = r - 2 + ROOT
        hexagon = lambda p: max(abs(p[0]) + q * abs(p[1]), abs(r * p[1] - (ROOT - 1) * p[0]))
        cases = [(top, (1, -(ROOT - 1)), (q, r)), (hexagon, (1, 0), (0, 1))]
    for norm, x, z in cases:
        assert abs(norm(x) - 1) < 1e-12 and abs(norm(z) - r) < 1e-12
        m = norm(add(z, x))
        assert abs(m - norm(add(z, x, -1))) < 1e-12
        t = argmin(lambda s: norm(add(z, x, s)), -9, 9)
        assert abs(norm(add(z, x, t)) - phi(r)) < 1e-9
        # Corollary 3: u, v = (x + z)/m, (x - z)/m and weights a, b with (a - b)/(a + b) = t
        t = r / (2 - r) if r <= 2 - ROOT else ROOT - 1
        u, v = (add(x, z)[0] / m, add(x, z)[1] / m), (add(x, z, -1)[0] / m, add(x, z, -1)[1] / m)
        a, b = 1 + t, 1 - t
        d, s = norm(add(u, v, -1)), norm(add(u, v))
        left = norm((a * u[0] - b * v[0], a * u[1] - b * v[1]))
        assert b > 0 and abs(d / s - r) < 1e-12 and abs(left - (a + b) / 2 * s * phi(r)) < 1e-12


def dunkl_williams(rng, trials):
    for _ in range(trials):
        norm = polygon_norm(rng, rng.randint(2, 6))
        p = [(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(2)]
        n = [norm(q) for q in p]
        if min(n) < 1e-3:
            continue
        u, v = [(q[0] / k, q[1] / k) for q, k in zip(p, n)]
        d, s = norm(add(u, v, -1)), norm(add(u, v))
        if s < 1e-6:
            continue
        left = norm(add(p[0], p[1], -1))
        new, old = sum(n) / 2 * s * phi(d / s), sum(n) / 4 * d
        assert left >= new - 1e-9 and new >= old - 1e-12
        assert left >= sum(n) / 2 * (d - K * s) - 1e-9


if __name__ == "__main__":
    rng = random.Random(20261225)
    used, worst = random_norms(rng, 6000)
    print(f"random polygonal norms: {used} pairs, no violation; smallest ||z + t x|| / ||z|| seen: {worst:.4f}")
    for r in (0.01, 0.2, 0.5, 2 - ROOT, 0.6, 0.8, 1.0, 1.7, 4.0):
        equality(r)
    print("equality cases for nine lengths r, maximum norm and hexagonal norm: ok")
    dunkl_williams(rng, 20000)
    print("Corollary 3 on 20000 random pairs: ok, and its second bound is never weaker than the Dunkl-Williams inequality")
    print(f"phi(1) = {phi(1):.6f} = 2*sqrt(2) - 2, phi(1/5)/(1/5) = {phi(0.2) / 0.2:.6f} = 5/9")
