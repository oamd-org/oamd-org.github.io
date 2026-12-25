"""Numeric checks for the planar burst-erasure value. Standard library only.

They do not use the Lean files. Run: python3 check.py
"""
import cmath
import math
import random

TOL = 1e-9
random.seed(20261225)


def short_inverse(L, n):
    """Smallest r >= 1 with r*L congruent to 1 or -1 modulo n."""
    return next(r for r in range(1, n) if (r * L) % n in (1, n - 1))


def value(n, L):
    if math.gcd(n, L) > 1:
        return L / n
    r = short_inverse(L, n)
    assert 2 * r <= n
    return (L + math.sin(math.pi / n) / math.sin(r * math.pi / n)) / n


def largest_eigenvalue(vectors):
    """Largest eigenvalue of the sum of v v^T over plane vectors v."""
    a = sum(x * x for x, _ in vectors)
    b = sum(x * y for x, y in vectors)
    c = sum(y * y for _, y in vectors)
    return (a + c) / 2 + math.hypot((a - c) / 2, b)


def worst(vectors, L):
    n = len(vectors)
    return max(largest_eigenvalue([vectors[(j + k) % n] for k in range(L)]) for j in range(n))


def lines(angles):
    s = math.sqrt(2 / len(angles))
    return [(s * math.cos(t), s * math.sin(t)) for t in angles]


def is_parseval(vectors):
    a = sum(x * x for x, _ in vectors)
    b = sum(x * y for x, y in vectors)
    c = sum(y * y for _, y in vectors)
    return max(abs(a - 1), abs(b), abs(c - 1)) < TOL


def best_design(n, L):
    g = math.gcd(n, L)
    step = math.pi / g if g > 1 else math.pi * short_inverse(L, n) / n
    return lines([step * j for j in range(n)])


# 1. The stated designs are Parseval and attain the stated value.
pairs = 0
for n in range(2, 41):
    for L in range(1, n):
        v = best_design(n, L)
        assert is_parseval(v), (n, L)
        assert abs(worst(v, L) - value(n, L)) < TOL, (n, L)
        pairs += 1
print("designs attain the value for", pairs, "pairs with n <= 40")

# 2. The frequency minimum, by listing every nonzero frequency.
for n in range(2, 81):
    for L in range(1, n):
        gains = [abs(sum(cmath.exp(2j * math.pi * m * k / n) for k in range(L))) for m in range(1, n)]
        assert abs((L + min(gains)) / n - value(n, L)) < 1e-8, (n, L)
print("frequency minimum agrees for all pairs with n <= 80")


# 3. Search for a better equal-power Parseval frame by random improvement.
def close_up(z):
    """Replace the last two units so that the sum is zero, if possible."""
    s = -sum(z[:-2])
    if abs(s) > 2 or abs(s) < 1e-12:
        return None
    turn = math.acos(abs(s) / 2)
    return z[:-2] + [cmath.exp(1j * (cmath.phase(s) + turn)), cmath.exp(1j * (cmath.phase(s) - turn))]


def peak(z, L):
    n = len(z)
    return max(abs(sum(z[(j + k) % n] for k in range(L))) for j in range(n))


tested, closest = 0, math.inf
for n in range(4, 10):
    for L in range(2, n - 1):
        low = n * value(n, L) - L
        for _ in range(6):
            z = None
            while z is None:
                z = close_up([cmath.exp(2j * math.pi * random.random()) for _ in range(n)])
            score, size = peak(z, L), 0.5
            for _ in range(1500):
                new = close_up([u * cmath.exp(1j * random.gauss(0, size)) for u in z])
                if new is None:
                    continue
                tested += 1
                p = peak(new, L)
                assert p >= low - TOL, (n, L, p, low)
                if p < score:
                    z, score = new, p
                else:
                    size = max(size * 0.995, 1e-3)
            if low > 0:
                closest = min(closest, score - low)
print("random search:", tested, "frames tested, none below the value; smallest gap %.4f" % closest)

# 4. The worked example.
root5 = math.sqrt(5)
good = worst(lines([2 * math.pi * j / 5 for j in range(5)]), 2)
plain = worst(lines([math.pi * j / 5 for j in range(5)]), 2)
assert abs(good - (3 + root5) / 10) < TOL and abs(plain - (5 + root5) / 10) < TOL
assert abs(plain - good - 1 / 5) < TOL
print("n=5, L=2: best order %.6f, order by angle %.6f" % (good, plain))

# 5. Unequal power reaches 1/k with kL+1 measurements, equal power does not.
for k in range(2, 8):
    for L in range(2, 8):
        base = [(1 / math.sqrt(L - 1), 0.0)] * (L - 1) + [(0.0, 1.0)]
        v = [(x / math.sqrt(k), y / math.sqrt(k)) for _ in range(k) for x, y in base]
        half = (v[-1][0] / math.sqrt(2), v[-1][1] / math.sqrt(2))
        v = v[:-1] + [half, half]
        assert len(v) == k * L + 1 and is_parseval(v)
        assert abs(worst(v, L) - 1 / k) < TOL
        assert value(k * L + 1, L) > 1 / k + TOL
print("unequal power reaches 1/k for 2 <= k, L <= 7; the equal-power value is larger each time")

# 6. Ring lattices: the smallest nonzero Laplacian eigenvalue sits at index 1, sometimes tied.
def ring(N, m, t):
    return 2 * sum(1 - math.cos(2 * math.pi * j * t / N) for j in range(1, m + 1))


for N in range(4, 61):
    for m in range(1, N // 2):
        assert all(ring(N, m, t) >= ring(N, m, 1) - TOL for t in range(1, N))
print("ring lattices N <= 60: index 1 is minimal; N=8, m=3 gives %.6f at index 1 and %.6f at index 3"
      % (ring(8, 3, 1), ring(8, 3, 3)))

# 7. Bursts must be cyclic: n = 5, L = 3, a frame whose bursts inside the list all have error 0.7.
a = complex(-1, math.sqrt(15)) / 4
v = lines([cmath.phase(z) / 2 for z in (a, a.conjugate(), 1, a, a.conjugate())])
assert is_parseval(v)
inside = [largest_eigenvalue(v[j:j + 3]) for j in range(3)]
assert max(abs(e - 0.7) for e in inside) < TOL
assert abs(value(5, 3) - (5 + root5) / 10) < TOL and worst(v, 3) > value(5, 3)
print("n=5, L=3: errors %.4f %.4f %.4f for bursts inside the list, %.4f for cyclic bursts, best cyclic value %.4f"
      % (*inside, worst(v, 3), value(5, 3)))
print("all checks passed")
