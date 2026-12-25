"""Numerical checks for OAMD-2026-0067 (Python standard library only, floating-point numbers).

They illustrate the statements. They are not part of the proofs.
"""
import itertools
import math
import random

R5 = math.sqrt(5)
PHI = (1 + R5) / 2


def eigenvalues(a):
    """Eigenvalues of a small symmetric matrix, by Jacobi rotations."""
    a = [row[:] for row in a]
    n = len(a)
    for _ in range(60):
        off = sum(a[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-18:
                    continue
                t = 0.5 * math.atan2(2 * a[p][q], a[q][q] - a[p][p])
                c, s = math.cos(t), math.sin(t)
                for k in range(n):
                    a[k][p], a[k][q] = c * a[k][p] - s * a[k][q], s * a[k][p] + c * a[k][q]
                for k in range(n):
                    a[p][k], a[q][k] = c * a[p][k] - s * a[q][k], s * a[p][k] + c * a[q][k]
    return sorted(a[i][i] for i in range(n))


def gram(rows, d):
    return [[sum(r[i] * r[j] for r in rows) for j in range(d)] for i in range(d)]


def constants(rows):
    """L^2 and U^2 from Lemma 1."""
    d, m = len(rows[0]), len(rows)
    low = math.inf
    for mask in range(2 ** (m - 1)):
        one = [rows[i] for i in range(m) if mask >> i & 1]
        two = [rows[i] for i in range(m) if not mask >> i & 1]
        low = min(low, eigenvalues(gram(one, d))[0] + eigenvalues(gram(two, d))[0])
    return low, eigenvalues(gram(rows, d))[-1]


def beta(rows):
    low, up = constants(rows)
    return math.sqrt(up / low) if low > 1e-15 else math.inf


def spread(rows):
    e = eigenvalues(gram(rows, len(rows[0])))
    return e[-1] - e[0]


def quotient(rows, x, y):
    dot = lambda a, b: sum(p * q for p, q in zip(a, b))
    top = sum((abs(dot(a, x)) - abs(dot(a, y))) ** 2 for a in rows)
    minus = sum((p - q) ** 2 for p, q in zip(x, y))
    plus = sum((p + q) ** 2 for p, q in zip(x, y))
    return top / min(minus, plus)


def report(name, rows, expected):
    value = beta(rows)
    print(f"   {name:34s} {value:.6f}   expected {expected:.6f}")
    assert abs(value - expected) < 1e-9


rng = random.Random(67)
gauss = lambda m, d: [[rng.gauss(0, 1) for _ in range(d)] for _ in range(m)]

print("1. Lemma 1 against direct sampling (random frames, 4000 random pairs x, y each)")
for m, d in ((4, 2), (5, 2), (5, 3), (6, 3)):
    rows = gauss(m, d)
    low, up = constants(rows)
    values = [quotient(rows, *gauss(2, d)) for _ in range(4000)]
    assert low - 1e-12 <= min(values) and max(values) <= up + 1e-12
    print(f"   m={m} d={d}: L^2 {low:.4f} <= {min(values):.4f} ... {max(values):.4f} <= U^2 {up:.4f}")

print("2. Condition numbers of the frames in the text")
three = [(math.sqrt(2 / 3) * math.cos(k * math.pi / 3), math.sqrt(2 / 3) * math.sin(k * math.pi / 3))
         for k in range(3)]
report("three directions in the plane", three, math.sqrt(3))
report("(1,0), (0,1), (1,1)", [(1, 0), (0, 1), (1, 1)], math.sqrt(6 / (3 - R5)))
icosahedron = [(0, 1, PHI), (0, 1, -PHI), (1, PHI, 0), (1, -PHI, 0), (PHI, 0, 1), (PHI, 0, -1)]
report("icosahedron", icosahedron, math.sqrt((5 + R5) / 2))
cone = [(1 / R5, math.sqrt(.4) * math.cos(2 * math.pi * j / 5), math.sqrt(.4) * math.sin(2 * math.pi * j / 5))
        for j in range(5)]
report("five vectors on a cone", cone, (5 + R5) / 2)

print("3. The tie in Section 3")
a, b = math.sqrt(.075), math.sqrt(.9)
tight = [(math.sqrt(.7), 0), (a, .5), (a, .5), (a, -.5), (a, -.5)]
loose = [(p, b * q) for p, q in tight]
for name, rows in (("tight", tight), ("not tight", loose)):
    low, up = constants(rows)
    print(f"   {name:10s} L^2 {low:.6f}  U^2 {up:.6f}  largest minus smallest eigenvalue {spread(rows):.3f}")
    assert abs(low - .3) < 1e-9 and abs(up - 1) < 1e-9
t, h = .05, .7
better = [(math.sqrt(1 - t * (1 - h)) * p, q) if q == 0 else (math.sqrt(1 + t * h) * p, q) for p, q in tight]
low, up = constants(better)
print(f"   Step 4 with t = {t}: L^2 {low:.6f} (formula {.3 + t * .3 * .7:.6f}), U^2 {up:.6f}")
assert abs(low - (.3 + t * .3 * .7)) < 1e-9 and abs(up - 1) < 1e-9

print("4. Theorems 2 and 3 against other frames in space")
for m, best_frame, best in ((5, cone, (5 + R5) / 2), (6, icosahedron, math.sqrt((5 + R5) / 2))):
    least = min(beta(gauss(m, 3)) for _ in range(1500))
    near = min(beta([[x * (1 + rng.gauss(0, .01)) + rng.gauss(0, .01) for x in r] for r in best_frame])
               for _ in range(1500))
    print(f"   m={m}: theorem {best:.5f}, least of 1500 random frames {least:.5f}, "
          f"least of 1500 small changes of the best frame {near:.5f}")
    assert min(least, near) >= best - 1e-9
print("All checks passed.")
