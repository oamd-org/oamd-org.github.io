"""Independent checks: exact rationals for the two examples, floating point for the rest. Runs in under a minute."""
from fractions import Fraction as Q
from math import sqrt, sin, cos, pi, floor, ceil
import random

# --- 1. The worked example, m = 4, and the triangle, m = 3, in exact arithmetic ------------------------
def example(name, rows, w, scale, t0, t1, corners):
    """rows: gradients a_i of the inequalities a_i . y <= 1; q = scale * (w(t-1)^2 - (1+w)(t^2+(k^2-1)s^2))"""
    m = len(rows); k = m - 1; r2 = Q(k + 1, k)
    assert sum(a for a, _ in rows) == 0 == sum(b for _, b in rows)
    h = (sum(a * a for a, _ in rows), sum(a * b for a, b in rows), sum(b * b for _, b in rows))
    assert h == (r2, 0, r2 * (k * k - 1))
    q = lambda t, s: scale * (w * (t - 1) ** 2 - (1 + w) * (t * t + (k * k - 1) * s * s))
    ok = lambda t, s: all(a * t + b * s <= 1 for a, b in rows)
    assert min(1 / a for a, _ in rows if a > 0) == t1 and max(1 / a for a, _ in rows if a < 0) == t0
    vert = set()
    for i in range(m):
        for j in range(i):
            (a, b), (c, d) = rows[i], rows[j]
            det = a * d - b * c
            if det:
                p = ((d - b) / det, (a - c) / det)
                if ok(*p): vert.add(p)
    assert vert == set(corners), vert
    out = min(q(t0, 0), q(t1, 0))
    qmin, qmax = q(1, 1), q(-w, 0)                      # Section 5, Step 4; here checked on corners and on samples
    assert all(qmin <= q(*p) <= qmax for p in vert) and ok(-w, 0)
    rnd = random.Random(1); V = sorted(vert)
    for _ in range(3000):
        x = sorted(Q(rnd.randrange(1001), 1000) for _ in range(2)); lam = (x[0], x[1] - x[0], 1 - x[1])
        p = tuple(sum(l * v[i] for l, v in zip(lam, V)) for i in (0, 1))
        assert ok(*p) and qmin <= q(*p) <= qmax
    print(f"{name}: q(1,0) = {q(1, 0)}, output {out}, min {qmin}, max {qmax}, quality {(qmax - out) / (qmax - qmin)}"
          f" = {float((qmax - out) / (qmax - qmin)):.6f}")
S = Q(1, 63)
example("m=4", [(-21 * S, -168 * S), (59 * S, 4 * S), (-37 * S, 100 * S), (-S, 64 * S)], Q(693, 2183), 2183,
        Q(-63, 37), Q(63, 59), [(1, 1), (Q(-67, 33), Q(-4, 33)), (Q(43, 39), Q(-20, 39))])
H = Q(1, 2)
example("m=3", [(-H, -3 * H), (Q(1), Q(0)), (-H, 3 * H)], H, 2, Q(-2), Q(1), [(1, 1), (-2, 0), (1, -1)])

# --- 2. The two bounds (floating point) ----------------------------------------------------------------
def phi(k, w): return (k / (k + 1) * (1 + sqrt(1 + 4 * (k + 1) / (k - 1) * w * w)) + w * w) / ((1 + w) * (k * k + w))
def up(k, z):
    c = (1 + 1 / k - 1 / k ** 2 - z * z - (z - 1 / k) ** 2 / (k - 2)) / 2
    if c <= 0 or z < 1 / k: return 9.0
    w = z / (2 * c)
    return (1 / c + w * w) / ((1 + w) * (k * k + w)) if w <= 1 else 9.0
def least(f, a, b, n=2000):
    for _ in range(4):
        x = min((a + (b - a) * i / n for i in range(n + 1)), key=f); d = (b - a) / n; a, b = max(a, x - 2 * d), min(b, x + 2 * d)
    return f(x), x
print("m=3 lower bound", least(lambda w: phi(2, w), 0, 1))
for m in (4, 5, 6, 7, 8, 10, 15, 20, 50, 100, 1000):
    k = m - 1; lo, w = least(lambda w: phi(k, w), 0, 1); hi, z = least(lambda z: up(k, z), 1 / k, 0.99)
    print(f"m={m}: no search {1 / k ** 2:.8g}  lower {lo:.8g}  upper {hi:.8g} (z={z:.4f})  gap {100 * (hi / lo - 1):.4f} %  m^2 * bounds {m * m * lo:.5f} {m * m * hi:.5f}")
print("kappa, w0 =", least(lambda w: (1 + sqrt(1 + 4 * w * w) + w * w) / (1 + w), 0, 3))

# --- 3. The line lemma on random data -------------------------------------------------------------------
rnd = random.Random(7); worst = 9.0
for _ in range(60000):
    m = rnd.randrange(3, 9); k = m - 1; r2 = (k + 1) / k
    v = [rnd.gauss(0, 1) * rnd.choice((0.05, 1, 3)) for _ in range(m)]; a = sum(v) / m; v = [x - a for x in v]
    n = sqrt(r2 / sum(x * x for x in v)); v = [x * n for x in v]
    w = rnd.random() * min(1, (k - 1) / 2); M = sqrt(k / (k + 1) * (1 + sqrt(1 + 4 * (k + 1) / (k - 1) * w * w)) + w * w)
    worst = min(worst, max(1 / max(v) - (M - w), -1 / min(v) - (M + w)))
print("line lemma: smallest slack in 60000 random tests", worst); assert worst > -1e-12

# --- 4. Search for the worst quadratic function on a triangle (all triangles are affinely equivalent) ----
R = sqrt(2 / 3); E = [(R * cos(pi / 2 + 2 * pi * i / 3), R * sin(pi / 2 + 2 * pi * i / 3)) for i in range(3)]
def cross(a, b):
    d = a[0] * b[1] - a[1] * b[0]; return ((b[1] - a[1]) / d, (a[0] - b[0]) / d)
V = [cross(E[i], E[(i + 1) % 3]) for i in range(3)]
def quality(th, a, b, c):
    """x^ = u on the circle |u|^2 = 3/2, multiplier 1, second-order form [[a^2, ab], [ab, b^2+c^2]]"""
    P = (a * a, a * b, b * b + c * c); u = (sqrt(1.5) * cos(th), sqrt(1.5) * sin(th))
    def q(x):
        d, e = x[0] - u[0], x[1] - u[1]
        return (1.5 - x[0] ** 2 - x[1] ** 2 + P[0] * d * d + 2 * P[1] * d * e + P[2] * e * e) / 2
    def on(A, B):
        f, g, h = q(A), q(B), q(((A[0] + B[0]) / 2, (A[1] + B[1]) / 2)); al = 2 * (f + g - 2 * h); be = g - f - al
        t = -be / (2 * al) if al else 0
        return [f, g] + ([q((A[0] + t * (B[0] - A[0]), A[1] + t * (B[1] - A[1])))] if 0 < t < 1 else [])
    vals = sum((on(V[i], V[(i + 1) % 3]) for i in range(3)), [])
    h11, h22 = P[0] - 1, P[2] - 1; g = (P[0] * u[0] + P[1] * u[1], P[1] * u[0] + P[2] * u[1]); D = h11 * h22 - P[1] ** 2
    if abs(D) > 1e-14:
        x = ((g[0] * h22 - g[1] * P[1]) / D, (h11 * g[1] - P[1] * g[0]) / D)
        if all(e[0] * x[0] + e[1] * x[1] <= 1 for e in E): vals.append(q(x))
    s = [e[0] * u[0] + e[1] * u[1] for e in E]; hi = 1 / max(s); lo = 1 / min(s)
    return (max(vals) - min(on((lo * u[0], lo * u[1]), (hi * u[0], hi * u[1])))) / (max(vals) - min(vals))
rnd = random.Random(3); best = 9.0
for _ in range(250):
    x = [rnd.uniform(0, 2 * pi)] + [rnd.gauss(0, 1) for _ in range(3)]; f = quality(*x); st = 0.5
    for _ in range(2500):
        y = [v + rnd.gauss(0, st) for v in x]; g = quality(*y)
        if g < f: x, f, st = y, g, st * 1.3
        else: st = max(st * 0.97, 1e-9)
    best = min(best, f)
print("triangle: smallest quality found by a random search", best); assert best > 0.300996
