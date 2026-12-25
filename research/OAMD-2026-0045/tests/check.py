"""Independent checks (exact rationals where stated, otherwise floating point). Runs in a few seconds."""
from fractions import Fraction as Q
from math import sqrt

# --- 1. The worked example, m = 3, exact ------------------------------------------------------------
m = 3
w = Q(5, 23); s = Q(27, 23); X = 1 + s
assert s * s == 1 + Q(4 * (m + 1), m - 1) * w * w
M2 = Q(m, m + 1) * X + w * w
d = 2 * w * (m + 1) / (m * (m - 1) * X)
be = Q(m + 1, m) - m * (m - 1) * d * d; ka = m * (m - 1) * d * (1 + d); ga = 2 * m - be - 2 * ka
assert (d, be, ka, ga) == (Q(2, 15), Q(92, 75), Q(68, 75), Q(74, 25))
a = [((m - 1) * d, -(m - 1) * (1 + d))] + [(-d, 1 + d)] * (m - 1)
assert sum(x for x, _ in a) == 0 and sum(y for _, y in a) == 0 and be * ga - ka * ka > 0
h = (be + sum(x * x for x, _ in a), ka + sum(x * y for x, y in a), ga + sum(y * y for _, y in a))
assert h == (Q(4, 3), 0, Q(4, 3) * 8)
f = lambda t, u: 5 * (t - 1) ** 2 - 28 * (t * t + 8 * u * u)
g1 = lambda t, u: 1 - a[0][0] * t - a[0][1] * u - (be * t * t + 2 * ka * t * u + ga * u * u) / 2
g2 = lambda t, u: 1 - a[1][0] * t - a[1][1] * u
assert g1(1, 1) == 0 == g2(1, 1) and f(1, 1) == -252 and f(-w, 0) == Q(140, 23) and f(1, 0) == -28
# ends of the segment: t = -w +- M; f(t,0) = 23 (w^2 + w - (t+w)^2); g1(t,0) = 0 iff (t+w)^2 = M^2
assert be / 2 * 2 * w == a[0][0] and 1 + be / 2 * w * w == be / 2 * M2
out = 23 * (w * w + w - M2)
assert out == Q(-65, 2)
qual = (Q(140, 23) - out) / (Q(140, 23) + 252)
print("example m=3: output value", out, " quality", qual, "=", float(qual))

# --- 2. The table and the range of m for which the extremal instance exists (floating point) ----------
def Xf(m, w): return 1 + sqrt(1 + 4 * (m + 1) / (m - 1) * w * w)
def phi(m, w): return (m * Xf(m, w) + (m + 1) * w * w) / ((m + 1) * (1 + w) * (m * m + w))
def argmin(fun, lo=0.0, hi=1.0, n=20000):
    i = min(range(n + 1), key=lambda i: fun(lo + (hi - lo) * i / n))
    lo, hi = max(lo, lo + (hi - lo) * (i - 1) / n), lo + (hi - lo) * (i + 1) / n
    for _ in range(80):
        x, y = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if fun(x) < fun(y): hi = y
        else: lo = x
    return (lo + hi) / 2
def psd(m, w):
    d = 2 * w * (m + 1) / (m * (m - 1) * Xf(m, w)); r = (m + 1) / m
    return (r + m * (m - 1) * d) ** 2 <= 2 * m * (r - m * (m - 1) * d * d)
for m in range(2, 18):
    x = argmin(lambda w: phi(m, w), n=2000)
    print(f"m={m:2d} minimiser w={x:.6f} value={phi(m, x):.10f} m^2*value={m*m*phi(m, x):.5f} instance exists: {psd(m, x)}")

# --- 3. Two constraints: agreement with Wang's closed form and with a quintic -------------------------
lo, hi = 1 / 6, 1 / 5
P = lambda t: 648*t**5 - 135*t**4 - 576*t**3 + 135*t**2 + 112*t - 20
for _ in range(80):
    c = (lo + hi) / 2
    if P(c) > 0: hi = c
    else: lo = c
wang = (4 - 9*lo*lo) / (3 * (1 + lo - 3*lo*lo) * (4 + lo - 12*lo*lo))
ours = phi(2, argmin(lambda w: phi(2, w), n=2000))
quint = lambda a: 67743*a**5 + 263242*a**4 - 196101*a**3 + 123664*a**2 - 19536*a - 2304
print("m=2: ours", ours, " Wang", wang, " quintic residual", quint(ours))
assert abs(ours - wang) < 1e-12

# --- 4. The second family (Theorem 3): upper bound for m >= 16 ----------------------------------------
def Y(m, w):
    xs = -(m + 1) / m**2; v0, v1 = 0.0, 1.0            # v = 1/Y
    F = lambda v: xs*xs + 4*w*w*v*v + (2*w*v + xs)**2 / (m - 2) + 2*v - (m + 1) / m
    for _ in range(60):
        c = (v0 + v1) / 2
        if F(c) > 0: v1 = c
        else: v0 = c
    return 2 / (v0 + v1)
def up2(m, w): return (Y(m, w) + w*w) / ((1 + w) * (m*m + w))
worst = (0, 0)
for m in list(range(16, 61)) + [100, 1000]:
    lo = phi(m, argmin(lambda w: phi(m, w), n=400))
    u2 = min(up2(m, .2 + .2 * i / 400) for i in range(401))
    u1 = min(phi(m, i / 4000) for i in range(1, 2000) if psd(m, i / 4000))
    gap = min(u1, u2) / lo - 1
    if m <= 60: worst = max(worst, (gap, m))
    if m in (16, 20, 30, 60, 100, 1000): print(f"m={m}: lower {lo:.8g}, upper {min(u1,u2):.8g}, relative gap {gap:.2e}")
print("largest relative gap for 16 <= m <= 60: %.3e at m=%d" % worst)
kap = lambda w: (1 + sqrt(1 + 4*w*w) + w*w) / (1 + w)
x = argmin(kap); print("kappa =", kap(x), "at w =", x)

# --- 5. The numbers W of Section 5, Step 1 (exact rationals) ------------------------------------------
def root_up(q, N=10**15):                             # a rational s with s >= sqrt(q), very close to it
    s = Q(int(sqrt(q) * N), N)
    while s * s < q: s += Q(1, N)
    return s
for m in range(2, 16):
    W = Q(1, 5) if m == 2 else Q(591, 2000) if m == 15 else Q(3, 10); K = Q(4 * (m + 1), m - 1)
    w0 = Q(round(argmin(lambda w: phi(m, w), n=2000) * 10**6), 10**6); s = root_up(1 + K * w0 * w0)
    c = (m * (1 + s) + (m + 1) * w0 * w0) / ((m + 1) * (1 + w0) * (m * m + w0))       # c >= phi_m(w0)
    # sqrt(1 + K w^2) >= (1 + K w0 w)/s, so phi_m(w) > c on [W, 1] if the quadratic p is positive there
    p = lambda w: m * (1 + (1 + K * w0 * w) / s) + (m + 1) * w * w - c * (m + 1) * (1 + w) * (m * m + w)
    slope = m * K * w0 / s + 2 * (m + 1) * W - c * (m + 1) * (m * m + 1 + 2 * W)
    assert c < 1 and w0 < W and 2 * W <= m - 1 and p(W) > 0 and slope > 0
    # condition of Step 1 at W; a lower bound for X gives an upper bound for delta, the bad direction
    X = 1 + root_up(1 + K * W * W) - Q(2, 10**15); assert (X - 1) ** 2 <= 1 + K * W * W
    d = 2 * W * (m + 1) / (m * (m - 1) * X); r = Q(m + 1, m); be = r - m * (m - 1) * d * d
    assert be > 0 and (r + m * (m - 1) * d) ** 2 <= 2 * m * be
print("W = 0.2 for m = 2, 0.3 for m = 3 to 14, 0.2955 for m = 15: exact check passed")
