"""Independent checks for the study. Python standard library only, under a minute.

Part 1 is exact (rational arithmetic). Parts 2 and 3 use floating point and illustrate the theorems;
they prove nothing.
"""
from fractions import Fraction as Q
from math import sqrt


def hom(x, d):
    """[h_0(x), ..., h_d(x)] by adding one variable at a time."""
    h = [1] + [0] * d
    for z in x:
        for j in range(1, d + 1):
            h[j] += z * h[j - 1]
    return h


def facts(vals, mult, k):
    """L, slopes, L*R, determinant factor of a list with three values (any scaling)."""
    x = [z for z, m in zip(vals, mult) for _ in range(m)]
    norm = sum(z * z for z in x)
    h = hom(x, 2 * k)
    L = 2 * k * h[2 * k] / norm if not isinstance(norm, int) else Q(2 * k * h[2 * k], norm)
    slope = [hom([z, z] + x, 2 * k - 2)[2 * k - 2] - L for z in vals]
    LR = sum(L / d for d in slope)
    fac = 1 + sum(L / d * Q(m, m + 1) if isinstance(L, Q) else L / d * m / (m + 1)
                  for d, m in zip(slope, mult))
    err = max(abs(hom([z] + x, 2 * k - 1)[2 * k - 1] - L * z) for z in vals) / L
    return x, L, slope, LR, fac, err


def form(x, L, k, v):
    """v^T (Hessian - L) v from the full matrix of second derivatives; Hessian entry (i,j) is
    h_{2k-2}(x_i, x_j, x), doubled on the diagonal."""
    keys = sorted(set(x))
    e = {(p, q): hom([p, q] + x, 2 * k - 2)[2 * k - 2] for p in keys for q in keys}
    n = len(x)
    s = sum(v[i] * v[j] * e[x[i], x[j]] * (2 if i == j else 1) for i in range(n) for j in range(n))
    return s - L * sum(t * t for t in v)


def v_D(mult, k):
    n = sum(mult)
    return [1] * mult[0] + [1 - (n + 2 * k - 2)] + [1] * mult[2]


def points(mult, k, grid=160):
    """Critical lists with h_1(x) > 0, scaled to c = 1. Then 0 < b < 1, and for each b the equation
    h_{2k-3}(y) = 0 has one root a, because h_{2k-3} increases in every variable."""
    A, B, C = mult
    d = 2 * k - 1

    def ys(a, b):
        return hom([a] * (A + 1) + [b] * (B + 1) + [1.0] * (C + 1), d)

    def root(b):
        lo, hi = -1.0, 0.0
        while ys(lo, b)[d - 2] > 0:
            lo *= 2
        for _ in range(70):
            m = (lo + hi) / 2
            if ys(m, b)[d - 2] > 0:
                hi = m
            else:
                lo = m
        return (lo + hi) / 2

    def g(b):
        a = root(b)
        h = ys(a, b)
        return h[d] / h[d - 1] - (a + b + 1)

    out = []
    bs = [(i + .5) / grid for i in range(grid)]
    val = [g(b) for b in bs]
    for i in range(grid - 1):
        if val[i] * val[i + 1] < 0:
            lo, hi, s = bs[i], bs[i + 1], val[i]
            for _ in range(60):
                m = (lo + hi) / 2
                if g(m) * s > 0:
                    lo = m
                else:
                    hi = m
            b = (lo + hi) / 2
            out.append((root(b), b, 1.0))
    return out


print("PART 1: exact")
x, L, slope, LR, fac, err = facts((-1, 0, 1), (1, 1, 1), 4)
print(" (-1,0,1), degree 8: L =", L, " slopes =", *slope, " LR =", LR, " det_fac =", fac)
assert (L, slope, LR, fac, err) == (4, [12, -3, 12], Q(-2, 3), Q(2, 3), 0)
count = 0
for k in range(3, 11):
    for r in range(1, 6):
        x, L, slope, LR, fac, err = facts((-1, 0, 1), (r, 1, r), k)
        n = 2 * r + 1
        assert err == 0 and LR == Q(-(k - 2), k - 1) and fac == Q(1, 2) + Q(r, 2 * k - 2)
        v = v_D((r, 1, r), k)                      # Hessian acting on v_D gives a multiple of e_0
        h2 = {(p, q): hom([p, q] + x, 2 * k - 2)[2 * k - 2] for p in (-1, 0, 1) for q in (-1, 0, 1)}
        w = [sum(h2[x[i], x[j]] * v[j] for j in range(n)) + (h2[x[i], x[i]] - L) * v[i] for i in range(n)]
        assert w == [0] * r + [L * (2 * k - 2)] + [0] * r
        count += 1
print(" symmetric points (r,1,r), r = 1..5, degree 6..20: equality in the bound, and v_D is exact:", count, "cases")
p = lambda S: 3*S**7 + 41*S**6 + 236*S**5 + 612*S**4 - 442*S**3 - 9102*S**2 - 26352*S - 24528
lo, hi = Q(-306728, 100000), Q(-306727, 100000)
print(" degree-seven polynomial for a+b: signs at -3.06728 and -3.06727:", *("+" if p(s) > 0 else "-" for s in (lo, hi)))
assert p(lo) * p(hi) < 0
for S in (Q(-3), Q(-7, 2), Q(5, 3)):               # the elimination, on exact numbers
    P = 2 * (S**3 + 6*S**2 + 18*S + 30) / (3*S + 8)
    # power sums of (a,b) from a+b = S, ab = P, then h_j of y = (a,a,b,b,1^8) by Newton's identities
    q = [2, S]
    for _ in range(4):
        q.append(S * q[-1] - P * q[-2])
    h = [Q(1)]
    for j in range(1, 6):
        h.append(sum((2 * q[i] + 8) * h[j - i] for i in range(1, j + 1)) / j)
    assert h[3] == 0
    assert (h[5] - (S + 1) * h[4]) * (3*S + 8)**2 == -p(S)
print(" elimination identity: confirmed at three rational values")

print("PART 2: the bound, floating point")
tot = 0; low = 9; worst = 0; far = 9; lowfac = 9
for k in (3, 4, 5, 6):
    found = 0
    for A in (1, 2, 3, 5):
        for C in (1, 2, 3, 5):
            for B in (1, 2, 6):
                if k > 3 and B > 2 * k - 2:
                    continue
                for vals in points((A, B, C), k, 60):
                    x, L, s, LR, fac, err = facts(vals, (A, B, C), k)
                    found += 1; worst = max(worst, err)
                    low = min(low, LR + (k - 2) / (k - 1)); far = min(far, -vals[0] - 1)
                    if B == 1:
                        lowfac = min(lowfac, fac - k / (2 * (k - 1)))
                    a, b, c = vals; M = 2 * k - 2; th = sum(x) / M
                    y = x + [a, b, c]; W = (A + 1, B + 1, C + 1)
                    r1 = max(abs(w * z * d / L - M * (z - th)) for w, z, d in zip(W, vals, s))
                    hq = hom([th] + y, 2 * k - 4)[-1]; dq = hom([th, th] + y, 2 * k - 5)[-1]
                    r2 = abs(LR + (k - 2) / (k - 1) - th * dq / (M * hq))
                    assert r1 < 1e-6 and r2 < 1e-6 and a < 0 < b < th < c
    tot += found
    print(f" degree {2*k}: {found} critical points with h_1 > 0 found")
print(f" total {tot}; largest residual of the critical equations {worst:.1e}")
print(f" smallest LR + (k-2)/(k-1): {low:.6f}   smallest |a|/c - 1: {far:.4f}   smallest det_fac - k/(2(k-1)): {lowfac:.6f}")
assert low > 0 and lowfac > 0
seen = 0; low = 9; far = 9                         # the open range B > 2k-2 for 2k >= 8
for k in (4, 5, 6):
    for A, C in ((1, 1), (1, 3), (3, 1), (2, 5), (5, 2), (1, 9), (9, 1)):
        for B in (2 * k - 1, 20, 45):
            for vals in points((A, B, C), k, 60):
                x, L, s, LR, fac, err = facts(vals, (A, B, C), k)
                seen += 1; low = min(low, LR + (k - 2) / (k - 1)); far = min(far, -vals[0] - 1)
print(f" open range B > 2k-2, degrees 8 to 12: {seen} points, smallest LR + (k-2)/(k-1): {low:.6f}, smallest |a|/c - 1: {far:.4f}")
x, L, s, LR, fac, err = facts(points((1, 1, 2), 3)[0], (1, 1, 2), 3)
print(" (1,1,2), degree 6:", *(f"{z:.6f}" for z in (x[0], x[1], x[2])), f" LR = {LR:.6f}  det_fac = {fac:.6f}")
for vals in points((1, 1, 2), 4):
    x, L, s, LR, fac, err = facts(vals, (1, 1, 2), 4)
    print(" (1,1,2), degree 8:", *(f"{z:.6f}" for z in vals), f" L = {L:.6f}  slopes", *(f"{d:.6f}" for d in s), f" LR = {LR:.6f}  det_fac = {fac:.6f}")

print("PART 3: the vector v_D, floating point, values divided by L")
for mult, k in (((1, 1, 2), 3), ((1, 1, 6), 3), ((1, 1, 7), 3), ((2, 1, 10), 3), ((1, 1, 8), 4), ((1, 1, 9), 4), ((1, 1, 11), 5)):
    for vals in points(mult, k):
        x, L, s, LR, fac, err = facts(vals, mult, k)
        v = v_D(mult, k); q = form(x, L, k, v)
        t = sum(p * q for p, q in zip(x, v)) / sum(p * p for p in x)
        w = [p - t * q for p, q in zip(v, x)]
        print(f" {mult} degree {2*k}: a={vals[0]:.6f} b={vals[1]:.6f} c=1  theta={sum(x)/(2*k-2):.6f}  slopes/L", *(f"{d/L:.6f}" for d in s),
              f" form at v_D {q/L:.4f}, tangent part {form(x, L, k, w)/L:.4f}, det_fac {fac:.4f}")
print("ALL CHECKS PASSED")
