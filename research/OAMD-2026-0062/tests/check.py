"""Exact checks for OAMD-2026-0062 (rational arithmetic, Python standard library only).

1. The worked example (two-step method) and s midpoint steps satisfy the order equations and the SSP conditions.
   The two examples of Section 2 that need other conventions (partly in floating point).
   The composite Runge-Kutta method of Section 8, built from the two-step method.
2. For random convex combinations of Euler steps with s stages and k external values, the inequality
   W >= H - s that the proof gives when the second order equation has the defect W (order two: W = 0).
3. The test function G of Step 1 at random levels.
"""
from fractions import Fraction as Q
import random


def solve(A, B):
    """Solve A X = B exactly; A is square, B a matrix."""
    n = len(A)
    M = [list(A[i]) + list(B[i]) for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [row[n:] for row in M]


def mul(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def col(v):
    return [[x] for x in v]


def order_two(A, U, B, V, T, S):
    s, k = len(A), len(V)
    c = [sum(U[i][l] * T[l] for l in range(k)) + sum(A[i]) for i in range(s)]
    one = all(sum(V[l][m] * T[m] for m in range(k)) + sum(B[l]) == T[l] + 1 for l in range(k))
    two = all(sum(V[l][m] * S[m] for m in range(k)) + 2 * sum(B[l][j] * c[j] for j in range(s))
              == S[l] + 2 * T[l] + 1 for l in range(k))
    return one and two and all(sum(r) == 1 for r in U) and all(sum(r) == 1 for r in V)


def admissible(A, U, B, V, r):
    s, k = len(A), len(V)
    I = [[Q(i == j) for j in range(s)] for i in range(s)]
    Ni = solve([[I[i][j] + r * A[i][j] for j in range(s)] for i in range(s)], I)
    q = [[r * x for x in row] for row in mul(Ni, A)]
    d, P = mul(Ni, U), [[r * x for x in row] for row in mul(B, Ni)]
    PU = mul(P, U)
    D = [[V[l][m] - PU[l][m] for m in range(k)] for l in range(k)]
    return all(x >= 0 for M in (q, d, P, D) for row in M for x in row)


# 1. examples
A, U, B = [[Q(2, 5)]], [[Q(0), Q(4, 5), Q(1, 5)]], [[Q(2, 5)], [Q(7, 5)], [Q(0)]]
V = [[Q(0), Q(4, 5), Q(1, 5)], [Q(0), Q(4, 5), Q(1, 5)], [Q(1), Q(0), Q(0)]]
assert order_two(A, U, B, V, [Q(0), Q(1), Q(-1)], [Q(0), Q(0), Q(1)])
assert admissible(A, U, B, V, Q(1))
# the method u+ = (4u + u-)/5 + h(2f+ + 4f)/5 is exact for u = 1, t, t^2, t^3 and not for t^4
for p in range(5):
    f = lambda t: p * Q(t) ** (p - 1) if p else Q(0)
    val = (4 * Q(0) ** p + Q(-1) ** p) / 5 + (2 * f(1) + (4 * f(0) if p else 0)) / 5
    assert (val == 1) == (p <= 3), p
# with external values u, u + (h/r)f(u), u- : r = 1 is the largest admissible value (weight of u is 4/5 - 4r/5)
for r in (Q(1, 2), Q(1), Q(101, 100)):
    U2 = [[Q(4, 5) - Q(4, 5) * r, Q(4, 5) * r, Q(1, 5)]]
    B2 = [[Q(2, 5)], [Q(2, 5) + 1 / r], [Q(0)]]
    V2 = [U2[0], U2[0], [Q(1), Q(0), Q(0)]]
    assert order_two(A, U2, B2, V2, [Q(0), 1 / r, Q(-1)], [Q(0), Q(0), Q(1)])
    assert admissible(A, U2, B2, V2, r) == (r <= 1)
for s in range(1, 8):
    A = [[Q(1, s) if j < i else Q(1, 2 * s) if i == j else Q(0) for j in range(s)] for i in range(s)]
    U, B, V = [[Q(1)]] * s, [[Q(1, s)] * s], [[Q(1)]]
    assert order_two(A, U, B, V, [Q(0)], [Q(0)])
    assert admissible(A, U, B, V, Q(2 * s)) and not admissible(A, U, B, V, 2 * s + Q(1, 100))
print("examples: ok (two-step method with r = 1; s midpoint steps with r = 2s for s = 1..7, not with 2s + 1/100)")

# 1b. why the conventions matter
A = [[Q(1), Q(0), Q(0)], [Q(0), Q(1, 2), Q(0)], [Q(0), Q(1, 2), Q(1, 2)]]      # a: one Euler step, b: two half steps
U, B, V = [[Q(1), Q(0)], [Q(0), Q(1)], [Q(0), Q(1)]], [[Q(1), Q(0), Q(0)], [Q(0), Q(1, 2), Q(1, 2)]], [[Q(1), Q(0)], [Q(0), Q(1)]]
assert all(admissible(A, U, B, V, r) for r in (Q(1, 10), Q(1), Q(10), Q(10 ** 6)))
root = lambda x, h: (-1 + (1 + 4 * h * x) ** 0.5) / (2 * h)                    # implicit Euler step for u' = -u^2


def error(n):
    a = b = 1.0
    for _ in range(n):
        a, b = root(a, 1 / n), root(root(b, 0.5 / n), 0.5 / n)
    return [abs(x - 0.5) for x in (a, b, 2 * b - a)]


coarse, fine = error(200), error(400)
assert [round(x / y) for x, y in zip(coarse, fine)] == [2, 2, 4]               # orders one, one and two
g, r = 2 ** 0.5, 2 + 2 ** 0.5
b, c = (1 / r, (1 + g) / r), (0, (1 + g) / r)
assert abs(sum(b) - 1) < 1e-14 and abs(b[1] * c[1] - 0.5) < 1e-14 and 2 < r < 4
print("conventions: ok (extrapolated implicit Euler; two evaluations with r = 2 + sqrt 2)")

# 1c. Section 8: starting steps and n steps of the two-step method (r = 1) as one Runge-Kutta method
def composite(n):
    """Values are rows of weights of hF(Y_1), hF(Y_2), ...; every value is u plus such a sum."""
    rows = []

    def one_stage(y, a, kind):             # forward Euler, backward Euler or midpoint step of size a from y
        inner = {"forward": Q(0), "backward": a, "midpoint": a / 2}[kind]
        j = len(rows)
        rows.append({**y, j: inner})
        return {**y, j: a}

    u = {}
    # times T + 2 = 2, 3, 1 and defects sigma - T^2 = 0, -1, 0
    x1 = one_stage(u, Q(2), "midpoint")
    x2 = one_stage(one_stage(u, Q(1), "forward"), Q(2), "midpoint")
    x3 = one_stage(u, Q(1), "midpoint")
    for _ in range(n):
        j, y = len(rows), {}
        for w, x in ((Q(4, 5), x2), (Q(1, 5), x3)):
            for i, c in x.items():
                y[i] = y.get(i, Q(0)) + w * c
        y[j] = Q(2, 5)
        rows.append(y)
        x1, x2, x3 = y, {**y, j: Q(7, 5)}, x1
    S = len(rows)
    return [[r.get(j, Q(0)) for j in range(S)] for r in rows], [x1.get(j, Q(0)) for j in range(S)]


for n in (1, 2, 5, 8):
    A, b = composite(n)
    S, size = len(A), Q(n + 2)
    assert S == n + 4 and sum(b) == size and 2 * sum(b[i] * sum(A[i]) for i in range(S)) == size ** 2
    A, b = [[x / size for x in row] for row in A], [x / size for x in b]        # its own step is (n + 2) h
    assert order_two(A, [[Q(1)]] * S, [b], [[Q(1)]], [Q(0)], [Q(0)])
    assert admissible(A, [[Q(1)]] * S, [b], [[Q(1)]], size) and size <= 2 * S
print("composite method: ok (n = 1, 2, 5, 8 steps; n + 4 stages, order two, SSP at n + 2)")

# 2. random methods in the form of the proof, time unit 2/r
rnd = random.Random(62)


def weights(n):
    w = [Q(rnd.choice([0, 0, 1, 1, 2, 5, 20])) for _ in range(n)]
    if not sum(w):
        w[rnd.randrange(n)] = Q(1)
    t = sum(w)
    return [x / t for x in w]


count, least = 0, None
while count < 400:
    s, k = rnd.randint(1, 4), rnd.randint(1, 3)
    R = [weights(s + k) for _ in range(s)]
    O = [weights(s + k) for _ in range(k)]
    q, d = [r[:s] for r in R], [r[s:] for r in R]
    P, D = [r[:s] for r in O], [r[s:] for r in O]
    Iq = [[Q(i == j) - q[i][j] for j in range(s)] for i in range(s)]
    half = Q(1, 2)

    def stages(rhs):                      # x = rhs + q x
        return [r[0] for r in solve(Iq, col(rhs))]

    def outer(const):
        """Find x with x_0 = 0 and a number c with x + c + extra = D x + P y, y = stages(const + d x)."""
        base = stages(const)
        resp = [stages([d[i][m] for i in range(s)]) for m in range(k)]
        M = [[Q(0)] * k for _ in range(k)]
        rhs = []
        for l in range(k):
            for m in range(1, k):
                M[l][m] = Q(l == m) - D[l][m] - sum(P[l][j] * resp[m][j] for j in range(s))
            M[l][0] = Q(1)
            rhs.append(sum(P[l][j] * base[j] for j in range(s)))
        return M, rhs, base, resp

    try:
        M, rhs, base, resp = outer([half] * s)
        x = [r[0] for r in solve(M, col(rhs))]
        H, T = x[0], [Q(0)] + x[1:]
        a = [base[i] + sum(resp[m][i] * T[m] for m in range(k)) for i in range(s)]
        M, rhs, base, resp = outer([a[i] - half for i in range(s)])
        rhs = [rhs[l] - 2 * H * T[l] - H * H for l in range(k)]
        x = [r[0] for r in solve(M, col(rhs))]
        W, S = x[0], [Q(0)] + x[1:]
    except StopIteration:                 # singular system: skip
        continue
    v = [base[i] + sum(resp[m][i] * S[m] for m in range(k)) for i in range(s)]
    for i in range(s):
        assert a[i] - half == sum(d[i][l] * T[l] for l in range(k)) + sum(q[i][j] * a[j] for j in range(s))
        assert v[i] - a[i] + half == sum(d[i][l] * S[l] for l in range(k)) + sum(q[i][j] * v[j] for j in range(s))
    for l in range(k):
        assert T[l] + H == sum(D[l][m] * T[m] for m in range(k)) + sum(P[l][j] * a[j] for j in range(s))
        assert S[l] + 2 * H * T[l] + H * H + W == sum(D[l][m] * S[m] for m in range(k)) + sum(P[l][j] * v[j] for j in range(s))
    assert W >= H - s, (W, H, s)
    least = min(least, W - (H - s)) if least is not None else W - (H - s)
    count += 1
print(f"random methods: ok ({count} cases, smallest W - (H - s) = {float(least):.4f})")

# 3. the test function G
for _ in range(300):
    lev = [Q(rnd.randint(-20, 20), 7) for _ in range(rnd.randint(1, 5))]
    pts = sorted({p for a in lev for p in (a, a - half)})

    def G(y):
        cut = [p for p in pts if p < y] + [y]
        covered = sum((hi - lo for lo, hi in zip(cut, cut[1:]) if any(a - half <= lo and hi <= a for a in lev)), Q(0))
        return 2 * y - 2 * covered

    ys = [Q(rnd.randint(-60, 60), 13) for _ in range(12)] + lev
    for y in ys:
        assert 2 * y - len(lev) <= G(y) <= 2 * y
        assert all(G(a) - G(y) <= (a - y) ** 2 for a in lev)
        assert all(0 <= G(z) - G(y) <= 2 * (z - y) for z in ys if z >= y)
print("test function: ok (300 random sets of levels)")
