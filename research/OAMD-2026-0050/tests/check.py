"""Numerical checks for the best constants C_n. Standard library only, under a minute.

1. C_n from the delay equation phi'(t) = -phi(t-M), phi = 1 for t <= 0.
2. The polynomial for C_2.
3. The worked example (two terms, bound 4/5), integrated step by step from its coefficients and delays.
4. The examples of the theorem just above C_n for n = 1,...,6, and at C_n for n = 1, 2, 3: growth factor
   and largest value of Q.
"""
import math


def undershoot(M, N=2000):
    """m(M): minus the first minimum of phi, or 0 if phi stays positive (trapezoidal rule)."""
    h = M / N
    x = [1.0] * (N + 1)
    i = N
    while True:
        new = x[i] - h * (x[i - N] + x[i - N + 1]) / 2
        x.append(new)
        i += 1
        if x[i - N] <= 0:
            return -min(x[i - N:])
        if 0 < new < 1e-9 or i > 300 * N:
            return 0.0


def constant(n, N=2000):
    lo, hi = 0.2 / n, 2.0
    for _ in range(34):
        mid = (lo + hi) / 2
        if (n - 1) * mid + undershoot(mid, N) < 1:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def polynomial_root():
    p = lambda s: 3 * s**4 - 8 * s**3 - 18 * s**2 + 11
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if p(mid) > 0 else (lo, mid)
    return (1 + lo * lo) / 2


def simulate(phases, h):
    """phases: list of (length, active term, look-back function of the time t). One cycle from x(0) = 1.
    Returns x at the end and the largest Q, both computed from the coefficients and delays only."""
    n = 1 + max(j for _, j, _ in phases)
    x = [1.0]
    F = [[0.0] for _ in range(n)]          # F[j][k] = integral of a_j up to step k
    qmax = 0.0
    at = lambda arr, t: arr[min(int(t / h), len(arr) - 1)] + (
        0 if int(t / h) + 1 >= len(arr) else (t / h - int(t / h)) * (arr[int(t / h) + 1] - arr[int(t / h)]))
    k = 0
    for length, j, back in phases:
        for _ in range(round(length / h)):
            t = k * h + h / 2                # midpoint of the step
            b = back(t)
            ref = 0.0 if b is None else at(x, b)
            if b is None:                    # undelayed term
                x.append(x[-1] * (1 - h / 2) / (1 + h / 2))
            else:
                x.append(x[-1] - h * ref)
                qmax = max(qmax, F[j][-1] + h / 2 - at(F[j], b))
            for i in range(n):
                F[i].append(F[i][-1] + (h if i == j else 0.0))
            k += 1
    return x[-1], qmax


def example(n, M, h):
    """The unstable cycle of the theorem for the bound M."""
    m = undershoot(M)
    if m == 0:                               # n >= 4
        S = math.log(2 / ((n - 1) * M - 1))
        return simulate([(S, 0, lambda t: None)] + [(M, j, lambda t: 0.0) for j in range(1, n)], h)
    H, x = h, [1.0]                          # first zero z of phi
    N = round(M / H)
    while x[-1] > 0:
        k = len(x) - 1
        x.append(x[-1] - H * (1.0 if k < N else (x[k - N] + x[k - N + 1]) / 2))
    z = (len(x) - 1) * H
    c = z + (n - 1) * M
    return simulate([(z, 0, lambda t: max(t - M, 0.0))] + [(M, j, lambda t: 0.0) for j in range(1, n)]
                    + [(M, 0, lambda t: max(z + (t - c) - M, 0.0))], h)


print("n   C_n (numerical)")
C = {}
for n in range(1, 8):
    C[n] = constant(n)
    note = "3/2" if n == 1 else ("1/(n-1) = %.6f" % (1 / (n - 1)) if n >= 4 else "")
    print(n, " %.6f " % C[n], note)
    if n == 1:
        assert abs(C[n] - 1.5) < 1e-5
    if n >= 4:
        assert abs(C[n] - 1 / (n - 1)) < 1e-5
r = polynomial_root()
print("C_2 from the polynomial: %.9f" % r)
assert abs(r - C[2]) < 1e-5
assert 1 / math.e < C[3] < 0.5

x, q = simulate([(0.8, 0, lambda t: 0.0), (0.8, 1, lambda t: 0.0), (0.8, 0, lambda t: t - 1.6)], 1e-3)
print("worked example: x(12/5) = %.6f (exact -1.08), largest Q = %.6f (bound 0.8)" % (x, q))
assert abs(x + 1.08) < 1e-5 and q < 0.8 + 1e-9

print("n   M        growth factor   largest Q")
for n in range(1, 7):
    M = round(C[n] + 0.01, 2)
    x, q = example(n, M, 1e-3)
    print(n, " %.2f    %.4f          %.4f" % (M, -x, q))
    assert -x > 1 and q < M + 2e-3
for n in range(1, 4):
    x, q = example(n, C[n], C[n] / 1500)
    print("border n = %d, M = C_n: growth factor %.4f, largest Q = %.4f" % (n, -x, q))
    assert abs(x + 1) < 3e-3 and q < C[n] + 2e-3
print("all checks passed")
