"""Numerical checks for OAMD-2026-0090. Needs numpy and scipy. These are checks, not proofs.

1. The extremal system and the table of Section 3.
2. The closed formula of Theorem 3 against direct maximisation of Re z |(z - A)^-1|, random matrices.
3. The bound |exp(tA)| <= K + sqrt(K^2 - 1) of Theorem 1 on a grid of times, random matrices.
4. The Lemma of Step 2 and the factorisation in Step 4, at random points.
5. The matrices with ratio close to 2 in Step 6.
6. The matrices A_c of Section 3.
"""

import math

import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(90)


def norm(matrix):
    return np.linalg.norm(matrix, 2)


def closed_h(A):
    """h of Theorem 3, from the eigenvalues and the Frobenius norm."""
    lam, mu = np.linalg.eigvals(A)
    a, b = -lam.real, -mu.real
    c2 = max(0.0, np.linalg.norm(A) ** 2 - abs(lam) ** 2 - abs(mu) ** 2)
    N, D = abs(lam + np.conj(mu)), abs(lam - mu)
    return max(1.0, (math.sqrt(c2) + math.sqrt(c2 + D * D)) / (N + 2 * math.sqrt(a * b)))


def kreiss_search(A, starts=6):
    """The supremum over the half-plane by local searches in (log x, y)."""
    def value(p):
        x = math.exp(p[0])
        return -x * norm(np.linalg.inv((x + 1j * p[1]) * np.eye(2) - A))
    best = 1.0
    for _ in range(starts):
        r = minimize(value, [rng.uniform(-3, 3), rng.normal()], method="Nelder-Mead",
                     options={"xatol": 1e-10, "fatol": 1e-13, "maxiter": 2000})
        best = max(best, -r.fun)
    return best


def exponential(A, t):
    w, V = np.linalg.eig(A)
    return (V * np.exp(w * t)) @ np.linalg.inv(V)


def peak(A, end, steps=1500):
    return max(norm(exponential(A, t)) for t in np.linspace(0, end, steps))


print("1. Section 3")
A = np.array([[0, 2], [-0.5, 0]])
print(f"   extremal system, h = 2: |exp(pi/2 A)| = {norm(exponential(A, math.pi / 2)):.6f}, "
      f"Kr by search = {kreiss_search(A):.6f}")
print("   c      Kr by Theorem 3   M on a grid   h")
for c in (3, 5, 10, 20, 100):
    A = np.array([[-1.0, c], [0, -2.0]])
    h = closed_h(A)
    print(f"   {c:<6d} {(h + 1 / h) / 2:<17.4f} {peak(A, 10, 20001):<13.4f} {h:.4f}")
    assert abs(h - (c + math.sqrt(c * c + 1)) / (3 + 2 * math.sqrt(2))) < 1e-9

print("2. and 3. 150 random matrices")
low = high = ratio = 0.0
for _ in range(150):
    a, b = np.exp(rng.uniform(-4, 2, 2))
    y1, y2 = rng.normal(size=2)
    T = np.array([[-a + 1j * y1, np.exp(rng.uniform(-1, 3))], [0, -b + 1j * y2]])
    Q, _ = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))
    A = Q @ T @ Q.conj().T
    h = closed_h(A)
    K, found = (h + 1 / h) / 2, kreiss_search(A)
    low, high = max(low, K - found), max(high, found - K)
    ratio = max(ratio, peak(A, 12 / min(a, b)) / h)
print(f"   largest value of formula - search: {low:.1e}, of search - formula: {high:.1e}")
print(f"   largest value of |exp(tA)| / (K + sqrt(K^2 - 1)): {ratio:.12f}")
assert low < 1e-6 and high < 1e-6 and ratio < 1 + 1e-9

print("4. Lemma and factorisation, 20000 random points")
worst = gap = factor = 0.0
for _ in range(20000):
    a, b = np.exp(rng.uniform(-3, 2, 2))
    y1, y2, y = rng.normal(size=3) * 2
    x, K = math.exp(rng.uniform(-3, 3)), 1 + math.exp(rng.uniform(-4, 2))
    L, N = math.sqrt(K * K - 1), math.hypot(a + b, y1 - y2)

    def phi(x, y):
        p2, q2 = (x + a) ** 2 + (y - y1) ** 2, (x + b) ** 2 + (y - y2) ** 2
        return (K * p2 / x - x / K) * (K * q2 / x - x / K)

    T = (2 * K * math.sqrt(a * b) + L * N) ** 2
    worst = max(worst, 1 - phi(x, y) / T)
    best = phi(K / L * math.sqrt(a * b) * N / (a + b), (b * y1 + a * y2) / (a + b))
    gap = max(gap, abs(best / T - 1))
    u, v = rng.uniform(0, 1, 2)
    r, G, H = u * v, math.sqrt((1 - u * u) * (1 - v * v)), (K + L) ** 2
    left = 4 * ((H - u * u) * (H - v * v) - H * (K * G + L * (1 + r)) ** 2)
    right = (H - 1) * (1 - r - G) * ((H - 1) * (1 - r + G) + 2 * (H + 1) * (1 + r))
    factor = max(factor, abs(left - right) / H ** 2)
    assert right > -1e-9 * H ** 2
print(f"   largest violation of the inequality: {worst:.1e}")
print(f"   largest relative error of the equality: {gap:.1e}, of the factorisation: {factor:.1e}")
assert worst < 1e-9 and gap < 1e-9 and factor < 1e-9

print("5. Ratio M / Kr for the damped extremal matrices")
for h in (2, 5, 20, 100):
    A = np.array([[-1 / h ** 2, h], [-1 / h, -1 / h ** 2]])
    k = closed_h(A)
    value = peak(A, math.pi, 20001) / ((k + 1 / k) / 2)
    print(f"   h = {h:<4d} ratio {value:.5f}, lower bound 2 - 6/(h^2 + 1) = {2 - 6 / (h * h + 1):.5f}")
    assert 2 - 6 / (h * h + 1) <= value < 2
print("6. The matrices A_c")
print("   c      (c^2 + 4)/(4c)    Kr by Theorem 3   Kr by search")
for c in (2, 3, 5, 10, 50):
    A = np.array([[-1.0, c], [0, -1.0]])
    h, formula, found = closed_h(A), (c * c + 4) / (4 * c), kreiss_search(A)
    print(f"   {c:<6d} {formula:<17.6f} {(h + 1 / h) / 2:<17.6f} {found:.6f}")
    assert abs((h + 1 / h) / 2 - formula) < 1e-9 and abs(found - formula) < 1e-6
print("all checks passed")
