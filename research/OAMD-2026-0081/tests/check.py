"""Numerical cross-checks for the edition (floating point, not a proof). Needs numpy."""
from fractions import Fraction as Fr
import itertools
import numpy as np
rng = np.random.default_rng(81)

# 1. The five qubit states, exact arithmetic with 2x2 diagonal matrices
p = [(Fr(1), Fr(0)), (Fr(0), Fr(1))] + [(Fr(1, 2), Fr(1, 2))] * 3
r = {(i, j): p[i][0] * p[j][0] + p[i][1] * p[j][1] for i, j in itertools.combinations(range(5), 2)}
print("one overlap 0 and nine overlaps 1/2:", r[0, 1] == 0 and all(v == Fr(1, 2) for k, v in r.items() if k != (0, 1)))

def state(d, rank):
    m = rng.normal(size=(d, rank)) + 1j * rng.normal(size=(d, rank)); m = m @ m.conj().T; return m / np.trace(m).real

def pure_fit(target, n, starts, steps=150):
    """Least squares (Levenberg-Marquardt) for n vectors in C^n with given squared overlaps and length 1.
    Returns the smallest sum of squared errors (overlaps and squared lengths) that was found."""
    pairs = list(target); best = np.inf
    for _ in range(starts):
        x = rng.normal(size=(n, 2 * n)); x /= np.linalg.norm(x, axis=1)[:, None]; mu = 1e-2
        def err(x):
            z = x[:, :n] + 1j * x[:, n:]; g = z.conj() @ z.T
            return np.array([abs(g[e]) ** 2 - target[e] for e in pairs] + [g[i, i].real - 1 for i in range(n)]), z, g
        f, z, g = err(x)
        for _ in range(steps):
            jac = np.zeros((len(f), n, 2 * n))
            for a, (i, j) in enumerate(pairs):
                for k, u in ((i, np.conj(g[i, j]) * z[j]), (j, g[i, j] * z[i])):
                    jac[a, k, :n] = 2 * u.real; jac[a, k, n:] = 2 * u.imag
            for i in range(n): jac[len(pairs) + i, i] = 2 * x[i]
            jac = jac.reshape(len(f), -1)
            y = x - (jac.T @ np.linalg.solve(jac @ jac.T + mu * np.eye(len(f)), f)).reshape(n, 2 * n)
            f2, z2, g2 = err(y)
            if f2 @ f2 < f @ f: x, f, z, g = y, f2, z2, g2; mu = max(mu * .3, 1e-14)
            else: mu *= 4
            if f @ f < 1e-22 or mu > 1e8: break
        best = min(best, f @ f)
        if best < 1e-22: break
    return best

# 2. No pure states were found for the list of Theorem 1
print("list of Theorem 1, best fit by vectors of length close to 1: sum of squared errors of overlaps and squared lengths = %.2e" % pure_fit({k: float(v) for k, v in r.items()}, 5, 40))

# 3. Inequality (1) for random states a, b with orthogonal ranges
worst = 9.
for _ in range(5000):
    d = int(rng.integers(2, 6)); k = int(rng.integers(1, d)); u = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))[0]
    a = u[:, :k] @ state(k, k) @ u[:, :k].conj().T; b = u[:, k:] @ state(d - k, d - k) @ u[:, k:].conj().T; c = state(d, int(rng.integers(1, d + 1)))
    worst = min(worst, 1 - np.trace(a @ c).real - np.trace(b @ c).real)
print("inequality (1): smallest slack in 5000 random cases = %.1e" % worst)

# 4. Theorem 3: random mixed states on graphs with three neighbours at every vertex are matched by pure states
graphs = {"K4": (4, list(itertools.combinations(range(4), 2))),
          "K_{3,3}": (6, [(i, j) for i in range(3) for j in range(3, 6)]),
          "prism": (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)])}
for name, (n, edges) in graphs.items():
    bad = 0.
    for _ in range(150):
        s = [state(2, 2) for _ in range(n)]
        bad = max(bad, pure_fit({(i, j): np.trace(s[i] @ s[j]).real for i, j in edges}, n, 8))
    print("%s: largest sum of squared errors in 150 random mixed lists = %.1e" % (name, bad))
# 5. K4 with six overlaps 1/2 (the remark on d >= 3): pure states exist
print("K4, all overlaps 1/2: sum of squared errors = %.1e" % pure_fit({e: .5 for e in graphs["K4"][1]}, 4, 10))
