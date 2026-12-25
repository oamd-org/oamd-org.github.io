"""Numeric checks for the note on switched systems and equiangular lines.

Run:  python3 check.py > check.out      (needs numpy, takes about 20 seconds)

Modes are numbered 0..n-1 and mode n is mode 0 again. A family consists of
symmetric matrices P[i] and maps F[i]. It is admissible when
  I <= P[i] <= 2I   and   2 F[i]^T P[j] F[i] <= P[i]  for every j except i+1.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import numpy as np

TOL = 1e-12


def rate(n, d):
    """R_n of the note, as an exact fraction."""
    return Q(d*(n-1), d*(n-1) + n-d)


def ten_lines():
    """The ten unit vectors a(e_i+e_j)+2b(1,1,1,1,1) in R^5, in dictionary order."""
    a = np.sqrt(2/3)
    b = (1 - 2*a)/10
    rows = []
    for i, j in combinations(range(5), 2):
        v = np.full(5, 2*b)
        v[[i, j]] += a
        rows.append(v)
    return np.array(rows)


def rank_one_family(v, r):
    n, d = v.shape
    P = [np.eye(d) + np.outer(v[i], v[i]) for i in range(n)]
    F = [np.sqrt(r)*np.outer(v[(i+1) % n], v[i]) for i in range(n)]
    return P, F


def violation(P, F):
    """Largest amount by which any of the constraints fails (<= 0 means none)."""
    n, d = len(P), P[0].shape[0]
    worst = -np.inf
    for i in range(n):
        ev = np.linalg.eigvalsh(P[i])
        worst = max(worst, 1 - ev[0], ev[-1] - 2)
        for j in range(n):
            if j != (i+1) % n:
                gap = P[i] - 2*F[i].T @ P[j] @ F[i]
                worst = max(worst, -np.linalg.eigvalsh((gap + gap.T)/2)[0])
    return worst


def check_ten():
    v = ten_lines()
    G = v @ v.T
    off = np.abs(G[~np.eye(10, dtype=bool)])
    assert np.allclose(np.diag(G), 1, atol=TOL) and np.allclose(off, 1/3, atol=TOL)
    assert np.allclose(v.T @ v, 2*np.eye(5), atol=TOL)
    print("ten lines in R^5: unit vectors, all 45 pairs have |inner product| = 1/3 to",
          f"{np.abs(off - 1/3).max():.0e}")
    # The same configuration as the ten ways to split six points into two triples.
    s = np.array([[1 if k in (i, j, 5) else -1 for k in range(6)]
                  for i, j in combinations(range(5), 2)])/np.sqrt(6)
    assert np.allclose(s @ s.T, G, atol=TOL) and np.allclose(s.sum(axis=1), 0)
    print("the splits of six points into two triples have the same inner products")

    P, F = rank_one_family(v, 0.9)
    bad = violation(P, F)
    assert bad < TOL
    print(f"all 20 eigenvalue bounds and 90 comparisons hold; worst violation {bad:.0e}")
    P2, F2 = rank_one_family(v, 0.901)
    assert violation(P2, F2) > 1e-4
    print(f"with 0.901 in place of 0.9 a comparison fails by {violation(P2, F2):.1e}")

    x, worst = v[0].copy(), 0
    for k in range(1, 201):
        x = F[(k-1) % 10] @ x
        worst = max(worst, abs(x @ x/0.9**k - 1))
    assert worst < 1e-10
    print(f"cycle from v_0: |x_k|^2 = 0.9^k for k <= 200, relative error {worst:.0e}")
    M = np.eye(5)
    for i in range(10):
        M = F[i] @ M
    rho = max(abs(np.linalg.eigvals(M)))**(2/10)
    assert abs(rho - 0.9) < 1e-10
    print(f"spectral radius of one lap, squared, per step: {rho:.12f}")
    # Largest |F_w|^2 over all words of length k. The maps have rank one, so this
    # is a longest-path computation on the ten modes.
    gain = np.array([[0.9*(v[b] @ v[(a+1) % 10])**2 for b in range(10)] for a in range(10)])
    best = np.full(10, 0.9)
    for k in range(1, 61):
        assert abs(best.max()/0.9**k - 1) < 1e-10
        best = (best[:, None]*gain).max(axis=0)
    print("no word of length <= 60 beats 0.9^k for this family")


def check_parameters():
    half = Q(1, 2)
    print("\n  n  d      R_n   R_n^(d+1)  condition R_n^(d+1) >= 1/2")
    for n, d in ((3, 2), (4, 3), (10, 5), (14, 7), (36, 15), (6, 3), (16, 6), (28, 7)):
        R = rate(n, d)
        h = Q(n-d, d*(n-1))
        assert R*(1+h) == 1
        print(f"{n:3d} {d:2d}  {str(R):>7s}   {float(R**(d+1)):.6f}  {'yes' if R**(d+1) >= half else 'no'}")
    for d in range(2, 200):
        assert rate(d+1, d) == Q(d*d, d*d+1) and rate(d+1, d)**(d+1) >= half
    print("n = d+1 satisfies the condition for 2 <= d < 200")
    count = 0
    for d in range(1, 13):
        for m in range(d+1, 4*d+2):
            # Step 6, first line: (R_m^m)^(d+1) <= 2^-(m-d)
            assert rate(m, d)**(m*(d+1)) <= half**(m-d)
            count += 1
    print(f"Step 6 inequality holds exactly for {count} pairs (m, d)")


def check_condition_needed():
    """d orthonormal directions, d-1 free steps, then one break."""
    n, d = 28, 7
    e = np.eye(d)
    P = [np.eye(d) + (np.outer(e[i], e[i]) if i < d else 0) for i in range(n)]
    F = [np.zeros((d, d)) for _ in range(n)]
    for i in range(d-1):
        F[i] = np.outer(e[i+1], e[i])
    F[d-1] = np.sqrt(0.5)*np.outer(e[0], e[d-1])
    assert violation(P, F) < TOL
    r = 2**(-1/d)
    x = e[0]
    for k in range(1, 141):
        x = F[(k-1) % d] @ x
        assert x @ x >= r**k*(1 - 1e-10)
    print(f"\nn=28, d=7: orthonormal family with one break supports {r:.6f} > R_28 = 0.9")


def worst_growth(F, words):
    top = 0
    for batch in words:
        M = F[batch[:, 0]]
        for c in range(1, batch.shape[1]):
            M = F[batch[:, c]] @ M
        top = max(top, (np.abs(np.linalg.eigvals(M)).max(axis=1)**(2/batch.shape[1])).max())
    return top


def tight_family(S, raw):
    """Turn free parameters into an admissible family that is scaled as large as allowed."""
    n, d = len(S), S[0].shape[0]
    P, F = [], []
    for A in S:
        w, U = np.linalg.eigh((A + A.T)/2)
        P.append(U @ np.diag(1 + np.clip(w, 0, 1)) @ U.T)
    for i in range(n):
        w, U = np.linalg.eigh(P[i])
        R = U @ np.diag(w**-0.5) @ U.T
        size = max(np.linalg.eigvalsh(2*R @ raw[i].T @ P[j] @ raw[i] @ R)[-1]
                   for j in range(n) if j != (i+1) % n)
        F.append(raw[i]/np.sqrt(size))
    return P, np.array(F)


def simplex(d):
    """d+1 unit vectors in R^d with all inner products -1/d."""
    w, U = np.linalg.eigh(np.eye(d+1) - 1/(d+1))
    return U[:, 1:]*np.sqrt((d+1)/d)


def check_search():
    """Local search over general families: nothing may exceed the proved ceiling.

    Half of the searches start at random, half near the optimal rank-one family.
    A search like this can miss better families, so it supports the proof only weakly.
    """
    rng = np.random.default_rng(1)
    for n, d, length, rounds in ((3, 2, 6, 1200), (4, 3, 4, 1200)):
        words = [np.array(list(product(range(n), repeat=k))) for k in range(1, length+1)]
        v, R = simplex(d), float(rate(n, d))
        assert np.allclose(v @ v.T, np.eye(n)*(1 + 1/d) - 1/d)
        for name in ("random start", "near optimum"):
            top, families = 0, 0
            for start in range(3):
                S, raw = rng.normal(size=(n, d, d)), rng.normal(size=(n, d, d))
                if name == "near optimum":
                    S = np.array([np.outer(v[i], v[i]) for i in range(n)]) + 0.1*S
                    raw = np.array([np.outer(v[(i+1) % n], v[i]) for i in range(n)]) + 0.1*raw
                best, step = 0, 0.5 if name == "random start" else 0.05
                for t in range(rounds):
                    S1 = S + step*rng.normal(size=S.shape)
                    raw1 = raw + step*rng.normal(size=raw.shape)
                    P, F = tight_family(S1, raw1)
                    if t % 100 == 0:
                        assert violation(P, list(F)) < 1e-9
                    g = worst_growth(F, words)
                    families += 1
                    assert g <= R + 1e-9
                    if g > best:
                        S, raw, best = S1, raw1/np.abs(raw1).max(), g
                    else:
                        step = max(step*0.99, 1e-4)
                top = max(top, best)
            print(f"n={n}, d={d}, {name}: {families} general families, "
                  f"best squared rate {top:.4f}, ceiling {R:.4f}")


if __name__ == "__main__":
    check_ten()
    check_parameters()
    check_condition_needed()
    print()
    check_search()
    print("\nall checks passed")
