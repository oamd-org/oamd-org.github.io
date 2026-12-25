"""Numerical checks for the note on equal-strength frames under burst erasures. Needs numpy.
They illustrate the statements and catch slips. They prove nothing."""
import numpy as np
from math import pi, sin, cos, sqrt, gcd

def windows(V, L):
    n = len(V)
    return [sum(np.outer(V[(i+j) % n], V[(i+j) % n]) for j in range(L)) for i in range(n)]

def worst(V, L):
    return max(np.linalg.eigvalsh(W)[-1] for W in windows(V, L))

def retighten(U, steps=4000):
    """Alternate between unit rows and a Parseval list. Returns vectors of squared length d/n."""
    n, d = U.shape
    for _ in range(steps):
        U = U/np.linalg.norm(U, axis=1)[:, None]
        a, s, b = np.linalg.svd(U, full_matrices=False)
        U = a @ b*sqrt(n/d)
    U = U/np.linalg.norm(U, axis=1)[:, None]
    return U*sqrt(d/n)

def is_frame(V, tol=1e-12):
    n, d = V.shape
    return abs(V.T @ V-np.eye(d)).max() < tol and abs((V*V).sum(1)-d/n).max() < tol

def harmonic(n, d, step):
    j = np.arange(n)
    f = [m-(d-1)/2 for m in range(d) if m-(d-1)/2 > 0]
    rows = [np.ones(n)/sqrt(2)] if d % 2 else []
    for q in f:
        rows += [np.cos(2*pi*q*step*j/n), np.sin(2*pi*q*step*j/n)]
    return np.array(rows).T*sqrt(2/n)

def closed_harmonic(k, L, d, b=1):
    n = k*L+b
    G = [[b/k if p == q else sin(b*(p-q)*pi/n)/sin(k*(p-q)*pi/n) for p in range(d)] for q in range(d)]
    return 1/k-np.linalg.eigvalsh(np.array(G))[0]/n

def floor_value(n, L):
    r = next(r for r in range(1, n) if (r*L) % n in (1, n-1))
    return (L+sin(pi/n)/sin(r*pi/n))/n

rng = np.random.default_rng(0)

print("1. Worked example: d=3, n=7, L=3, k=2")
V = harmonic(7, 3, 2)
assert is_frame(V)
print("   harmonic frame, step 2 :", round(worst(V, 3), 6), " formula", round(.5+(1/cos(2*pi/7)-1)/14, 6))
print("   floor of Theorem 3     :", round(floor_value(7, 3), 6))
B = np.vstack([np.eye(3), np.eye(3)[:2], np.eye(3)[2:]/sqrt(2), np.eye(3)[2:]/sqrt(2)])/sqrt(2)
assert abs(B.T @ B-np.eye(3)).max() < 1e-12
print("   unequal strengths      :", round(worst(B, 3), 6))

print("2. Slide and packing identities on random equal-strength Parseval frames")
err = 0
for d, k, L, b in [(3, 3, 4, 2), (4, 4, 5, 3), (3, 2, 5, 1), (5, 4, 3, 3)]:
    n = k*L+b
    V = retighten(rng.normal(size=(n, d)))
    assert is_frame(V)
    E = worst(V, L); W = windows(V, L); P = [n/d*np.outer(v, v) for v in V]
    T = [n/d*(E*np.eye(d)-w) for w in W]; eta = n/d*(k*E-1)
    for i in range(n):
        err = max(err, abs(T[i]+P[i]-T[(i+1) % n]-P[(i+L) % n]).max())
        pack = sum(T[(i+b+m*L) % n] for m in range(k))-eta*np.eye(d)-sum(P[(i+a) % n] for a in range(b))
        err = max(err, abs(pack).max())
    assert E > 1/k
print("   largest error", f"{err:.1e}", "and E > 1/k in each case")

print("3. Theorem 3 on random frames and on harmonic frames")
low = 9
for d in (2, 3, 4, 5):
    for n in range(d+2, 16):
        for L in range(2, n-1):
            if gcd(L, n) > 1: continue
            fr = [harmonic(n, d, s) for s in range(1, n//2+1)]
            fr = [F for F in fr if is_frame(F, 1e-9)]+[retighten(rng.normal(size=(n, d)), 300)]
            for F in fr:
                if is_frame(F, 1e-9): low = min(low, worst(F, L)-floor_value(n, L))
print("   smallest value of E - floor:", f"{abs(low):.0e}", "(zero up to rounding, reached for d=2)")

print("4. Theorem 4: n^3 (E - 1/k) for the harmonic frame with step k, and the limit")
for d, k in [(2, 2), (3, 2), (3, 3), (4, 3), (5, 2)]:
    lim = d*(d*d-1)*(k*k-1)*pi**2/(36*k); out = []
    for L in (5, 20, 80, 320):
        n = k*L+1; e = closed_harmonic(k, L, d)
        if L <= 20: assert abs(e-worst(harmonic(n, d, k), L)) < 1e-12
        out.append(float(round((e-1/k)*n**3, 3)))
    print("   d", d, "k", k, out, "limit", round(lim, 3))

print("5. The harmonic frame is not always best: d=4, n=13, L=4, k=3")
S = np.array([
    [0.556, -0.2993, 0.7518, 0.1899],
    [0.7533, 0.2419, -0.3553, 0.4978],
    [0.3849, 0.6328, -0.0748, -0.6677],
    [0.2722, -0.6692, -0.6285, -0.2882],
    [0.4559, -0.3986, 0.733, -0.3098],
    [0.6643, 0.0903, -0.095, 0.7359],
    [0.5045, 0.5002, -0.3273, -0.623],
    [0.1092, -0.6646, -0.7341, -0.0864],
    [0.4053, -0.5465, 0.559, -0.4739],
    [0.6975, -0.0558, 0.1986, 0.6862],
    [0.6711, 0.4586, -0.5136, -0.2746],
    [0.0692, 0.6882, 0.5825, -0.4269],
    [0.3601, -0.6395, -0.1025, -0.6715]])
S = retighten(S)
assert is_frame(S)
print("   harmonic", round(worst(harmonic(13, 4, 3), 4), 6), " stored frame", round(worst(S, 4), 6))

print("6. Two extra vectors: d=3, L even, alternating phases")
dev = 0
for k in (3, 4, 5):
    for L in (2, 4, 10, 40, 160):
        n = k*L+2; x = pi/n; A = k*x; psi = A+2*sqrt(k*k-1)*x; j = np.arange(n)
        ph = 2*A*j+(-1.)**j*psi
        V = np.array([np.ones(n), sqrt(2)*np.cos(ph), sqrt(2)*np.sin(ph)]).T/sqrt(n)
        assert is_frame(V, 1e-11)
        vals = []
        for i in (0, 1):
            y = psi-(-1)**i*A; s1 = 2*sin(2*x)*cos(y)/sin(2*A); s2 = 2*sin(4*x)*cos(2*y)/sin(4*A)
            M = np.array([[L, sqrt(2)*s1, 0], [sqrt(2)*s1, L-s2, 0], [0, 0, L+s2]])/n
            w = np.linalg.eigvalsh(M); vals.append(w[-1])
            W = sum(np.outer(V[(i+q) % n], V[(i+q) % n]) for q in range(L))
            dev = max(dev, abs(np.linalg.eigvalsh(W)-w).max())
        h = closed_harmonic(k, L, 3, 2)
        if L >= 40: print("   k", k, "n", n, " n^5*gap", round((max(vals)-1/k)*n**5), "  gap", f"{max(vals)-1/k:.2e}", " harmonic gap", f"{h-1/k:.2e}")
print("   closed window matrix against direct eigenvalues:", f"{dev:.1e}")

print("7. Bursts that stay inside the list: d=2, n=7, L=3, k=2, b=1")
p, q, r = np.array([1, 0]), np.array([1, sqrt(7)])/sqrt(8), np.array([1, -sqrt(7)])/sqrt(8)
V = np.array([p, q, r, p, q, r, p])*sqrt(2/7)
assert is_frame(V)
e = [np.linalg.eigvalsh(W)[-1] for W in windows(V, 3)]
assert max(abs(x-.5) for x in e[:5]) < 1e-12 and max(e) > .5
print("   five bursts inside the list:", round(max(e[:5]), 6), "  two bursts past the end:", round(max(e[5:]), 6))
