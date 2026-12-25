"""Independent checks for the sharp Wielandt constants. Needs Python 3 and numpy. Runs in well under a minute."""
from fractions import Fraction as F
from math import sqrt
import numpy as np

GOLD = (1 + sqrt(5)) / 2
norm_c = lambda q: 1 - 1/q**2 if q <= GOLD else q*q/(2*q + 1)
rad_c = lambda q: 1 - 1/q**2 if q <= 2 else (q + 1)/4

def gamma(B, k=2):
    P, Q, R = B[:k, :k], B[:k, k:], B[k:, k:]
    return Q @ np.linalg.solve(R, Q.conj().T) @ np.linalg.inv(P)

print("1. The integer example, in exact arithmetic")
P = [[F(3), F(2)], [F(2), F(2)]]; b = [F(2), F(1)]; r = F(2)
det = P[0][0]*P[1][1] - P[0][1]**2
Pi = [[P[1][1]/det, -P[0][1]/det], [-P[0][1]/det, P[0][0]/det]]
G = [[sum(b[i]*b[k]/r*Pi[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
assert G == [[F(1), F(-1, 2)], [F(1, 2), F(-1, 4)]]
back = [G[0][0]*2 - G[0][1], G[1][0]*2 - G[1][1]]
assert back == [F(5, 2), F(5, 4)]
assert (back[0]**2 + back[1]**2)/5 == F(25, 16)
B = [[3, 2, 2], [2, 2, 1], [2, 1, 2]]
prod = lambda X, Y: [[sum(X[i][k]*Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
I = [[int(i == j) for j in range(3)] for i in range(3)]
W = [[6*B[i][j] - prod(B, B)[i][j] - I[i][j] for j in range(3)] for i in range(3)]
v = [0, 1, -1]
assert W == [[2*v[i]*v[j] for j in range(3)] for i in range(3)]
print("   Gamma =", [[str(x) for x in row] for row in G], " (2,-1) ->", [str(x) for x in back], " factor 5/4")
print("   6B - B^2 - 1 = 2 vv^T with v = (0,1,-1), so 3-2*sqrt2 <= B <= 3+2*sqrt2")

print("2. The four polynomial identities of Step 3, at 7 x 9 rational points")
for q in [F(11, 10), F(3, 2), F(8, 5), F(2), F(5, 2), F(4), F(9)]:
    N = lambda p, s, C: 2*s*C*p**2*(2*q - p) - (2*q*p - p*p - 1)*(p*p + s*s)
    K = lambda p, s, C: 4*s*C*p**2*(2*q - p) - (2*q*p - p*p - 1)*(p + s)**2
    e, e2, s = q - 1/q, q - 2/q, (2*q + 1)/(q + 1)
    for p in [F(j, 3) for j in range(-2, 7)]:
        assert N(p, q, 1 - 1/q**2) == (p - q)**2*((p - e)**2 + 1 - e**2)
        assert N(p, s, q*q/(2*q + 1)) == (p*p - q*s*p + s)**2
        assert K(p, q, 1 - 1/q**2) == (p - q)**2*((p - e2)**2 + 1 - e2**2)
        assert K(p, F(2), (q + 1)/4) == (p*p - (2*q - 1)*p + 2)**2
print("   all equal (each side has degree at most 4 in p, so nine points prove the identity for these q)")

print("3. The extremal matrices")
for q in [1.2, 1.7, 2.0, 2.5, 5.05, 50.005]:
    m, M = q - sqrt(q*q - 1), q + sqrt(q*q - 1); line = f"   q={q}: M/m={M/m:.4g}"
    B2 = np.array([[q, sqrt(q*q - 1)], [sqrt(q*q - 1), q]])
    assert abs(gamma(B2, 1)[0, 0] - (1 - 1/q**2)) < 1e-9
    if q >= GOLD:
        d = (3*q + 2)/(q*(2*q + 1)); c = 2*(q + 1)*sqrt(q*q - q - 1)/(q*(2*q + 1)); be = (2*q + 1)/(q + 1)
        t = q*sqrt(2*q + 1)/(q + 1); B = np.array([[q*be - d, c, t], [c, d, 0], [t, 0, be]])
        ka = sqrt(q*q - q - 1); w = np.array([ka, q + 1, -ka*sqrt(2*q + 1)])
        assert np.allclose(2*q*B - B@B - np.eye(3), 2/((2*q + 1)*(q + 1))*np.outer(w, w), atol=1e-7*q*q)
        assert np.allclose(np.linalg.eigvalsh(B), [m, 1, M]); n = np.linalg.norm(gamma(B), 2)
        assert abs(n - norm_c(q)) < 1e-8*q; line += f"  norm {n:.6f}"
    if q >= 2:
        e, f = sqrt(q + 1), sqrt(q - 2); B = np.array([[q, e*f, e], [e*f, q - 1, f], [e, f, 2]])
        w = np.array([0, 1, -f]); assert np.allclose(2*q*B - B@B - np.eye(3), 2*np.outer(w, w), atol=1e-7*q*q)
        assert np.allclose(np.linalg.eigvalsh(B), [m, 1, M]); assert abs(gamma(B)[0, 0] - rad_c(q)) < 1e-8*q
        line += f"  numerical radius {gamma(B)[0, 0]:.6f}"
    print(line)

print("   thresholds in M/m:", round((GOLD + sqrt(GOLD))**2, 4), round((2 + sqrt(3))**2, 4))
print("   M/m    Lin     norm    Gumus   real part")
for r in [4, 10, 14, 50, 100]:
    q = (r + 1)/(2*sqrt(r)); print(f"   {r:<5}  {1 - 1/q**2:.4f}  {norm_c(q):.4f}  {q - 1/q:.4f}  {rad_c(q):.4f}")

print("4. Random ascent over real matrices with spectrum in [m, M]")
rng = np.random.default_rng(56)
def build(G, d, m, M):
    U, _ = np.linalg.qr(G); return (U*(m + (M - m)*np.clip(d, 0, 1))) @ U.T
top = {"norm": lambda T: np.linalg.norm(T, 2), "real part": lambda T: max(abs(np.linalg.eigvalsh((T + T.T)/2)))}
for q in [1.3, 1.9, 2.5, 4.0]:
    m, M = q - sqrt(q*q - 1), q + sqrt(q*q - 1)
    for name, c in (("norm", norm_c(q)), ("real part", rad_c(q))):
        best = 0
        for n, k in [(3, 2), (4, 2), (5, 3)]:
            for _ in range(4):
                G, d, s = rng.normal(size=(n, n)), rng.uniform(size=n), 0.5
                v = top[name](gamma(build(G, d, m, M), k))
                for _ in range(1500):
                    G2, d2 = G + s*rng.normal(size=(n, n)), np.clip(d + s*rng.normal(size=n), 0, 1)
                    w = top[name](gamma(build(G2, d2, m, M), k))
                    if w > v: G, d, v, s = G2, d2, w, s*1.3
                    else: s *= 0.97
                    if s < 1e-8: break
                best = max(best, v)
        assert best <= c + 1e-9
        print(f"   q={q} {name}: best found {best:.6f}, theorem {c:.6f}")

print("5. Partial isometries: m=1, M=2 fixed")
m, M = 1.0, 2.0; p, t = (m + M)/2, (M - m)/2
Pb, Qb = np.diag([p, m]), np.diag([t, 0.0]); A = np.block([[Pb, Qb], [Qb, Pb]]); Z0, I2 = np.zeros((2, 2)), np.eye(2)
X, Y = np.block([[I2, Z0], [Z0, Z0]]), np.block([[Z0, Z0], [I2, Z0]])
assert np.allclose(np.linalg.eigvalsh(A), [m, m, m, M])
for eps in [1, 1e-1, 1e-2, 1e-3]:
    L = np.array([[.5, 0], [.5, eps/2]]); S = np.eye(2) - L.T @ L; Gf = np.linalg.cholesky(S).T
    Phi = lambda Z: L.T @ Z[:2, :2] @ L + Gf.T @ Z[2:, 2:] @ Gf
    assert np.allclose(Phi(np.eye(4)), np.eye(2))
    T = Phi(X.T @ A @ Y) @ np.linalg.inv(Phi(Y.T @ A @ Y)) @ Phi(Y.T @ A @ X) @ np.linalg.inv(Phi(X.T @ A @ X))
    print(f"   eps={eps}: norm {np.linalg.norm(T, 2):.4f}  (formula {t*t/p/p*sqrt(1 + 1/eps**2):.4f})")
print("6. Isometries with a map that is not unital: q=1.25 fixed")
q = 1.25; r = sqrt(q*q - 1); D2 = np.diag([q, 1.0]); T2 = np.diag([r, 0.0]); A = np.block([[D2, T2], [T2, D2]])
assert np.allclose(np.linalg.eigvalsh(A), [q - r, 1, 1, q + r])
for eps in [1, 1e-1, 1e-2, 1e-3]:
    L = np.array([[.5, 0], [.5, eps/2]]); Phi = lambda Z: L.T @ Z @ L
    T = Phi(T2) @ np.linalg.inv(Phi(D2)) @ Phi(T2) @ np.linalg.inv(Phi(D2)); c = 1 - 1/q**2
    assert np.allclose(T, c*np.array([[1, -1/eps], [0, 0]]), atol=1e-6)
    print(f"   eps={eps}: norm {np.linalg.norm(T, 2):.4f}, |<Tu,u>| for u=(1,1)/sqrt2: {abs(T.sum())/2:.4f}")
print("all checks passed")
