"""Independent numerical checks. Standard library only: python3 check.py"""
import math, random
random.seed(53)
I = 1j

def mul(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def star(A): return [[complex(x).conjugate() for x in c] for c in zip(*A)]
def add(A, B, s=1): return [[a + s * b for a, b in zip(r, q)] for r, q in zip(A, B)]
def scale(t, A): return [[t * a for a in r] for r in A]
def eye(n): return [[1.0 * (i == j) for j in range(n)] for i in range(n)]

def eigh(A):
    """Cyclic complex Jacobi method: eigenvalues and a unitary matrix of eigenvectors."""
    n = len(A); A = [[complex(x) for x in r] for r in A]; V = [[complex(x) for x in r] for r in eye(n)]
    for _ in range(60):
        if sum(abs(A[i][j]) ** 2 for i in range(n) for j in range(i)) < 1e-30 * (1e-300 + sum(abs(x) ** 2 for r in A for x in r)): break
        for p in range(n):
            for q in range(p + 1, n):
                b = A[p][q]
                if abs(b) < 1e-300: continue
                ph = b / abs(b); th = 0.5 * math.atan2(2 * abs(b), (A[p][p] - A[q][q]).real)
                c, s = math.cos(th), math.sin(th)
                for M in (A, V):                       # columns
                    for r in M:
                        x, y = r[p], r[q] * ph.conjugate()
                        r[p], r[q] = c * x + s * y, -s * x + c * y
                x, y = A[p][:], [ph * z for z in A[q]]  # rows
                A[p] = [c * u + s * v for u, v in zip(x, y)]; A[q] = [-s * u + c * v for u, v in zip(x, y)]
    return [A[i][i].real for i in range(n)], V

def fun(A, f):
    e, V = eigh(A); n = len(A)
    return [[sum(V[i][k] * f(max(e[k], 0.0)) * V[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]
def mod(T): return fun(mul(star(T), T), math.sqrt)
def norm(T): return math.sqrt(max(eigh(mul(star(T), T))[0]))
def mean(T, p):
    if p == 1: return scale(0.5, add(mod(T), mod(star(T))))
    P = scale(0.5, add(fun(mod(T), lambda t: t ** p), fun(mod(star(T)), lambda t: t ** p)))
    return fun(P, lambda t: t ** (1 / p))
def least(T, p):
    """Least g with [[g M, T], [T*, g M]] >= 0, where M is the mean of order p."""
    R = fun(mean(T, p), lambda t: t ** -0.5); return norm(mul(mul(R, T), R))
def angle(T):
    H = scale(0.5, add(T, star(T))); K = scale(-0.5j, add(T, star(T), -1)); R = fun(H, lambda t: t ** -0.5)
    return math.atan(max(abs(x) for x in eigh(mul(mul(R, K), R))[0]))
def sharp(a):
    s = math.sin(a); return math.sqrt(1 + 2 * s * s / (2 - s * s + s * math.sqrt(4 + s * s)))
def closed(a):
    s = math.sin(a); g = (2 + s * s + s * math.sqrt(4 + s * s)) / 2; return g / math.sqrt(2 * g - 1)
def average(a): return math.sqrt(1 + math.sin(a) ** 2)
def earlier(a, p): return (2 / (1 + math.cos(a) ** (2 * p))) ** (1 / p)
def source(a, p): return min(2 ** (1 / p), 1 / math.cos(a))
def extremal(a):
    s = math.sin(a); g = (2 + s * s + s * math.sqrt(4 + s * s)) / 2
    z2, u, v = 2 * g - 1, math.sqrt(3 * g - 1), math.sqrt(3 - g); b = (g - 1) ** 1.5
    return [[(z2 * v + u) / 2, I * b], [I * b, (z2 * v - u) / 2]]
def rand_sectorial(n, a):
    G = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    P = add(mul(G, star(G)), scale(0.02, eye(n))); R = fun(P, math.sqrt)
    G = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    _, V = eigh(add(G, star(G))); d = [random.choice((-1, 1)) if random.random() < .8 else random.uniform(-1, 1) for _ in range(n)]
    K = [[sum(V[i][k] * d[k] * V[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]
    return mul(mul(R, add(eye(n), scale(I * math.tan(a), K))), R)

def kron(A, B): return [[a * b for a in r for b in q] for r in A for q in B]
def conj(A): return [[complex(x).conjugate() for x in r] for r in A]  # kron(X, conj(star(Y))) is the matrix of the map Z -> XZY
def family(p, a):
    """Largest least coefficient of order p in the family [[x, it], [it, 1/x]], t = tan a, x >= 1."""
    t = math.tan(a); f = lambda y: least([[math.exp(y), I * t], [I * t, math.exp(-y)]], p)
    n = 40; top = 4.0; i = max(range(n + 1), key=lambda j: f(top * j / n))
    lo, hi = top * max(i - 1, 0) / n, top * min(i + 1, n) / n
    for _ in range(40):
        x, y = lo + (hi - lo) * 0.382, lo + (hi - lo) * 0.618
        if f(x) < f(y): lo = x
        else: hi = y
    return f((lo + hi) / 2)

print("1. The extremal matrix, order p = 2")
print("   angle  angle of T  least coefficient   first formula  second formula  sqrt(1+sin^2)  earlier value  source value")
for d in (5, 15, 30, 45, 60, 75, 85):
    a = math.radians(d); T = extremal(a)
    print(f"   {d:5d} {math.degrees(angle(T)):11.6f} {least(T, 2):18.9f} {sharp(a):15.9f} {closed(a):15.9f} {average(a):14.6f} {earlier(a, 2):14.6f} {source(a, 2):13.6f}")
    assert abs(least(T, 2) - sharp(a)) < 1e-6 and abs(sharp(a) - closed(a)) < 1e-12 and abs(math.degrees(angle(T)) - d) < 1e-4

print("2. Random sectorial matrices, order 2")
for n in (1, 2, 3, 4):
    r = tens = 0
    for _ in range(1500 if n < 4 else 500):
        a = math.radians(random.uniform(5, 85)); T = rand_sectorial(n, a); r = max(r, least(T, 2) / sharp(a))
    for _ in range(60 if n < 4 else 15):
        T = rand_sectorial(n, math.radians(random.uniform(5, 80))); S = mean(T, 2); R = fun(S, lambda t: t ** -0.5); M = mul(mul(R, T), R)
        tens = max(tens, max(eigh(scale(0.5, add(kron(M, conj(M)), kron(star(M), conj(star(M))))))[0]))
    print(f"   size {n}: largest (least coefficient)/(bound) {r:.6f}   largest eigenvalue in the tensor inequality minus 1: {tens - 1:.1e}")
    assert r < 1 + 1e-7 and tens < 1 + 1e-7

print("3. Steps 3, 4 and 5 for random matrices of size 2")
m3 = m4 = m5 = 9
for _ in range(3000):
    a = math.radians(random.uniform(3, 87)); T = rand_sectorial(2, a); R = fun(mean(T, 2), lambda t: t ** -0.5); M = mul(mul(R, T), R)
    F2 = sum(abs(x) ** 2 for r in M for x in r); D = abs(M[0][0] * M[1][1] - M[0][1] * M[1][0])
    d = (M[0][0] * M[1][1].conjugate()).real - (abs(M[0][1]) ** 2 + abs(M[1][0]) ** 2) / 2; s2 = math.sin(a) ** 2
    m3 = min(m3, 1 - d + D * (1 + d) - F2); m4 = min(m4, d - (1 - 2 * s2) * D); m5 = min(m5, 1 + 2 * s2 * D + (1 - 2 * s2) * D * D - F2)
print(f"   smallest slack: step 3 {m3:.1e}, step 4 {m4:.1e}, step 5 {m5:.1e}")
assert min(m3, m4, m5) > -1e-7

print("4. The worked example at 45 degrees")
f = (1 + math.sqrt(5)) / 2; T = [[f * f, I], [I, 1 / f / f]]; S = mean(T, 2)
print("   |T|_2 =", [[round(x.real, 6) for x in r] for r in S], " sqrt3*phi =", round(math.sqrt(3) * f, 6), " sqrt3/phi =", round(math.sqrt(3) / f, 6))
x = [1, -I / f]; w = [1, I / f]
q = lambda A, u, v: sum(complex(v[i]).conjugate() * A[i][j] * u[j] for i in range(2) for j in range(2))
print(f"   x*|T|_2 x = {q(S, x, x).real:.6f}, w*|T|_2 w = {q(S, w, w).real:.6f}, 3 sqrt3/phi = {3 * math.sqrt(3) / f:.6f}; w*Tx = {q(T, x, w).real:.6f}, 6/phi = {6 / f:.6f}")
print(f"   least coefficient {least(T, 2):.6f}, 2/sqrt3 = {2 / math.sqrt(3):.6f}")

print("5. Comparison on a grid of angles from 1 to 89.9 degrees")
G = [math.radians(1 + 0.1 * j) for j in range(890)]
print(f"   smallest gap to sqrt(1+sin^2): {min(average(a) - sharp(a) for a in G):.1e}, to the earlier value: {min(earlier(a, 2) - sharp(a) for a in G):.1e}")
print(f"   value at 89.9 degrees {sharp(G[-1]):.6f}, square root of the golden ratio {math.sqrt(f):.6f}")
assert all(1 < sharp(a) < average(a) < earlier(a, 2) for a in G)

print("6. Sums: norm of the sum divided by the norm of the sum of the quadratic means (Section 7)")
for d in (30, 45, 60):
    a = math.radians(d); T = extremal(a); S = mean(T, 2); Ri = fun(S, lambda t: t ** -0.5); Si = fun(S, lambda t: 1 / t)
    rho = max(eigh(Si)[0]); E = fun(add(scale(rho, eye(2)), Si, -1), math.sqrt); r = max(1, math.ceil(norm(mul(mul(E, S), E)) - 1e-9)); N = 2 * (r + 1)
    A = [[0j] * N for _ in range(N)]; B = [[0j] * N for _ in range(N)]
    for j in range(1, r + 1):
        for e in (1, -1):
            V = [[0j, 0j] for _ in range(N)]
            for i in range(2):
                for k in range(2): V[i][k] = Ri[i][k] / math.sqrt(rho); V[2 * j + i][k] = e * E[i][k] / math.sqrt(rho)
            X = mul(mul(V, T), star(V)); A = add(A, X); B = add(B, mul(mul(V, S), star(V)))
    print(f"   {d} degrees: {2 * r} matrices of size {N}, ratio {norm(A) / norm(B):.6f}, sharp value {sharp(a):.6f}")
    assert abs(norm(A) / norm(B) - sharp(a)) < 1e-6

print("7. Other orders: lower bounds for the best coefficient from one family of 2 x 2 matrices (no proof that they are best)")
print("   order   " + "".join(f"{d:>4d} degrees (earlier)" for d in (30, 45, 60)))
for p in (1, 1.5, 2, 3, 4, 8):
    print(f"   {p:5}   " + "".join(f"   {family(p, math.radians(d)):.6f} ({earlier(math.radians(d), p):.6f})" for d in (30, 45, 60)))
print("all checks passed")
