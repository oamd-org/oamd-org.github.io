"""Independent numerical checks. Standard library only: python3 check.py"""
import math, random
random.seed(42)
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
def sharp(a): return math.sqrt(1 + math.sin(a) ** 2)
def earlier(a, p): return (2 / (1 + math.cos(a) ** (2 * p))) ** (1 / p)
def source(a, p): return min(2 ** (1 / p), 1 / math.cos(a))
def extremal(a):
    s2 = math.sin(a) ** 2; y = math.sqrt(1 + s2 * math.cos(a) ** 2)
    return [[y + I * s2, 1], [1, y - I * s2]]
def rand_sectorial(n, a):
    G = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    P = add(mul(G, star(G)), scale(0.02, eye(n))); R = fun(P, math.sqrt)
    G = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    _, V = eigh(add(G, star(G))); d = [random.choice((-1, 1)) if random.random() < .8 else random.uniform(-1, 1) for _ in range(n)]
    K = [[sum(V[i][k] * d[k] * V[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]
    return mul(mul(R, add(eye(n), scale(I * math.tan(a), K))), R)

print("1. The extremal matrix, order p = 1")
print("   angle  angle of T  least coefficient  sqrt(1+sin^2)  earlier value  source value")
for d in (5, 15, 30, 45, 60, 75, 85):
    a = math.radians(d); T = extremal(a); g = least(T, 1)
    assert abs(angle(T) - a) < 1e-9 and abs(g - sharp(a)) < 1e-9
    print(f"   {d:5d}  {math.degrees(angle(T)):10.6f}  {g:17.9f}  {sharp(a):13.9f}  {earlier(a,1):13.6f}  {source(a,1):12.6f}")

print("2. Random sectorial matrices: largest value of (least coefficient) / (bound)")
for n in (1, 2, 3, 4):
    w1 = w2 = 0
    for _ in range(400):
        a = random.uniform(0.05, 1.5); T = rand_sectorial(n, a); w1 = max(w1, least(T, 1) / sharp(a))
        p = random.choice((1, 1.5, 2, 3)); w2 = max(w2, least(T, p) / earlier(a, p))
    assert w1 < 1 + 1e-7 and w2 < 1 + 1e-7
    print(f"   size {n}: order 1 against sqrt(1+sin^2): {w1:.6f}   orders 1, 1.5, 2, 3 against the earlier value: {w2:.6f}")

print("3. The worked example at 45 degrees")
r5 = math.sqrt(5); T = [[r5 + I, 2], [2, r5 - I]]; S = mean(T, 1)
form = lambda A, u, v: sum(complex(v[i]).conjugate() * A[i][j] * u[j] for i in range(2) for j in range(2))
x, w = (1 - I, 1 + I), (1 + I, 1 - I)
print("   mean of |T| and |T*|:", [[round(z.real, 6) + 0 * z.imag for z in r] for r in S], " sqrt6 =", round(math.sqrt(6), 6), " sqrt(10/3) =", round(math.sqrt(10 / 3), 6))
print("   left side per unit coefficient:", round((form(S, x, x) + form(S, w, w)).real, 6), " 8 sqrt6 =", round(8 * math.sqrt(6), 6), " right side:", round(2 * form(T, x, w).real, 6))
print("   least coefficient:", round(least(T, 1), 6), " sqrt(3/2) =", round(math.sqrt(1.5), 6), " earlier 4/3, source sqrt2 =", round(math.sqrt(2), 6))
assert abs(least(T, 1) - math.sqrt(1.5)) < 1e-9

print("4. sqrt(1+sin^2) is below the earlier value for all orders 1 <= p <= 2")
m = min(earlier(math.radians(d / 10), 1 + k / 50) - sharp(math.radians(d / 10)) for d in range(50, 896) for k in range(51))
assert m > 0; print("   smallest gap on a grid of angles from 5 to 89.5 degrees:", f"{m:.3e}")

print("5. Sums: norm of the sum divided by the norm of the sum of the averages (Step 7)")
for d in (30, 45, 60):
    a = math.radians(d); T = extremal(a); S = mean(T, 1); Si = fun(S, lambda t: 1 / t); rho = norm(Si)
    E = fun(add(scale(rho, eye(2)), Si, -1), math.sqrt); r = max(1, math.ceil(norm(mul(mul(E, S), E)) - 1e-9))
    top = fun(S, lambda t: t ** -0.5); N = 2 * (r + 1); A = scale(0, eye(N)); B = scale(0, eye(N)); eps = 1e-8
    for j in range(1, r + 1):
        for sg in (1, -1):
            V = [[0j, 0j] for _ in range(N)]
            for u in range(2):
                for v in range(2): V[u][v] = top[u][v] / math.sqrt(rho); V[2 * j + u][v] = sg * E[u][v] / math.sqrt(rho)
            rest = scale(eps, add(eye(N), mul(V, star(V)), -1)); X = add(mul(mul(V, T), star(V)), rest)
            A = add(A, X); B = add(B, mean(X, 1))
    q = norm(A) / norm(B); assert abs(q - sharp(a)) < 1e-5
    print(f"   {d} degrees: {2 * r} matrices of size {N}, ratio {q:.6f}, sqrt(1+sin^2) = {sharp(a):.6f}")

print("6. An arbitrary matrix can need the coefficient 2")
E = [[0, 1], [0, 0]]; print("   T = E12: least coefficient", round(least(E, 1), 6))
