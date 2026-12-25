"""Numerical checks for the study. Plain Python, no packages, a few seconds.
They illustrate the statements. They are not part of the proof."""
import cmath, math, random
random.seed(29)

def solve(F, al):
    """Taylor coefficients of Q with al*z*Q' = 1 - F*Q, Q(0) = 1. F is a list with F[0] = 1."""
    n = len(F); q = [0j]*n; q[0] = 1+0j
    for m in range(1, n):
        s = sum(F[j]*q[m-j] for j in range(1, m+1))
        q[m] = -s/(1+al*m) if s else 0j
    return q

def inv(q):
    n = len(q); p = [0j]*n; p[0] = 1/q[0]
    for m in range(1, n):
        p[m] = -sum(q[j]*p[m-j] for j in range(1, m+1))*p[0]
    return p

def a23(P):
    """a2 and a3 of f from P = z f'/f."""
    a2 = P[1]; return a2, (P[2]+a2*P[1])/2

def T(c, n):
    return [1]+[2*c if m % 2 else 2 for m in range(1, n)]

def zeros(q, R=0.97, N=6000):
    """Number of zeros of the polynomial q in |z| < R (argument principle)."""
    val = lambda t: sum_poly(q, R*cmath.exp(1j*t))
    t = 0; old = val(0); w = 0.0
    for k in range(1, N+1):
        new = val(2*math.pi*k/N); w += cmath.phase(new/old); old = new
    return round(w/(2*math.pi))

def sum_poly(q, z):
    s = 0j
    for c in reversed(q): s = s*z+c
    return s

def herglotz(n, atoms):
    """Random F with positive real part: a finite average of rotated half-plane maps."""
    w = [random.random() for _ in range(atoms)]; S = sum(w)
    e = [cmath.exp(2j*math.pi*random.random()) for _ in range(atoms)]
    return [1]+[2*sum(a/S*x**m for a, x in zip(w, e)) for m in range(1, n)]

print("1. Theorem 1: how many of 12 random right-hand sides F give Q with a zero in |z| < 0.97")
for al in (-3, -2, -1.6, -1.2, -0.7, -0.3, 0.5):
    bad = sum(zeros(solve(herglotz(260, 3), al), N=1500) > 0 for _ in range(12))
    print(f"   alpha = {al:5}: {bad}")
    if al <= -2 or al > 0: assert bad == 0

print("2. Lemma 4 and Theorem 2: Q for F = T_c has no zero in |z| < 0.97, and (9) is an equality")
worst = 0
for al in (-1.05, -1.3, -1.6, -1.9, -2, -3):
    top = min(2, 2/abs(1+al))
    for i in range(5):
        s = top*i/4; c = abs(1+al)*s/2
        q = solve(T(c, 260), al); assert zeros(q, N=1500) == 0
        a2, a3 = a23(inv(q[:4]))
        rhs = (1+(abs(1-al*al)-(1+al)**2)/4*s*s)/abs(1+2*al)
        worst = max(worst, abs(abs(a2)-s), abs(abs(a3-a2*a2)-rhs))
print(f"   largest difference {worst:.1e}"); assert worst < 1e-9

print("3. Theorem 4 (a) and (d): upper bound over all pairs allowed by both constraints")
for al in (-3, -2, -1.7, -1.4, -1.1):
    n = abs(1+2*al); ks = (2*al*al+4*al+1)/n; ex = -9.0; mx = 0
    for _ in range(60000):
        k = random.uniform(-2, 2) if al <= -2 else random.uniform(-2, ks)
        mu = (3-k)/4; K = al*al+8*al+3-4*mu*(1+2*al)
        s = random.random()                      # |x|^2 = (1+al)^2 |X|^2, |X| <= 1, |x| <= 1
        x2 = s if al <= -2 else (1+al)**2*s
        val = (1-x2+abs(K)/(1+al)**2*x2)/n
        ex = max(ex, val-max(1/n, abs(K)/(1+al)**2/n if al <= -2 else abs(k)))
    print(f"   alpha = {al:5}: largest excess over the stated maximum {ex:.1e}"); assert ex < 1e-12

print("4. Theorem 3: the preprint's right-hand sides and the true maxima")
for al in (-3, -2, -1.5, -1.25, -0.75, -0.25):
    n = abs(1+2*al)
    b14 = 1/abs(1+al); b15 = max(1/(2*n), abs(al*al+4*al+1)/(2*(1+al)**2*n))
    t1, t2 = (b14, b15) if al <= -2 else (1, .5)
    print(f"   alpha = {al:5}: (14) {b14:.4f}  true {t1:.4f}   (15) {b15:.4f}  true {t2:.4f}")
    if al > -2: assert b14 > 1 and b15 > .5

print("5. Theorem 5, beta <= 1: |1-Q| < 1 on |z| = 0.97 for F = beta/2+(1-beta/2)T_c, and the two values")
for be in (-2, -0.5, 0.25, 0.9):
    al = 1-be
    for c in (0, 1):
        F = [1]+[(1-be/2)*t for t in T(c, 400)[1:]]; q = solve(F, al)
        m = max(abs(1-sum_poly(q, .97*cmath.exp(2j*math.pi*k/400))) for k in range(400)); assert m < 1
        a2, a3 = a23(inv(q[:4]))
        assert abs(a2-c) < 1e-9 and abs(a3-(1 if c else (2-be)/(6-4*be))) < 1e-9
print("   passed")

print("6. Theorem 5, 1 < beta < 3/2: coefficients of Q for F = (1-r z^2)/(1-z^2), r = beta-1")
for be in (1.15, 1.27, 1.32, 4/3, 1.4, 1.47):
    r = be-1; N = 401
    F = [1]+[0 if m % 2 else 1-r for m in range(1, N)]
    q = solve(F, -r); p = {2: -(1-r)/(1-2*r)}
    for n in range(4, N, 2): p[n] = -r*(n-3)*p[n-2]/(1-n*r)
    assert all(abs(q[n]-p[n]) < 1e-6*max(1, abs(p[n])) for n in p)
    first = next((n for n in p if abs(p[n]) > 2+1e-9), None)
    print(f"   beta = {be:.4f}: q2 = {p[2]:.4f}, q4 = {p[4]:.4f}, first |q_n| > 2 at n = {first}")
print("all checks passed")
