"""Independent checks for the zero forcing number of powers of the cylinder P_b x C_l.
Part 1: exact values by complete search (longest chain of forces), compared with the formula.
Part 2: the matrix of the written proof, built modulo a large prime: pattern and rank.
Part 3: exact values for some tori C_b x C_l (no theorem is claimed for them)."""
import random, sys
sys.setrecursionlimit(10000)
random.seed(52)

def graph(b, l, k, torus=False):
    """closed neighbourhoods as bit masks; vertex (r,t) has number r*l+t"""
    n, N = b*l, []
    for u in range(n):
        m = 0
        for w in range(n):
            rho, delta = abs(u//l - w//l), abs(u % l - w % l)
            if torus: rho = min(rho, b-rho)
            if rho + min(delta, l-delta) <= k: m |= 1 << w
        N.append(m)
    return n, N

def Z(b, l, k, torus=False):
    """n - Z is the largest number of moves u1->w1, u2->w2, ... where u_i neither is nor sees w_j for j > i"""
    n, N = graph(b, l, k, torus)
    memo = {}
    def longest(S):                       # S: vertices that may still be forced
        if S in memo: return memo[S]
        seen = sorted({N[u] & S for u in range(n) if N[u] & S & ~(1 << u)}, key=lambda m: bin(m).count("1"))
        minimal = []
        for m in seen:
            if not any(q & m == q for q in minimal): minimal.append(m)
        best = 0
        for m in minimal:
            if bin(S & ~m).count("1") + 1 > best: best = max(best, 1 + longest(S & ~m))
        memo[S] = best
        return best
    return n - longest((1 << n) - 1)

def formula(b, l, k):
    if k <= b-1 or l >= 2*k+2: return k*min(2*b, l)
    if k < b-1 + l//2: return b*l - (l+2*b-2-2*k)
    return b*l - 1

def prime(n):
    if n % 2 == 0: return False
    d, s = n-1, 0
    while d % 2 == 0: d, s = d//2, s+1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def field(n):
    """a prime q = 1 mod n and an element of order n"""
    q = (2**61//n)*n + 1
    while not prime(q): q += n
    ps = [p for p in range(2, n+1) if n % p == 0 and all(p % d for d in range(2, p))]
    g = 2
    while True:
        w = pow(g, (q-1)//n, q)
        if all(pow(w, n//p, q) != 1 for p in ps): return q, w
        g += 1

def rank(A, q):
    A, rk = [r[:] for r in A], 0
    for c in range(len(A[0])):
        p = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if p is None: continue
        A[rk], A[p] = A[p], A[rk]
        iv = pow(A[rk][c], -1, q); A[rk] = [x*iv % q for x in A[rk]]
        for i in range(rk+1, len(A)):
            f = A[i][c]
            if f: A[i] = [(x-f*y) % q for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk

def path_side(b, q):
    """G[i][r][s] = L(x^i p_r p_s) for random moments"""
    m = [random.randrange(1, q) for _ in range(b)]
    L = lambda P: sum(a*c for a, c in zip(P, m)) % q
    def mul(P, Q):
        R = [0]*(len(P)+len(Q)-1)
        for i, a in enumerate(P):
            for j, c in enumerate(Q): R[i+j] = (R[i+j]+a*c) % q
        return R
    ps = []
    for t in range(b):
        P = [0]*t+[1]
        for Q in ps:
            f = L(mul([0]*t+[1], Q))*pow(L(mul(Q, Q)), -1, q) % q
            for i, a in enumerate(Q): P[i] = (P[i]-f*a) % q
        ps.append(P)
    return [[[L([0]*i+mul(p, s)) for s in ps] for p in ps] for i in range(b)]

def operator(l, zeros, w, q):
    """V^s S^(-s) prod (S - w^x), x in zeros, 2s = number of zeros"""
    s, P = len(zeros)//2, [1]
    for x in zeros:
        c = pow(w, x % l, q)
        P = [((P[i-1] if i else 0) - (c*P[i] if i < len(P) else 0)) % q for i in range(len(P)+1)]
    K = [[0]*l for _ in range(l)]
    for t in range(l):
        for h, a in enumerate(P): K[t][(t+h-s) % l] = (K[t][(t+h-s) % l] + a*pow(w, s*t % l, q)) % q
    return K

def matmul(A, B, q):
    T = list(zip(*B)); return [[sum(x*y for x, y in zip(r, c)) % q for c in T] for r in A]

def matrix_ok(b, l, k):
    q, g = field(b*l); w, zeta = pow(g, b, q), pow(g, l, q)
    e = max(0, k-b+1); n = k-e; D = l-2*e
    B = b if D >= 2*b else (D-1)//2
    J, K = operator(l, [e-1, e-1-B], w, q), [operator(l, list(range(2*e)), w, q)]
    for _ in range(n): K.append(matmul(J, K[-1], q))        # K[j] = J^j E
    a = [1]                                                  # coefficients of prod (y - zeta^s x)
    for s in range(n):
        a = [((a[i] if i < len(a) else 0) - (pow(zeta, s, q)*a[i-1] if i else 0)) % q for i in range(len(a)+1)]
    G, c = path_side(b, q), random.randrange(1, q)
    M = [[sum(a[i]*pow(c, i, q)*G[i][r][rr]*K[n-i][t][tt] for i in range(n+1)) % q
          for rr in range(b) for tt in range(l)] for r in range(b) for t in range(l)]
    N = graph(b, l, k)[1]
    pattern = all((M[u][v] != 0) == bool(N[u] >> v & 1) for u in range(b*l) for v in range(b*l) if u != v)
    return pattern and b*l - rank(M, q) == formula(b, l, k)

cases = [(b, l, k) for b in range(1, 7) for l in range(3, 11) if b*l <= 24 for k in range(1, b+l//2+1)]
bad = [c for c in cases if Z(*c) != formula(*c)]
print("Part 1: exact search agrees with the formula in", len(cases)-len(bad), "of", len(cases), "cases (b <= 6, l <= 10, b*l <= 24, all k up to one more than the diameter)")
cases2 = [(b, l, k) for b in range(1, 6) for l in range(3, 11) for k in range(1, b-1+l//2)]
bad2 = [c for c in cases2 if not matrix_ok(*c)]
print("Part 2: pattern and rank as claimed in", len(cases2)-len(bad2), "of", len(cases2), "cases (b <= 5, l <= 10, k below the diameter)")
print("Part 3: tori C_b x C_l, exact Z")
for k in (1, 2):
    print("  k =", k, " ".join(f"{b}x{l}:{Z(b,l,k,True)}" for b in range(3, 6) for l in range(max(b, 2*k+2), 9) if b*l <= 25))
sys.exit(bool(bad or bad2))
