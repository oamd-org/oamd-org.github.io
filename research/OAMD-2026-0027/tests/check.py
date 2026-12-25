"""Numerical checks of the disk of the first free coefficient (needs mpmath; about 20 s).
Part 1 uses exact Taylor coefficients of the closed formula for f, and the identity
J = P + alpha z P'/P with P = z f'/f from Step 1 of the text. Part 2 computes J directly from
its definition, by numerical differentiation of the closed formula. Part 3 prescribes J with
positive real part, solves for 1/P as a power series, and compares |a| with the radius."""
import random
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, hyp2f1, log, exp, diff, pi, polyval

mp.dps = 25
random.seed(1)

def R(n, al): return 2/(n*max(1, abs(1+n*al)))

print("1. Exact rational series: coefficient of z^(n+1) in f, and J against (1+cz^n)/(1-cz^n) with c=-1")
def mul(a, b, N):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(N)]
def div(a, b, N):
    q = []
    for k in range(N): q.append((a[k]-sum(q[i]*b[k-i] for i in range(k)))/b[0])
    return q
for n, al in ((1, Fr(-3)), (2, Fr(-3,2)), (2, Fr(-11,10)), (3, Fr(-2)), (4, Fr(-7,5))):
    N = 5*n+1; c = -1; lam = -1/(n*al)
    # T = 2F1(-2 lam, -lam; 1-lam; c z^n), as a series in z
    T = [Fr(0)]*N; t = Fr(1)
    for k in range(6):
        if k*n < N: T[k*n] = t*c**k
        t *= (-2*lam+k)*(-lam+k)/((1-lam+k)*(k+1))
    # v = f/z = T^alpha from T v' = alpha T' v
    v = [Fr(1)]
    for k in range(1, N):
        v.append((al*sum(j*T[j]*v[k-j] for j in range(1, k+1)) - sum((k-j)*T[j]*v[k-j] for j in range(1, k)))/k)
    f1 = [(k+1)*v[k] for k in range(N)]                  # f'
    P = div(f1, v, N)                                    # z f'/f
    zP = [k*P[k] for k in range(N)]
    J = [x+al*y for x, y in zip(P, div(zP, P, N))]
    want = [Fr(1)]+[Fr(0)]*(N-1)
    for k in range(1, 6):
        if k*n < N: want[k*n] = Fr(2*c**k)
    assert J == want and v[1:n] == [0]*(n-1) and v[n] == R(n, al)
    print("  n=%d alpha=%s: a = %s = radius, J matches to order %d" % (n, al, v[n], N-1))

print("2. Below the threshold: Re J > 0 and Re zf'/f > 0 for the closed form, |z| = 0.98")
for n, al in ((1, mpf(-2.05)), (2, mpf(-1.5)), (3, mpf(-2)), (5, mpf(-0.5))):
    b = n*al; c = exp(mpc(0, 0.7)); mJ = mP = mpf(9); err = 0
    f = lambda z: z*exp(al*log(hyp2f1(2/b, 1/b, 1+1/b, c*z**n)))
    for k in range(24):
        z = 0.98*exp(2j*pi*k/24); d1 = diff(f, z); d2 = diff(f, z, 2)
        P = z*d1/f(z); J = (1-al)*P+al*(1+z*d2/d1); u = c*z**n
        mJ = min(mJ, J.real); mP = min(mP, P.real); err = max(err, abs(J-(1+u)/(1-u)))
    print("  n=%d alpha=%s: min Re J = %s, min Re P = %s, error in J = %s" % (n, mp.nstr(al, 4), mp.nstr(mJ, 4), mp.nstr(mP, 4), mp.nstr(err, 2)))

print("3. Random members of the class with the gap, n*alpha <= -2: largest |a|/radius found")
def random_input(n, N):
    # J = (1+w)/(1-w), w = s z^n * (Blaschke factors)
    w = [mpc(0)]*N; w[n] = random.random()**0.2*exp(2j*pi*random.random())
    for _ in range(random.randrange(3)):
        a = 0.9*random.random()*exp(2j*pi*random.random())
        fac = [-a]+[(1-abs(a)**2)*a.conjugate()**(k-1) for k in range(1, N)]
        w = mul(w, fac, N)
    one = [mpc(1)]+[mpc(0)]*(N-1)
    return div([x+y for x, y in zip(one, w)], [x-y for x, y in zip(one, w)], N)
for n, al in ((1, -3), (2, -1.5), (2, -1), (3, -2)):
    N = 90; best = 0; low = 9
    for _ in range(12):
        J = random_input(n, N); Q = [mpc(1)]             # Q = 1/P solves z Q' = (1-JQ)/alpha
        for k in range(1, N):
            s = sum(J[i]*Q[k-i] for i in range(1, k+1))
            Q.append(mpc(0) if k < n else -s/(al*k+1))
        best = max(best, abs(Q[n]/n)/R(n, al))
        low = min(low, min(polyval(Q[::-1], 0.8*exp(2j*pi*j/40)).real for j in range(40)))
    print("  n=%d alpha=%s: %s, min Re 1/P on |z|=0.8: %s" % (n, al, mp.nstr(best, 6), mp.nstr(low, 4)))
