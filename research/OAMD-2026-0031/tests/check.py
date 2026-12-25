"""Independent numerical check, standard library only (a few seconds).
1. The periodic signal of Theorem 1: the state returns, and the energy ratio is (tau/sinh tau)^2.
2. Random dwell-time signals: the gain of the input-output map, restricted to inputs that are constant on small
   steps, never exceeds the proved value; the periodic signal comes close to it.
3. Theorem 2: growth factor per double step for dwell times around T = 1.
These are checks, not proofs."""
from math import exp, sinh, cosh, sqrt
import random

def flow(k, low, h, x):            # e^{Ah}x for A = [[-1,0],[k,-1]] (low) or its transpose
    a, b = x
    e = exp(-h)
    return (e*a, e*(b + k*h*a)) if low else (e*(a + k*h*b), e*b)

print("1. periodic signal")
for t in (0.1, 0.5, 1, 2, 3):
    G = t/sinh(t)
    x = (1.0, 2*G*exp(-t))
    y = flow(4, True, t, x)
    z = (y[0]*exp(t), y[1]*exp(-t))
    ein, eout = 2*(1 - exp(-2*t)), 2*G*G*(1 - exp(-2*t))
    print(f"   tau={t}: state error {max(abs(z[0]-x[0]), abs(z[1]-x[1])):.1e}, "
          f"gain of the round {sqrt(eout/ein):.6f}, tau/sinh(tau) {G:.6f}")

def gain(modes, sig, h, its):
    """largest singular value of u -> y for step inputs, exact flow, output energy by the midpoint rule.
    modes: (k, low, b, c) with b, c index of the input / output coordinate or None"""
    n = len(sig)
    e = exp(-h)
    def fwd(u):
        x, y = (0.0, 0.0), []
        for m, v in zip(sig, u):
            k, low, b, c = modes[m]
            mid = flow(k, low, h/2, x)
            x = flow(k, low, h, x)
            if b is not None:
                mid = (mid[0] + (1 - exp(-h/2))*v, mid[1])
                x = (x[0] + (1 - e)*v, x[1])
            y.append(0.0 if c is None else mid[c])
        return y
    def adj(y):
        p, u = (0.0, 0.0), [0.0]*n
        for i in range(n - 1, -1, -1):
            k, low, b, c = modes[sig[i]]
            if b is not None:
                u[i] += (1 - e)*p[0]
            q = flow(k, not low, h, p)
            if c is not None:
                r = (y[i], 0.0) if c == 0 else (0.0, y[i])
                if b is not None:
                    u[i] += (1 - exp(-h/2))*r[0]
                s = flow(k, not low, h/2, r)
                q = (q[0] + s[0], q[1] + s[1])
            p = q
        return u
    u = [1.0]*n
    g = 0.0
    for _ in range(its):
        nu = sqrt(sum(a*a for a in u)) or 1.0
        u = [a/nu for a in u]
        y = fwd(u)
        g = sqrt(sum(a*a for a in y))
        u = adj(y)
    return g

rng = random.Random(1)
def signal(k, extra, n, nxt, m):
    s = []
    while len(s) < n:
        s += [m]*(k + (rng.randrange(extra + 1) if extra else 0))
        m = nxt(m)
    return s[:n]

print("2. two-mode system, step 0.05, horizon 60")
two = [(0, True, 0, 1), (4, True, None, None)]
for t in (0.25, 0.5, 1, 1.5, 2):
    k = round(t/0.05)
    per = gain(two, signal(k, 0, 1200, lambda m: 1 - m, 0), 0.05, 60)
    rnd = max(gain(two, signal(k, 8, 1200, lambda m: 1 - m, 0), 0.05, 25) for _ in range(6))
    print(f"   tau={t}: periodic {per:.4f}, best of 6 random {rnd:.4f}, proved {t/sinh(t):.4f}")

print("3. three-mode system, T = 1: growth factor of one double step")
k = 2*sinh(1)
for t in (0.8, 0.9, 0.99, 1, 1.01, 1.1):
    tr = 2 + (k*t)**2
    print(f"   tau={t}: {(tr + sqrt(tr*tr - 4))/2*exp(-2*t):.6f}")

a, b = 1.0, 4.0
for _ in range(60):
    m = (a + b)/2
    a, b = (m, b) if m/sinh(m) > 0.5 else (a, m)
s, c = sinh(1), cosh(1)
print("4. convexity:", f"g(1)={1/s:.6f}, mean of g(0) and g(2)={(1 + 2/sinh(2))/2:.6f}, c(2-s)={c*(2-s):.4f}")
print("5. corner:", f"tau*={a:.6f}, left slope {(sinh(a) - a*cosh(a))/sinh(a)**2:.6f}, right slope 0")
