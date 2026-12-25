"""Checks for the note on planar switched systems with omitted comparisons.

Run:  python3 check.py > output.txt      (standard library only, under a minute)

Modes are 0..n-1. D is a set of pairs (i, j): the comparison from mode i to mode j
is omitted. A family has symmetric matrices P_i = I + B_i with 0 <= B_i <= I and maps F_i.
It is admissible when 2 F_i^T P_j F_i <= P_i for every pair (i, j) that is not in D.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import cos, sin, pi, sqrt
from random import Random

W = (81/200)**(1/3)


def predicted(n, D):
    """The value in the theorem, first case that applies."""
    M = range(n)
    if any((i, j) in D and (j, i) in D for i in M for j in M):
        return 1.0
    if any((i, j) in D and (j, k) in D and (k, i) in D for i in M for j in M for k in M):
        return 4/5
    if any((i, j) in D and (j, k) in D for i in M for j in M for k in M):
        return W
    return sqrt(1/2) if D else 1/2


# 1. The five examples ------------------------------------------------------------
S2, S3 = sqrt(2), sqrt(3)
E = (1.0, 0.0)
EXAMPLES = {   # name: (n, D, directions v, weights c, squared gains g, cycle of modes)
    'loop':            (2, {(0, 0)}, [E], [1], [Q(1)], [0]),
    'opposite pair':   (2, {(0, 1), (1, 0)}, [E, (0.0, 1.0)], [1, 1], [Q(1), Q(1)], [0, 1]),
    'triangle':        (3, {(0, 1), (1, 2), (2, 0)}, [E, (-.5, S3/2), (-.5, -S3/2)],
                        [1, 1, 1], [Q(4, 5)]*3, [0, 1, 2]),
    'two arcs':        (3, {(0, 1), (1, 2)}, [E, (1/S3, S2/S3), (1/S3, -S2/S3)],
                        [Q(1, 3), 1, 1], [Q(3, 5), Q(9, 10), Q(3, 4)], [1, 2, 0]),
    'one arc':         (2, {(0, 1)}, [E, (0.0, 1.0)], [1, 1], [Q(1), Q(1, 2)], [0, 1]),
    'nothing omitted': (2, set(), [E], [1], [Q(1, 2)], [0]),
}


def largest_eigenvalue(a, b, d):
    """Largest eigenvalue of the symmetric matrix ((a, b), (b, d))."""
    return (a+d)/2 + sqrt(((a-d)/2)**2 + b*b)


def example(name, extra=2):
    """Check all comparisons, with unused modes added, and the growth over 60 steps."""
    n, D, v, c, g, cycle = EXAMPLES[name]
    n += extra
    P, F = [], []
    nxt = {cycle[t]: cycle[(t+1) % len(cycle)] for t in range(len(cycle))}
    for i in range(n):
        if i in nxt:
            x, y = v[i]
            w, s = float(c[i]), sqrt(g[i])
            P.append((1+w*x*x, w*x*y, 1+w*y*y))
            p, q = v[nxt[i]]
            F.append((s*p*x, s*p*y, s*q*x, s*q*y))
        else:
            P.append((1.0, 0.0, 1.0))
            F.append((0.0,)*4)
    worst = -9.0
    for i, j in product(range(n), repeat=2):
        if (i, j) in D:
            continue
        a, b, d = P[j]
        f, h, k, m = F[i]
        # entries of 2 F_i^T P_j F_i - P_i, which must be negative semidefinite
        e = (2*(a*f*f + 2*b*f*k + d*k*k) - P[i][0],
             2*(a*f*h + b*(f*m + h*k) + d*k*m) - P[i][1],
             2*(a*h*h + 2*b*h*m + d*m*m) - P[i][2])
        worst = max(worst, largest_eigenvalue(*e))
    x, r = v[cycle[0]], predicted(n, D)
    margin, size = 9.0, [1.0]
    for t in range(60):
        f, h, k, m = F[cycle[t % len(cycle)]]
        x = (f*x[0] + h*x[1], k*x[0] + m*x[1])
        size.append(x[0]**2 + x[1]**2)
        margin = min(margin, size[-1]/r**(t+1))
    gain = 1
    for i in cycle:
        gain *= g[i]
    print(f'{name:16s} worst comparison {worst:+.1e}  gain of one round {str(gain):7s}'
          f' rate {float(gain)**(1/len(cycle)):.6f}  value {r:.6f}  min |x_k|^2/R^k {margin:.6f}')
    assert worst < 1e-12 and margin > 1-1e-12
    assert abs(float(gain)**(1/len(cycle)) - r) < 1e-12


# 2. The upper bound by direct search -----------------------------------------------
GRID = 120
ANGLES = [(cos(pi*k/GRID), sin(pi*k/GRID)) for k in range(GRID)]
SQUARES = [(x*x, 2*x*y, y*y) for x, y in ANGLES]


def forms(z):
    """n triples (s, u, phi) -> matrices B = s*(projector on phi) + s*u*(projector on phi+90)."""
    out = []
    for s, u, phi in z:
        x, y = cos(phi), sin(phi)
        out.append((s*(x*x + u*y*y), s*(1-u)*x*y, s*(y*y + u*x*x)))
    return out


def cycles(n):
    """Simple cycles, each once."""
    return [(a,)+p for m in range(1, n+1) for a in range(n)
            for p in permutations(range(a+1, n), m-1)]


def best_cycle(n, D, B, cyc):
    """Largest geometric mean over simple cycles of the weights
    T_ij = max over unit v of (1+B_j(v)) / (2 max over compared l of (1+B_l(v)))."""
    vals = [[1 + b[0]*p + b[1]*q + b[2]*r for b in B] for p, q, r in SQUARES]
    T = [[0.0]*n for _ in range(n)]
    for i in range(n):
        keep = [l for l in range(n) if (i, l) not in D]
        row = T[i]
        for w in vals:
            m = 2*max([w[l] for l in keep])
            for j in range(n):
                q = w[j]/m
                if q > row[j]:
                    row[j] = q
    best = 0.0
    for c in cyc:
        p = 1.0
        for a, b in zip(c, c[1:]+c[:1]):
            p *= T[a][b]
        best = max(best, p**(1/len(c)))
    return best


def improve(n, D, z, h, steps, cyc, rng):
    """Random local improvement with shrinking step h."""
    val = best_cycle(n, D, forms(z), cyc)
    for _ in range(steps):
        y = [[min(1, max(0, s+h*rng.gauss(0, 1))), min(1, max(0, u+h*rng.gauss(0, 1))),
              phi+2*h*rng.gauss(0, 1)] for s, u, phi in z]
        new = best_cycle(n, D, forms(y), cyc)
        if new >= val:
            z, val = y, new
        else:
            h = max(h*.985, 1e-4)
    return val, z


def search(n, D, starts, steps, rng):
    """Many short searches from random energies, then a longer one from the best result.
    Returns the best rate and the number of energies tried."""
    cyc, runs = cycles(n), []
    for _ in range(starts):
        z = [[rng.random()**.3, rng.random()**3, rng.random()*pi] for _ in range(n)]
        runs.append(improve(n, D, z, .4, steps, cyc, rng))
    return improve(n, D, max(runs)[1], .02, 4*steps, cyc, rng)[0], starts*(steps+1) + 4*steps + 1


# 3. The final polynomial inequality ---------------------------------------------------
def difference(e, t):
    """Right side minus left side of inequality (7) of the note, with t for tau."""
    m, k = 2*(1+e+t), 1-e*e-Q(4, 7)*t*t
    return (81*(1+e*e)**2*(m*(1+e)**2 + k*k)
            - 100*(1-t*t/2)*(m+4*e*e)*(1+e)**2)


def expansion(e, t):
    """The same as a polynomial in t."""
    g = 43 - 71*e - 46*e**2 - 138*e**3 - 9*e**4 - 27*e**5
    c = 100*(1+e+2*e*e)*(1+e)**2 - Q(648, 7)*(1+e*e)**2*(1-e*e)
    return ((1+e)**2*(1-3*e)*(g - 2*(1+3*e)*(19+9*e*e)*t) + c*t*t
            + 100*(1+e)**2*t**3 + Q(1296, 49)*(1+e*e)**2*t**4)


def remainder(e):
    """Coefficient of t^2 minus (1+e)^2 (7+192e), and its expansion with positive terms."""
    c = 100*(1+e+2*e*e)*(1+e)**2 - Q(648, 7)*(1+e*e)**2*(1-e*e)
    return (c - (1+e)**2*(7+192*e),
            Q(3, 7) + 94*e + Q(115, 7)*e**2 + 308*e**3 + Q(2048, 7)*e**4 + Q(648, 7)*e**6)


if __name__ == '__main__':
    print('1. Examples, each with two additional unused modes')
    for name in EXAMPLES:
        example(name)
    print('\n2. Search over energies for the largest rate (never above the value)')
    rng = Random(13)
    cases = [
        ('loop, n=2', 2, {(0, 0)}), ('opposite pair, n=2', 2, {(0, 1), (1, 0)}),
        ('triangle, n=3', 3, {(0, 1), (1, 2), (2, 0)}),
        ('triangle plus one arc, n=4', 4, {(0, 1), (1, 2), (2, 0), (3, 0)}),
        ('two arcs, n=3', 3, {(0, 1), (1, 2)}),
        ('four-cycle, n=4', 4, {(0, 1), (1, 2), (2, 3), (3, 0)}),
        ('one arc, n=2', 2, {(0, 1)}), ('two arcs into one mode, n=3', 3, {(0, 2), (1, 2)}),
        ('nothing omitted, n=3', 3, set()),
    ]
    for name, n, D in cases:
        (found, tried), value = search(n, D, 40, 100, rng), predicted(n, D)
        print(f'{name:28s} tried {tried}  best found {found:.5f}  value {value:.5f}')
        assert value - .02 < found < value + 1e-9
    print('\n3. Polynomial inequality of the return step')
    pts = [(Q(a, 7), Q(b, 5)) for a in range(12) for b in range(8)]
    assert all(difference(e, t) == expansion(e, t) for e, t in pts)
    assert all(p == q for p, q in (remainder(Q(a, 7)) for a in range(12)))
    print('expansion in powers of t agrees at', len(pts), 'rational points (a 12 x 8 grid, degrees at most 8 and 4)')
    low = min((difference(Q(a, 300), Q(b, 160)), a, b) for a in range(101) for b in range(101))
    print('smallest value on a grid of 101 x 101 points:', low[0], 'at e =', Q(low[1], 300), 'tau =', Q(low[2], 160))
    assert low == (0, 100, 0)
    print('\nall checks passed')
