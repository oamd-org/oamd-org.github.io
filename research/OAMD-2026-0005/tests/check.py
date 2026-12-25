"""Numerical and exact checks for three-value critical points of h6.

Standard library only. Run:  python3 check.py > output.txt
Slopes, multiplier and residue sum are always computed from the definitions,
never from the closed forms that the proof derives.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod

if not __debug__:
    raise SystemExit("run without -O")
getcontext().prec = 60
ORDER = 6


def h(blocks, top=ORDER):
    """h_0..h_top for blocks [(value, multiplicity), ...]."""
    out = [1] + [0]*top
    for z, m in blocks:
        for _ in range(m):
            for j in range(1, top+1):
                out[j] += z*out[j-1]
    return out


def marked(hx, z, n):
    """h_n of the list with one extra entry z."""
    return sum(hx[j]*z**(n-j) for j in range(n+1))


def report(nodes, A, C):
    """Multiplier, slopes, residue sum LR and determinant factor, by definition."""
    a, b, c = nodes
    x = [(a, A), (b, 1), (c, C)]
    hx = h(x)
    norm2 = A*a*a + b*b + C*c*c
    L = 6*hx[6]/norm2
    resid = max(abs(marked(hx, z, 5) - L*z) for z in nodes)
    slope = [5*z**4 + 4*hx[1]*z**3 + 3*hx[2]*z**2 + 2*hx[3]*z + hx[4] - L for z in nodes]
    LR = L*sum(1/d for d in slope)
    fac = 1 + sum(m*L/((m+1)*d) for m, d in zip((A, 1, C), slope))
    return L, slope, LR, fac, resid, hx, norm2


# 1. Two definitions of h agree.
cases = 0
for size in range(1, 5):
    for xs in product([F(-1, 2), F(0), F(2)], repeat=size):
        fast = h([(z, 1) for z in xs])
        assert fast == [sum(prod(q) for q in combinations_with_replacement(xs, k)) for k in range(7)]
        cases += 1
print(f"1. recursion equals the sum over monomials in {cases} exact cases")

# 2. Symmetric points (-1,...,-1,0,1,...,1): exact equality.
print("2. symmetric points, exact arithmetic")
for m in range(1, 9):
    L, d, LR, fac, resid, *_ = report((F(-1), F(0), F(1)), m, m)
    assert resid == 0 and LR == F(-1, 2) and fac == F(m+2, 4) and L > 0
    if m <= 3:
        print(f"   outer sizes ({m},{m}): L={L}, slopes={[str(q) for q in d]}, LR={LR}, factor={fac}")
print("   LR = -1/2 and factor = (m+2)/4 for m = 1..8")

# 3. An exact sign change proves that an asymmetric point with sizes (2,1,1) exists.
ends = []
for s in (F(4, 3), F(11, 8)):
    p = (4*s**3 - 9*s**2 + 12*s - 10)/(6*(s-1))
    g = [F(1)] + [F(0)]*5
    for _ in range(3):
        for j in range(1, 6):
            g[j] -= g[j-1]
    for _ in range(2):
        for j in range(1, 6):
            g[j] += s*g[j-1] - (p*g[j-2] if j > 1 else 0)
    assert g[3] == 0 and p < 0 and 1 + s + p > 0
    ends.append(g[5] - (s-1)*g[4])
assert ends[0] > 0 > ends[1]
print(f"3. sizes (2,1,1), exact: H5-sH4 changes sign, {ends[0]} > 0 > {ends[1]}")


# 4. Search. Scale so that c = 1. Critical triples are the zeros of
#    H3 = 0, H5 = (a+b+1) H4 for the list enlarged by a, b, 1.
#    For fixed b, H3 is strictly increasing in a, so a = a(b) is unique.
def enlarged(a, b, A, C, one):
    return h([(a, A+1), (b, 2), (one, C+1)], 5)


def solve_a(b, A, C, one, steps):
    size = 2*abs(enlarged(0*one, b, A, C, one)[3]) + 1
    lo, hi = -size, size
    for _ in range(steps):
        mid = (lo+hi)/2
        if enlarged(mid, b, A, C, one)[3] > 0:
            hi = mid
        else:
            lo = mid
    return (lo+hi)/2


def gap_eq(b, A, C, one, steps):
    a = solve_a(b, A, C, one, steps)
    H = enlarged(a, b, A, C, one)
    return a, H[5] - (a+b+one)*H[4]


def refine(lo, hi, A, C):
    lo, hi, one = D(lo), D(hi), D(1)
    up = gap_eq(lo, A, C, one, 180)[1] > 0
    for _ in range(150):
        mid = (lo+hi)/2
        if (gap_eq(mid, A, C, one, 180)[1] > 0) == up:
            lo = mid
        else:
            hi = mid
    b = (lo+hi)/2
    return solve_a(b, A, C, one, 190), b, one


def search(A, C, grid=240):
    """All sign changes with a < b < 1 on a grid of b in (-3, 1)."""
    found, prev = [], None
    for i in range(grid):
        b = -3 + 4*(i+0.5)/grid
        a, g = gap_eq(b, A, C, 1.0, 60)
        if a < b and prev is not None and prev[1]*g < 0:
            found.append(refine(prev[0], b, A, C))
        prev = (b, g) if a < b else None
    return found


def schur_ratio(nodes, A, C):
    """s_(2,2,2)(x,a,b,c,a,b,c) / (Q(a)Q(b)Q(c)), the Jacobi-Trudi 3x3 determinant."""
    a, b, c = nodes
    k = h([(a, A+2), (b, 3), (c, C+2)], 4)
    det = (k[2]*(k[2]*k[2]-k[3]*k[1]) - k[3]*(k[1]*k[2]-k[3]*k[0]) + k[4]*(k[1]*k[1]-k[2]*k[0]))
    y = h([(a, A+1), (b, 2), (c, C+1)], 2)
    return det/prod(z*z + y[1]*z + y[2] for z in nodes)


def identity(nodes, A, C):
    """T(T+E)/(4B), the closed form of LR + 1/2."""
    a, b, c = nodes
    y = h([(a, A+1), (b, 2), (c, C+1)], 2)
    u, v, s, p = y[1], y[2], a+b+c, a*b*c
    T = (A+C+6)*p
    E = v*(s+u) - p
    return T*(T+E)/(4*prod(z*z + u*z + v for z in nodes))


def negatives(nodes, A, C, L, hx, norm2):
    """Number of negative eigenvalues of the Hessian on the tangent space.

    Full n x n matrix from second derivatives, then symmetric elimination after
    adding a large positive multiple of x x^T to remove the radial direction."""
    a, b, c = nodes
    xs = [a]*A + [b] + [c]*C
    n = len(xs)
    M = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            pair = h([(xs[i], 1), (xs[j], 1)], 4)
            val = sum(pair[k]*hx[4-k] for k in range(5))
            M[i][j] = (2 if i == j else 1)*val - (L if i == j else 0) + 1000*L*xs[i]*xs[j]/norm2
    count = 0
    for k in range(n):
        piv = M[k][k]
        assert abs(piv) > D(10)**-30
        count += piv < 0
        for i in range(k+1, n):
            q = M[i][k]/piv
            for j in range(k, n):
                M[i][j] -= q*M[k][j]
    return count


print("4. search with c = 1 (columns: sizes, a, b, LR, determinant factor, tangent index)")
tiny = D(10)**-40
points = 0
for A, C in [(1, 1), (2, 2), (3, 3), (7, 7), (1, 2), (2, 1), (1, 3), (1, 6), (1, 7), (2, 3),
             (2, 5), (3, 2), (2, 10), (4, 9), (10, 40)]:
    hits = search(A, C)
    assert len(hits) == 1, (A, C, len(hits))
    for nodes in hits:
        L, d, LR, fac, resid, hx, norm2 = report(nodes, A, C)
        assert nodes[0] < nodes[1] < nodes[2] and resid < tiny*abs(L) and L > 0
        assert d[0] > 0 > d[1] and d[2] > 0
        assert abs(LR + D("0.5") - identity(nodes, A, C)) < tiny
        assert abs(1 + LR - schur_ratio(nodes, A, C)) < tiny
        if A == C:
            assert abs(nodes[1]) < tiny and abs(LR + D("0.5")) < tiny
        else:
            assert LR > D("-0.5") and fac > D("0.75") and nodes[1]*(C-A) > 0
        index = negatives(nodes, A, C, L, hx, norm2) if A + C <= 13 else "-"
        assert index in (1, "-")
        points += 1
        print(f"   ({A},1,{C})  a={float(nodes[0]):+.10f}  b={round(float(nodes[1]), 10)+0.0:+.10f}  "
              f"LR={float(LR):+.12f}  factor={float(fac):.8f}  index={index}")
print(f"   {points} points: equations hold to 40 digits, slopes have signs +,-,+,")
print("   LR >= -1/2 with equality only in the symmetric cases")
print("   LR + 1/2 = T(T+E)/(4 Pi) and 1 + LR = s_(2,2,2)/(Q(a)Q(b)Q(c)) hold to 40 digits")

print("5. pairs for which the same search finds no critical triple")
for A, C in [(1, 8), (1, 10), (2, 20), (10, 60)]:
    assert not search(A, C), (A, C)
    print(f"   ({A},1,{C}): none found")

# 6. Near equality: sizes (m, 1, m+d) with m large.
print("6. near equality, sizes (m,1,m+d): ratio of LR+1/2 to d^2/(9(m+1)^3)")
for d in (1, 2, 5):
    row = []
    for m in (10, 40, 160):
        e = D(1)/(m+1)
        mid = float(D(d)/3*e)
        lo, hi = mid*0.4, mid*1.6
        assert gap_eq(lo, m, m+d, 1.0, 70)[1]*gap_eq(hi, m, m+d, 1.0, 70)[1] < 0
        lo, hi, one = D(lo), D(hi), D(1)
        up = gap_eq(lo, m, m+d, one, 90)[1] > 0
        for _ in range(60):
            mid = (lo+hi)/2
            if (gap_eq(mid, m, m+d, one, 90)[1] > 0) == up:
                lo = mid
            else:
                hi = mid
        b = (lo+hi)/2
        nodes = (solve_a(b, m, m+d, one, 110), b, one)
        LR = report(nodes, m, m+d)[2]
        assert LR > D("-0.5")
        row.append((m, float((LR + D("0.5"))*9*(m+1)**3/d**2)))
    assert abs(row[-1][1]-1) < abs(row[0][1]-1) and abs(row[-1][1]-1) < 0.1
    print(f"   d={d}: " + ", ".join(f"m={m}: {r:.6f}" for m, r in row))
print("ALL CHECKS PASSED")
