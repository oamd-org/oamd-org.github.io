"""Exact checks (standard library only) of
1. the monoid of Theorem 1 for six small groups,
2. the worked example with 13 elements,
3. the 14-element monoid of GitHub issue 45195 (the-omega-institute/trureturing), rebuilt from its description."""
import itertools

def cyclic(n): return list(range(n)), (lambda a, b: (a + b) % n), 0
def klein(): return list(itertools.product((0, 1), repeat=2)), (lambda a, b: (a[0] ^ b[0], a[1] ^ b[1])), (0, 0)
def sym3(): return list(itertools.permutations(range(3))), (lambda a, b: tuple(a[b[i]] for i in range(3))), (0, 1, 2)

def build(G, m, e):
    """Nonzero elements of the monoid of Theorem 1 and its product; None is the zero."""
    E = [(t, g) for t in 'uxas' for g in G] + [('y',), ('ay',), ('yx',), ('b',)]
    ones = {('s', 'y'), ('y', 's'), ('x', 'ay'), ('ay', 'x'), ('yx', 'a'), ('a', 'yx')}
    def mul(p, q):
        if p is None or q is None: return None
        P, Q = p[0], q[0]
        if P == 'u': return (Q, m(p[1], q[1])) if Q in ('u', 'x', 's') else q
        if Q == 'u': return (P, m(p[1], q[1])) if P in ('a', 's') else p
        if (P, Q) == ('x', 'a'): return ('s', m(p[1], q[1]))
        if (P, Q) == ('a', 'x'): return ('b',) if m(p[1], q[1]) == e else None
        if (P, Q) == ('a', 'y'): return ('ay',)
        if (P, Q) == ('y', 'x'): return ('yx',)
        return ('b',) if (P, Q) in ones else None
    return E, mul

def det(A):
    """Fraction-free (Bareiss) determinant of an integer matrix."""
    A = [r[:] for r in A]; n = len(A); sign = 1; prev = 1
    for k in range(n - 1):
        p = next((i for i in range(k, n) if A[i][k]), None)
        if p is None: return 0
        if p != k: A[p], A[k] = A[k], A[p]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[-1][-1]

def common(E, mul, one, lam):
    """Associativity, units, idempotents, powers of the nonunits, determinant, orbit product."""
    A = E + [None]
    assert all(mul(mul(a, b), c) == mul(a, mul(b, c)) for a in A for b in A for c in A)
    assert all(mul(one, a) == a == mul(a, one) for a in A)
    U = [a for a in A if any(mul(a, b) == one == mul(b, a) for b in A)]
    assert {a for a in A if mul(a, a) == a} == {one, None}
    N = [a for a in A if a not in U]; P = set(N); k = 1
    while P != {None}: P = {mul(p, n) for p in P for n in N}; k += 1
    d = det([[lam(mul(a, b)) for b in E] for a in E])
    wd = all({mul(a, g) for g in U} <= {mul(g, a) for g in U} for a in A)
    return A, U, k, d, wd

print("1. Theorem 1")
for name, (G, m, e) in [('C1', cyclic(1)), ('C2', cyclic(2)), ('C3', cyclic(3)), ('C4', cyclic(4)), ('C2xC2', klein()), ('S3', sym3())]:
    E, mul = build(G, m, e)
    lam = lambda z: 1 if z in (('s', e), ('b',)) else 0
    A, U, k, d, wd = common(E, mul, ('u', e), lam)
    assert len(A) == 4 * len(G) + 5 and U == [('u', g) for g in G] and k == 4 and d != 0
    assert all(lam(mul(a, b)) == lam(mul(b, a)) for a in A for b in A)
    a, x = ('a', e), ('x', e)
    assert all(mul(g, a) == a for g in U) and [g for g in U if mul(g, mul(x, a)) == mul(x, a)] == [('u', e)]
    assert wd == (len(G) == 1)
    print(f"  {name:5}: {len(A)} elements, least k with N^k = 0 is {k}, determinant of lambda(mn) = {d}, orbit product well defined: {wd}")

print("2. Worked example")
G, m, e = cyclic(2); E, mul = build(G, m, e); g = ('u', 1)
I = [z for z in E + [None] if mul(g, z) == z]
names = lambda z: '0' if z is None else (('g' if z[0] == 'u' else 'ag' if z[0] == 'a' else 'g' + z[0]) if z[1] else ('1' if z[0] == 'u' else z[0])) if len(z) == 2 else z[0]
print("  I_chi =", ' '.join(sorted(map(names, I)))); assert mul(('x', 0), ('a', 0)) == ('s', 0) and ('s', 0) not in I

print("3. The example of issue 45195")
G = [('g', p, q) for p in (0, 1) for q in (0, 1)]
E = G + [(t, i, c) for t in 'XY' for i in (0, 1) for c in (0, 1)] + [('s',)]
def mul(u, v):
    if u is None or v is None: return None
    if u[0] == 'g' and v[0] == 'g': return ('g', u[1] ^ v[1], u[2] ^ v[2])
    if u[0] == 'g': return v if v == ('s',) else (v[0], v[1], v[2] ^ u[1 + v[1]])
    if v[0] == 'g': return u if u == ('s',) else (u[0], u[1], u[2] ^ v[1 + ((1 - u[1]) if u[0] == 'X' else u[1])])
    if u == ('s',) or v == ('s',): return None
    if u[0] == 'X' and v[0] == 'X' and u[1] != v[1]: return ('Y', u[1], u[2] ^ v[2])
    if (u[0] == 'X' and v[0] == 'Y' and u[1] != v[1]) or (u[0] == 'Y' and v[0] == 'X' and u[1] == v[1]): return ('s',)
    return None
lam = lambda z: 1 if z in (('g', 0, 0), ('Y', 0, 0), ('Y', 1, 0), ('s',)) else 0
A, U, k, d, wd = common(E, mul, ('g', 0, 0), lam)
bad = []
for c in ((0, 1), (1, 0), (1, 1)):
    I = {z for z in A if any(mul(g, z) == z and (c[0] * g[1] + c[1] * g[2]) % 2 for g in U)}
    if any(mul(x, z) not in I for x in A for z in I): bad.append(c)
assert len(A) == 14 and U == G and k == 4 and d == -256 and wd and len(bad) == 2
print(f"  14 elements, least k with N^k = 0 is {k}, determinant = {d}, orbit product well defined: {wd}, I_chi not an ideal for {len(bad)} of 3 nontrivial characters")
print("all checks passed")
