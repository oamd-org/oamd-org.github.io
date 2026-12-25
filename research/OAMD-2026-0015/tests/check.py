#!/usr/bin/env python3
"""Exact checks of the graphs G_q, written independently of the Lean proof. Standard library only."""
import itertools, random
from fractions import Fraction as F
from math import comb
random.seed(1)

class Prime:                                       # the field with p elements
    def __init__(s, p): s.q = p; s.els = range(p)
    def add(s, x, y): return (x + y) % s.q
    def neg(s, x): return -x % s.q
    def mul(s, x, y): return x * y % s.q

class Nine:                                        # the field with 9 elements, F_3[i] with i^2 = -1; x + 3y means x + yi
    q = 9; els = range(9)
    def add(s, x, y): return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)
    def neg(s, x): return -(x % 3) % 3 + 3 * (-(x // 3) % 3)
    def mul(s, x, y):
        a, b, c, d = x % 3, x // 3, y % 3, y // 3
        return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)

class Graph:
    def __init__(s, K):
        s.K = K; one = 1; s.lam = [one, one, K.neg(K.add(one, one))]
    def HK(s, i, a, b, c, A, C):                   # the increments of h and k along an edge from type i to i+1
        K = s.K; m, p, n = K.mul, K.add, K.neg
        H = p(m(s.lam[i], m(a, C)), m(s.lam[(i + 1) % 3], m(A, b)))
        k = p(p(m(b, p(p(C, m(a, A)), n(m(A, A)))), m(c, C)), n(m(m(a, a), C)))
        return H, k
    def R(s, i, u, v):                             # the definition
        K = s.K; a, b, c, h, k = u; A, B, C, h1, k1 = v
        H, M = s.HK(i, a, b, c, A, C)
        return B == K.add(K.mul(a, A), K.neg(c)) and h1 == K.add(h, H) and k1 == K.add(k, M)
    def adj(s, x, y):
        (i, u), (j, v) = x, y
        return (j == (i + 1) % 3 and s.R(i, u, v)) or (i == (j + 1) % 3 and s.R(j, v, u))
    def nbrs(s, x):
        K = s.K; i, (a, b, c, h, k) = x; j = (i + 2) % 3; out = []
        for A in K.els:
            for C in K.els:
                H, M = s.HK(i, a, b, c, A, C)
                out.append(((i + 1) % 3, (A, K.add(K.mul(a, A), K.neg(c)), C, K.add(h, H), K.add(k, M))))
        for A in K.els:                            # u = (A, B, ...) of type i-1 with x as its successor
            for B in K.els:
                c0 = K.add(K.mul(A, a), K.neg(b))
                H, M = s.HK(j, A, B, c0, a, c)
                out.append((j, (A, B, c0, K.add(h, K.neg(H)), K.add(k, K.neg(M)))))
        return out
    def check(s, vertices):
        """degree 2q^2, every edge in q triangles, any two common neighbours of nonadjacent vertices adjacent"""
        q = s.K.q
        for x in vertices:
            N = s.nbrs(x)
            assert len(set(N)) == 2 * q * q and all(s.adj(x, y) for y in N)
            Nset = set(N); common = {}
            for y in N:
                inside = 0
                for z in s.nbrs(y):
                    if z in Nset: inside += 1
                    elif z != x: common.setdefault(z, []).append(y)
                assert inside == q
            for z, l in common.items():
                assert all(s.adj(y, y2) for y, y2 in itertools.combinations(l, 2))
                assert len(l) <= (2 if z[0] == x[0] else 1)      # the graph is 3-closed
        return True

def points(K, r=None):
    if r is None: return [(i, u) for i in range(3) for u in itertools.product(K.els, repeat=5)]
    return [(i, tuple(random.choice(K.els) for _ in range(5))) for i in range(3) for _ in range(r)]

print("1. The graphs, from the definition")
G = Graph(Prime(3)); V = points(G.K)
E = sum(G.adj(x, y) for x, y in itertools.combinations(V, 2))
print("   q=3: all pairs tested,", len(V), "vertices,", E, "edges; expected", 3 * 3**5, 3 * 3**7); assert E == 3 * 3**7
G.check(V); print("   q=3: all vertices: degree 2q^2, each edge in exactly q triangles, no induced four-cycle, 3-closed")
G = Graph(Prime(5)); G.check([(i, (a, b, c, 0, 0)) for i in range(3) for a in range(5) for b in range(5) for c in range(5)])
print("   q=5: same, all vertices with h=k=0 (enough, since adding constants to h and k is a symmetry)")
for K, r in ((Prime(7), 40), (Nine(), 20), (Prime(11), 10)):
    Graph(K).check(points(K, r)); print(f"   q={K.q}: same, {3*r} random vertices")

print("2. The closing identity, by expanding polynomials")
def P(d): return {k: v for k, v in d.items() if v}
def add(*ps):
    r = {}
    for p in ps:
        for k, v in p.items(): r[k] = r.get(k, 0) + v
    return P(r)
def mul(*ps):
    r = {(): 1}
    for p in ps:
        t = {}
        for k, v in r.items():
            for l, w in p.items():
                m = tuple(sorted(k + l)); t[m] = t.get(m, 0) + v * w
        r = P(t)
    return r
def neg(p): return {k: -v for k, v in p.items()}
x, y, z, b, c, C = [{(s,): 1} for s in ("x", "y", "z", "b", "c", "c'")]
B = add(mul(x, y), neg(c)); C2 = add(mul(x, z), neg(b)); B2 = add(mul(y, z), neg(C))   # b', c'', b''
def Kf(a, b, c, A, D): return add(mul(b, add(D, mul(a, A), neg(mul(A, A)))), mul(c, D), neg(mul(a, a, D)))
parts = [Kf(x, b, c, y, C), Kf(y, B, C, z, C2), Kf(z, B2, C2, x, c)]
print("   numbers of monomials:", [len(p) for p in parts], " sum:", add(*parts)); assert add(*parts) == {}
l0, l1 = {("l0",): 1}, {("l1",): 1}; l2 = neg(add(l0, l1))
S = add(mul(l0, x, C), mul(l1, y, b), mul(l1, y, C2), mul(l2, z, B), mul(l2, z, c), mul(l0, x, B2))
print("   h-part with weights of sum zero:", S); assert S == {}

print("3. The triangle in the worked example, q=11")
G = Graph(Prime(11)); u, v, w = (1, 2, 3, 0, 0), (4, 1, 5, 2, 7), (6, 8, 4, 6, 10)
print("   relations hold:", G.R(0, u, v), G.R(1, v, w), G.R(2, w, u)); assert G.R(0, u, v) and G.R(1, v, w) and G.R(2, w, u)

print("4. Densities, exact fractions")
def dens(n, E, T, w): return F(w, n), F(E, comb(n, 2)), F(T, comb(n, 3))
def bound(k, e): return (3 - k * k) * k * e / (1 + 2 * k - k * k)
for q in (3, 5, 7, 9, 11, 13):
    n, E, T = 3 * q**5, 3 * q**7, q**8; k, e, t = dens(n, E, T, 3)
    assert t / e == F(q, n - 2) and k == F(1, q**5)
    print(f"   q={q}: n={n} E={E} T={T} tau/bound={float(t / bound(k, e)):.6f} violated={t > bound(k, e)}")
    assert (t > bound(k, e)) == (q >= 9)
k, e, t = dens(3 * 11**5, 3 * 11**7, 11**8, 3)
print(f"   q=11: kappa={float(k):.6e} epsilon={float(e):.6e} tau={float(t):.6e} bound={float(bound(k, e)):.6e}")

print("5. Replacing each vertex by s adjacent copies")
def blow(q, s):
    N, E, T = 3 * q**5, 3 * q**7, q**8
    return N * s, N * comb(s, 2) + E * s * s, N * comb(s, 3) + 2 * E * s * comb(s, 2) + T * s**3, 3 * s
for s in range(1, 7):
    n, E, T, w = blow(7, s); k, e, t = dens(n, E, T, w)
    print(f"   q=7 s={s}: n={n} tau/bound={float(t / bound(k, e)):.4f}")
    assert (t > bound(k, e)) == (s >= 4) and k == F(1, 7**5)
# 3T/((n-2)E) > beta is, for fixed q, a quadratic inequality in s after dividing by s; check it for all s >= 4
q = 7; N = 3 * q**5; k = F(1, q**5); beta = bound(k, F(1)); D = 2 * q * q
# 6T/n = (s-1)(s-2) + 3D s(s-1) + 2Dq... per vertex; 2E/n = (s-1) + D s
def f(s): return (s - 1) * (s - 2) + 3 * D * s * (s - 1) + D * q * s * s - beta * (N * s - 2) * ((s - 1) + D * s)
for s in range(1, 7):
    n, E, T, w = blow(q, s); assert f(F(s)) == F(6 * T, n) - beta * (n - 2) * F(2 * E, n)
c0 = f(F(4)); c2 = (f(F(6)) - 2 * f(F(5)) + c0) / 2; c1 = f(F(5)) - c0 - c2
print("   f(4+t) = c0 + c1 t + c2 t^2 has positive coefficients:", c0 > 0, c1 > 0, c2 > 0); assert min(c0, c1, c2) > 0
print("   limit of epsilon as s grows: 99/50421 =", round(99 / 50421, 5))
print("all checks passed")
