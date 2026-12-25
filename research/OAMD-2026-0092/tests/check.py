"""Exact checks (rational arithmetic unless noted) of the examples and of small cases of the theorems."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import cos, pi
def mul(A, B):
    C = list(zip(*B)); return [[sum(x * y for x, y in zip(r, c)) for c in C] for r in A]
def traces(A, top=None):
    """traces of the powers 1..n; for symmetric matrices they determine the spectrum"""
    P, t = A, []
    for _ in range(top or len(A)): t.append(sum(P[i][i] for i in range(len(A)))); P = mul(P, A)
    return t
def sds(A):
    n = range(len(A)); return all(A[i][j] == A[j][i] and A[i][j] >= 0 for i in n for j in n) and all(sum(r) == 1 for r in A)
def circ(row): n = len(row); return [[row[(j - i) % n] for j in range(n)] for i in range(n)]

# Theorem 1
def matrix(alpha, beta, gamma, w):
    n = len(w); return [[alpha + (beta if i == j else 0) - gamma * w[i] * w[j] for j in range(n)] for i in range(n)]
def linked(A):
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for y in range(len(A)):
            if A[x][y] and y not in seen: seen.add(y); todo.append(y)
    return len(seen) == len(A)
def off_segments(A, w):
    """the comparison of Step 6 and a zero on the diagonal"""
    n = range(len(w)); pos = [i for i in n if w[i] > 0]; neg = [i for i in n if w[i] < 0]
    return len(pos) > 1 and len(neg) > 1 and any(A[i][i] == 0 for i in n) and 0 <= A[pos[0]][pos[1]] < min(A[i][j] for i in pos for j in neg)
def spectrum_ok(A, low, mid):
    n = len(A); return traces(A) == [1 + (n - 2) * mid**p + low**p for p in range(1, n + 1)]
for n in (5, 7, 9, 11):
    for t in (F(1, n), F(1, 2 * n), F(1, n + 4), F(1, 100)):
        w = [0] + [1] * (n // 2) + [-1] * (n // 2); A = matrix((1 - t) / (n - 1), (n * t - 1) / (n - 1), t, w); mid = (n * t - 1) / (n - 1)
        assert sds(A) and traces(A)[0] == t and linked(A) and off_segments(A, w) and spectrum_ok(A, mid - (n - 1) * t, mid)
for n in (4, 6, 8, 10):
    for rho in (F(n - 1), F(2 * n - 3, 2), F(3 * n)):
        s, D = n // 2, rho + n - 1; w = [rho, -rho] + [1, -1] * (s - 1); A = matrix(1 / D, (rho - 1) / D, 1 / (rho * D), w); mid = (rho - 1) / D
        assert sds(A) and traces(A)[0] == (n - 2) * (rho**2 - 1) / (rho * D) and linked(A) and off_segments(A, w)
        assert spectrum_ok(A, -(rho + 1 + (n - 2) / rho) / D, mid)
print("Theorem 1: nonnegative, row sums 1, trace, spectrum, irreducible, comparison of Step 6: right for n = 4, ..., 11 and several parameters")
A = matrix(F(1, 6), F(1, 3), F(1, 18), [3, -3, 1, -1]); assert [[9 * x for x in r] for r in A] == [[0, 6, 0, 3], [6, 0, 3, 0], [0, 3, 4, 2], [3, 0, 2, 4]]
assert spectrum_ok(A, F(-7, 9), F(1, 3))
A = matrix(F(2, 9), F(-1, 9), F(1, 9), [0, 1, 1, -1, -1])
assert [[9 * x for x in r] for r in A] == [[1, 2, 2, 2, 2], [2, 0, 1, 3, 3], [2, 1, 0, 3, 3], [2, 3, 3, 0, 1], [2, 3, 3, 1, 0]] and spectrum_ok(A, F(-5, 9), F(-1, 9))
print("Theorem 1: the two printed matrices and their spectra are right")

# Remark at the end of Section 4: n = 8, rho = 2; here u = c (1, ..., 1, -1, ..., -1) with c^2 = 14/8
n, rho = 8, F(2); D = rho + n - 1; w = [rho, -rho] + [1, -1] * 3; A = matrix(1 / D, (rho - 1) / D, 1 / (rho * D), w)
c2 = F(14, 8); B = matrix(1 / D, (rho - 1) / D, c2 / (rho * D), [1, -1] * 4)
assert sds(A) and sds(B) and traces(A) == traces(B) and len({B[i][i] for i in range(n)}) == 1 < len({A[i][i] for i in range(n)})
print("Remark: for n = 8, rho = 2 there is a second matrix with the same spectrum")

# Section 5, octahedron and hexagon
O = circ([F(x, 4) for x in (0, 1, 1, 0, 1, 1)]); H = circ([F(x, 12) for x in (0, 1, 3, 4, 3, 1)])
want = [1 + 2 * F(-1, 2)**t for t in range(1, 7)]
assert sds(O) and sds(H) and traces(O) == traces(H) == want
print("Section 5: both printed matrices are symmetric doubly stochastic with spectrum 1, 0, 0, 0, -1/2, -1/2")
for deg in range(0, 61, 5):   # floating point
    a = [0, 120, 240, deg, deg + 120, deg + 240]
    S = [[(1 - cos((x - y) * pi / 180)) / 6 for y in a] for x in a]
    assert min(min(r) for r in S) > -1e-12 and all(abs(x - y) < 1e-12 for x, y in zip(traces(S), want))
    assert abs(min(S[i][j] for i in range(6) for j in range(6) if i != j) - (1 - cos(deg * pi / 180)) / 6) < 1e-12
print("Section 5: turning by 0, 5, ..., 60 degrees keeps the spectrum (floating point)")

# Theorem 2, matrix side
for m, r in ((3, 2), (3, 3), (4, 2), (5, 2), (4, 3)):
    V = [(i, a) for i in range(r) for a in range(m)]; k = r * (m - 1)
    N = [[F(int(p[1] != q[1]), k) for q in V] for p in V]
    W = [[(F(2, m) - (p[1] == q[1]) if p[0] == 0 else F(int(p[1] == q[1]))) if p[0] == q[0] else F(0) for q in V] for p in V]
    B = mul(mul(W, N), W)
    assert sds(N) and sds(B) and traces(N) == traces(B) and {x for q in N for x in q} == {0, F(1, k)} and any((1 - F(2, m)) / k in q for q in B)
    if (m, r) == (3, 2):   # the same matrix as H after a change of order
        assert any(all(B[p[i]][p[j]] == H[i][j] for i in range(6) for j in range(6)) for p in permutations(range(6)))
print("Theorem 2: N and B have the same spectrum and different entries for (m, r) = (3,2), (3,3), (4,2), (5,2), (4,3)")

# Theorem 2, graph side for the octahedron: all graphs with 6 vertices and 12 edges
pairs = list(combinations(range(6), 2)); octa = traces([[int(4 * x) for x in q] for q in O]); found = 0
for E in combinations(pairs, 12):
    A = [[0] * 6 for _ in range(6)]
    for i, j in E: A[i][j] = A[j][i] = 1
    if traces(A) == octa:
        found += 1; missing = [e for e in pairs if e not in E]; assert len({v for e in missing for v in e}) == 6
print("Theorem 2:", found, "labelled graphs with the spectrum of the octahedron; all are octahedra (6!/48 =", 720 // 48, ")"); assert found == 15

# Theorem 3(b): the regular graphs with k >= 1 and at most five vertices, up to isomorphism
kinds = []
for n in range(2, 6):
    P = list(combinations(range(n), 2)); seen = set()
    for bits in range(1, 1 << len(P)):
        E = {P[i] for i in range(len(P)) if bits >> i & 1}; deg = {sum(v in e for e in E) for v in range(n)}
        if len(deg) == 1:
            key = min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)) for p in permutations(range(n)))
            if key not in seen: seen.add(key); kinds.append((n, deg.pop()))
print("Theorem 3(b): regular graphs (vertices, degree):", kinds)
assert kinds and sorted(kinds) == [(2, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 2), (5, 4)]
