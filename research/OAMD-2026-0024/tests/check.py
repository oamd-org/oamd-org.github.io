"""Two independent checks for powers of small grids. Python standard library only.

Part 1 finds the zero forcing number by exhaustive search. If u_1 -> w_1, ..., u_m -> w_m are the forces of a complete
run in order, then each u_i has a neighbour (its w_i) outside the closed neighbourhoods of u_1, ..., u_{i-1}.
Conversely, read a sequence with this property backwards and let w_i force u_i. This is a run that starts from the
n - m vertices other than u_1, ..., u_m.
So Z = n - (length of a longest such sequence), and the search only needs to remember the union of the
closed neighbourhoods used so far.

Part 2 builds the matrix M of the proof over a finite field that contains the needed roots of unity, with random moments,
and checks its zero pattern and its rank.
"""
import random


def dist(u, v):
    return abs(u[0] - v[0]) + abs(u[1] - v[1])


def zero_forcing(b, l, k):
    V = [(r, t) for r in range(b) for t in range(l)]
    nb = [sum(1 << j for j, w in enumerate(V) if w != v and dist(v, w) <= k) for v in V]
    layer, m = {0}, 0
    while True:
        nxt = {C | nb[u] | 1 << u for C in layer for u in range(len(V)) if nb[u] & ~C}
        if not nxt:
            return len(V) - m
        layer, m = nxt, m + 1


def matrix_ok(b, l, k, p, rnd, second=False):
    def mul(f, g):
        h = [0] * (len(f) + len(g) - 1)
        for i, x in enumerate(f):
            for j, y in enumerate(g):
                h[i + j] = (h[i + j] + x * y) % p
        return h
    g = next(x for x in range(2, p) if all(pow(x, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0))
    w = pow(g, (p - 1) // l, p)
    mom = [rnd.randrange(1, p) for _ in range(l)]

    def orthogonal(n):
        L = lambda f: sum(m * c for m, c in zip(mom[:n], f)) % p
        q = []
        for t in range(n):
            f = [0] * t + [1]
            for s in range(t):
                c = L([0] * t + q[s]) * pow(L(mul(q[s], q[s])), -1, p) % p
                f = [(x - c * (q[s][i] if i < len(q[s]) else 0)) % p for i, x in enumerate(f)]
            q.append(f)
        return [[[L([0] * i + mul(q[s], q[t])) for t in range(n)] for s in range(n)] for i in range(k + 1)]
    X, Y = orthogonal(b), orthogonal(l)
    c = rnd.randrange(1, p)
    e = [1]
    for s in range(k):
        e = [((e[i] if i < len(e) else 0) - (pow(w, s, p) * c * e[i - 1] if i else 0)) % p for i in range(len(e) + 1)]
    if second:
        e = [pow(c, i, p) for i in range(k + 1)]
    V = [(r, t) for r in range(b) for t in range(l)]
    M = [[sum(e[i] * X[i][u[0]][v[0]] * Y[k - i][u[1]][v[1]] for i in range(k + 1)) % p for v in V] for u in V]
    pattern = all((M[i][j] != 0) == (dist(u, v) <= k) for i, u in enumerate(V) for j, v in enumerate(V))
    rank = 0
    for col in range(len(V)):
        piv = next((i for i in range(rank, len(V)) if M[i][col]), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], -1, p)
        for i in range(rank + 1, len(V)):
            if M[i][col]:
                f = M[i][col] * inv % p
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[rank])]
        rank += 1
    return pattern and rank == (b + l - 1 - k if second else b * (l - k))


def prime(l):
    n = 10 ** 6 // l * l + 1
    while any(n % d == 0 for d in range(2, int(n ** .5) + 1)):
        n += l
    return n


print("Part 1: exhaustive zero forcing numbers Z of the k-th power of the b x l grid")
cases = large = 0
for b in range(1, 5):
    for l in range(b, 7):
        zs = [zero_forcing(b, l, k) for k in range(1, max(2, b + l - 1))]
        for k, z in enumerate(zs, 1):
            if k < l:
                assert z == k * b, (b, l, k, z)
                cases += 1
            if l - 1 <= k <= b + l - 2:
                assert z == b * l - (b + l - 1 - k), (b, l, k, z)
                large += 1
        print(f"  b={b} l={l}: Z for k=1,2,... =", zs)
print(f"  Z = k*min(b,l) in all {cases} cases with k < max(b,l)")
print(f"  Z = bl-(b+l-1-k) in all {large} cases with max(b,l)-1 <= k <= b+l-2")
print("  transposed example (b,l,k)=(3,2,1): Z =", zero_forcing(3, 2, 1))

print("Part 2: the matrices M modulo a prime")
rnd, n = random.Random(1), 0
for l in range(2, 8):
    for b in range(1, l + 1):
        for k in range(1, l):
            assert matrix_ok(b, l, k, prime(l), rnd), (b, l, k)
            n += 1
print(f"  nonzero exactly at distance <= k, and rank b(l-k), in all {n} cases with b <= l <= 7, 1 <= k < l")
n = 0
for l in range(2, 7):
    for b in range(1, l + 1):
        for k in range(l - 1, b + l - 1):
            assert matrix_ok(b, l, k, prime(l), rnd, True), (b, l, k)
            n += 1
print(f"  second matrix: same pattern, and rank b+l-1-k, in all {n} cases with b <= l <= 6, l-1 <= k <= b+l-2")
