"""Exact check of the congruences on small Latin squares of even order (standard library only, a few seconds).

Everything is counted from the definitions, by running through all n! diagonals of each square."""
import random
from itertools import permutations, combinations
from math import comb


def sign(p):
    s, seen = 1, set()
    for i in range(len(p)):
        k = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            k += 1
        if k and k % 2 == 0:
            s = -s
    return s


def count(L):
    """E[k], t[i][j], N[r], types of transversals, and H (diagonals missing one given symbol) of a Latin square."""
    n = len(L)
    E, t, N, types, H = [0] * (n + 1), [[0] * n for _ in range(n)], [0] * n, {}, [0] * n
    for p in permutations(range(n)):
        d = [L[i][p[i]] for i in range(n)]
        w = len(set(d))
        E[w] += 1
        if w == n:
            q, s = [0] * n, [0] * n
            for i in range(n):
                q[p[i]], s[d[i]] = d[i], i
            key = (sign(p), sign(q), sign(s))
            types[key] = types.get(key, 0) + 1
            for i in range(n):
                t[i][p[i]] += 1
        elif w == n - 1:
            for i in range(n):
                if d.count(d[i]) == 2:
                    N[i] += 1
                    t[i][p[i]] += 1          # the other n-1 cells carry different symbols
            H[(set(range(n)) - set(d)).pop()] += 1
    return E, t, N, types, H


def R_direct(L, k):
    """Sum of permanents over all k-sets of symbols."""
    n = len(L)
    return sum(all(L[i][p[i]] in S for i in range(n)) for S in combinations(range(n), k) for p in permutations(range(n)))


def check(L):
    n = len(L)
    m = n // 2
    assert all(sorted(r) == list(range(n)) for r in L) and all(sorted(c) == list(range(n)) for c in zip(*L))
    E, t, N, types, H = count(L)
    h = t[0][0] % 2
    assert all(x % 2 == h for r in t for x in r)
    w, x, y, z = (types.get(k, 0) for k in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)))
    assert w + x + y + z == E[n]
    signed = w + x - y - z
    # the theorem
    assert all((v - 2 * h) % 4 == 0 for v in N) and (E[n - 1] - 2 * h) % 4 == 0
    assert (E[n - 2] - (m + 1) * h) % 2 == 0
    assert (E[n] - (n + 2) * h) % 4 == 0 and (signed - (n + 2) * h) % 4 == 0
    assert w % 2 == x % 2 == y % 2 == z % 2
    # the display (17); a diagonal with w symbols lies in comb(n-w, k-w) sets of k symbols
    R = [sum(E[v] * comb(n - v, k - v) for v in range(1, k + 1)) for k in range(n + 1)]
    if n <= 4:
        assert R == [R_direct(L, k) for k in range(n + 1)]
    if n % 4 == 0:
        assert sum(R[1::2]) % 4 == 0 and (sum(R[2::2]) - E[n]) % 4 == 0
    # steps of the proof: H has parity h, for symbols and for rows, and N_r is exactly twice the row version
    rows = [[0] * n for _ in range(n)]       # exchange the roles of rows and symbols
    for i in range(n):
        for j in range(n):
            rows[L[i][j]][j] = i
    Hr = count(rows)[4] if n <= 6 else None
    assert all(v % 2 == h for v in H)
    if Hr:
        assert N == [2 * v for v in Hr]
    # number of transversals of the rectangle without row r (Lemma 3.10 of the source)
    assert all(sum(t[r]) == E[n] + N[r] for r in range(n))
    return h, E, (w, x, y, z), t, N


def random_square(n, steps, rng):
    """Random walk that exchanges two rows along one cycle, or passes to a conjugate square."""
    L = [[(i + j) % n for j in range(n)] for i in range(n)]
    for _ in range(steps):
        a, b = rng.sample(range(n), 2)
        j = start = rng.randrange(n)
        cyc = [j]
        while L[b][j] != L[a][start]:
            j = L[a].index(L[b][j])
            cyc.append(j)
        for j in cyc:
            L[a][j], L[b][j] = L[b][j], L[a][j]
        if rng.random() < 0.5:
            L = [list(c) for c in zip(*L)]
        else:
            M = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    M[L[i][j]][j] = i
            L = M
    return L


if __name__ == "__main__":
    rng = random.Random(2026)
    for n, number in ((2, 2), (4, 200), (6, 300), (8, 40)):
        seen = [0, 0]
        for _ in range(number):
            seen[check(random_square(n, 60, rng))[0]] += 1
        print(f"order {n}: {number} random squares, no violation; t odd in {seen[1]}, t even in {seen[0]}")
    print("cyclic square of order 4:", check([[(i + j) % 4 for j in range(4)] for i in range(4)])[1:3])
    # the example of order 8 in the text
    rows = "01234567 17520643 26453701 30746125 43671250 52107436 64315072 75062314".split()
    h, E, types, t, N = check([[int(c) for c in r] for r in rows])
    print("order 8 example: E_1..E_8", E[1:], "types", types)
    print("  t_ij", t)
    print("  N_r", N)
    assert h == 1 and E[6:] == [10575, 1994, 42] and types == (7, 9, 17, 9) and t[0][0] == 67
    assert N == [510, 490, 466, 534, 518, 494, 490, 486]
    # the parity h of t_ij and the parity of w are independent for order 8
    pairs = set()
    while len(pairs) < 4:
        r = check(random_square(8, 60, rng))
        pairs.add((r[0], r[2][0] % 2))
    print("order 8: pairs (h, w mod 2) that occur:", sorted(pairs))
