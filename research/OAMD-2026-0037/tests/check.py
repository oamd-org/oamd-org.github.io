"""Exact checks for small groups, in plain Python and independent of the Lean files.

Field elements are integers modulo a prime p, and matrices are tuples of rows.
"""
import itertools


def mul(x, y, p):
    cols = list(zip(*y))
    return tuple(tuple(sum(a * b for a, b in zip(r, c)) % p for c in cols) for r in x)


def one(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def order(x, p):
    e, y, k = one(len(x)), x, 1
    while y != e:
        y, k = mul(y, x, p), k + 1
    return k


def inverse(x, p):
    e, y = one(len(x)), x
    while True:
        z = mul(y, x, p)
        if z == e:
            return y
        y = z


def scale(c, x, p):
    return tuple(tuple(c * a % p for a in r) for r in x)


def inv(x, p):
    return x if x == one(len(x)) else (x if mul(x, x, p) == one(len(x)) else inverse(x, p))


def group(n, p):
    """All invertible matrices, built row by row."""
    out = [()]
    for _ in range(n):
        new = []
        for rows in out:
            span = {tuple(sum(c * r[j] for c, r in zip(cs, rows)) % p for j in range(n))
                    for cs in itertools.product(range(p), repeat=len(rows))}
            new += [rows + (v,) for v in itertools.product(range(p), repeat=n) if v not in span]
        out = new
    return out


def unitriangular(n, p):
    pos = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for vals in itertools.product(range(p), repeat=len(pos)):
        m = [list(r) for r in one(n)]
        for (i, j), v in zip(pos, vals):
            m[i][j] = v
        yield tuple(map(tuple, m))


def is_family(F, p):
    Fi = [inv(h, p) for h in F]
    return len(set(F)) == len(F) and all(
        order(mul(g, h, p), p) % p == 0 for i, g in enumerate(F) for h in Fi[i + 1:])


def closed(F, p):
    S = set(F)
    return all(mul(g, h, p) in S for g in S for h in S)


def elementary(n, i, j, p):
    return tuple(tuple((int(a == b) + int((a, b) == (i, j))) % p for b in range(n)) for a in range(n))


def largest_through_one(n, p):
    """All largest p-singular families that contain 1, with members taken up to scalars."""
    G = [g for g in group(n, p) if next(a for r in g for a in r if a) == 1]
    N = [g for g in G if order(g, p) % p == 0]
    Ni = {g: inv(g, p) for g in N}
    ok = {g: {h for h in N if h != g and order(mul(g, Ni[h], p), p) % p == 0} for g in N}
    best = [0, []]

    def go(clique, cand):
        if len(clique) + 1 > best[0]:
            best[0], best[1] = len(clique) + 1, []
        if len(clique) + 1 == best[0]:
            best[1].append([one(n)] + clique)
        for i, g in enumerate(cand):
            if len(clique) + 1 + len(cand) - i < best[0]:
                break
            go(clique + [g], [h for h in cand[i + 1:] if h in ok[g]])

    go([], N)
    return best


def scalar_twist(n, p):
    P = list(unitriangular(n, p))
    F = [scale(2, g, p) if g == elementary(n, 0, 1, p) else g for g in P]
    return P, F


def block_twist(n, p):
    P, x = list(unitriangular(n, p)), elementary(n, 3, 2, p)
    return P, [g if g[0][1] else mul(mul(x, g, p), inv(x, p), p) for g in P]


def right_twist(n, p):
    P = list(unitriangular(n, p))
    D = tuple(tuple((2 if i == 2 else 1) * int(i == j) for j in range(n)) for i in range(n))
    return P, [mul(g, D, p) if g[0][1] else g for g in P], D


def report(text, good):
    print(("ok    " if good else "WRONG ") + text)
    assert good


def main():
    # Theorem 1 and Theorem 2: the families that are not double translates.
    for n, p in ((2, 3), (2, 5), (3, 3)):
        P, F = scalar_twist(n, p)
        report(f"one member of P replaced by a multiple, GL_{n}({p}): {len(F)} members, "
               "p-singular, not a group", is_family(F, p) and len(F) == len(P) and not closed(F, p))
    P, F = block_twist(4, 2)
    report(f"conjugated half, GL_4(2): {len(F)} members, 2-singular, not a group",
           is_family(F, 2) and len(F) == len(P) == 64 and not closed(F, 2))
    for p in (3, 5):
        P, F, D = right_twist(3, p)
        y = mul(elementary(3, 0, 1, p), D, p)
        bad = all(order(scale(m, y, p), p) not in (1, p, p * p) for m in range(1, p))
        report(f"half multiplied by D, GL_3({p}): {len(F)} members, p-singular, contains 1 and tD, "
               "and no multiple of tD has p-power order",
               is_family(F, p) and len(F) == len(P) and one(3) in F and y in F and bad)

    # Theorem 1, positive cases: all largest families through 1 are subgroups.
    for n, size, count in ((2, 2, 3), (3, 8, 21)):
        m, fams = largest_through_one(n, 2)
        report(f"GL_{n}(2): largest size {m}, {len(fams)} largest families contain 1, all are groups",
               m == size and len(fams) == count and all(closed(F, 2) for F in fams))

    # Theorem 3 for q = 3, 5, 7. Up to scalars; a family is Sylow up to scalars if and only if
    # the unipotent multiples of its members form a group.
    for q in (3, 5, 7):
        m, fams = largest_through_one(2, q)
        good = 0
        for F in fams:
            u = [next((scale(c, g, q) for c in range(1, q) if order(scale(c, g, q), q) in (1, q)))
                 for g in F]
            good += closed(u, q)
        report(f"GL_2({q}): largest size {m}; up to scalars {len(fams)} largest families contain 1, "
               f"{good} of them are Sylow subgroups", m == q and good == q + 1 and
               len(fams) == (16 if q == 3 else q + 1))

    # All families of size 3 in GL_2(3), without scaling.
    G = group(2, 3)
    idx = {g: i for i, g in enumerate(G)}
    Gi = [inv(g, 3) for g in G]
    ok = [[order(mul(g, h, 3), 3) % 3 == 0 for h in Gi] for g in G]
    trip = {frozenset((a, b, c)) for a in range(48) for b in range(a) if ok[a][b]
            for c in range(b) if ok[a][c] and ok[b][c]}
    four = sum(1 for t in trip for d in range(48) if d not in t and all(ok[d][a] for a in t))
    U = list(unitriangular(2, 3))
    dt = {frozenset(idx[mul(mul(a, u, 3), b, 3)] for u in U) for a in G for b in G}
    neg = [idx[scale(2, g, 3)] for g in G]
    resc = {frozenset(neg[a] if s else a for a, s in zip(sorted(f), bits))
            for f in dt for bits in itertools.product((0, 1), repeat=3)}
    report(f"GL_2(3): {len(trip)} families of size 3, none of size 4; {len(dt)} double translates, "
           f"{len(resc)} rescaled double translates",
           (len(trip), four, len(dt), len(resc)) == (1024, 0, 64, 256) and resc <= trip)
    ex = [one(2), ((1, 1), (0, 1)), ((2, 1), (0, 2))]
    q = [[order(mul(g, inv(h, 3), 3), 3) for h in ex if h != g] for g in ex]
    report(f"worked example: orders of the six quotients {q}",
           frozenset(idx[g] for g in ex) in trip - dt and q == [[3, 6], [3, 6], [6, 6]])


main()
