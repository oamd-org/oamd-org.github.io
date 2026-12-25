#!/usr/bin/env python3
"""Exact checks (rational arithmetic, standard library only) for the study on randomized median distortion.

1. The construction of the proof of the key lemma (star, pair, triple) on random and structured tournaments:
   the average payoff is at least 3/m, and every candidate used is reaching.
2. The distances of the lower bound: consistency, the inequality for d, the median costs and their sums, for m = 3,...,13;
   the same with an additional candidate ranked last by everybody.
3. The tables for two, three, four and six candidates in the text.
4. The bounds along paths (Steps 1 and 6) for random voters and candidates in the plane.
"""
import random
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter

random.seed(39)

def tournament(m, structured):
    T = [[False]*m for _ in range(m)]
    k = random.choice([3, 5]); lab = [random.randrange(k) for _ in range(m)]
    for i in range(m):
        for j in range(i):
            if structured:
                w = (lab[j]-lab[i]) % k in range(1, (k-1)//2+1) if lab[i] != lab[j] else True
                if random.random() < .06: w = not w
            else: w = random.random() < .5
            T[i][j] = w; T[j][i] = not w
    return T

def key_lemma(T, q):
    m = len(T); V = range(m)
    cov = [[T[u][a] and all(T[u][z] for z in V if T[a][z]) for a in V] for u in V]
    unc = [a for a in V if not any(cov[u][a] for u in V)]
    S = lambda a, b: 3 if a == b else 1 if T[a][b] else -3 if cov[b][a] else -1
    W = set(V); tau = {}; kinds = []
    C = lambda u: [b for b in W if cov[u][b]]
    while W:
        u = random.choice([x for x in unc if x in W]); c = C(u)
        if len(c) == 1:
            a = c[0]; others = [y for y in unc if y != u and cov[y][a]]
            if not others:
                assert [x for x in V if cov[x][a]] == [u]
                tau[u] = u; tau[a] = u if q[a] <= 3*q[u] else a
                W -= {u, a}; kinds.append('pair'); continue
            y = others[0]; assert y in W
            if len(C(y)) == 1:
                if not T[u][y]: u, y = y, u
                tau[u] = tau[a] = u; tau[y] = y
                W -= {u, y, a}; kinds.append('triple'); continue
            u, c = y, C(y)
        for b in [u]+c: tau[b] = u
        W -= set([u]+c); kinds.append('star')
    total = sum(q[a]*q[b]*S(tau[a], b) for a in V for b in V)
    assert total >= F(3, m)
    for a in set(tau.values()):
        for b in V:
            if cov[b][a]: assert any(T[a][z] and T[z][y] and T[y][b] for z in V for y in V)
            elif a != b and not T[a][b]: assert any(T[a][z] and T[z][b] for z in V)
    return kinds, total == F(3, m)

count = Counter(); tested = equal = 0
for it in range(20000):
    m = random.randrange(3, 11); T = tournament(m, it % 2)
    if any(sum(r) == m-1 for r in T): continue
    zero = random.random()
    q = [F(random.randrange(1, 40)) if random.random() < zero else F(0) for _ in range(m)]
    if not any(q): q = [F(1)]*m
    s = sum(q); kinds, eq = key_lemma(T, [x/s for x in q]); count.update(kinds); tested += 1; equal += eq
print(f'key lemma: {tested} random cases, groups used {dict(sorted(count.items()))}, equality in {equal}')

def median(col):
    return sorted(col)[len(col)//2]          # the (floor(n/2)+1)-st smallest

def valid(d, pos):
    n, m = len(d), len(d[0])
    for v in range(n):
        for a, b in product(range(m), repeat=2):
            if pos[v][a] < pos[v][b] and d[v][a] > d[v][b]: return False
            if any(d[v][a] > d[v][b]+d[w][b]+d[w][a] for w in range(n)): return False
    return True

for m in range(3, 14, 2):
    k = m//2; pos = [[(c-i) % m for c in range(m)] for i in range(m)]
    total = [0]*m
    for o in range(m):
        d = [[5 if pos[i][o] > k else 1 if pos[i][c] <= pos[i][o] else 5 if pos[i][o] == k else 3 for c in range(m)] for i in range(m)]
        assert valid(d, pos)
        med = [median([d[i][c] for i in range(m)]) for c in range(m)]
        assert med[o] == 1 == min(med); total = [x+y for x, y in zip(total, med)]
        d2 = [r+[5] for r in d]; pos2 = [r+[m] for r in pos]
        assert valid(d2, pos2) and median([r[m] for r in d2]) == 5
    assert all(F(x, m) == 4-F(3, m) for x in total) and 5 > 4-F(3, m)
print('lower bound: distances valid and average cost 4-3/m for m = 3,5,...,13; also with one more candidate')

d = [[5, 5, 5], [5, 1, 1], [3, 3, 1]]; pos = [[0, 1, 2], [2, 0, 1], [1, 2, 0]]
assert valid(d, pos) and [median([r[c] for r in d]) for c in range(3)] == [5, 3, 1]
d = [[3, 3], [1, 1], [3, 1]]; pos = [[0, 1], [0, 1], [1, 0]]
assert valid(d, pos) and [median([r[c] for r in d]) for c in range(2)] == [3, 1]

def costs(T):
    m = len(T); D = [[0 if i == j else 1 if T[i][j] else 99 for j in range(m)] for i in range(m)]
    for k in range(m):
        for i in range(m):
            for j in range(m): D[i][j] = min(D[i][j], D[i][k]+D[k][j])
    return [[1+2*x for x in r] for r in D]
T = [[0, 0, 0, 1], [1, 0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0]]; c = costs(T); p = [F(2, 9), F(1, 9), F(3, 9), F(3, 9)]
assert [[c[a][o] for a in range(4)] for o in range(4)] == [[1, 3, 3, 5], [5, 1, 3, 3], [5, 7, 1, 3], [3, 5, 5, 1]]
assert all(sum(p[a]*c[a][o] for a in range(4)) == F(29, 9) for o in range(4))
# every tournament on four candidates: a winner, or a loser below a 3-cycle, or the one in the text up to renaming
from itertools import permutations
pairs = list(combinations(range(4), 2)); kinds = Counter()
for bits in range(64):
    A = [[0]*4 for _ in range(4)]
    for e, (i, j) in enumerate(pairs): A[i][j], A[j][i] = (1, 0) if bits >> e & 1 else (0, 1)
    if any(sum(r) == 3 for r in A): kinds['winner'] += 1
    elif any(sum(r) == 0 for r in A): kinds['loser below a cycle'] += 1
    else:
        assert any(all(A[s[i]][s[j]] == T[i][j] for i in range(4) for j in range(4)) for s in permutations(range(4)))
        kinds['the tournament of the text'] += 1
# six candidates in three pairs: lotteries on the uncovered candidates 0,2,4 guarantee at most 11/3 from the bounds of Step 1
P = [[int(i != j and ((j//2-i//2) % 3 == 1 or (i//2 == j//2 and i < j))) for j in range(6)] for i in range(6)]; c = costs(P)
assert all(P[i][j]+P[j][i] == 1 for i in range(6) for j in range(i))
cov = lambda u, a: P[u][a] and all(P[u][z] for z in range(6) if P[a][z])
assert [a for a in range(6) if not any(cov(u, a) for u in range(6))] == [0, 2, 4]
assert all(F(c[a][1]+c[a][3]+c[a][5], 3) == F(11, 3) for a in (0, 2, 4))      # average over the best candidates 1,3,5
p = [F(1, 4), F(1, 12)]*3
assert all(sum(p[a]*c[a][o] for a in range(6)) == F(7, 2) for o in range(6))
assert all(c[a][o] == 7 for a, o in ((1, 0), (3, 2), (5, 4)))
print('six candidates in three pairs: uncovered candidates only give 11/3, the full lottery gives 7/2')
print('tables for two, three and four candidates: ok;', dict(kinds))

def bounds(n, m, voters, cands):
    dd = [[abs(x-a)+abs(y-b) for a, b in cands] for x, y in voters]
    rk = [sorted(range(m), key=lambda c: (dd[v][c], random.random())) for v in range(n)]
    ps = [{c: i for i, c in enumerate(r)} for r in rk]
    wins = lambda a, b: sum(p[a] < p[b] for p in ps)
    A = [[int(a != b and (2*wins(a, b) > n or (2*wins(a, b) == n and a < b))) for b in range(m)] for a in range(m)]
    f = costs(A)
    lists = [[sorted(dd[v][c] for v in range(n))[t-1] for c in range(m)] for t in range(n//2+1, n+1)]
    lists.append([sum(dd[v][c] for v in range(n)) for c in range(m)])
    for cost in lists:
        for a in range(m):
            for o in range(m):
                if f[a][o] < 99: assert cost[a] <= f[a][o]*cost[o]
for _ in range(4000):
    n, m, g = random.randrange(1, 9), random.randrange(2, 7), random.choice([2, 4, 9])
    pt = lambda: (random.randrange(g), random.randrange(g))
    bounds(n, m, [pt() for _ in range(n)], [pt() for _ in range(m)])
print('bounds along paths: 4000 random elections in the plane, all t > n/2 and the total distance: ok')
