"""Independent numeric and exact checks for OAMD-2026-0048. Needs numpy. Runs in under a minute."""
import itertools, math, random
from fractions import Fraction as Fr
import numpy as np
comb = math.comb

# 1. The table in Section 3 (r=4, k=3): u in {0,1}, so u^2 = u. Exact K, S, d_i, lambda.
E = list(itertools.combinations(range(4), 2))
def row(ones):
    u = {e: Fr(int(e in ones)) for e in E}
    K = sum(math.prod(u[e] for e in itertools.combinations(t, 2)) for t in itertools.combinations(range(4), 3))
    S = sum(x**2 for x in u.values()); d = [sum(u[e]**2 for e in E if i in e) for i in range(4)]
    lam = Fr(4, 2**2*2)/S**2*sum((x-2*S/4)**2 for x in d); b = 4*(S/6)**1.5
    return K, S, [int(x) for x in d], round(b, 3), lam, round(b*(1-lam), 3)
print('1. table: K, S, d, bound (1), lambda, bound (2)')
for name, ones in [('all six', E), ('five', E[:-1]), ('one triangle', [(0,1),(0,2),(1,2)]), ('opposite edges', [(0,1),(2,3)])]:
    K, S, d, b, lam, b2 = row(ones); print('  ', name, K, S, d, b, lam, b2); assert K <= b2 + 1e-9

# 2. Example in Section 5: K4 minus the edge ab, l=2. Squares of weights are exact; products use f^2.
for t in [Fr(1,7), Fr(1,2), Fr(5,6)]:
    sq = {'pq': Fr(1,3), 'ap': t/3, 'aq': t/3, 'bp': (1-t)/3, 'bq': (1-t)/3}
    assert sum(sq.values()) == 1
    # product over triangle a,p,q squared = t^2/27
    assert sq['pq']*sq['ap']*sq['aq'] == t**2/27 and sq['pq']*sq['bp']*sq['bq'] == (1-t)**2/27
print('2. example with a, b, p, q: f = (t + (1-t))/sqrt(27) confirmed for three values of t')

# 3. Inequality (2) on random weights; for k=2 it is an identity.
rng = np.random.default_rng(48)
print('3. smallest value of (1-lambda) - K/bound(1)')
for r, k in [(5,2),(4,3),(5,3),(6,3),(5,4),(6,4),(7,4),(6,5)]:
    m = k-1; F = list(itertools.combinations(range(r), m)); ix = {f: i for i, f in enumerate(F)}
    A = np.array([[ix[c] for c in itertools.combinations(a, m)] for a in itertools.combinations(range(r), k)])
    inc = np.array([[i in f for f in F] for i in range(r)], float); lo, hi = 9., -9.
    for t in range(3000):
        v = rng.random(len(F))**rng.choice([.3,1,4])
        if t % 3 == 0: v *= rng.random(len(F)) < rng.random()
        S = v.sum()
        if S == 0: continue
        K = np.prod(v[A]**(1/m), axis=1).sum(); d = inc@v
        lam = r*((d-m*S/r)**2).sum()/(m*m*(r-m)*S*S); q = 1-lam-K/(comb(r,k)*(S/comb(r,m))**(k/m))
        lo, hi = min(lo, q), max(hi, q)
    assert lo > -1e-12 and (k > 2 or hi < 1e-12)
    print('   r,k =', (r, k), ' min %.2e' % lo, ' (identity)' if k == 2 else '')

# 4. Theorem B: numerical maximisers on random graphs against formula (8).
random.seed(5); rng = np.random.default_rng(5); cnt = 0; err = 0; bad = 0; nonconst = 0
def cl(n, adj, s): return [c for c in itertools.combinations(range(n), s) if all(adj[a][b] for a, b in itertools.combinations(c, 2))]
for trial in range(400):
    n = random.choice([5,6,7]); l = random.choice([1,2,2,3])
    if trial % 2:
        q = l+random.choice([1,2]); c = [random.randrange(q) for _ in range(n)]; adj = [[int(c[a] != c[b]) for b in range(n)] for a in range(n)]
    else:
        p = random.choice([.6,.75,.9]); adj = [[0]*n for _ in range(n)]
        for a, b in itertools.combinations(range(n), 2): adj[a][b] = adj[b][a] = int(random.random() < p)
    om = max(s for s in range(1, n+1) if cl(n, adj, s))
    if om <= l: continue
    L = cl(n, adj, l); ix = {c: i for i, c in enumerate(L)}
    A = np.array([[ix[c] for c in itertools.combinations(t, l)] for t in cl(n, adj, l+1)])
    top = comb(om, l+1)*comb(om, l)**(-(l+1)/l); v = rng.random(len(L)); v /= v.sum()   # v = x^l
    for it in range(20000):
        P = np.prod(v[A]**(1/l), axis=1); g = np.zeros(len(L)); np.add.at(g, A.ravel(), np.repeat(P, l+1)); w = g/g.sum()
        if abs(w-v).max() < 1e-15: break
        v = w
    f = np.prod(v[A]**(1/l), axis=1).sum(); assert f <= top+1e-12
    if f < top-1e-11: continue                                     # only a local maximum
    W = sorted({a for c, x in zip(L, v) if x > 1e-7 for a in c}); cls = []
    for a in W:
        for C in cls:
            if not adj[a][C[0]]: C.append(a); break
        else: cls.append([a])
    same = {a: i for i, C in enumerate(cls) for a in C}
    ok = len(cls) == om and all(adj[a][b] == int(same[a] != same[b]) for a, b in itertools.combinations(W, 2))
    t = {a: sum(x for c, x in zip(L, v) if a in c)*om/l for a in W}
    ok &= all(abs(sum(t[a] for a in C)-1) < 1e-9 for C in cls); bad += not ok
    err = max(err, max(abs(x-(math.prod(t[a] for a in c)/comb(om, l) if all(a in t for a in c) else 0)) for c, x in zip(L, v)))
    cnt += 1; nonconst += len(W) > om
assert bad == 0 and err < 1e-11
print('4. Theorem B: maximisers found', cnt, '| with a class of two or more vertices', nonconst, '| largest error in (8) %.1e' % err)

# 5. Theorem C: every nonempty family, for five choices of k and the class sizes.
print('5. Theorem C: k, class sizes, nonempty families, families with equality in (9), number predicted, not of the stated form')
def shadow(k, sizes):
    r = len(sizes); pts = [(i, j) for i in range(r) for j in range(sizes[i])]
    R = [c for c in itertools.combinations(pts, k) if len({a for a, _ in c}) == k]
    si = {b: i for i, b in enumerate(sorted({b for c in R for b in itertools.combinations(c, k-1)}))}
    mask = [sum(1 << si[b] for b in itertools.combinations(c, k-1)) for c in R]; sh = [0]*(1 << len(R)); eq = wrong = 0
    for F in range(1, 1 << len(R)):
        low = F & -F; sh[F] = sh[F ^ low] | mask[low.bit_length()-1]
        d = comb(r, k)**(k-1)*sh[F].bit_count()**k - F.bit_count()**(k-1)*comb(r, k-1)**k; assert d >= 0
        if d == 0:
            eq += 1; fam = [R[i] for i in range(len(R)) if F >> i & 1]; X = [{p for c in fam for p in c if p[0] == i} for i in range(r)]
            x = len(X[0]); wrong += not (all(len(Y) == x for Y in X) and len(fam) == comb(r, k)*x**k)
    pred = sum(math.prod(comb(c, x) for c in sizes) for x in range(1, min(sizes)+1)); assert eq == pred and wrong == 0
    print('  ', k, sizes, (1 << len(R))-1, eq, pred, wrong)
for a in [(2,(2,2,2)), (3,(2,2,2)), (2,(3,2,2)), (3,(2,2,1,1)), (2,(3,3))]: shadow(*a)
print('all checks passed')
