"""Exact upper bounds for m = 4, 6, 8 candidates.   python upper_exact.py m   (needs scipy; LPs only propose, all checks use Fractions)

For every tournament T on m vertices (up to isomorphism) it finds a rational lottery p with expected cost
sum_c p_c (1 + 2 dist_T(c,o)) <= L(m) for all o.  If T has no such lottery, it proves that not all worst cases (layerings) can
have a majority of voters behind them (rational weights lam with lam(ranking) <= 1/2 for every ranking) and branches
on the first one that fails."""
import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from itertools import combinations
from gen import gen
INF = None
def layers(G, m, o):
    h = [INF]*m; h[o] = 0; fr = seen = 1 << o; d = 0
    while fr:
        d += 1; n = 0
        for v in range(m):
            if not seen >> v & 1 and G[v] & fr: h[v] = d; n |= 1 << v
        seen |= n; fr = n
    return tuple(h)
def gap(h, b, c):            # voters near o may not rank c above b
    return h[c] is not INF and h[b] is not INF and h[c] >= h[b]+2 or h[c] is INF and h[b] is not INF
def lottery(cols, m, L):
    act = [c for c in range(m) if all(h[c] is not INF for _, h, _ in cols)]
    if not act: return None, None, None
    A = np.array([[1+2*h[c] for c in act]+[-1] for _, h, _ in cols], float)
    r = linprog([0]*len(act)+[1], A_ub=A, b_ub=np.zeros(len(cols)), A_eq=[[1]*len(act)+[0]], b_eq=[1],
                bounds=[(0, None)]*len(act)+[(None, None)], method='highs')
    for D in (1000, 10**6, L.denominator, 3*L.denominator):
        w = [round(x*D) for x in r.x[:-1]]
        if min(w) >= 0 and sum(w) and all(sum(F(wi)*(1+2*h[c]) for wi, c in zip(w, act)) <= L*sum(w) for _, h, _ in cols):
            return w, r.fun, None
    return None, r.fun, -r.ineqlin.marginals
def fits(hs, S, m):          # is there one ranking that respects all layerings in S?
    out = [0]*m
    for i in S:
        for b in range(m):
            for c in range(m):
                if gap(hs[i], b, c): out[b] |= 1 << c
    left = (1 << m)-1; ch = True
    while left and ch:
        ch = False
        for v in range(m):
            if left >> v & 1 and not out[v] & left: left &= ~(1 << v); ch = True
    return left == 0
def solve(T, m, L, stat):
    stack = [[(o, layers(T, m, o), T) for o in range(m)]]
    while stack:
        cols = stack.pop(); stat['nodes'] += 1
        w, v, q = lottery(cols, m, L)
        if w: stat['max'] = max(stat['max'], v) if abs(v-float(L)) > 1e-9 else stat['max']; stat['tight'] += abs(v-float(L)) <= 1e-9; continue
        print('  no lottery reaches L(m): value', v, 'layerings', len(cols), 'T', [bin(x) for x in T] if len(cols) == m else '')
        sup = [i for i in range(len(cols)) if q[i] > 1e-9]; hs = [cols[i][1] for i in sup]; n = len(sup)
        sets = [S for k in range(1, n+1) for S in combinations(range(n), k) if fits(hs, S, m)]
        # weights lam minimising the largest weight that one ranking can respect
        A = np.array([[1.0 if i in S else 0.0 for i in range(n)]+[-1] for S in sets])
        r = linprog([0]*n+[1], A_ub=A, b_ub=np.zeros(len(sets)), A_eq=[[1]*n+[0]], b_eq=[1], bounds=[(0, None)]*(n+1), method='highs')
        lam = [F(x).limit_denominator(1000) for x in r.x[:-1]]; lam = [x/sum(lam) for x in lam]
        worst = max(sum(lam[i] for i in S) for S in sets)
        print('  weights', [str(x) for x in lam], 'largest weight in one ranking', worst)
        assert worst <= F(1, 2)
        for k, i in enumerate(sup):
            if lam[k] == 0: continue
            o, h, G = cols[i]; new = cols[:i]+cols[i+1:]
            for b in range(m):
                for c in range(m):
                    if gap(h, b, c):       # some voter near o ranks c above b
                        G2 = list(G); G2[c] |= 1 << b
                        new.append((o, layers(G2, m, o), tuple(G2)))
            stack.append(new)
if __name__ == '__main__':
    m = int(sys.argv[1]); N = 2**(m-1); L = 4-3/(m-1+F(4*(N+1), 5*N+2))
    print('m', m, 'L(m) =', L, float(L))
    Ts = gen(m)[m]; stat = {'nodes': 0, 'max': 0, 'tight': 0}
    for T in sorted(Ts): solve(T, m, L, stat)
    print('tournaments', len(Ts), 'all bounded by L(m); equality in', stat['tight'], 'case(s); next largest value', stat['max'])
