"""Independent exact checks for OAMD-2026-0019. Standard library only, about half a minute.
Run: python3 check.py
1. all weight systems whose subset sums miss exactly one type (Section 7 of the text)
2. the 17-vertex example, by going through all vertex subsets
3. the exceptional hypergraphs for r = 4, 5, 8, 9, built edge by edge
4. the least order over all abstract bag trees, without the counting argument, r = 2..9
"""
import sys
from itertools import combinations
from math import comb
INF = 10**9

def M(r):
    """largest order of a middle block, table in the theorem (0: no exceptional degree)"""
    if r == 5: return 7
    if r == 16: return 21
    q = 2**(r.bit_length()-1)
    if r < 4: return 0
    return 5*r//4 if r == q else 3*(r-1)//2 if r == q+1 else 0

def sigma(r, D):
    s = r
    while comb(s-1, r-1) < D: s += 1
    return s

def least(r, D):
    s, d = sigma(r, D), r.bit_length()
    return d*s - int(D == comb(s-2, r-1)+1 and s-1 <= M(r))

def systems(p,r):
    k=p.bit_length()-1; out=[]
    def rec(A,types,sums,lo):
        if len(A)==k:
            w=set(range(1,p+1))-types; assert len(w)==1
            out.append((sum(A)+min(w),tuple(A),min(w),r-sum(A))); return
        for a in range(lo,r):
            new=[a+s for s in sums]
            if new[-1]>=r or max(new)>=r: break
            t={min(x,r-x) for x in new}
            if len(t)<len(new) or t&types: continue
            rec(A+[a],types|t,sums+new,a)
    rec([],set(),[0],1); return sorted(out)

def comps(h,E):
    p=list(range(h))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for e in E:
        a=f(e[0])
        for y in e[1:]: p[f(y)]=a
    c={}
    for v in range(h): c.setdefault(f(v),[]).append(v)
    return list(c.values())
def analyse(r,h,E):
    deg=[0]*h
    for e in E:
        for v in e: deg[v]+=1
    assert len(comps(h,E))==1 and all(len(set(e))==r for e in E) and len(set(map(tuple,map(sorted,E))))==len(E)
    S={j:set() for j in range(1,r)}
    for i,e in enumerate(E):
        c=comps(h,E[:i]+E[i+1:])
        if len(c)==1: continue
        wt=[(len(set(e)&set(x)),len(x)) for x in c]
        for m in range(1,2**len(c)-1):
            j=sum(w for k,(w,_) in enumerate(wt) if m>>k&1); a=sum(n for k,(_,n) in enumerate(wt) if m>>k&1)
            S[j].add(a)
    if any(not S[j] for j in S): return min(deg),None
    vals=sorted(set().union(*S.values())); best=10**9
    for lo in vals:
        hi=max((min([a for a in S[j] if a>=lo],default=10**9)) for j in S)
        best=min(best,hi-lo)
    return min(deg),h+best
def exceptional(r,sig,A,w):
    a=sig-1; k=len(A); d=k+2; V=0; blocks=[]
    for n in [sig]*(k+1)+[a]: blocks.append(list(range(V,V+n))); V+=n
    X=blocks[-1]; x1=r-sum(A); x2=r-w
    if x1+x2<a or x2>a: return None
    e=[v for b,t in zip(blocks,A) for v in b[:t]]+X[:x1]; f=blocks[k][:w]+X[a-x2:]
    return V,[c for b in blocks for c in combinations(b,r)]+[tuple(e),tuple(f)]

def parts(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def tm(ps,r):
    S={0}
    for p in ps: S|={a+p for a in S}
    m=0
    for a in S:
        if 0<a<r: m|=1<<(min(a,r-a)-1)
    return m
def conv(A,B,ub):
    C={}
    for a,ca in A.items():
        for b,cb in B.items():
            c=ca+cb
            if c<=ub and c<C.get(a|b,INF): C[a|b]=c
    return C
def solve(r,D):
    s=r
    while comb(s-1,r-1)<D: s+=1
    d=r.bit_length(); ub=d*s; full=(1<<(r//2))-1
    need=[(a,min(3,D-comb(a-1,r-1))) for a in range(1,s)]   # each vertex needs k incident separating edges (k relaxed to <=3)
    cap=max([a*k for a,k in need]+[1])
    def size(M,S):
        for a,k in need:
            if a>=M and S>=a*k: return a
        return s
    # Fb[x]: bag hanging from an edge by weight x -> {types:cost}; Fe[y]: edge hanging from a bag by weight y
    assert all(size(x,x)==s for x in range(1,r)), "leaf"
    Fb={x:{0:s} for x in range(1,r)}; Fe={y:{} for y in range(1,r)}
    P={n:list(parts(n)) for n in range(1,r+1)}
    ty={(y,p):tm((y,)+p,r) for y in range(1,r) for p in P[r-y]}
    ch=True
    while ch:
        ch=False; G={():{0:0}}
        def g(p):
            if p not in G: G[p]=conv(g(p[1:]),Fb[p[0]],ub)
            return G[p]
        for y in range(1,r):
            for p in P[r-y]:
                t=ty[y,p]
                for m,c in g(p).items():
                    if c<Fe[y].get(m|t,INF): Fe[y][m|t]=c; ch=True
        for x in range(1,r):
            st={(x,x,0):0}; fr=dict(st)
            while fr:
                nx={}
                for (M,S,m),c in fr.items():
                    for y in range(1,r):
                        for m2,c2 in Fe[y].items():
                            c3=c+c2
                            if c3>ub: continue
                            k=(max(M,y),min(S+y,cap),m|m2)
                            if c3<st.get(k,INF): st[k]=c3; nx[k]=c3
                fr=nx
                for (M,S,m),c in fr.items():
                    z=c+size(M,S)
                    if z<=ub and z<Fb[x].get(m,INF): Fb[x][m]=z; ch=True
    best=INF
    for p in P[r]:
        if len(p)<2: continue
        t=tm(p,r)
        for m,c in g(p).items():
            if m|t==full: best=min(best,c)
    return best,s

print("1. weight systems: least value of Sigma + w, and the bound 2r - (Sigma + w) = M(r)")
for p in (2, 4, 8, 16, 32):
    for r in (2*p, 2*p+1):
        found = systems(p, r); m = found[0][0]
        assert 2*r - m == M(r)
        print("   r = %2d: %2d systems, least %2d, M(r) = %2d, e.g. weights %s, missing type %d"
              % (r, len(found), m, M(r), found[0][1], found[0][2]))

print("2. the example r = 4, D = 5 on 17 vertices")
B1, B2, X = range(6), range(6, 12), range(12, 17)
E = [c for b in (B1, B2, X) for c in combinations(b, 4)] + [(0, 1, 12, 13), (6, 14, 15, 16)]
masks = [sum(1 << v for v in e) for e in E]
deg = [sum(m >> v & 1 for m in masks) for v in range(17)]
S = {1: set(), 2: set(), 3: set()}
for A in range(1, 2**17-1):
    cross = None; n = 0
    for m in masks:
        k = m & A
        if k and k != m:
            n += 1; cross = k
            if n > 1: break
    assert n > 0                      # connected
    if n == 1: S[bin(cross).count("1")].add(bin(A).count("1"))
print("   edges", len(E), "degrees", sorted(set(deg)), "split sizes by type", {j: sorted(s) for j, s in S.items()})
assert min(deg) == 5 and S == {1: {6}, 2: {6, 11}, 3: {11}}

print("3. exceptional hypergraphs from their edges: least host order against 2h - 2 sigma")
best = {4: ((2,), 1), 5: ((2,), 1), 8: ((1, 3), 2), 9: ((2, 3), 1)}
for r, (A, w) in best.items():
    for a in range(r, M(r)+1):
        s, D = a+1, comb(a-1, r-1)+1
        h, E = exceptional(r, s, A, w)
        md, m = analyse(r, h, E)
        assert h == least(r, D) and sigma(r, D) == s and md >= D and m == 2*h-2*s
        print("   r = %d D = %3d: h = %2d, minimum degree %3d, m = %2d" % (r, D, h, md, m))
    assert exceptional(r, M(r)+2, A, w) is None

print("4. least order over all bag trees against the theorem")
for r in range(2, 10):
    Ds = sorted({D for a in range(r, r+8) for D in (comb(a-1, r-1)+1, comb(a-1, r-1)+2, comb(a, r-1)) if D >= 2})
    for D in Ds:
        assert solve(r, D) == (least(r, D), sigma(r, D)), (r, D)
    print("   r = %d: %d degrees from %d to %d agree" % (r, len(Ds), Ds[0], Ds[-1]))
print("all checks passed")
