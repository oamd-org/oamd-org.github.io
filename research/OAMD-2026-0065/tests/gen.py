import sys,pickle
def refine(T,m,col):
    while True:
        sig=[(col[v],tuple(sorted(col[w] for w in range(m) if T[v]>>w&1))) for v in range(m)]
        ids={s:i for i,s in enumerate(sorted(set(sig)))}
        new=[ids[s] for s in sig]
        if len(ids)==len(set(col)): return new
        col=new
def canon(T,m):
    best=[None]
    def rec(col):
        col=refine(T,m,col)
        cells={}
        for v in range(m): cells.setdefault(col[v],[]).append(v)
        big=[(len(vs),c) for c,vs in cells.items() if len(vs)>1]
        if not big:
            pos=col; key=[0]*m
            for v in range(m):
                r=0
                for w in range(m):
                    if T[v]>>w&1: r|=1<<pos[w]
                key[pos[v]]=r
            key=tuple(key)
            if best[0] is None or key<best[0]: best[0]=key
            return
        _,c=min(big)
        for v in cells[c]:
            col2=[2*x+1 for x in col]; col2[v]=2*c
            rec(col2)
    rec([0]*m)
    return best[0]
def gen(M):
    cur={(0,)}; out={1:cur}
    for m in range(1,M):
        nxt=set()
        for T in cur:
            for s in range(1<<m):
                T2=[T[v]|(0 if s>>v&1 else 1<<m) for v in range(m)]+[s]
                nxt.add(canon(T2,m+1))
        cur=nxt; out[m+1]=cur
        print(m+1,len(cur),flush=True)
    return out
if __name__=="__main__":
    pickle.dump(gen(int(sys.argv[1])),open('tours.pkl','wb'))
