import numpy as np, sys, time
from scipy.optimize import minimize
def solve(n,d,seed,linear=False):
    rng=np.random.default_rng(seed)
    # points x_0..x_{n-1}, u=0 ; f_i on points x_i..x_{n-1}; value at u = -s_i>=max affine; set f_i(x_i)=0
    idx=[(i,j) for i in range(n) for j in range(i,n)]; m=len(idx); pos={k:a for a,k in enumerate(idx)}
    nx=n*d; ng=m*d
    def un(v): return v[:nx].reshape(n,d), v[nx:nx+ng].reshape(m,d), v[nx+ng:nx+ng+m], v[nx+ng+m:]
    def cons(v):
        X,G,F,S=un(v); c=[]
        P=np.vstack([X,np.zeros(d)])
        D=((P[:,None]-P[None])**2).sum(-1); c.append(1-D[np.triu_indices(n+1,1)])
        c.append(1-(G**2).sum(1))
        for i in range(n):
            for j in range(i,n):
                a=pos[i,j]
                c.append([S[i]-F[a]+G[a]@X[j]])       # f_i(u) >= f_i(x_j)+<g,u-x_j>
                for k in range(i,n):
                    if k!=j: c.append([F[pos[i,k]]-F[a]-G[a]@(X[k]-X[j])])
        for t in range(1,n):
            g=sum(G[pos[i,t]] for i in range(t))
            c.append((P-X[t])@g)
        return np.concatenate([np.atleast_1d(z) for z in c])
    f=lambda v:-(sum(un(v)[2][pos[i,i]] for i in range(n))-un(v)[3].sum())
    v0=rng.normal(size=nx+ng+m+n)*.4
    r=minimize(f,v0,constraints=[{'type':'ineq','fun':cons}],method='SLSQP',options={'maxiter':500,'ftol':1e-12})
    return -r.fun, cons(r.x).min(), un(r.x)
if __name__=='__main__':
    t0=time.time(); np.set_printoptions(precision=5,suppress=True,linewidth=160)
    for n,ds,S in ((1,(1,),2),(2,(1,2,3),6),(3,(1,2,3),14),(4,(2,3,4),6)):
        for d in ds:
            b=0;B=None
            for s in range(S):
                v,c,x=solve(n,d,s)
                if c>-1e-7 and v>b: b=v;B=x
                if time.time()-t0>105: break
            print(n,d,b,flush=True)
        if n==3: print(B[0]); print(B[0]@B[0].T); print(B[1]); print(B[2],B[3])
