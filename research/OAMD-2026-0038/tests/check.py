"""Numerical cross-checks for the edition (floating point, not a proof)."""
import numpy as np, itertools
rng = np.random.default_rng(38)
def proj(v): v=np.asarray(v,dtype=complex); v=v/np.linalg.norm(v); return np.outer(v,v.conj())
def tr(x,y): return float(np.trace(x@y).real)
def state(d, B, rank):
    M=B@(rng.normal(size=(d,rank))+1j*rng.normal(size=(d,rank))); M=M @ M.conj().T; return M/np.trace(M).real

# 1. The four-state inequality, exact zeros
worst=9.
for _ in range(20000):
    d=int(rng.integers(3,7)); U=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
    i=int(rng.integers(1,d-1)); j=int(rng.integers(1,d-i))
    A=U[:,:i]@U[:,:i].conj().T; D=U[:,d-j:]@U[:,d-j:].conj().T; I=np.eye(d)
    a=state(d,A,int(rng.integers(1,d+1))); dd=state(d,D,int(rng.integers(1,d+1)))
    b=state(d,(I-D)@(I+rng.exponential(3)*A),int(rng.integers(1,d+1)))
    c=state(d,(I-A)@(I+rng.exponential(3)*D),int(rng.integers(1,d+1)))
    worst=min(worst,(1-tr(a,b))*(1-tr(c,dd))-tr(b,c))
print("four-state inequality: smallest slack in 20000 random cases = %.2e"%worst)

# 2. Equality family and the diamond
for t in (0,.3,.7,1.2):
    a=proj([1,0,0,0]); d=proj([0,0,0,1]); b=proj([1,1,0,0]); c=proj([0,np.cos(t),np.sin(t),1])
    print("diamond t=%.1f: ab=%.3f cd=%.3f ac=%.3f ad=%.3f bd=%.3f bc=%.4f (cos^2 t/4=%.4f)"%(t,tr(a,b),tr(c,d),tr(a,c),tr(a,d),tr(b,d),tr(b,c),np.cos(t)**2/4))

# 3. Robust form: Tr bc <= (1-Tr ab)(1-Tr cd)+10 sqrt(eps)
worst=9.
for _ in range(20000):
    d=int(rng.integers(2,6)); e=10**rng.uniform(-4,0)
    v=[rng.normal(size=d)+1j*rng.normal(size=d) for _ in range(4)]
    a=proj(np.eye(d)[0]+e*v[0]); dd=proj(np.eye(d)[-1]+e*v[1])
    bb=rng.normal(size=d)+0j; bb[-1]=0; cc=rng.normal(size=d)+0j; cc[0]=0
    b=proj(bb+e*v[2]); c=proj(cc+e*v[3]); p=rng.uniform(0,.3); b=(1-p)*b+p*proj(v[2])
    eps=max(tr(a,c),tr(a,dd),tr(b,dd)); worst=min(worst,(1-tr(a,b))*(1-tr(c,dd))+10*np.sqrt(eps)-tr(b,c))
print("robust inequality: smallest slack in 20000 random cases = %.2e"%worst)

# 4. Angle criterion on the 5-cycle and on K4 minus an edge: random pure (and mixed) states satisfy it
def angles(r): return np.arccos(np.sqrt(np.clip(r,0,1)))
cycles={"5-cycle":[[(0,1),(1,2),(2,3),(3,4),(0,4)]],
        "K4 minus an edge":[[(0,1),(0,2),(1,2)],[(0,1),(0,3),(1,3)],[(0,2),(1,2),(1,3),(0,3)]]}
for name,cs in cycles.items():
    m=9.
    for k in range(20000):
        d=int(rng.integers(2,5)); S=[state(d,np.eye(d),1 if k%2 else int(rng.integers(1,d+1))) for _ in range(5)]
        for c in cs:
            th=angles(np.array([tr(S[i],S[j]) for i,j in c])); m=min(m,th.sum()-2*th.max())
    print("angle criterion, %s: smallest (sum of others - largest) = %.4f"%(name,m))
# maximum of the n-cycle expression from the angle criterion
for n in (3,4,5,6):
    x=np.pi/(2*n); print("n=%d: value at equal angles %.6f, n cos^2(pi/2n)-1 = %.6f"%(n,(n-1)*np.cos(x)**2-np.cos((n-1)*x)**2,n*np.cos(x)**2-1))

# 5. The 1/2,1/2,1/2,0,0,0 point on K4 satisfies all triangle conditions
D=lambda x,y,z:1-x-y-z+2*np.sqrt(x*y*z)
r={(0,1):.5,(1,2):.5,(2,3):.5,(0,2):0.,(1,3):0.,(0,3):0.}
print("triangle conditions at the K4 point:",[round(float(D(r[t[0],t[1]],r[t[0],t[2]],r[t[1],t[2]])),12) for t in itertools.combinations(range(4),3)])
# 6. concavity of F (midpoints)
F=lambda x,y:(np.sqrt(x*y)+np.sqrt((1-x)*(1-y)))**2
P=rng.uniform(size=(200000,4)); print("concavity of F: smallest midpoint gap = %.2e"%np.min(F((P[:,0]+P[:,2])/2,(P[:,1]+P[:,3])/2)-(F(P[:,0],P[:,1])+F(P[:,2],P[:,3]))/2))
# 7. qubits: average of the 16 sign patterns gives Gram matrix = identity (rank 4), impossible in R^3
S=np.array(list(itertools.product((1,-1),repeat=4))); print("qubit example: average Gram matrix is the identity:",np.allclose(sum(np.outer(v,v) for v in S)/16,np.eye(4)))
# 8. random lists on K4 minus an edge that satisfy the angle criterion are realised by real vectors in R^3
def add(u,v,x,y,z):
    X,Y,Z=np.sqrt([x,y,z]); v=v if u@v>=0 else -v; s=(X-Y*Z)/(1-Z*Z); t=(Y-X*Z)/(1-Z*Z); e=np.cross(u,v); e/=np.linalg.norm(e)
    w=s*u+t*v; return w+np.sqrt(max(0,1-w@w))*e
err=0; n=0
while n<2000:
    x1,y1,x2,y2,z=rng.uniform(size=5)
    if D(x1,y1,z)<0 or D(x2,y2,z)<0 or z>.999: continue
    u=np.array([1.,0,0]); v=np.array([np.sqrt(z),np.sqrt(1-z),0]); p=add(u,v,x1,y1,z); q=add(u,v,x2,y2,z)
    err=max(err,*(abs((a@b)**2-c) for a,b,c in((u,v,z),(u,p,x1),(v,p,y1),(u,q,x2),(v,q,y2)))); n+=1
print("two triangles glued along an edge, vectors in R^3: largest error in 2000 cases = %.1e"%err)
