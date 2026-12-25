"""Checks for the text (exact rational arithmetic unless said otherwise). Python standard library only."""
from fractions import Fraction as F
import math, random
def fam(q):
    d=1-q*q; R=q*q+2*q; s=-(d+R-q*q*d)/R
    def h(x):
        if x<=-d: return q*q*R-q/2*(x+d)
        if x<=0: return R-q*q*d+2*q*x
        if x<=R: return R-q*q*d+s*x
        return -d-2*q*(x-R)
    assert h(-d)==q*q*R and h(F(0))==R-q*q*d and h(R)==-d and q*q*R+2*q*d==R-q*q*d
    return h,s,d,R
def split(q,d,R,x,y):
    """r and v with x=R+r, y=-d-2q(r-v)."""
    r=x-R; return r,r+(y+d)/(2*q)
def trapped(q,d,R,x,y):
    r,v=split(q,d,R,x,y); return r>=0 and r>=3*v

# 1. Section 4: slopes, trapped pairs, starts on both sides
qs=[F(6181,10000)]+[F(k,1000) for k in range(620,1000,20)]+[F(999,1000)]
runs=0
for q in qs:
    h,s,d,R=fam(q); assert -2*q<=s<0 and d*R==1-(q*q+q-1)**2
    for c in (R,R+F(1,7),3*R,F(50),F(1000),F(-20),F(-41,2),F(-60),F(-1000)):
        x=[c,c]
        for _ in range(26): x.append(h(x[-1])-q*q*x[-2])
        x=x[1:]                                   # x[t] is x_t
        m=0 if c>0 else 4
        if c<0: assert x[3]==q**3/2*c and split(q,d,R,x[4],x[5])[1]==-q**4/4*c
        for t in range(m,m+18,3):
            assert trapped(q,d,R,x[t],x[t+1])
            r,v=split(q,d,R,x[t],x[t+1]); r2,v2=split(q,d,R,x[t+3],x[t+4])
            assert x[t+2]==-q*q*v and v2==q**3/2*v and r2>=2*q**3*(r-v-abs(v))
        runs+=1
_,s,_,_=fam(F(617,1000)); assert s<-2*F(617,1000)
print("Section 4:",runs,"runs,",len(qs),"values of q, all as claimed; at q = 0.617 the slope is too steep, as it should be")

# 2. Section 5, in the field Q(sqrt 17): numbers a + b*sqrt(17)
class K:
    def __init__(s,a,b=0): s.a,s.b=F(a),F(b)
    def __add__(s,o): o=o if isinstance(o,K) else K(o); return K(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __neg__(s): return K(-s.a,-s.b)
    def __sub__(s,o): return s+(-(o if isinstance(o,K) else K(o)))
    def __mul__(s,o): o=o if isinstance(o,K) else K(o); return K(s.a*o.a+17*s.b*o.b,s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def sign(s):
        a,b=s.a,s.b
        if a>=0 and b>=0: return int(a>0 or b>0)
        if a<=0 and b<=0: return -1
        t=a*a-17*b*b; return (1 if t>0 else -1)*(1 if a>0 else -1)
    def __eq__(s,o): return (s-o).sign()==0
p=K(F(-1,4),F(1,4)); assert 2*p*p+p==K(2)
n=0
for q in [F(k,1000) for k in range(791,1000,16)]+[F(9,11)]:
    A=(2*p+1)*q**4; assert (A-1).sign()>0 and (K(q)-p).sign()>0
    for c in (1,-1):
        x=[K(c),K(c)]
        for _ in range(24):
            y=x[-1]; hy=y*(-2*q) if y.sign()>=0 else p*q*y
            x.append(hy-x[-2]*(q*q))
        x=x[1:]; P=K(1)
        for k in range(5):
            if c==1: assert x[4*k]==P and x[4*k+1].sign()<0
            else: assert x[4*k+2]==P*(q*q)*(K(1)-2*(K(q)-p)) and x[4*k+3].sign()<0
            P=P*A
        n+=1
u=((1+math.sqrt(17))/2)**.25
print("Section 5:",n,"runs as claimed; kappa_2 =",round(((u+1)/(u-1))**2,6),"; A at kappa=100:",round((1+math.sqrt(17))/2*(9/11)**4,6))
c=2**(1/3); print("2 q^3 = 1 at kappa =",round(((c+1)/(c-1))**2,6))

# 3. Section 6: the inequality for V_t and the identity for T_t, at random rational points
random.seed(1); rnd=lambda: F(random.randint(-99,99),random.randint(1,40))
S=lambda q,a,b,c:(q**2/2-q**4)*a*a+(q**4-q**3-q**2+q)*a*b-(q**3+q**2+q)*a*c+(-q**4/2+q**3+2*q**2+q+F(1,2))*b*b+(q**3+q**2-q-1)*b*c-q**2/2*c*c
for _ in range(300):
    q=F(random.randint(1,99),100); a,b,w1,w2=rnd(),rnd(),rnd(),rnd()
    c=2*q*w1-q*q*a; e=2*q*w2-q*q*b                       # y_{t+1}, y_{t+2}
    bound=(b+w1)*((b-w1)-(c-w2))                         # right side of (3)
    E=(q*c+(1-q*q)*b+q*a)-(q*e+(1-q*q)*c+q*b)
    assert S(q,a,b,c)-S(q,b,c,e)-4*q*q*bound==E*E/2+2*q*(1-q-q*q)*(c-b)**2
    P=q**4-q**3-q**2+q+4; T=S(q,a,b,c)-(2*q*b)**2+(c+q*q*a)**2
    assert 2*q*P*T==4*q*(1-q)**2*(q**3+2*q+1)*c*c+q*P*(q*a+(1-q)**2*(1+q)*b-(q*q-q+1)*c)**2+(1-q)*(q*P*b-q*(1+q)*(q*q-2*q+3)*c)**2
print("Section 6: both identities hold at 300 random points")

# 4. The worked example, kappa = 25
g,be,low=F(25,9),F(4,9),F(1984,377)
def df(x):
    if x<=-5: return F(-129,25)+F(16,25)*(x+5)
    if x<=0: return F(-124,25)+F(1,25)*x
    if x<=16: return F(-124,25)+F(377,400)*x
    return F(253,25)+(x-16)
assert df(low)==0 and df(F(-5))==F(-129,25) and df(F(16))==F(253,25)
def nxt(a,y): return y,y-g*df(y)+be*(y-a)
for c in (20,100,-200):
    a=y=F(c); x=[y]
    for _ in range(8): a,y=nxt(a,y); x.append(y)
    print("start",c,":",", ".join(str(v) for v in x[:4]),"; decimals",", ".join(f"{float(v):.2f}" for v in x))
def fails(c):
    a=y=F(c)
    for _ in range(300):
        r=a-16; v=r+(y+5)*F(3,4)
        if r>=0 and r>=3*v: return True                  # trapped pair (all lengths times 9)
        if abs(a-low)<F(1,4) and abs(y-low)<F(1,4): return False   # here the run converges, see below
        a,y=nxt(a,y)
    raise RuntimeError(c)
# In [0,16] the example is quadratic. With e=x-low the norm N(a,y)=max(|y|, ...) stays small: checked by iterating the linear map.
import itertools
m=1+be-g*F(377,400)
for e0,e1 in itertools.product((F(-1,4),F(1,4)),repeat=2):
    a,y=e0,e1
    for _ in range(60): a,y=y,m*y-be*a; assert abs(y)<5
    assert abs(a)+abs(y)<F(1,10**9)
good=[k for k in range(-12000,12001) if not fails(F(k,50))]
assert good==list(range(good[0],good[-1]+1))
print("starts k/50 in [-240,240] that reach the minimiser: from",good[0]/50,"to",good[-1]/50)
steps=[]
for c in (16.0,20.0,25.0,100.0):
    a=y=c; t=0
    while abs(a-float(low))>.1 or abs(y-float(low))>.1: a,y=y,y-25/9*float(df(F(y)))+4/9*(y-a); t+=1
    steps.append(t)
print("floating point only: starts 16, 20, 25, 100 come close to the minimiser after",steps,"steps")
