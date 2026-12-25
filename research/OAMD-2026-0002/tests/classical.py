"""Numerical test of the remark on classical coefficient bounds (floating point, grid search).
For each t it maximises |K r^4 + B r^2 b + L r c - C b^2| over the relaxed set
|b| <= w, |c| <= w - |b|^2/(1+r), w = 1-r^2, and divides by the claimed maximum M(u*)."""
import numpy as np
def co(t):
    C=3*t**3*(3*t+2);L=4*t*t*(2*t+1)**2;B=2*t*t*(7*t*t+4*t-2);K=(t+2)*(7*t**3-16*t*t-28*t-8)
    return C,L,B,K,12*t**3*(t+1),K+B+L-C
for t in (1.01,1.5,2,3,3.3,4,6,10,50):
    C,L,B,K,F,G=co(t); u=1 if 2*G<=F else F/(2*G); M=C+F*u-G*u*u
    r=np.linspace(0,1,241)[:,None,None]; w=1-r*r; p=np.linspace(0,1,161)[None,:,None]*w; ph=np.exp(1j*np.linspace(0,2*np.pi,181))[None,None,:]
    b=p*ph; cmax=np.maximum(w-p**2/(1+r),0)
    Q=abs(K*r**4+B*r*r*b-C*b*b)+L*r*cmax   # c chosen freely in its disc: worst case of the relaxed problem
    print(t, 'relaxed max / M(u*) =', round(float(Q.max()/M),7))
