// Random search for the worst pair of real 2 x 2 matrices (numerical evidence only, floating point).
// For each pair: the least r in (5.1) divided by the largest rho(product)^(1/length) up to length 12.
// Build: g++ -O2 -o pairs pairs.cpp     Run: ./pairs SEED SECONDS 2
#include <chrono>
#include <cmath>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <algorithm>
#include <array>
using namespace std;
struct M2{double a,b,c,d;};
inline M2 mul(const M2&x,const M2&y){return {x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d};}
inline double srad(const M2&m){double t=m.a+m.d,D=m.a*m.d-m.b*m.c,q=t*t/4-D; if(q>=0) return fabs(t)/2+sqrt(q); return sqrt(D);}
// lower bound for JSR by all products up to length L (m matrices)
inline double jsrlow(const vector<M2>&A,int L){double best=0;vector<M2> cur={{1,0,0,1}};for(int l=1;l<=L;l++){vector<M2> nx;nx.reserve(cur.size()*A.size());for(auto&x:cur)for(auto&y:A){M2 z=mul(x,y);nx.push_back(z);double r=pow(srad(z),1.0/l);if(r>best)best=r;}cur.swap(nx);}return best;}
// LMIs: general list. each: lam*P[p] - A^T P[q] A >0 ; sym as (x,y,z)=[[x,y],[y,z]]
struct Lmi{int p,q;M2 A;};
struct S3{double x,y,z;};
inline S3 cong(const M2&A,double x,double y,double z){ // A^T P A
 double p=x*A.a+y*A.c,q=x*A.b+y*A.d,r=y*A.a+z*A.c,s=y*A.b+z*A.d; return {A.a*p+A.c*r,A.a*q+A.c*s,A.b*q+A.d*s};}
// method of centers; N nodes; returns lam=gamma^2
inline bool solve(vector<double>&H,vector<double>&g,int n){ for(int i=0;i<n;i++){int p=i;for(int r=i;r<n;r++)if(fabs(H[r*n+i])>fabs(H[p*n+i]))p=r; if(fabs(H[p*n+i])<1e-300)return false; if(p!=i){for(int c=0;c<n;c++)swap(H[p*n+c],H[i*n+c]);swap(g[p],g[i]);} for(int r=i+1;r<n;r++){double f=H[r*n+i]/H[i*n+i]; if(f==0)continue; for(int c=i;c<n;c++)H[r*n+c]-=f*H[i*n+c]; g[r]-=f*g[i];}} for(int i=n-1;i>=0;i--){for(int c=i+1;c<n;c++)g[i]-=H[i*n+c]*g[c]; g[i]/=H[i*n+i];} return true;}
inline double gevp(int N,const vector<Lmi>&C,double tol,vector<double>*out=nullptr){
 int n=3*N; vector<double>P(n);for(int i=0;i<N;i++){P[3*i]=1;P[3*i+1]=0;P[3*i+2]=1;}
 auto lammax=[&](const vector<double>&P){double m=0;for(auto&c:C){S3 q=cong(c.A,P[3*c.q],P[3*c.q+1],P[3*c.q+2]);double x=P[3*c.p],y=P[3*c.p+1],z=P[3*c.p+2];double D=x*z-y*y; // eig of P^-1 Q
  double t=(z*q.x-2*y*q.y+x*q.z)/D, d=(q.x*q.z-q.y*q.y)/D; double l=t/2+sqrt(max(0.0,t*t/4-d)); m=max(m,l);}return m;};
 double lam=lammax(P)*1.2+1e-9; 
 auto phi=[&](const vector<double>&P,double lam,bool&ok){double f=0;ok=true;for(int i=0;i<N;i++){double D=P[3*i]*P[3*i+2]-P[3*i+1]*P[3*i+1];if(D<=0||P[3*i]<=0){ok=false;return 0.0;}f-=log(D);}for(auto&c:C){S3 q=cong(c.A,P[3*c.q],P[3*c.q+1],P[3*c.q+2]);double x=lam*P[3*c.p]-q.x,y=lam*P[3*c.p+1]-q.y,z=lam*P[3*c.p+2]-q.z;double D=x*z-y*y;if(D<=0||x<=0){ok=false;return 0.0;}f-=log(D);}return f;};
 for(int it=0;it<400;it++){
  // Newton centering (few steps) with homogeneous => add penalty via fixing trace: use equality tr sum=2N
  double dec=1;
  for(int k=0;k<30&&dec>1e-3;k++){
   vector<double>H((n+1)*(n+1),0.0),g(n+1,0.0);
   auto add=[&](double x,double y,double z,const vector<array<double,3>>&J,const vector<int>&idx){ // -logdet S, S=sum J_k v_k
     double D=x*z-y*y; // inverse
     double ix=z/D,iy=-y/D,iz=x/D; int m=idx.size();
     vector<array<double,4>> T(m);
     for(int i=0;i<m;i++){double a=J[i][0],b=J[i][1],c=J[i][2]; // S^-1 J
       T[i]={ix*a+iy*b,ix*b+iy*c,iy*a+iz*b,iy*b+iz*c}; g[idx[i]]+= (T[i][0]+T[i][3]);}
     for(int i=0;i<m;i++)for(int j=0;j<m;j++)H[idx[i]*(n+1)+idx[j]]+=T[i][0]*T[j][0]+T[i][1]*T[j][2]+T[i][2]*T[j][1]+T[i][3]*T[j][3];};
   for(int i=0;i<N;i++)add(P[3*i],P[3*i+1],P[3*i+2],{{1,0,0},{0,1,0},{0,0,1}},{3*i,3*i+1,3*i+2});
   for(auto&c:C){S3 q=cong(c.A,P[3*c.q],P[3*c.q+1],P[3*c.q+2]);double x=lam*P[3*c.p]-q.x,y=lam*P[3*c.p+1]-q.y,z=lam*P[3*c.p+2]-q.z;
     S3 e0=cong(c.A,1,0,0),e1=cong(c.A,0,1,0),e2=cong(c.A,0,0,1);
     if(c.p==c.q)add(x,y,z,{{lam-e0.x,-e0.y,-e0.z},{-e1.x,lam-e1.y,-e1.z},{-e2.x,-e2.y,lam-e2.z}},{3*c.p,3*c.p+1,3*c.p+2});
     else add(x,y,z,{{lam,0,0},{0,lam,0},{0,0,lam},{-e0.x,-e0.y,-e0.z},{-e1.x,-e1.y,-e1.z},{-e2.x,-e2.y,-e2.z}},{3*c.p,3*c.p+1,3*c.p+2,3*c.q,3*c.q+1,3*c.q+2});}
   for(int i=0;i<N;i++){H[(3*i)*(n+1)+n]=1;H[(3*i+2)*(n+1)+n]=1;H[n*(n+1)+3*i]=1;H[n*(n+1)+3*i+2]=1;}
   vector<double> g0=g; if(!solve(H,g,n+1))break;
   dec=0;for(int i=0;i<n;i++)dec+=g[i]*g0[i]; dec=fabs(dec);
   bool ok;double f0=phi(P,lam,ok);double s=dec>0.06?1/(1+sqrt(dec)):1;vector<double>Q(n);
   for(int b=0;b<40;b++){for(int i=0;i<n;i++)Q[i]=P[i]+s*g[i];double f=phi(Q,lam,ok);if(ok&&f<=f0+1e-9)break;s*=0.5;ok=false;}
   if(!ok)break;P=Q;}
  double lm=lammax(P); double nl=lm+0.02*(lam-lm); if(lam-lm<tol*lm){lam=lm;break;} 
  lam=nl+1e-13*lm;}
 if(out)*out=P;
 return lammax(P);}
inline double g1hat2(const vector<M2>&A,double tol=1e-9,vector<double>*out=nullptr){int m=A.size();vector<Lmi>C;for(int i=0;i<m;i++)for(int j=0;j<m;j++)C.push_back({i,j,A[i]});return gevp(m,C,tol,out);} // gamma^2
mt19937_64 R;normal_distribution<double>G;uniform_real_distribution<double>U(0,1);
int L=8;
double rat(const vector<double>&p,int L){ vector<M2>A;for(size_t i=0;i+3<p.size();i+=4)A.push_back({p[i],p[i+1],p[i+2],p[i+3]}); double r=jsrlow(A,L); if(!(r>1e-6))return 0; return sqrt(g1hat2(A,1e-7))/r;}
int main(int c,char**v){int seed=atoi(v[1]);double T=atof(v[2]);int m=atoi(v[3]);R.seed(seed);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double gb=0;int runs=0;while(el()<T){runs++;vector<double>p(4*m);double f=0;for(int k=0;k<30;k++){vector<double>q(4*m);for(auto&x:q)x=G(R);double g=rat(q,6);if(g>f){f=g;p=q;}}
  // adaptive (1+1) ES w/ random directions
  double s=0.3;int fail=0;for(int k=0;k<4000&&s>1e-7;k++){vector<double>q=p;for(auto&x:q)x+=s*G(R)*(U(R)<0.7);double g=rat(q,L);if(g>f){f=g;p=q;s*=1.5;}else s*=0.93;}
  double r=rat(p,12);if(r>gb){gb=r;vector<M2>A;for(int i=0;i<m;i++)A.push_back({p[4*i],p[4*i+1],p[4*i+2],p[4*i+3]});double j=jsrlow(A,12);printf("run %d ratio %.8f (L8 %.8f):",runs,r,f);for(double x:p)printf(" %.6f",x/j);puts("");fflush(stdout);}}
 printf("runs %d best %.8f\n",runs,gb);}
