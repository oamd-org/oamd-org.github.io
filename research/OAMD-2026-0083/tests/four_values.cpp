// Evidence for Section 7: H(X+Y) - H(X-Y) on four integers, for the five kinds of coincidences x+y = z+w.
// All weight vectors with a sum of at most 70, then a random ascent. Compile: g++ -O2 four_values.cpp
#include <cstdio>
#include <cmath>
#include <random>
static double lg[20000];
static double f(double x){ return x>1e-300 ? x*std::log(x) : 0; }
int main(){
  for(int i=1;i<20000;i++) lg[i]=i*std::log(i);
  const int sets[5][4]={{0,1,5,25},{0,1,2,10},{0,1,3,4},{0,1,2,3},{0,1,2,4}};
  std::mt19937_64 rng(83); std::normal_distribution<double> gauss;
  for(auto&A:sets){
    double best=-9; long n=0;
    for(int T=2;T<=70;T++) for(int a=0;a<=T;a++) for(int b=0;a+b<=T;b++) for(int c=0;a+b+c<=T;c++){
      int w[4]={a,b,c,T-a-b-c}, s[64]={0}, d[64]={0};
      for(int i=0;i<4;i++) if(w[i]) for(int j=0;j<4;j++) if(w[j]){ s[A[i]+A[j]]+=w[i]*w[j]; d[A[i]-A[j]+30]+=w[i]*w[j]; }
      double g=0; for(int i=0;i<64;i++) g+=lg[d[i]]-lg[s[i]];
      n++; best=std::fmax(best,g/T/T);
    }
    double top=-9;
    for(int start=0;start<60;start++){
      double x[4]; for(double&v:x) v=1.2*gauss(rng);
      auto gap=[&](const double*y){ double p[4],t=0,s[64]={0},d[64]={0},g=0; for(int i=0;i<4;i++) t+=p[i]=std::exp(y[i]);
        for(int i=0;i<4;i++) for(int j=0;j<4;j++){ double z=p[i]*p[j]/t/t; s[A[i]+A[j]]+=z; d[A[i]-A[j]+30]+=z; }
        for(int i=0;i<64;i++) g+=f(d[i])-f(s[i]); return g; };
      double now=gap(x), step=.7;
      for(int it=0;it<4000;it++){ double y[4]; for(int i=0;i<4;i++) y[i]=x[i]+step*gauss(rng); double g=gap(y);
        if(g>now){ now=g; for(int i=0;i<4;i++) x[i]=y[i]; step*=1.3; } else step*=.95; if(step<1e-6) step=it<2000?.3:1e-6; }
      top=std::fmax(top,now);
    }
    printf("{%d,%d,%d,%d}: %ld weight vectors, largest H(X+Y)-H(X-Y) = %.1e; random ascent: %.1e\n",A[0],A[1],A[2],A[3],n,best,top); fflush(stdout);
  }
}
