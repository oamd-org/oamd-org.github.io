// for all m-vertex tournaments (m-1 vertex canonical list on stdin, extended by a vertex of maximal score): is the tournament game value <= NUM/DEN ?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MX 12
int main(int argc,char**argv){ int m=atoi(argv[1]); long long NUM=atoll(argv[2]),DEN=atoll(argv[3]); long from=atol(argv[4]),to=atol(argv[5]);
  int m0=m-1; unsigned R[MX],T[MX]; long line=0,cnt=0,bad=0; double L=(double)NUM/DEN;
  while(1){ for(int i=0;i<m0;i++) if(scanf("%x",&R[i])!=1) goto end; line++; if(line<=from) continue; if(line>to) break;
    for(int s=0;s<1<<m0;s++){ int sc=__builtin_popcount(s),ok=1; for(int i=0;i<m0;i++){ T[i]=R[i]|((s>>i&1)?0:1u<<m0); if(__builtin_popcount(T[i])>sc){ok=0;break;} }
      if(!ok) continue; T[m0]=s; cnt++;
      if(sc==m0) continue; // Condorcet winner: value <= 3
      int C[MX][MX]; int play[MX],np=0; // costs
      unsigned In[MX]={0}; for(int a=0;a<m;a++) for(int b=0;b<m;b++) if(T[a]>>b&1) In[b]|=1u<<a;
      int fin[MX]; for(int c=0;c<m;c++) fin[c]=1;
      for(int o=0;o<m;o++){ unsigned seen=1u<<o,fr=seen; int d=0; for(int c=0;c<m;c++) C[c][o]=0; C[o][o]=1;
        while(fr){ d++; unsigned n=0; for(int b=0;b<m;b++) if(fr>>b&1) n|=In[b]; n&=~seen; for(int c=0;c<m;c++) if(n>>c&1) C[c][o]=1+2*d; seen|=n; fr=n; }
        for(int c=0;c<m;c++) if(!(seen>>c&1)) fin[c]=0; }
      for(int c=0;c<m;c++) if(fin[c]) play[np++]=c;
      // max sum x, C^T x <= 1, x>=0 ; tableau
      double t[MX+1][2*MX+2]; int bas[MX]; int nv=np; 
      for(int o=0;o<m;o++){ for(int j=0;j<nv;j++) t[o][j]=C[play[j]][o]; for(int j=0;j<m;j++) t[o][nv+j]=(j==o); t[o][nv+m]=1; bas[o]=nv+o; }
      for(int j=0;j<=nv+m;j++) t[m][j]=j<nv?-1:0;
      int it=0,good=0;
      while(1){ int e=-1; double be=-1e-10; if(it<60){for(int j=0;j<nv+m;j++) if(t[m][j]<be){be=t[m][j];e=j;}} else for(int j=0;j<nv+m;j++) if(t[m][j]<-1e-10){e=j;break;}
        if(t[m][nv+m]>1/L+1e-7||e<0||it>500){ // certificate in integers
          long long w[MX]={0},S=0; for(int o=0;o<m;o++) if(bas[o]<nv) w[bas[o]]=(long long)(t[o][nv+m]*(1<<28)+0.5); for(int j=0;j<nv;j++) S+=w[j];
          good=(S>0); for(int j=0;j<nv;j++) if(w[j]<0) good=0; for(int o=0;o<m&&good;o++){ long long v=0; for(int j=0;j<nv;j++) v+=w[j]*C[play[j]][o]; if((__int128)v*DEN>(__int128)NUM*S) good=0; }
          break; }
        int l=-1; double br=1e30; for(int o=0;o<m;o++) if(t[o][e]>1e-11){ double r=t[o][nv+m]/t[o][e]; if(r<br-1e-13||(r<br+1e-13&&l>=0&&bas[o]<bas[l])){br=r;l=o;} }
        double pv=t[l][e]; for(int j=0;j<=nv+m;j++) t[l][j]/=pv; for(int i=0;i<=m;i++) if(i!=l&&t[i][e]!=0){ double f=t[i][e]; for(int j=0;j<=nv+m;j++) t[i][j]-=f*t[l][j]; }
        bas[l]=e; it++; }
      if(!good){ bad++; printf("T %.9f",1/t[m][nv+m]); for(int i=0;i<m;i++) printf(" %x",T[i]); printf("\n"); }
    } }
end: fprintf(stderr,"lines %ld..%ld tested %ld exceptions %ld\n",from,to,cnt,bad); }
