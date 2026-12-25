// extend all m-vertex tournaments (hex rows on stdin) by one vertex; print canonical forms (as rows). Uses refinement + branching.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned short u16;
static int m; static u16 T[12]; static u16 best[12]; static int have;
static int cmp64(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
static void refine(int*col){
  int nc=0; {int s[64]={0}; for(int v=0;v<m;v++) if(!s[col[v]]){s[col[v]]=1;nc++;}}
  while(1){
    uint64_t sig[12],so[12];
    for(int v=0;v<m;v++){ int cnt[12]={0}; for(int w=0;w<m;w++) if(T[v]>>w&1) cnt[col[w]]++;
      uint64_t h=col[v]; for(int c=0;c<m;c++) h=h*11+cnt[c]; // m<=11 colours, counts<=10: injective below 2^64? 11^12<2^42
      sig[v]=h; so[v]=h; }
    qsort(so,m,8,cmp64); int k=0; for(int i=0;i<m;i++) if(!i||so[i]!=so[i-1]) so[k++]=so[i];
    for(int v=0;v<m;v++){int i=0; while(so[i]!=sig[v]) i++; col[v]=i;}
    if(k==nc) return; nc=k;
  }}
static void rec(int*col0){
  int col[12]; memcpy(col,col0,sizeof col); refine(col);
  int cnt[12]={0}; for(int v=0;v<m;v++) cnt[col[v]]++;
  int c=-1; for(int i=0;i<m;i++) if(cnt[i]>1&&(c<0||cnt[i]<cnt[c])) c=i;
  if(c<0){ u16 key[12]={0}; for(int v=0;v<m;v++){u16 r=0; for(int w=0;w<m;w++) if(T[v]>>w&1) r|=1<<col[w]; key[col[v]]=r;}
    if(!have||memcmp(key,best,2*m)<0){memcpy(best,key,sizeof key);have=1;} return; }
  for(int v=0;v<m;v++) if(col[v]==c){ int c2[12]; // individualise v: colours doubled then compressed
    int map[24]={0},seen[24]={0}; for(int w=0;w<m;w++){c2[w]=2*col[w]+1;} c2[v]=2*c; for(int w=0;w<m;w++) seen[c2[w]]=1;
    int k=0; for(int i=0;i<24;i++) if(seen[i]) map[i]=k++; for(int w=0;w<m;w++) c2[w]=map[c2[w]]; rec(c2);} }
int main(int argc,char**argv){ int m0=atoi(argv[1]); m=m0+1; u16 R[12];
  while(1){ for(int i=0;i<m0;i++){unsigned x; if(scanf("%x",&x)!=1) return 0; R[i]=x;}
    for(int s=0;s<1<<m0;s++){ int sc=__builtin_popcount(s),ok=1; for(int i=0;i<m0;i++){ T[i]=R[i]|((s>>i&1)?0:1<<m0); if(__builtin_popcount(T[i])>sc){ok=0;break;} }
      if(!ok) continue; T[m0]=s; have=0; int col[12]={0}; rec(col); for(int i=0;i<m;i++) printf("%x%c",best[i],i==m-1?'\n':' '); } } }
