/* Two lower bounds for the zero forcing number of (H box P_l)^k. Arguments: n l and the edges of H as pairs of numbers.
   counting:  the largest value, over m, of the smallest number of outside neighbours of a set of m vertices
   pathwidth: computed as the vertex separation number, by dynamic programming over all sets of vertices */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c,char**a){int n=atoi(a[1]),l=atoi(a[2]);int d[8][8];for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i][j]=i==j?0:99;
for(int i=3;i+1<c;i+=2){int u=atoi(a[i]),v=atoi(a[i+1]);d[u][v]=d[v][u]=1;}
for(int m=0;m<n;m++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(d[i][m]+d[m][j]<d[i][j])d[i][j]=d[i][m]+d[m][j];
int N=n*l;unsigned F=1u<<N;unsigned*cl=malloc(4ul*F);unsigned char*f=malloc(F);
for(int k=1;k<l;k++){unsigned nb[32];for(int p=0;p<N;p++){nb[p]=0;for(int q=0;q<N;q++)if(d[p/l][q/l]+abs(p%l-q%l)<=k)nb[p]|=1u<<q;}
int mn[33];for(int i=0;i<=N;i++)mn[i]=99;cl[0]=0;f[0]=0;mn[0]=0;
for(unsigned s=1;s<F;s++){cl[s]=cl[s&(s-1)]|nb[__builtin_ctz(s)];int m=__builtin_popcount(s),b=__builtin_popcount(cl[s])-m;if(b<mn[m])mn[m]=b;
int g=99;for(unsigned r=s;r;r&=r-1){int x=f[s^(r&-r)];if(x<g)g=x;}f[s]=g>b?g:b;}
int cb=0;for(int i=0;i<=N;i++)if(mn[i]>cb)cb=mn[i];
printf("n=%d l=%d k=%d counting=%d pathwidth=%d kn=%d%s%s\n",n,l,k,cb,f[F-1],k*n,cb<k*n?" C":"",f[F-1]<k*n?" P":"");}
}
