/* Discrete version of the problem of OAMD-2026-0091: a 45 x 45 grid with a given step. The mass function is
   proportional to the bivariate normal density at the grid points. It is moved to the product of its own marginals
   along grid lines, at cost r per unit of x and 1 per unit of y (standard normal coordinates, sigma_X = r, sigma_Y = 1).
   The least cost is found as a minimum-cost flow. It is compared with
     potential: sum of -|y - r x| * (mass before - mass after), the discrete form of the lower bound with q = r,
     vertical:  the cost of the best plan that keeps x.
   Theorems 1 and 2 predict: optimum = potential for r <= k, optimum = vertical for r >= k, with k = (1+sqrt(1-rho^2))/rho.
   Compile: cc -O2 -o grid_flow grid_flow.c -lm      Run: ./grid_flow 0.19 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define N 45
double DV;
static double P[N][N],D[N*N],mx[N],my[N],f[N*N][4],pi_[N*N],dist[N*N];int prv[N*N],pd[N*N];char dn[N*N];
int nb(int v,int d){int x=v/N,y=v%N;if(d==0)x++;if(d==1)x--;if(d==2)y++;if(d==3)y--;if(x<0||y<0||x>=N||y>=N)return -1;return x*N+y;}
double run(double rho,double r,double h,double*vert,double*hor,double*ev){
 double S=0;for(int i=0;i<N;i++)for(int j=0;j<N;j++){double x=(i-N/2)*h,y=(j-N/2)*h;P[i][j]=exp(-(x*x-2*rho*x*y+y*y)/(2*(1-rho*rho)));S+=P[i][j];}
 memset(mx,0,sizeof mx);memset(my,0,sizeof my);for(int i=0;i<N;i++)for(int j=0;j<N;j++){P[i][j]/=S;mx[i]+=P[i][j];my[j]+=P[i][j];}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)D[i*N+j]=P[i][j]-mx[i]*my[j];
 *vert=*hor=*ev=0;for(int i=0;i<N;i++){double F=0,G=0;for(int j=0;j<N;j++){F+=D[i*N+j];G+=D[j*N+i];*vert+=fabs(F)*h;*hor+=fabs(G)*h*r;}}
 double G=0;for(int j=0;j<N;j++){G+=my[j];*ev+=2*G*(1-G)*h;}
 memset(f,0,sizeof f);memset(pi_,0,sizeof pi_);double c[4]={r*h,r*h,h,h},cost=0;int it=0;
 while(1){ // multi-source Dijkstra from all excess nodes
  int V=N*N;double ex=0;for(int v=0;v<V;v++){dist[v]=1e18;dn[v]=0;prv[v]=-1;}
  // use shortest path with potentials; sources need pi equal: use Bellman-like by super source cost pi
  int any=0;double base=-1e18;for(int v=0;v<V;v++)if(D[v]>1e-13){any=1;ex+=D[v];if(pi_[v]>base)base=pi_[v];}
  if(!any||ex<1e-10)break;
  for(int v=0;v<V;v++)if(D[v]>1e-13)dist[v]=base-pi_[v];
  int t=-1;
  for(;;){int u=-1;double b=1e17;for(int v=0;v<V;v++)if(!dn[v]&&dist[v]<b){b=dist[v];u=v;}if(u<0)break;dn[u]=1;if(D[u]<-1e-13){t=u;break;}
   for(int d=0;d<4;d++){int w=nb(u,d);if(w<0||dn[w])continue;double cc=(f[w][d^1]>1e-15)?-c[d]:c[d];double nd=dist[u]+cc+pi_[u]-pi_[w];if(nd<dist[u])nd=dist[u];if(nd<dist[w]){dist[w]=nd;prv[w]=u;pd[w]=d;}}}
  if(t<0)break;double T=dist[t];for(int v=0;v<V;v++)pi_[v]+=dist[v]<T?dist[v]:T;
  double q=-D[t];int v=t;while(prv[v]>=0){int u=prv[v],d=pd[v];if(f[v][d^1]>1e-15&&f[v][d^1]<q)q=f[v][d^1];v=u;}if(D[v]<q)q=D[v];
  D[v]-=q;D[t]+=q;v=t;while(prv[v]>=0){int u=prv[v],d=pd[v];if(f[v][d^1]>1e-15)f[v][d^1]-=q;else f[u][d]+=q;v=u;}
  if(++it>400000){printf("it!\n");break;}}
 for(int v=0;v<N*N;v++)for(int d=0;d<4;d++)cost+=f[v][d]*c[d];extern double DV;double dv=0;for(int i=0;i<N;i++)for(int j=0;j<N;j++)dv-=fabs((j-N/2)*h-r*(i-N/2)*h)*(P[i][j]-mx[i]*my[j]);DV=dv;return cost;}
int main(int a,char**v){double T[][2]={{.05,1},{.05,2},{.5,1},{.8,1},{.8,1.5},{.8,1.9},{.8,2},{.8,2.2},{.6,2.5},{.6,3.0},{.6,3.2}};
 double step=a>1?atof(v[1]):0.19;printf(" rho    r     k      optimum  potential  vertical | eCor: grid  theorem  conjecture\n");
 for(int i=0;i<11;i++){double rho=T[i][0],r=T[i][1],ve,ho,ev,o=run(rho,r,step,&ve,&ho,&ev),k=(1+sqrt(1-rho*rho))/rho,cj=sqrt(1-sqrt(1-rho*rho));
 double th=r<=k?(sqrt(1+r*r)-sqrt(1+r*r-2*rho*r))/sqrt(2):cj;
 printf("%.2f  %.1f  %6.3f  %.6f  %.6f  %.6f |      %.4f   %.4f   %.4f\n",rho,r,k,o,DV,ve,o/ev,th,cj);fflush(stdout);}}
