// Random search (simulated annealing), not exhaustive. Usage: search n T d seconds seed p2
// n vertices, T distinct edges of size 2 or 3 (size 2 with probability p2), degree sum >= n+d for non-adjacent pairs.
// Every hypergraph found that meets the condition is tested for a Hamiltonian Berge cycle by exhaustive search.
#include <bits/stdc++.h>
using namespace std; int n,T,d0; int cod[16][16]; int deg_[16]; vector<unsigned> E; mt19937_64 R;
void add(unsigned e,int s){int v[3],k=0;for(int i=0;i<n;i++)if(e>>i&1)v[k++]=i;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){int a=v[i],b=v[j];int o=cod[a][b];cod[a][b]+=s;cod[b][a]+=s;if(o==0&&s>0){deg_[a]++;deg_[b]++;}if(o==1&&s<0){deg_[a]--;deg_[b]--;}}}
int cost(){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!cod[i][j])c+=max(0,n+d0-deg_[i]-deg_[j]);return c;}
long nodes; bool dfs(int v,unsigned vis,vector<char>&used,int cnt){nodes++; if(cnt==n){for(size_t i=0;i<E.size();i++)if(!used[i]&&(E[i]&1u)&&(E[i]>>v&1))return true;return false;}
  for(size_t i=0;i<E.size();i++)if(!used[i]&&(E[i]>>v&1)){unsigned r=E[i]&~vis;while(r){int w=__builtin_ctz(r);r&=r-1;used[i]=1;if(dfs(w,vis|1u<<w,used,cnt+1)){used[i]=0;return true;}used[i]=0;}}return false;}
bool ham(){if((int)E.size()<n)return false;vector<char>u(E.size(),0);nodes=0;return dfs(0,1u,u,1);}
unsigned rnd(double p2){int a=R()%n,b,c;do b=R()%n;while(b==a);if((R()>>11)*0x1p-53<p2)return 1u<<a|1u<<b;do c=R()%n;while(c==a||c==b);return 1u<<a|1u<<b|1u<<c;}
int main(int ac,char**av){n=atoi(av[1]);T=atoi(av[2]);d0=atoi(av[3]);double TL=atof(av[4]);R.seed(atoi(av[5]));double p2=ac>6?atof(av[6]):0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long feas=0,hm=0;int best=1e9,rs=0,found=0;
 while(el()<TL){rs++;memset(cod,0,sizeof cod);memset(deg_,0,sizeof deg_);E.clear();set<unsigned>S;while((int)E.size()<T){unsigned e=rnd(p2);if(S.insert(e).second){E.push_back(e);add(e,1);}}
  int c=cost();int L=200000;for(int it=0;it<L;it++){double t=2.0*pow(0.15/2.0,(double)it/L);int i=R()%T;unsigned o=E[i],e;if(R()%2){e=rnd(p2);}else{int w;do w=R()%n;while(o>>w&1);unsigned r=o;int k=R()%__builtin_popcount(o);while(k--)r&=r-1;e=(o&~(r&-r))|1u<<w;}if(S.count(e))continue;add(o,-1);add(e,1);int c2=cost();if(c2<=c||exp((c-c2)/t)>(R()>>11)*0x1p-53){S.erase(o);S.insert(e);E[i]=e;c=c2;best=min(best,c);if(c==0){feas++;if(!ham()){printf("COUNTER n=%d T=%d d0=%d:",n,T,d0);for(unsigned x:E){printf(" ");for(int q=0;q<n;q++)if(x>>q&1)printf("%x",q);}puts("");fflush(stdout);if(++found>=2)return 0;break;}else hm++; if(feas%50==0)break;}}else{add(e,-1);add(o,1);}if((it&255)==0&&el()>TL)break;}}
 printf("no n=%d T=%d d0=%d best=%d feasible=%ld restarts=%d\n",n,T,d0,best,feas,rs);}
