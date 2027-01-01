// Optional search. The proofs and independent verifier do not rely on this code.
// Compile as C++20 with assertions enabled. The default prints the graph table.
// Each move preserves simplicity and all degrees. Disconnected proposals are
// penalized. Only connected results with an independent BFS check are printed.
#include <algorithm>
#include <array>
#include <iostream>
#include <cstdlib>
#include <string>
#include <cmath>
#include <cstdint>
#include <cassert>
#include <ctime>
#include <bit>
using namespace std;
using U=uint64_t;
U seed=1;
inline U ul(){
  U x=seed; x^=x<<13; x^=x>>7; x^=x<<17; return seed=x;
}
inline unsigned ran(unsigned m){return (uint32_t(ul())*U(m))>>32;}
inline double rnd(){return (ul()>>11)*0x1p-53;}
const int C=256;
using Neighbors=array<int,4>;
int lim(int n){
  if(n<=180)return (76*n*n-1090*n-34190-1)/36;
  return (26*n*n-69*n-71697-1)/12;
}
using Row=array<U,4>;
inline Row operator|(const Row& x, const Row& y) {
 return {x[0]|y[0],x[1]|y[1],x[2]|y[2],x[3]|y[3]};
}
alignas(64) Row singleton[C],tmp[2][C];
void start(){
 for(int i=0;i<C;i++){
  singleton[i][i/64]=U(1)<<(i%64);
 }
}
inline Row join4(Row *a, Neighbors z){
  return (a[z[0]]|a[z[1]])|(a[z[2]]|a[z[3]]);
}
struct Graph{
 int n=0;
 Neighbors e[C]{};
 void init(int m){
  n=m;for(int i=0;i<n;i++)e[i]={(i+1)%n,(i+2)%n,(i+n-1)%n,(i+n-2)%n};
 }
 inline int at(int i,int j){
   for(int z=0;z<4;z++)if(e[i][z]==j)return z;
   return -1;
 }
 inline bool adjacent(int i,int j){
   auto a=e[i];
   return (a[0]==j)|(a[1]==j)|(a[2]==j)|(a[3]==j);
 }
 bool valid(){
  for(int i=0;i<n;i++)for(int z=0;z<4;z++){
   int j=e[i][z];if(i==j||j<0||j>=n||!adjacent(j,i)||at(i,j)!=z)return false;
  }
  return true;
 }
 // For all vertices at once, replace B_r by B_{r+1}. Every vertex has
 // a neighbour, so no additional copy of the centre row is needed for r>=1.
 inline int layer(Row *a, Row*b){
  int t=0;
  for(int i=0;i<n;i++){
    auto r=join4(a,e[i]);b[i]=r;
    for(U x:r)t+=std::popcount(x);
  }
  return n*n-t;
 }
 int cost(){
   Row *a=tmp[0],*b=tmp[1];
   for(int i=0;i<n;i++)a[i]=join4(singleton,e[i])|singleton[i];
   int t=n*(n-1)+n*(n-5);
   for(int k=2;k<=8;k++){
    int z=layer(a,b);
    t+=z;
    if(k>=4 && !z)return t/2;
    swap(a,b);
   }
   return t/2+100000;
 }
 int exact(){
   int t=0;
   for(int i=0;i<n;i++){
    int q[C],d[C]={};q[0]=i;d[i]=1;
    int len=1;
    for(int a=0;a<len;a++){
     int v=q[a];t+=d[v]-1;
     for(int w:e[v])if(!d[w])q[len++]=w,d[w]=1+d[v];
    }
    assert(len==n);
   }
   return t/2;
 }
 // Select two edges (a,b),(c,d). Replace by (a,d),(c,b).
 struct Move{int *a,*b,*c,*d;void make(){swap(*a,*c);swap(*b,*d);}};
 Move move(int local=0){
  for(;;){
   int i=ran(n),j=ran(4),u=e[i][j];
   int m=ran(n),r=ran(4);
   if(local){
    m=e[i][ran(4)];
    if(local>=2)m=e[m][ran(4)];
    if(local>=3)m=e[m][ran(4)];
   }
   int v=e[m][r];
   if(i==m||u==m||v==u||v==i||adjacent(i,v)||adjacent(m,u))continue;
   return {&e[i][j],&e[u][at(u,i)],&e[m][r],&e[v][at(v,m)]};
  }
 }
 void save(){
  assert(valid() && exact()==cost() && cost()<=lim(n));
  for(int i=0;i<n;i++){
    cout<<n<<','<<i;
    for(int u:e[i])cout<<','<<u;
    cout<<'\n';
  }
 }
};
Graph anneal(Graph g, int steps, double t0=9,double t1=1.2,int stop=0){
  int c=g.cost();int best=c;
  Graph winner=g;
  double t=t0,decay=pow(t1/t,1./steps);
  for(int i=0;i<steps&&best>stop;i++,t*=decay){
    auto r=g.move(ran(6)%4);r.make();
    int f=g.cost();
    if(f<=c||rnd()<exp((c-f)/t)){
      c=f;
      if(c<best){
        best=c;winner=g;
      }
    }else r.make();
  }
  return winner;
}

int main(){
 start();
 cout<<"n,vertex,neighbor0,neighbor1,neighbor2,neighbor3\n";
 for(int n=101;n<=240;n++){
  seed=n==217 ? 36143*n+1224 : 36143*n+351;
  int goal=lim(n),best=1000000000;
  Graph g;
  g.init(n);
  for(int i=0;i<16*n;i++)g.move().make();
  for(int trial=0;trial<16;trial++){
   int duration=(n>=232 || (n<=180&&n>=174))?360000:90000;
   if(trial>0)duration=320000+80000*trial;
   double t=trial==0?11.:((trial%4==0)?8.:4.);
   Graph v=anneal(g,duration,t,0.85,goal-(n==217?224:32));
   int w=v.cost();
   if(w<best){best=w;g=v;}
   if(best<=goal)break;
  }
  if(best>goal || g.exact()!=best || !g.valid())return 1;
  g.save();
 }
}
