// Seeded search for comparison graphs. Vertex relabelling by a cyclic action.
#include <bits/stdc++.h>
using namespace std;
using Z=__uint128_t;
static constexpr int B=128;
static int n,k,b,rot[B][B],odd;
mt19937_64 rng;
unsigned pick(unsigned h) {return (Z(rng())*h)>>64;}
double unit(){return double(rng()>>12)*0x1p-52;}
using A=array<int,3>;
struct E {int i,j;};
struct Graph {
 A adj[B];
 int deg[B];
 E edge[2*B];
 int m;
 bool has(int x,int y) const {
   for(int i=0;i<deg[x];i++)if(adj[x][i]==y)return true;
   return false;
 }
 void put(int x,int y){
   adj[x][deg[x]++]=y;
   adj[y][deg[y]++]=x;
 }
 void remove(int x,int y){
   for(int i=0;i<deg[x];i++)if(adj[x][i]==y){adj[x][i]=adj[x][--deg[x]];return;}
   abort();
 }
 bool ok(int x,int y) const {
    return x!=y && (k%2||rot[k/2][x]!=y) && !has(x,y);
 }
 void add(int x,int y){
    for(int t=0;t<k;t++)put(rot[t][x],rot[t][y]);
 }
 void drop(int x,int y){
    for(int t=0;t<k;t++){
       remove(rot[t][x],rot[t][y]);
       remove(rot[t][y],rot[t][x]);
    }
 }
 bool init(){
    vector<int>stub;
    for(int rep=0;rep<1024;rep++){
       stub.clear();
       fill(deg,deg+n,0);
       m=0;
       for(int i=0;i<b;i++){
          if(i<odd)for(int t=0;t<k/2;t++)put(k*i+t,k*i+t+k/2);
          for(int j=(i<odd);j<3;j++)stub.push_back(k*i);
       }
       if(stub.size()%2)abort();
       shuffle(stub.begin(),stub.end(),rng);
       bool good=true;
       for(int i=0;i<int(stub.size());i+=2){
          int a=stub[i],c=stub[i+1]+pick(k);
          if(!ok(a,c)){good=false;break;}
          add(a,c);edge[m++]={a,c};
       }
       if(good)return true;
    }
    return false;
 }
 template<class T> int calc(int alpha=1,int beta=1, bool all=false) const {
    T p[B],q[B],r[B];
    for(int i=0;i<n;i++)p[i]=(T(1)<<i)|(T(1)<<adj[i][0])|(T(1)<<adj[i][1])|(T(1)<<adj[i][2]);
    auto step=[&](T*s,T*t,int by) {
       for(int i=0;i<n;i+=by)t[i]=s[adj[i][0]]|s[adj[i][1]]|s[adj[i][2]];
    };
    auto pc=[](T x) {if constexpr(sizeof(T)==8)return __builtin_popcountll(x);
       else return __builtin_popcountll(x)+__builtin_popcountll(x>>64);};
    step(p,q,1);step(q,r,1);step(r,p,1);
    int v=0;
    for(int i=0;i<n;i+=k)v+=alpha*(10-pc(q[i])+22-pc(r[i])+46-pc(p[i]));
    step(p,q,all?1:k);
    int rem=0;
    for(int i=0;i<n;i+=k)rem+=n-pc(q[i]);
    v+=beta*rem;
    if(all && rem){
       T *s=q,*d=p;
       for(int h=6;h<=n&&rem;h++){
          step(s,d,1);
          int f=0;
          for(int i=0;i<n;i+=k)f+=n-pc(d[i]);
          if(f==rem)return 1<<25;
          v+=f;
          rem=f;
          swap(s,d);
       }
    }
    return v*k;
 }
 int score(int a=1,int c=1,bool all=false)const {
    return n<=64 ? calc<uint64_t>(a,c,all) : calc<Z>(a,c,all);
 }
 int mutate(int old,double temp,int alpha,int beta){
    int u=pick(m),v=pick(m);
    auto [i,j]=edge[u];auto [x,y]=edge[v];
    if(k>1&&(u==v||pick(8)==0)){
      int z=rot[pick(k-1)+1][j];
      if(!ok(i,z))return old;
      drop(i,j);add(i,z);
      int s=score(alpha,beta);
      if(s<=old||unit()<exp((old-s)/temp)){
        edge[u]={i,z};return s;
      }
      drop(i,z);add(i,j);return old;
    }
    if(u==v)return old;
    if(pick(2))swap(x,y);
    int h=pick(k);x=rot[h][x];y=rot[h][y];
    if(!ok(i,x)||!ok(j,y))return old;
    drop(i,j);drop(x,y);
    add(i,x);
    if(!ok(j,y)){
      drop(i,x);add(i,j);add(x,y);return old;
    }
    add(j,y);
    int s=score(alpha,beta);
    if(s<=old||unit()<exp((old-s)/temp)){
       edge[u]={i,x};edge[v]={j,y};return s;
    }
    drop(i,x);drop(j,y);add(i,j);add(x,y);return old;
 }
 void writeout(const string& name) const {
    ofstream f(name);
    for(int i=0;i<n;i++){
       if(deg[i]!=3)abort();
       f<<adj[i][0]<<" "<<adj[i][1]<<" "<<adj[i][2]<<"\n";
    }
 }
};
int main(int argc,char**argv){
 // N, lifts list (comma separated), reps, steps, seed, basename
 assert(argc==7);n=atoi(argv[1]);assert(n<128&&n%2==0);
 stringstream s(argv[2]);vector<int> ks;string piece;
 while(getline(s,piece,','))ks.push_back(stoi(piece));
 int reps=atoi(argv[3]),steps=atoi(argv[4]),best=1<<21; rng.seed(atoi(argv[5]));
 for(int r=0;r<reps;r++){
    k=ks[r%ks.size()];assert(n%k==0&&k>0);b=n/k;
    for(int t=0;t<k;t++)for(int i=0;i<n;i++)rot[t][i]=i/k*k+(i+t)%k;
    odd=k%2?0:2*pick(b/2+1)+(b%2);
    if(k%2==0&&pick(3)!=0)odd=b%2+2*pick(min(3,b/2+1));
    Graph g;
    if(!g.init())continue;
    int alpha=1,beta=1;
    if(r%7==1)alpha=2;
    if(r%7==3)beta=2;
    if(r%7==5)alpha=3;
    if(r%7==6)beta=3;
    int old=g.score(alpha,beta);
    double temp=12*k;
    for(int step=0;step<steps;step++){
       if(step%250==0){
           if(step>=steps/2 && (alpha!=1||beta!=1)){
              alpha=1;beta=1;old=g.score();
           }
           temp=k*(alpha+beta)*6.0*exp(-3.4*step/steps);
       }
       int neu=g.mutate(old,temp,alpha,beta);
       if(neu!=old&&neu<best*max(alpha,beta)){
          int t=g.score(1,1,true);
          if(t<best){
            best=t; g.writeout(argv[6]);
            cout<<"n="<<n<<" k="<<k<<" odd="<<odd<<" rep="<<r<<" move="<<step<<" excess="<<t/2<<" W="<<(n*(5*n-83)+t)/2<<" seconds="<<double(clock())/CLOCKS_PER_SEC<<endl;
          }
       }
       old=neu;
    }
 }
 cerr<<"Finished "<<n<<" best "<<best/2<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
}

