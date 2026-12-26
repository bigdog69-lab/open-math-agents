// Search for finite proofs of the two spherical code exclusions.
// Success has to be checked by the standalone replay program.
#include <fstream>
#include "angles.hpp"
using namespace std;
using namespace caps;
const int M=12,TURN=turn;
using I=array<int,M>;
using D=array<I,M>;
long long survived=0, deep=0, rejected=0;
int n,mark;
vector<Band> bands;
vector<vector<int>> gap;
ofstream traceFile;
void emit(int x){
    require(0<=x && x<=255);
    traceFile.put(static_cast<char>(x));
}

// Find a cycle in the graph of inequalities which would force
// a positive increase in longitude on returning to the same vertex.
void reject(const I &a,int k){
    I v{},prev{};
    prev.fill(-1);
    int last=-1;
    for(int t=0;t<k;t++){
        last=-1;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){
            int gain=gap[a[i]][a[j]]-(i>j?TURN:0);
            if(v[i]+gain>v[j]){
                v[j]=v[i]+gain;
                last=j;
                prev[j]=i;
            }
        }
        require(last>=0);
    }
    int z=last;
    for(int i=0;i<k;i++){
        z=prev[z];
        require(z>=0);
    }
    int x=z,len=0,sum=0;
    I cycle{};
    do{
        require(len<k);
        cycle[len++]=x;
        int y=prev[x];require(y>=0);
        sum+=gap[a[y]][a[x]]-(y>x?TURN:0);
        x=y;
    }while(x!=z);
    require(sum>0);
    emit(32+len);
    while(len)emit(cycle[--len]);
    rejected++;
}

// A lexicographically least dihedral representative cannot have a smaller
// image already witnessed within a prefix of its first-level labels.
bool canon(const I&a,int k,bool final){
    for(int i=0;i<k;i++)if(a[i]==a[0])for(int dir:{-1,1}){
       if(i==0&&dir==1)continue;
       for(int j=1;j<k;j++){
         int z=i+dir*j;
         if(z<0||z>=k){
           if(!final)break;
           z=(z+k)%k;
         }
         if(a[z]==a[j])continue;
         if(a[z]<a[j])return false;
         break;
       }
    }
    return true;
}
// All-pairs maximum path matrix in the linear indexing (subtract 360 on descending edges).
bool append(const I &a,D &d,int k,int b) {
    I col{},row{};
    for(int i=0;i<k;i++){
       int t=gap[a[i]][b];
       if(t>TURN/2)return false;
       col[i]=t;row[i]=t-TURN;
    }
    for(int i=0;i<k;i++)for(int j=0;j<k;j++){
       row[j]=max(row[j],row[i]+d[i][j]);
       col[i]=max(col[i],d[i][j]+col[j]);
    }
    for(int i=0;i<k;i++)if(col[i]+row[i]>0)return false;
    for(int i=0;i<k;i++){
       for(int j=0;j<k;j++)d[i][j]=max(d[i][j],col[i]+row[j]);
       d[k][i]=row[i];d[i][k]=col[i];
    }
    d[k][k]=0;
    return true;
}
// Bounds on all new paths to and from the point whose band changed.
struct Update{
    I row{},col{};
    int gain=0;
};
bool step(const I&a,const D&d,int x,int b,Update&z) {
   auto &r=z.row,&c=z.col;
   r=d[x];
   for(int i=0;i<n;i++)c[i]=d[i][x];
   bool any=false;
   for(int i=0;i<n;i++){
      if(i==x)continue;
      int t=gap[a[i]][b];
      int u=t-TURN*int(i<x);
      int v=t-TURN*int(i>x);
      if(u>r[i]){r[i]=u;any=true;}
      if(v>c[i]){c[i]=v;any=true;}
      if(r[i]+c[i]>0)return false;
   }
   if(!any)return true;
   for(int i=0;i<n;i++){
      if(i!=x&&r[i]>d[x][i]){
        for(int j=0;j<n;j++)r[j]=max(r[j],r[i]+d[i][j]);
      }
      if(i!=x&&c[i]>d[i][x]){
        for(int j=0;j<n;j++)c[j]=max(c[j],c[i]+d[j][i]);
      }
   }
   for(int i=0;i<n;i++)if(i!=x){
      int v=-r[i]-c[i];
      if(v<0)return false;
      z.gain+= -v-d[x][i]-d[i][x];
   }
   return true;
}
void fillmat(D&out,const D&d,const Update&z){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
       out[i][j]=max(d[i][j],z.col[i]+z.row[j]);
}
void refine(I a, D d){
    bool again=true;
    while(again){
       again=false;
       ++deep;
       int best=-1,score=-1;
       Update aa,bb;
       for(int i=0;i<n;i++){
           Band q=bands[a[i]];
           if(q.left<0)continue;
           Update za,zb;
           bool aok=step(a,d,i,q.left,za),bok=step(a,d,i,q.right,zb);
           if(!aok&&!bok){
              emit(i);
              a[i]=q.left;reject(a,n);
              a[i]=q.right;reject(a,n);
              return;
           }
           if(!aok||!bok){
              emit(i+(aok?16:0));
              a[i]=aok?q.right:q.left;reject(a,n);
              a[i]=aok?q.left:q.right;
              fillmat(d,d,aok?za:zb);
              again=true;break;
           }
           int weight=za.gain+zb.gain+min(za.gain,zb.gain)*4;
           if(weight>score||(weight==score&&q.b-q.a>bands[a[best]].b-bands[a[best]].a)){
              score=weight;best=i;aa=za;bb=zb;
           }
       }
       if(again)continue;
       if(best==-1)throw runtime_error("unresolved box");
       emit(best);
       Band q=bands[a[best]];
       D t{};
       fillmat(t,d,aa);a[best]=q.left;refine(a,t);
       fillmat(t,d,bb);a[best]=q.right;refine(a,t);
    }
}
void enumerate(I&a,const D&d,int pos,int m,int left){
   if(pos==n){
       ++survived;
       refine(a,d);
       return;
   }
   int first=pos?a[0]:0;
   for(int i=first;i<m;i++){
       if(i>=mark&&left<=0)continue;
       a[pos]=i;
       if(!canon(a,pos+1,pos+1==n))continue;
       D u=d;
       if(!append(a,u,pos,i)){reject(a,pos+1);continue;}
       emit(255);
       enumerate(a,u,pos+1,m,left-(i>=mark));
   }
}
int main(int argc,char**argv){
    if(argc!=3)throw runtime_error("pass case number and proof output path");
    auto p=example(atoi(argv[1]));n=p.n;mark=p.restricted;
    traceFile.exceptions(ios::badbit|ios::failbit);
    traceFile.open(argv[2],ios::binary);
    Angles al(p);bands.swap(al.bands);gap.swap(al.gap);
    I a{};D d{};
    enumerate(a,d,0,al.m,p.quota);
    traceFile.close();
    cout<<n<<" points, "<<survived<<" complete words refined, "<<deep<<" splits, "
        <<rejected<<" closing cycles. Proof written. Replay required."<<endl;
}
