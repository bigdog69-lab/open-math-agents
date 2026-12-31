// All free simply connected polyhexes or just the tree duals. C++17.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
constexpr int M=26, S=4*M+7, O=S*(S/2)+S/2;
constexpr int D[6]={1,S,S-1,-1,-S,1-S};
using Count=unsigned long long;
int cap;
bool tree;
int Q[6*M+5];
bool seen[S*S], in[S*S];
Count num[M+1][2*M+1]{}, fixedCount[M+1]{};
Count pericondensed[M+1][2*M+1]{};
int degree(int v){
    int k=0;
    for(int a:D) k+=in[v+a];
    return k;
}
void record(int h,int edges){
    int v=O, incoming=2, m=0;
    while(!in[v+D[incoming]]) --incoming;
    const int start=incoming;
    int w[4*M+1],pr[4*M+1]={0};
    do{
        int g=1;
        while(!in[v+D[(incoming+g)%6]]) ++g;
        assert(g>=2 && g<=6 && m<2*h);
        w[m++]=g-3;
        const int s=(incoming+g)%6;
        v+=D[s];
        incoming=(s+3)%6;
    }while(v!=O || incoming!=start);
    assert(m==2*h-2-(edges-h+1));
    for(int i=0;i<m;++i) w[i+m]=w[i];
    for(int i=0;i<2*m;++i)pr[i+1]=pr[i]+w[i];
    assert(pr[m]==6);
    int k=0;
    for(;k<m;++k){
        int i=0;
        while(i<m && pr[i+k+1]>=pr[i])++i;
        if(i==m)break;
    }
    assert(k<m);
    // A directed start at a concave vertex determines the boundary.
    int sym=0;
    for(int j=0;j<m;++j) if(w[j]==w[0]){
        int i=1;
        while(i<m && w[i]==w[j+i])++i;
        sym+=(i==m);
        i=1;
        while(i<m && w[i]==w[j+m-i])++i;
        sym+=(i==m);
    }
    assert(sym && 12%sym==0);
    ++fixedCount[h]; num[h][k]+=sym;
    if(edges>h-1) pericondensed[h][k]+=sym;
}
void grow(int lo,int hi,int h,int e,int holes){
    if(h>=2 && holes==0)record(h,e);
    if(h==cap)return;
    for(int i=lo;i<hi;++i){
        int v=Q[i], deg=degree(v), b=0, k=hi;
        if(tree && deg!=1)continue;
        for(int j=0;j<6;++j) b+=in[v+D[j]]&&in[v+D[(j+1)%6]];
        int t=holes+deg-b-1;
        if(t>cap-h-1)continue;
        assert(t>=0);
        in[v]=true;
        if(h+1<cap)for(int a:D){
            int u=v+a;
            if(u>O && !seen[u]){ Q[k++]=u; seen[u]=true; }
        }
        grow(i+1,k,h+1,e+deg,t);
        while(k>hi)seen[Q[--k]]=false;
        in[v]=false;
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    cap=atoi(argv[1]); tree=string(argv[2])=="tree";
    assert(2<=cap && cap<=M && (tree||string(argv[2])=="all"));
    seen[O]=in[O]=true;
    for(int i=0;i<3;i++) {Q[i]=O+D[i];seen[Q[i]]=true;}
    grow(0,3,1,0,0);
    for(int h=2;h<=cap;++h){
        Count n=0;
        int last=-1;
        for(int k=0;k<2*h;++k){
            n+=num[h][k];
            if(num[h][k])last=k;
        }
        cout<<h<<" "<<fixedCount[h]<<" "<<n/12<<" "<<last<<" "<<pericondensed[h][last]/12;
        for(int k=0;k<=last;++k){
            assert(num[h][k]%12==0 && pericondensed[h][k]%12==0);
            cout<<" "<<num[h][k]/12;
        }
        cout<<endl;
    }
}
