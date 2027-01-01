#include "reroute.hpp"
#include <string>
#include <iomanip>
using namespace graph;
void reg(char id,int n,int k,int i,const Graph&g){
    Result r=effect(g);
    cout<<id<<" "<<n<<" "<<k<<" "<<i<<" "<<g.size()<<" "<<r.diam<<" "<<r.loss<<" "<<r.detours<<" "<<r.maxDetour<<" "<<r.delta()<<"\n";
    if(g.size()<=130 || abs(r.delta())<=5)assert(naive(g,-1)-naive(g,0)==r.delta());
}
// The four arcs per vertex and, optionally, the hub form two orbits.
Graph expand(const Graph&g,string pat,int hub){
    int n=g.size();
    bool simple=pat.empty();
    if(simple)assert(!hub);
    Graph h((4+hub)*n);
    for(int i=0;i<n;++i){
        int a=simple?0:pat[i]-'0';
        for(int j=0;j<4;++j){
            int v=g[i].nb[j];
            if(v>i){
                int l=find(g[v].begin(),g[v].end(),i)-g[v].begin();
                assert(l<4);h.edge(4*i+j,4*v+l);
            }
            for(int w=0;w<j;++w)if((j^w)!=a)h.edge(4*i+j,4*i+w);
            if(hub)h.edge(4*i+j,4*n+i);
        }
    }
    return h;
}
void wheel(int n,int k,int i,const Graph&g){
    vector<Int> a,b;
    auto u=effect(g,0,&a),v=effect(g,4*n,&b);
    // Each two-edge detour through the hub can also go around the square.
    assert(accumulate(a.begin()+4*n,a.end(),0LL)==0);
    assert(accumulate(b.begin()+4*n,b.end(),0LL)==0);
    Int e=u.detours*4+v.detours;
    assert(e%8==0);
    Int val=u.loss-e/8;
    cout<<"W"<<" "<<n<<" "<<k<<" "<<i<<" "<<g.size()<<" "<<u.diam<<" "<<u.loss<<" "<<e/4<<" "<<u.maxDetour<<" "<<val<<" "<<v.loss<<" "<<v.diam<<"\n";
    if(g.size()<=100 || abs(val)<=2)assert(naive(g,-1)-naive(g,0)==val);
    if(val==0){
        assert(n==480&&k==150&&i==3);
        assert(naive(g,-1)==32823120&&naive(g,4*n)==32795513);
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n,k,z;
    while(cin>>n>>k>>z){
        Graph g(n);
        for(int i=0;i<2*n;++i){int a,b;cin>>a>>b;g.edge(a,b);}
        for(Row& r:g){assert(r.deg==4);sort(r.begin(),r.end());}
        reg('G',n,k,0,g);
        reg('K',n,k,0,expand(g,"",0));
        for(int i=1;i<=z;++i){
            string x;cin>>x;assert((int)x.size()==n);
            reg('C',n,k,i,expand(g,x,0));
            wheel(n,k,i,expand(g,x,1));
        }
        if(k==1)cout.flush();
    }
}
