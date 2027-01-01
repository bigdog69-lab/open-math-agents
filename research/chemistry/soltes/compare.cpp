#include "reroute.hpp"
#include <random>
using namespace graph;
int main(){
    mt19937 rng(81791);
    for(int n=3;n<=48;++n){
        Graph g(n);for(int i=0;i<n;i++)g.edge(i,(i+1)%n);
        for(int i=0;i<3;++i){
            Int W=naive(g,-1);
            Int sum=0,agg=0;
            vector<Int> counts(n),row(n);
            for(int v=0;v<n;++v){
                auto a=effect(g,v,&row);
                for(int h=0;h<n;h++)counts[h]+=row[h];
                Int delta=W-naive(g,v);
                if(i==0)assert(a.delta()==delta);
                sum+=delta;
                agg+=a.twice();
            }
            assert(agg==2*sum);
            for(int u=0;u<n;u++){
                auto a=effect(g,u);
                assert(2*(W-naive(g,u))==2*a.loss-counts[u]);
            }
            if(i==0)assert((W==naive(g,0))==(n==11));
            if(n>=9)for(int t=0;t<n/2;++t){
                int u=rng()%n,v=rng()%n;
                if(u!=v && g[u].deg<8 && g[v].deg<8&&find(g[u].begin(),g[u].end(),v)==g[u].end())g.edge(u,v);
            }
        }
    }
    cout<<"PASS 138 cycle and chord tests, every deletion."<<endl;
}
