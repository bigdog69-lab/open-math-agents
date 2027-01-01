#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
#include <stdexcept>
#include <tuple>
namespace graph {
using namespace std;
using Int=long long;
struct Row {
    int deg=0;
    int nb[12];
    int*begin(){return nb;}
    int*end(){return nb+deg;}
    const int*begin()const{return nb;}
    const int*end()const{return nb+deg;}
    void add(int y){assert(deg<12 && find(begin(),end(),y)==end());nb[deg++]=y;}
};
struct Graph : vector<Row>{
    Graph(int n):vector<Row>(n){}
    void edge(int i,int j){assert((unsigned)i<size()&&(unsigned)j<size()&&i!=j);(*this)[i].add(j);(*this)[j].add(i);}
};
struct Result{
    Int loss,detours;
    int diam,maxDetour;
    // total ordered change summed over deletions, with this source
    Int twice()const{return 2*loss-detours;}
    Int delta()const{assert(twice()%2==0);return twice()/2;}
};
inline Int naive(const Graph& g,int skip){
    int n=g.size(); vector<int>d(n),q(n);Int sum=0;
    for(int s=0;s<n;s++)if(s!=skip){
        fill(d.begin(),d.end(),-1);int len=1;d[s]=0;q[0]=s;
        for(int i=0;i<len;i++){
            int u=q[i];
            for(int v:g[u])if(d[v]<0 && v!=skip){q[len++]=v;sum+=(d[v]=1+d[u]);}
        }
        assert(len==n-(skip>=0));
    }
    assert(sum%2==0);return sum/2;
}
inline Result effect(const Graph& g,int source=0,vector<Int>*by=nullptr){
    const int n=g.size(),inf=n+5;
    if(by)by->assign(n,0);
    vector<int>d(n,-1),ord(n),count(n),work(n),extra(n);
    int last=1;ord[0]=source;d[source]=0;
    for(int i=0;i<last;++i){
        int u=ord[i];
        for(int v:g[u]){
            if(d[v]==-1){ord[last++]=v;d[v]=d[u]+1;}
            if(d[v]==1+d[u])count[v]++;
        }
    }
    assert(last==n);
    Result out{accumulate(d.begin(),d.end(),0LL),0,d[ord[n-1]],0};
    // A deletion acts only on the vertices for which all shortest
    // paths from source visit the removed vertex. The BFS layer DAG
    // propagates the condition by decrementing surviving parent counts.
    vector<vector<int>> bins(4);
    for(int h=1;h<n;++h){
        int root=ord[h]; Int old=out.detours;
        int hi=1;work[0]=root;extra[root]=inf;
        for(int j=0;j<hi;++j){
            int u=work[j];
            for(int v:g[u])if(d[v]==d[u]+1){
                if(!--count[v]){work[hi++]=v;extra[v]=inf;}
            }
        }
        for(int j=0;j<hi;++j){
            int u=work[j];
            for(int v:g[u])if(d[v]==d[u]+1)++count[v];
        }
        if(hi>1){
            // Entries into the affected set from unaffected vertices
            // have nonnegative reduced cost 1+d[u]-d[v], at most two.
            for(int j=1;j<hi;++j){
                int u=work[j],r=inf;
                for(int v:g[u])if(extra[v]==0)r=min(r,1+d[v]-d[u]);
                if(r<inf){assert(r==1||r==2);extra[u]=r;bins[r].push_back(u);}
            }
            int done=1,high=2;
            for(int i=1;i<=high;++i){
                if(i>=(int)bins.size())bins.resize(i+1);
                for(int z=0;z<(int)bins[i].size();++z){
                    int u=bins[i][z];
                    if(extra[u]!=i)continue;
                    out.detours+=i;done++;out.maxDetour=max(out.maxDetour,i);
                    for(int v:g[u])if(v!=root){
                        int c=i+1+d[u]-d[v];
                        if(extra[v]>c){
                            if(c>=(int)bins.size())bins.resize(c+3);
                            extra[v]=c;high=max(high,c);bins[c].push_back(v);
                        }
                    }
                }
                bins[i].clear();
            }
            assert(done==hi);
        }
        if(by)(*by)[root]=out.detours-old;
        for(int j=0;j<hi;++j)extra[work[j]]=0;
    }
    return out;
}
}
