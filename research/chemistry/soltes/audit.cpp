// Check the diameter-four argument with direct BFS after every deletion.
// Reads simple biconnected graph6 records (4..32 vertices, degrees 3 or 4).
// Neither reroute.hpp nor its orbit shortcuts are used in this check.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
using Set=uint32_t;
using Z=long long;
constexpr int K=32;
Set bit(int u){return Set(1)<<u;}
int count(Set a){return __builtin_popcount(a);}
int first(Set a){assert(a);return __builtin_ctz(a);}
#define EACH(x,S) for(Set bits_##x=(S), x=0; bits_##x && ((x=first(bits_##x)),true); bits_##x&=bits_##x-1)
struct Check{
    int n,e[K],q[K],D[K+1][K][K];
    Set g[K];
    Z W[K+1],credits[K][K];
    static constexpr int scale=36; // |U| <= 3, and 2q is integral
    Z graphs=0, four=0, strong=0, paid=0, tied=0, nonzero=0;
    int hi2=0,hi3=0,hi4=0;
    int d(int a,int b,int x=K)const{return D[x][a][b];}
    int diff(int a,int b,int x)const{return d(a,b,x)-d(a,b);}
    Set layer(int x,int i)const{
        Set z=0;for(int y=0;y<n;y++)if(d(x,y)==i)z|=bit(y);
        return z;
    }
    Set next(int x,int s)const{return g[s]&layer(x,2);}
    Set mandatory(int a,int b)const{
        Set z=0;
        for(int x=0;x<n;x++)if(x!=a&&x!=b&&diff(a,b,x)>0)z|=bit(x);
        return z;
    }
    void paths(int x){
        W[x]=0;
        for(int a=0;a<n;a++)if(a!=x){
            auto& row=D[x][a];fill(row,row+n,-1);
            Set reach=bit(a), seen=reach|(x==K?0:bit(x));
            for(int l=0;reach;l++){
                Set up=0;
                EACH(u,reach){row[u]=l;W[x]+=l;up|=g[u];}
                reach=up&~seen;seen|=reach;
            }
            assert(count(seen)==n);
        }
        assert(W[x]%2==0); W[x]/=2;
    }
    void give(int a,int b,int v){
        assert(a!=b&&d(a,b)==4&&v>0);if(a>b)swap(a,b);
        credits[a][b]+=v;
    }
    void triples(int x,int s,int z){
        assert(d(s,x)==1&&d(z,x)==2&&d(s,z)==3);
        int bill=q[x]*diff(s,z,x)-3*q[s];
        if(bill<=0)return;
        assert(bill<=12&&d(s,z,x)>=6);
        assert(count(g[x]&g[z])==1);
        Set u=next(x,s);assert(u&&scale%count(u)==0);
        EACH(w,u){assert(d(w,z,x)>=5);give(w,z,bill*scale/count(u));}
        hi3=max(hi3,bill);paid++;
    }
    void small(int a,int b){
        const int l=d(a,b);
        Set m=mandatory(a,b);int k=count(m);assert(k<l);
        int budget=l*(q[a]+q[b]),cost=0;
        EACH(x,m)cost+=q[x]*diff(a,b,x);
        if(l==2&&cost>budget){
            int x=first(m),bill=cost-budget;
            assert(bill<=16&&d(a,b,x)>=6);
            if(d(a,b,x)==6)assert(bill<=8);
            Set u=next(x,a),v=next(x,b);assert(u&&v&&!(u&v));
            int r=count(u)*count(v);assert(scale%r==0);
            EACH(w,u)EACH(z,v)give(w,z,bill*scale/r);
            hi2=max(hi2,bill);paid++;
        }
        if(l==3){
            if(k<2)assert(cost<=budget);
            else{
                assert(count(m&g[a])==1&&count(m&g[b])==1);
                triples(first(m&g[a]),a,b);triples(first(m&g[b]),b,a);
            }
        }
    }
    void far(int w,int z){
        Set m=mandatory(w,z);int cost=0;
        const Set centers=layer(w,2)&layer(z,2);
        assert(centers);
        EACH(x,m){
            cost+=q[x]*diff(w,z,x);
            if(!(bit(x)&centers))assert(diff(w,z,x)==1);
        }
        if(count(centers)>1&&credits[w][z]){
            assert(cost==0);tied++;
        }
        if(count(centers)==1){
            int x=first(centers);assert(m&bit(x));
            bool marked=layer(x,3)&(g[w]|g[z]);
            if(marked)assert(d(w,z,x)<=5);
            else assert(q[x]*diff(w,z,x)<=24);
            for(int y:{w,z}){
                Set pa=g[x]&g[y];assert(pa);
                int h=0;
                EACH(s,pa){
                    assert(next(x,s));
                    h+=count(next(x,s))==1;
                }
                assert(h<=1);
                if(!marked)assert(!h&&count(pa)<=2);
            }
        }
        assert(credits[w][z]<=scale*(64-cost));
        hi4=max(hi4,cost);
    }
    void read(const string& s){
        n=s.at(0)-63;assert(n>=4&&n<=K);
        assert(int(s.size())==1+(n*(n-1)/2+5)/6);
        fill(g,g+n,0U);
        int i=0;
        for(int v=1;v<n;v++)for(int u=0;u<v;u++,i++){
            int c=s.at(1+i/6)-63;assert(0<=c&&c<64);
            if((c>>(5-i%6))&1){g[u]|=bit(v);g[v]|=bit(u);}
        }
        for(int x=0;x<n;x++)assert(count(g[x])>=3&&count(g[x])<=4);
    }
    void run(const string& s){
        read(s);graphs++; paths(K);
        int rad=K,diam=0,mindeg=4;bool clean=true;
        for(int x=0;x<n;x++){
            int h=0;
            for(int v=0;v<n;v++)if(v!=x){
                h=max(h,d(x,v));
                if(!(g[x]&~g[v])||!((g[x]|bit(x))&~(g[v]|bit(v))))clean=false;
            }
            e[x]=h; q[x]=h==2?3:2*h;
            rad=min(rad,h);diam=max(diam,h);
            mindeg=min(mindeg,count(g[x]));
            fill(credits[x],credits[x]+n,0);
        }
        if(diam>4)return;
        Z best=-1,total=0,edgeSum=0;
        for(int x=0;x<n;x++){
            paths(x);best=max(best,W[K]-W[x]);total+=q[x]*(W[K]-W[x]);edgeSum+=q[x]*count(g[x]);
        }
        assert(best>=mindeg);
        if(diam!=4)return;
        four++;
        if(!clean)return;
        strong++;assert(rad>=2);assert(total>=edgeSum);
        Z old=paid;
        for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(d(a,b)<4)small(a,b);
        for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(d(a,b)==4)far(b,a);
        if(old!=paid)nonzero++;
    }
    void report(){
        cout<<"graphs "<<graphs<<" D4 "<<four<<" without inclusions "<<strong
            <<" paying graphs "<<nonzero<<" transfers "<<paid<<" tied recipients "<<tied
            <<" maxima in half-units "<<hi2<<" "<<hi3<<" "<<hi4<<"\n";
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Check c;string s;
    while(getline(cin,s))c.run(s);
    assert(c.graphs>0);c.report();return 0;
}
