// Deterministic stress test; biased sample, no statistical extrapolation.
#define main audit_input
#include "audit.cpp"
#undef main
#include <random>
#include <vector>
#include <numeric>
using namespace std;
bool biconnected(int n,Set* g){
    for(int x=0;x<n;x++){
        Set reach=bit(x?0:1),seen=reach|bit(x);
        while(reach){
            Set up=0;EACH(u,reach)up|=g[u];
            reach=up&~seen;seen|=reach;
        }
        if(count(seen)!=n)return false;
    }
    return true;
}
string graph6(int n,Set* g){
    string s(1+(n*(n-1)/2+5)/6,63);s[0]+=n;
    int i=0;
    for(int v=1;v<n;v++)for(int u=0;u<v;u++,i++)
        if(g[v]&bit(u))s[1+i/6]+=1<<(5-i%6);
    return s;
}
int main(int argc,char** argv){
    assert(argc==2);
    int aim=stoi(argv[1]);assert(aim>=1);
    mt19937 r(331428);
    Check c;
    int made=0;
    while(made<aim){
        int n=14+r()%16;
        int d3=2*(r()%(n/2+1));
        int a[4*K],len=0;
        for(int i=0;i<n;i++)for(int j=0;j<4-(i<d3);j++)a[len++]=i;
        Set g[K]={};bool ok=true;
        while(len){
            int j=r()%len;int u=a[j];a[j]=a[--len];
            j=r()%len;int v=a[j];a[j]=a[--len];
            if(u==v||(bit(u)&g[v])){ok=false;break;}
            g[u]|=bit(v);g[v]|=bit(u);
        }
        if(!ok||!biconnected(n,g))continue;
        int x=c.hi2,y=c.hi3,z=c.tied;
        string s=graph6(n,g);
        c.run(s);made++;
        if(c.hi2>x||c.hi3>y||(!z&&c.tied))cout<<made<<" "<<s<<" "<<c.hi2<<" "<<c.hi3<<" "<<(!!c.tied)<<endl;
    }
    c.report();
}
