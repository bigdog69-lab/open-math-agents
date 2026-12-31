// Exact graph checks for the short balanced cycles. C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error This verifier requires assertions
#endif
using namespace std;
using I=int64_t;
constexpr int M=512;
int labels[M][M]{};
int nr=0;

struct Fullerene {
    int n;
    int seen[M]{},degree[M]{},adj[M][3],d[M],queue[M];
    void join(int v,int u) {
        assert(0<=u && u<v);
        for(int x=0;x<degree[v];x++)assert(adj[v][x]!=u);
        assert(degree[v]<3 && degree[u]<3);
        adj[v][degree[v]++]=u;
        adj[u][degree[u]++]=v;
    }
    void side(int v,int a,int b) {
        assert(0<=a && a<b && b<M);
        int& z=labels[a][b];
        if(z>0) {
            join(v,z-1);
            z=-nr;
        } else {
            assert(z!=-nr);
            z=v+1;
        }
    }
    I read(int expected){
        ++nr;
        cin>>n;
        assert(cin && n==expected && n>0 && n<M && n%2==0);
        for(int i=0;i<n;i++){
            array<int,3> x;
            cin>>x[0]>>x[1]>>x[2];
            assert(cin);
            sort(x.begin(),x.end());
            side(i,x[0],x[1]);
            side(i,x[1],x[2]);
            side(i,x[0],x[2]);
            for(auto y:x)seen[y]++;
        }
        assert(count(seen,seen+M,5)==12);
        assert(count(seen,seen+M,6)==n/2-10);
        for(int i=0;i<n;i++)assert(degree[i]==3);
        // Sum shortest path lengths once per unordered pair.
        I W=0;
        for(int i=0;i<n;i++){
            fill(d,d+n,-1);
            queue[0]=i;
            d[i]=0;
            int hi=1;
            for(int j=0;j<hi;j++){
                int a=queue[j];
                for(int b:adj[a])if(d[b]<0){
                    d[b]=d[a]+1;
                    queue[hi++]=b;
                }
            }
            assert(hi==n);
            for(int j=i+1;j<n;j++)W+=d[j];
        }
        return W;
    }
};

int main(int argc,char**argv){
    assert(argc==1 || argc==2);
    ofstream detail;
    if(argc==2){detail.open(argv[1]);assert(detail);}
    map<pair<I,I>,int> amounts;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int p=0,q=0,m=0,g=0,t=0,lo=0,hi=0,E=0,K=0,threshold=0,num=0;
    int i0=0,families=0,groups=0;
    array<I,3> minimum{};
    set<pair<int,int>> family;
    set<array<int,4>> used;
    auto finish=[&](){
        if(!m)return;
        assert(int(used.size())==num*num*m);
        if(argc==2){
            for(auto [key,count]:amounts){
                detail<<p<<" "<<q<<" "<<key.first<<" "<<key.second<<" "<<count<<'\n';
            }
            amounts.clear();
        }
        groups+=int(used.size());
        cout<<"p q "<<p<<" "<<q<<", caps "<<num<<", sizes "<<lo<<" "<<hi;
        cout<<", threshold "<<threshold<<", groups "<<used.size()<<", graphs "<<nr-i0;
        if(num)cout<<", minima "<<minimum[0]<<" "<<minimum[1]<<" "<<minimum[2];
        cout<<endl;
    };
    for(;;){
        int mode=0;
        cin>>mode;
        assert(cin);
        if(mode!=2)finish();
        if(mode==-1)break;
        if(mode==1){
            cin>>p>>q>>num>>lo>>hi>>E>>K>>threshold;
            m=p+q;
            assert(cin && 0<=p && p<=q && m>=3 && m<=7);
            assert(family.emplace(p,q).second);
            families++;
            g=gcd(p,q);
            t=m/g;
            assert(0<=num && num<=100 && (num==0 || m>=5));
            assert(0<=lo && lo<=hi && hi<=29);
            assert(E==((m+3)/4+2)*t && K==(m-1)*(q/g)+t);
            assert(threshold==2+(K-1+t-1)/t);
            used.clear();
            i0=nr;
            minimum.fill(10000000000LL);
            continue;
        }
        assert(mode==2 && m>=5);
        int a,b,i,j,r,w,x,y,start,end,cut;
        cin>>a>>b>>i>>j>>r>>w>>x>>y>>start>>end>>cut;
        assert(cin && a==p && b==q && 0<=i && i<num && 0<=j && j<num);
        assert(x>=lo && x<=hi && y>=lo && y<=hi);
        assert(0<=r && r<t && 0<=w && w<g && used.insert({i,j,r,w}).second);
        assert(cut==threshold && end==max(start,cut)+5 && start>=-4 && end<100);
        int bound=m==5?50:170;
        vector<I> delta;
        for(int l=start;l<=end;l++){
            int L=2*E+r+l*t;
            assert(L>=2*t+1);
            I n=2*g*L+x+y;
            assert(n>=bound && (l>start || n-2*m<bound));
            Fullerene F;
            I W=F.read(int(n));
            amounts[{n,W}]++;
            I val=n*n*n+1175*n-20100-30*W;
            if(m==5)assert(val==0);
            else assert(val>0);
            delta.push_back(val);
        }
        // The third forward difference is fixed by the leading term
        // proved in the note. Check the first three Newton coefficients
        // and all three available evaluations of this third difference.
        int v=max(0,cut-start);
        for(int depth=0;depth<3;depth++){
            assert(delta[v]>=0);
            minimum[depth]=min(minimum[depth],delta[v]);
            for(size_t z=0;z+1<delta.size();z++)delta[z]=delta[z+1]-delta[z];
            delta.pop_back();
        }
        assert(int(delta.size())==v+3);
        for(int z=v;z<v+3;z++)assert(delta[z]==48*m*m*(m-5));
    }
    for(int k=3;k<=7;k++)for(int a=0;a<=k/2;a++)assert(family.count({a,k-a})==1);
    if(argc==2){detail.close();assert(detail);}
    char extra;
    assert(!(cin>>extra) && cin.eof());
    cout<<"PASS "<<families<<" rim types, "<<groups<<" sequences, "<<nr<<" graph evaluations."<<endl;
}
