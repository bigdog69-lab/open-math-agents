// A finite comparison for the possible shortest balanced dual cycles.
// The hypotheses for the extension by third differences are proved in the text.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions are required
#endif
using namespace std;
using I=int64_t;
using Bits=uint64_t;
using Triangle=array<int,3>;
using Cap=vector<Triangle>;
constexpr int M=640;
int partner[M][M];
I graphs=0,ordinary_tests=0;
int smallest=M,largest=0;
struct Graph {
    int n,filled,tag;
    int seen[M],degree[M];
    array<int,3> G[M];
    void init(int v){
        n=v;
        assert(n<M && n>0 && n%2==0);
        fill(seen,seen+n,0);
        fill(degree,degree+n,0);
        tag=++graphs;
        assert(graphs>0 && graphs<100000000);
        filled=0;
    }
    void attach(int x,int y){
        if(x>y)swap(x,y);
        assert(0<=x && x<y && y<n);
        int& v=partner[x][y];
        if(v>0){
            int z=v-1;
            assert(0<=z && z<filled && degree[z]<3 && degree[filled]<3);
            G[z][degree[z]++]=filled;
            G[filled][degree[filled]++]=z;
            v=-tag;
        }else{
            assert(v!=-tag);
            v=filled+1;
        }
    }
    void face(int a,int b,int c){
        assert(filled<n);
        attach(a,b);attach(b,c);attach(c,a);
        seen[a]++;seen[b]++;seen[c]++;
        filled++;
    }
    void verify()const{
        assert(filled==n);
        assert(count(seen,seen+n,5)==12 && count(seen,seen+n,6)==n/2-10);
        for(int i=0;i<n;i++){
            assert(degree[i]==3);
            auto [a,b,c]=G[i];
            assert(a!=b && b!=c && a!=c);
        }
    }
    I distance_sum() const{
        // After r updates the i-th row holds sources within distance r
        // of i, for one group of at most 64 sources. Count every source
        // outside the ball once at each radius strictly below its distance.
        alignas(64) Bits u[M],v[M];
        I d=0;
        for(int lo=0;lo<n;lo+=64){
            int k=min(64,n-lo);
            fill(u,u+n,0);
            for(int s=0;s<k;s++)u[lo+s]=Bits(1)<<s;
            d+=k*(n-1);
            auto a=u,b=v;
            for(int r=1;;r++){
                assert(r<n);
                int cnt=0;
                for(int i=0;i<n;i++){
                    auto t=G[i];
                    Bits y=a[i]|a[t[0]]|a[t[1]]|a[t[2]];
                    b[i]=y;
                    cnt+=__builtin_popcountll(y);
                }
                if(cnt==k*n)break;
                d+=k*n-cnt;
                swap(a,b);
            }
        }
        assert(d%2==0);
        return d/2;
    }
    I ordinary() const{
        int d[M],q[M];
        I w=0;
        for(int s=0;s<n;s++){
            fill(d,d+n,-1);
            d[s]=0;q[0]=s;
            int h=1;
            for(int i=0;i<h;i++){
                int u=q[i];
                for(int v:G[u])if(d[v]<0){q[h++]=v;d[v]=d[u]+1;}
            }
            assert(h==n);
            for(int v=s+1;v<n;v++)w+=d[v];
        }
        return w;
    }
};

Graph graph;
int mod(int a,int m){int r=a%m;return r<0?r+m:r;}
struct Strip {
    int p,q,m,g,P,Q,t,r,s,E,H;
    array<int,12> u,v;
    vector<Cap> caps;
    void read(int a,int b){
        int z;
        cin>>p>>q>>r>>s>>z;
        assert(cin && p==a && q==b && 0<=z && z<=300);
        m=p+q;g=gcd(p,q);P=p/g;Q=q/g;t=P+Q;
        assert(-9<=r && r<=9 && -9<=s && s<=9 && P*r+Q*s==1);
        E=((m+3)/4+2)*t;
        int K=(m-1)*Q+t;
        H=2+(K-1+t-1)/t;
        u[0]=v[0]=0;
        for(int i=0;i<m;i++){
            if(u[i]<Q){
                u[i+1]=u[i]+P;v[i+1]=mod(v[i]+s,g);
            }else{
                u[i+1]=u[i]-Q;v[i+1]=mod(v[i]+r,g);
            }
            for(int j=0;j<i;j++)assert(u[i]!=u[j] || v[i]!=v[j]);
        }
        assert(u[m]==0 && v[m]==0 && (m>=5 || !z));
        caps.resize(z);
        for(auto& A:caps){
            int count;
            cin>>count;
            assert(cin && 0<count && count<=61);
            A.resize(count);
            for(auto& f:A)for(int& x:f){
                cin>>x;
                assert(cin && x>=0 && x<(count+m+2)/2);
            }
        }
    }
    I value(const Cap& A,const Cap& B,int L,int w){
        const int n=int(A.size()+B.size())+2*g*L;
        smallest=min(smallest,n);largest=max(largest,n);
        assert(2*t+1<=L);
        graph.init(n);
        auto label=[&](int i,int j){return i*g+mod(j,g);};
        auto left=[&](int x){
            return x<m? label(u[x],v[x]):(L+t)*g+2*(x-m);
        };
        auto right=[&](int x){
            return x<m? label(L+t-1-u[x],w-v[x]):(L+t)*g+2*(x-m)+1;
        };
        for(auto a:A)graph.face(left(a[0]),left(a[1]),left(a[2]));
        for(int i=0;i<L;i++)for(int j=0;j<g;j++){
            int x=label(i,j),y=label(i+t,j+s-r);
            graph.face(x,label(i+P,j+s),y);
            graph.face(x,label(i+Q,j-r),y);
        }
        for(auto a:B)graph.face(right(a[0]),right(a[1]),right(a[2]));
        graph.verify();
        I W=graph.distance_sum();
        if(graphs%101==1 || m==9){
            assert(W==graph.ordinary());ordinary_tests++;
        }
        for(int i=0;i<n;i++)if(graph.seen[i]==5)
            for(int j=i+1;j<n;j++)if(graph.seen[j]==5)assert(partner[i][j]!=-graph.tag);
        return W;
    }
    void catalogue(){
        for(int i=0;i<int(caps.size());i++)for(int k=0;k<int(caps.size());k++)
        for(int r0=0;r0<t;r0++)for(int w=0;w<g;w++){
            const auto& A=caps[i];const auto& B=caps[k];
            cout<<p<<' '<<q<<' '<<i<<' '<<k<<' '<<r0<<' '<<w<<' '<<A.size()<<' '<<B.size();
            for(int j=H;j<=H+3;j++){
                int L=2*E+r0+j*t;
                I W=value(A,B,L,w+j*(s-r));
                cout<<' '<<graph.n<<' '<<W;
            }
            cout<<'\n';
        }
    }
};
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int first,last;
    cin>>first>>last;
    assert(cin && first==3 && last==10);
    for(int m=first;m<=last;m++)for(int p=0;p<=m/2;p++){
        Strip x;
        x.read(p,m-p);
        assert(m>=9 || x.caps.empty());
        x.catalogue();
    }
    char extra;
    assert(!(cin>>extra) && cin.eof());
    cerr<<"PASS IPR graphs "<<graphs<<", orders "<<smallest<<" to "<<largest<<endl;
}
