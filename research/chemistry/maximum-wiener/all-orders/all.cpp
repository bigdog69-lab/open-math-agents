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
I desired(I n,int m){
    if(m==5)return n*n*n+1175*n-20100;
    if(m==6){
        if(n%6==2)return n*n*n+27*n*n+156*n-4352;
        if(n%6==0 || n%6==4){
            if(n%12==0 || n%12==4)
                return n*n*n+24*n*n+336*n-(n%12?7192:7128);
            return n*n*n+15*n*n+1068*n-(n%12==6?22788:22756);
        }
        assert(false);
    }
    return n*n*n+15*n*n+1068*n-22788;
}
bool equality(int p,int m,int n){
    if(m==5)return true;
    if(m!=6)return false;
    if(n%6==2)return p==3;
    if(n%12==0 || n%12==4)return p==2;
    return p==1;
}
struct Strip {
    int p,q,m,g,P,Q,t,r,s,E,H;
    array<int,10> u,v;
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
        if(m<=6 || graphs%8191==1 || graphs%8191==0){
            assert(W==graph.ordinary());ordinary_tests++;
        }
        I D=desired(n,m)-(m==5?30:36)*W;
        assert(equality(p,m,n)?D==0:D>0);
        return D;
    }
    I check(){
        I sequences=0,eq=0,initial=graphs;
        int mincap=M,maxcap=0;
        array<I,3> minimum;
        minimum.fill(10000000000LL);
        for(auto const& A:caps){
            mincap=min(mincap,int(A.size()));maxcap=max(maxcap,int(A.size()));
        }
        for(auto const& A:caps)for(auto const& B:caps){
            for(int r0=0;r0<t;r0++)for(int w=0;w<g;w++){
                int n0=2*g*(2*E+r0)+int(A.size()+B.size());
                int low=m==5?50:218;
                int start=0;
                while(n0+start*(2*m)<low)start++;
                while(n0+(start-1)*(2*m)>=low)start--;
                int h=max(start,H);
                assert(-12<=start && h<24 && n0+start*2*m>=low);
                sequences++;
                bool same=equality(p,m,n0);
                eq+=same;
                array<I,4> d{};
                for(int j=start;j<=h+3;j++){
                    int L=2*E+r0+j*t;
                    I D=value(A,B,L,w+j*(s-r));
                    assert(same==(D==0));
                    if(j>=h)d[j-h]=D;
                }
                for(int i=0;i<3;i++){
                    assert(d[0]>=0);
                    if(!same)minimum[i]=min(minimum[i],d[0]);
                    for(int k=0;k<3-i;k++)d[k]=d[k+1]-d[k];
                }
                assert(d[0]==48*m*m*(m-(m==5?5:6)));
            }
        }
        assert(sequences==I(m)*I(caps.size())*I(caps.size()));
        cout<<p<<' '<<q<<" caps "<<caps.size();
        if(sequences){
            cout<<" sizes "<<mincap<<' '<<maxcap<<" H "<<H;
            cout<<" sequences "<<sequences<<" equal "<<eq<<" graphs "<<graphs-initial;
            if(sequences!=eq)cout<<" other minima "<<minimum[0]<<' '<<minimum[1]<<' '<<minimum[2];
        }
        cout<<endl;
        return sequences;
    }
};
int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int first,last;
    cin>>first>>last;
    assert(cin && 3<=first && first<=last && last<=9);
    I groups=0;
    for(int m=first;m<=last;m++)for(int p=0;p<=m/2;p++){
        Strip x;
        x.read(p,m-p);
        groups+=x.check();
    }
    char extra;
    assert(!(cin>>extra) && cin.eof());
    cout<<"PASS widths "<<first<<" to "<<last<<", sequences "<<groups<<", graphs "<<graphs;
    if(graphs)cout<<", orders "<<smallest<<" to "<<largest<<", also checked by ordinary BFS "<<ordinary_tests;
    cout<<endl;
}
