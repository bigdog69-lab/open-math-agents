// Integer checks of offset profiles for capped honeycomb cylinders.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif

using namespace std;
using I = int64_t;
using Profile = array<I,32>;
int p,q,g,t,r,s,E,K,C,D,n,m,h,L0;
int period(int a,int b){int c=a%b;return c<0?c+b:c;}
int site(int i,int j,int c){return 2*(g*i+period(j,g))+c;}
int index_of(int v){return v/(2*g);}
int label(int v){
    return period((r-s)*index_of(v)+t*(v/2%g)-v%2,m);
}
I height(int v){return 2*g*index_of(v)+(v%2)*(q-p);}
int eta(int L){return 2*p+2*g-2*g*L-m;}

struct Graph{
    vector<array<int,3>> adj;
    vector<int> degree,d,path;
    explicit Graph(int size):adj(size),degree(size),d(size),path(size){
        assert(0<size&&size<20000);
    }
    void join(int x,int y){
        assert(x>=0&&x<(int)d.size()&&y>=0&&y<(int)d.size()&&x!=y);
        assert(degree[x]<3&&degree[y]<3);
        for(int i=0;i<degree[x];i++)assert(adj[x][i]!=y);
        adj[x][degree[x]++]=y;
        adj[y][degree[y]++]=x;
    }
    void strip(int L){
        for(int i=0;i<L;i++)for(int j=0;j<g;j++){
            int x=site(i,j,0);
            join(x,x+1);
            if(i+p/g<L)join(x,site(i+p/g,j+s,1));
            if(i>=q/g)join(x,site(i-q/g,j+r,1));
        }
    }
    I sum(int x){
        int k=1;
        fill(d.begin(),d.end(),-1);
        path[0]=x;
        d[x]=0;
        I total=0;
        for(int j=0;j<k;j++){
            int u=path[j];
            for(int i=0;i<degree[u];i++){
                int v=adj[u][i];
                if(d[v]<0){
                    path[k++]=v;
                    total+=d[v]=d[u]+1;
                }
            }
        }
        assert(k==(int)d.size());
        return total;
    }
};

struct Cap{
    int a,id;
    Profile x;
};

Profile zero(int L,Profile *sum0=nullptr){
    Graph G(2*g*L);
    G.strip(L);
    Profile X{};
    int v0=site(D+t,0,0);
    set<int> seen;
    for(int v=v0;v<v0+2*m;v+=2){
        int k=label(v);
        assert(seen.insert(k).second);
        I y=G.sum(v);
        if(sum0)(*sum0)[k]=y;
        I b=2*height(v)+eta(L);
        X[k]=4*m*y-b*b;
        assert(abs(X[k])<100000000000LL);
    }
    return X;
}

vector<Cap> read_discs(bool verbose){
    vector<Cap> out;
    int maximum=0,minimum=20000;
    vector<int> ports(m);
    for(int &x:ports){cin>>x;assert(0<=x&&x<2*m);}
    Profile Z;
    zero(L0,&Z);
    int first=site(D+t,0,0);
    for(int id=0;id<n;id++){
        int a;
        cin>>a;
        assert(cin&&a>0&&a<=2000&&a%2==m%2);
        maximum=max(maximum,a);
        minimum=min(minimum,a);
        int N=2*g*L0;
        Graph G(N+a);
        G.strip(L0);
        for(int x:ports){
            int j;
            cin>>j;
            assert(cin&&0<=j&&j<a);
            G.join(x,N+j);
        }
        for(int j=0;j<3*a-m;j+=2){
            int x,y;cin>>x>>y;
            assert(cin&&x>=0&&y>=0&&x<a&&y<a);
            G.join(N+x,N+y);
        }
        for(int i=N;i<N+a;i++)assert(G.degree[i]==3);
        for(int i=0;i<2*m;i++)assert(G.degree[i]==3);
        Profile X{};
        for(int v=first;v<first+2*m;v+=2){
            int k=label(v);
            X[k]=4*(m*(G.sum(v)-Z[k])-a*height(v));
            assert(abs(X[k])<100000000000LL);
        }
        if(verbose&&(id<2||id+1==n)){
            cout<<"response "<<id<<" "<<a;
            for(int i=0;i<m;i++)cout<<" "<<X[i];
            cout<<"\n";
        }
        // The residue of the size modulo 2m, the offsets up to an
        // additive constant and their cyclic orientation suffice.
        I low=*min_element(X.begin(),X.begin()+m);
        for(int i=0;i<m;i++)X[i]-=low;
        Profile best=X;
        for(int j=1;j<g;j++){
            Profile candidate=X;
            rotate(candidate.begin(),candidate.begin()+j*t,candidate.begin()+m);
            if(candidate<best)best=candidate;
        }
        out.push_back({a,id,best});
    }
    int end;
    cin>>end;
    assert(cin&&end==-1);
    cout<<"discs "<<out.size()<<" sizes "<<minimum<<" "<<maximum<<endl;
    // Normalize by rotations through the torsion subgroup. All relative
    // rotations are still included in the loop over the right rim.
    map<pair<int,Profile>,int> used;
    vector<Cap> groups;
    for(auto &z:out){
        if(used.emplace(make_pair(z.a%(2*m),z.x),z.id).second)groups.push_back(z);
    }
    cout<<"distinct responses "<<groups.size()<<endl;
    return groups;
}

struct Cases{
    Profile Z;
    array<int,32> order{},beta{};
    int slope;
    bool by_lemma;
    Cases(Profile z,int c):Z(z){
        int v=period(c,2*h);
        slope=min(v,2*h-v);
        by_lemma=(slope==0||slope==h||2*slope<h||h%(h-slope)==0);
        for(int i=0;i<m;i++){
            int a=period(4*p*i+c,2*m);
            beta[i]=min(a,2*m-a);
            order[i]=i;
        }
        sort(order.begin(),order.begin()+m,[&](int i,int j){
            return pair<int,int>(beta[i],i)<pair<int,int>(beta[j],j);
        });
        assert(beta[order[0]]==slope);
        if(!by_lemma){
            int cnt=count(beta.begin(),beta.begin()+m,slope);
            assert(cnt==h);
        }
    }
};
I maxabs=0;
I visits[33],passes[4],fails=0,algebra=0,table=0;

void compare(const Cases& W,const Cap &A,const Cap &B,int twist){
    Profile raw{};
    int prev[64];
    I values[32];
    uint64_t used=0;
    int b=W.slope;
    assert(!W.by_lemma&&b>0&&2*b<64);
    visits[b]++;
    auto hit=[&](int i,int j,I x,I y,int test){
        assert(i!=j&&abs(x)<10000000&&abs(y)<10000000);
        I v=W.beta[i]+2*m*x,w=W.beta[j]+2*m*y;
        assert(v*v+raw[i]==w*w+raw[j]);
        maxabs=max(maxabs,max(abs(v),abs(w)));
        passes[test]++;
    };
    I first=0;
    for(int l=0;l<m;l++){
        int i=W.order[l],j=twist-i;
        if(j<0)j+=m;
        raw[i]=W.Z[i]+A.x[i]+B.x[j];
        I v=raw[i]+W.beta[i]*W.beta[i];
        if(!l)first=v;
        assert((v-first)%(4*m)==0);
        values[i]=(v-first)/(4*m);
        if(l<h){
            int r0=int(values[i]%(2*b));
            if(r0<0)r0+=2*b;
            uint64_t flag=uint64_t(1)<<r0;
            if(used&flag){
                int k=prev[r0];
                I x=(values[k]-values[i])/(2*b);
                hit(i,k,x,-x,0);
                return;
            }
            used|=flag;
            prev[r0]=i;
        }else{
            for(int l0=0;l0<l;l0++){
                int k=W.order[l0];
                I v0=values[k]-values[i];
                I a0=W.beta[i]-W.beta[k];
                if(a0&&v0%a0==0){
                    hit(i,k,v0/a0,v0/a0,1);
                    return;
                }
                I b0=W.beta[i]+W.beta[k];
                if(v0%b0==0){
                    hit(i,k,v0/b0,-v0/b0,1);
                    return;
                }
            }
        }
    }
    for(int t0=1;t0<=128;t0++)for(int d:{-t0,t0}){
        for(int j=0;j<m;j++){
            I offset=values[j]+I(d)*(m*d+W.beta[j]);
            for(int i=0;i<j;i++){
                I u=offset-values[i];
                for(int e:{1,-1}){
                    I v=W.beta[i]-e*(2*m*d+W.beta[j]);
                    if(v&&u%v==0){
                        hit(i,j,u/v,d+e*(u/v),t0==1?2:3);
                        return;
                    }
                }
            }
        }
    }
    if(fails++<10)cout<<"unresolved "<<A.id<<" "<<B.id<<" twist "<<twist<<" slope "<<b<<endl;
}

int main(int argc,char**argv){
    bool verbose=argc>1&&string(argv[1])=="--verbose";
    cin>>p>>q>>g>>t>>r>>s>>E>>K>>C>>D>>n;
    assert(cin&&p>0&&p<=q&&p+q<=32&&gcd(p,q)==g&&t==(p+q)/g);
    m=p+q;h=gcd(2*g,m);
    assert(p*r+q*s==g&&abs(r)<=m&&abs(s)<=m);
    assert(E==((m+3)/4+2)*t&&K==(q*q+g-1)/g+t&&C==K+t+E&&D==K+3*t+E);
    assert(n>0&&n<1000000);
    L0=2*(D+2*t);
    cout<<"indices "<<p<<" "<<q<<", m "<<m<<", g "<<g<<", h "<<h<<", prototype "<<L0<<endl;
    auto caps=read_discs(verbose);
    vector<vector<Cases>> cases(2*t);
    for(int z=0;z<2*t;z++){
        int L=L0+z;
        Profile F=zero(L);
        for(int i=0;i<m;i++)assert(F[(i+t)%m]==F[i]);
        for(int j=0;j<2*m;j++)cases[z].emplace_back(F,eta(L)+j);
        if(verbose){
            cout<<"free "<<L;
            for(int i=0;i<m;i++)cout<<" "<<F[i];
            cout<<"\n";
        }
    }
    for(int z=0;z<2*t;z++){
        int L=L0+z;
        int f=period((r-s)*(L+t-1)-1,t);
        for(size_t j=0;j<caps.size();j++){
            auto& B=caps[j];
            for(size_t i=0;i<=j;i++){
                auto& A=caps[i];
                auto& W=cases[z][period(A.a-B.a,2*m)];
                if(W.by_lemma){
                    algebra+=g;
                    continue;
                }
                for(int u=f;u<m;u+=t){
                    compare(W,A,B,u);
                    table++;
                }
            }
        }
        cout<<"residue "<<z<<" cumulative "<<table<<" unresolved "<<fails<<endl;
    }
    I N=caps.size();
    assert(N*(N+1)*m==table+algebra);
    assert(accumulate(passes,passes+4,I(0))+fails==table);
    for(int j=0;j<=m;j++)if(visits[j])cout<<"slope "<<j<<" tests "<<visits[j]<<"\n";
    cout<<"by lemma "<<algebra<<", by table "<<table<<", largest |x| used "<<maxabs<<"\n";
    cout<<"hit counts "<<passes[0]<<" "<<passes[1]<<" "<<passes[2]<<" "<<passes[3]<<endl;
    if(fails)return 1;
    cout<<"PASS "<<p<<" "<<q<<" all phases and cap responses\n";
}
