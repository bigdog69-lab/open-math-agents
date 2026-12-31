// Independent small-order check on the headerless planar_code stream
// written by buckygen -d -h Nd. Counts and W are computed exactly.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#ifdef NDEBUG
#error Build with assertions
#endif
using namespace std;
using I=int64_t;
using Bits=uint64_t;
constexpr int M=224;
struct Graph {
    int n;
    array<int,3> G[M];
    bool read(){
        unsigned char line[4*M];
        int m=fgetc(stdin);
        if(m==EOF){assert(feof(stdin) && !ferror(stdin));return false;}
        assert(m==n && 0<m && m<=M);
        assert(fread(line,4,n,stdin)==size_t(n));
        for(int i=0;i<n;i++){
            assert(line[4*i+3]==0);
            for(int j=0;j<3;j++){
                int y=int(line[4*i+j])-1;
                assert(y>=0 && y<n && y!=i);
                G[i][j]=y;
            }
            assert(G[i][0]!=G[i][1] && G[i][0]!=G[i][2] && G[i][1]!=G[i][2]);
        }
        return true;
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
int main(int argc,char**argv){
    assert(argc==2);
    Graph graph;
    I n=graph.n=atoi(argv[1]);
    assert(50<=n && n<=M && n%10==0);
    I hi=(n*n*n+1175*n-20100)/30;
    I count=0,peak=0,hits=0;
    while(graph.read()){
        I w=graph.distance_sum();
        if(count%1000000==0 || w>=hi)assert(w==graph.ordinary());
        assert(w<=hi);
        count++;
        peak=max(w,peak);
        hits+=w==hi;
    }
    cout<<"order "<<n<<" count "<<count<<" maximum "<<peak<<" maximizers "<<hits<<endl;
    assert(peak==hi && hits>=1);
}
