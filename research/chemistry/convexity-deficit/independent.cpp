// Independent return computation using cells, Euler characteristic and
// unrounded integers. No input graph, interval partition or stored matrix.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <gmpxx.h>
using namespace std;
using cpp_int = mpz_class;
constexpr int width=9, rounds=143, W=width;
using Key=array<int,W>;
struct Forest {
    int v[2*W+1];
    Forest(){for(int i=0;i<=2*W;++i)v[i]=i;}
    int root(int i){return i==v[i]?i:v[i]=root(v[i]);}
    void join(int i,int j){v[root(i)]=root(j);}
};
// a is the vector of component labels at the old column, with blanks
// labelled 0. The new column has bit mask b and starts at height r.
bool step(const Key& a, int b, int r, Key& out){
    int n=*max_element(a.begin(),a.end());
    Forest F;
    int chi=n, linked=0;
    auto old=[&](int z){return (z>=0 && z<W)?a[z]:0;};
    for(int i=0;i<W;++i) if((b>>i)&1){
        int id=W+1+i, y=r+i;
        // Begin with an isolated hexagon. Each new common side
        // subtracts one, each newly completed 3-clique adds one.
        ++chi;
        int x=old(y), z=old(y+1);
        for(int j:{x,z})if(j){
            F.join(j,id);--chi;linked|=1<<(j-1);
        }
        if(x && z) ++chi;
        if(i && ((b>>(i-1))&1)){
            F.join(id-1,id);--chi;
            if(x) ++chi;
        }
    }
    if(linked!=(1<<n)-1)return false;
    int labels[2*W+1]={},new_count=0;
    out.fill(0);
    for(int i=0;i<W;++i) if((b>>i)&1){
        int& u=labels[F.root(W+1+i)];
        if(!u)u=++new_count;
        out[i]=u;
    }
    assert(new_count>=chi);
    return new_count==chi;
}
int main(){
    vector<Key> V={Key{1}};
    map<Key,int> index={{V[0],0}};
    vector<vector<pair<int,int>>> rows;
    vector<int> sizes;
    long long nnz=0, moves=0;
    for(int i=0;i<(int)V.size();++i){
        Key from=V[i];
        sizes.push_back(W-count(from.begin(),from.end(),0));
        map<int,int> freq;
        for(int b=1;b<(1<<W);b+=2)for(int r=-W;r<W;++r){
            Key to;
            if(!step(from,b,r,to))continue;
            auto j=index.emplace(to,(int)V.size());
            if(j.second)V.push_back(to);
            ++freq[j.first->second];++moves;
        }
        nnz+=(long long)freq.size();
        rows.emplace_back(freq.begin(),freq.end());
    }
    cout<<"columns "<<V.size()<<" arcs "<<nnz<<" moves "<<moves<<endl;
    assert(V.size()==1353 && nnz==802674 && moves==2066327);
    // Multiply by 24^9 per column and compute forwards from the singleton.
    // The Python verification rounds down, goes backwards and starts from
    // the terminal singleton.
    const int n=(int)V.size();
    vector<cpp_int> A(n),B(n);
    cpp_int weight[W+1];
    for(int k=0;k<=W;++k){
        weight[k]=1;
        for(int j=0;j<W;++j) weight[k]*=j<k?5:24;
    }
    A[0]=1;
    cpp_int den=1;
    for(int t=1;t<=rounds;++t){
        fill(B.begin(),B.end(),0);
        for(int i=0;i<n;++i)if(A[i]!=0){
            for(auto [j,c]:rows[i]){
                if(c==1) B[j]+=A[i];
                else     B[j]+=A[i]*c;
            }
        }
        for(int j=0;j<n;++j)A[j]=B[j]*weight[sizes[j]];
        den*=weight[0];
        if(t%20==0 || t==rounds)cout<<t<<" "<<A[0]*10000000000UL/den<<endl;
    }
    assert(A[0]>den && A[0]*10000000000UL>=den*10081927875UL);
    cout<<"PASS exact numerator "<<A[0]<<" denominator 24^"<<rounds*W<<endl;
}
