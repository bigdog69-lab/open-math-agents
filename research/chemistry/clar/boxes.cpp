// Exact Clar coefficients for all rectangular subboards of a fixed height.
// Run a positive zeta transform and then an antichain transform per layer.
// One coefficient uses w GMP limbs. The input order fixes the number of layers.
#include <gmpxx.h>
#include <cassert>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <string>
#include <array>
#include <cstdint>
#include <chrono>
using namespace std;
using Key=uint64_t;
struct Shape{ Key x;int pop,rect; };
struct Cover{ int idx,prev; };
struct Box{
    int a,b,m,last,w;
    vector<Shape> states;
    vector<size_t> start;
    vector<mp_limb_t> data;
    vector<Cover> covers;
    vector<int> chosen;
    int H=0;
    void gen(int i,int cap,int area,Key x){
        if(i==a){
            int t=0;
            Key y=x>>cap;
            if(y==((Key(1)<<a)-1))t=cap;
            states.push_back({x,area,t});return;
        }
        for(int len=0;len<=cap;len++)
            gen(i+1,len,area+len,x|(Key(1)<<(len+a-1-i)));
    }
    Box(int a,int b):a(a),b(b),m(a*b),last(2*m+b),chosen(b+1,-1){
        assert(a>0&&b>=a&&a+b<=63&&m<=140);
        // For every subset of P, projections to P have at most 1+2*last
        // choices per element (absent or one of last levels, with a bit).
        mpz_class u;mpz_ui_pow_ui(u.get_mpz_t(),1+2*last,m);
        w=(mpz_sizeinbase(u.get_mpz_t(),2)+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
        gen(0,b,0,0);size_t storage=0;
        {
            unordered_map<Key,int> index;index.reserve(2*states.size());
            vector<vector<Cover>> row(m);
            for(int id=0;id<(int)states.size();id++){
                auto [x,area,t]=states[id];
                auto inserted=index.emplace(x,id);assert(inserted.second);
                start.push_back(storage);storage+=(area+1)*w;
                if(t>=a)chosen[t]=id;
                int j=a;
                for(Key y=x;y;y&=y-1){
                    int k=__builtin_ctzll(y);--j;
                    if(k==0||(x&(Key(1)<<(k-1))))continue;
                    int len=k-(a-1-j);
                    assert(len>0&&len<=b);
                    Key v=x-(Key(1)<<(k-1));
                    int pred=index.at(v);assert(states[pred].pop==area-1);
                    row[j*b+len-1].push_back({id,pred});
                }
            }
            for(auto &r:row)covers.insert(covers.end(),r.begin(),r.end());
        }
        assert(states[0].pop==0&&states.back().pop==m);
        for(int j=a;j<=b;j++)assert(chosen[j]>=0);
        cerr<<a<<" by "<<b<<" ideals "<<states.size()<<" covers "<<covers.size()
            <<" limbs "<<w<<" MiB "<<(storage*sizeof(mp_limb_t)/(1<<20))<<endl;
        data.assign(storage,0);data[0]=1;
    }
    void step(Cover c,int shift){
        auto from=data.data()+start[c.prev],to=data.data()+start[c.idx]+shift;
        const int n=w*states[c.idx].pop;
        auto carry=mpn_add_n(to,to,from,n);
        assert(!carry);
    }
    void layer(){
        for(auto p:covers)step(p,0);
        for(int j=a;j<=b;j++){
            // Output after the zeta step. Restriction to the j-column
            // rectangle is automatic for its lower interval of ideals.
            if(H<j||H>j+2*a*j)continue;
            const int ix=chosen[j];
            assert(states[ix].pop==a*j);
            cout<<a<<" "<<j<<" "<<H;
            auto q=data.data()+start[ix];
            mpz_class v;
            for(int k=0;k<=a*j;k++){
                mpz_import(v.get_mpz_t(),w,-1,sizeof(mp_limb_t),0,GMP_NAIL_BITS,q+w*k);
                cout<<" "<<v.get_str(16);
            }
            cout<<"\n";
        }
        if(H==last)return;
        for(auto it=covers.rbegin();it!=covers.rend();++it)step(*it,w);
        H++;
    }
};
int main(int argc,char**argv){
    assert(argc==3);ios::sync_with_stdio(false);cin.tie(nullptr);
    auto start=chrono::steady_clock::now();
    Box F(stoi(argv[1]),stoi(argv[2]));
    for(int h=0;h<=F.last;h++){
        F.layer();
        if(h%25==0||h==F.last)cerr<<"h "<<h<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
