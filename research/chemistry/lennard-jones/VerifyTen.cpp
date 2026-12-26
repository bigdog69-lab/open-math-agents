// Second implementation of the ten-particle certificate.
// c++ -O3 -std=c++17 VerifyTen.cpp -lgmpxx -lgmp -o verify10 && ./verify10
//
// Force bounds use exact GMP rationals, with the square root rounded down
// in the distance argument of a decreasing force. The testing phase intersects
// affine constraints on the sum of the interior axial coordinates. This avoids
// discretizing that sum. Split the last widest interval, visit both halves,
// and count all sorted lists in the excluded leaves by dynamic programming.
#include <gmpxx.h>
#include <array>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <utility>
#include <vector>
#include <cstdint>

using Z = mpz_class;
using Q = mpq_class;
using I = std::int64_t;
using U64 = std::uint64_t;
using std::max;
using std::min;
constexpr int W = 128, M = 8;
constexpr I scale = 1000000, sub = 100000;
struct Interval { int lo, hi; };
using Side = std::vector<Interval>;
Q cube(Q q) { return q*q*q; }
Q square(Q q) { return q*q; }
Q F(Q q) { Q u = 1/cube(q*q); return u*(1-2*u)/q; }
I up(Q q) {
    q.canonicalize();
    if(q < 0 || q > 3) throw std::logic_error("bound out of range");
    Z rounded = (q.get_num()*scale+q.get_den()-1)/q.get_den();
    return rounded.get_si();
}
Q under_root(Q q) {
    // sqrt(q) to nine decimal places, rounded down
    Z unit = 1000000000;
    q.canonicalize();
    Z root = sqrt(Z((q.get_num()*unit*unit)/q.get_den()));
    Q out = Q(root)/unit;
    if(out*out > q || square(out+Q(1)/unit) <= q)
        throw std::logic_error("root mismatch");
    return out;
}

U64 sorted_count(const Side& s) {
    if(s.empty()) return 1;
    std::array<U64,W> counts{};
    counts[0]=1;
    for (auto h : s) {
        U64 sum=0;
        for (int k=0; k<W; ++k) {
            sum += counts[k];
            counts[k] = (h.lo<=k && k<=h.hi) ? sum : 0;
        }
    }
    U64 total=0;
    for(auto n : counts) total+=n;
    return total;
}
U64 choose(int n,int k) {
    U64 result=1;
    for(int j=1;j<=k;++j) result=result*(n-j+1)/j;
    return result;
}

struct Proof {
    I p, cap, slope, group[M+1], endpoint[W], ordinary[2*W];
    I better[8][2*W];
    int span[8]{}, start[8]{};
    U64 nodes=0, leaves=0;

    Proof(Q d,Q u) {
        Q rate = -u*F(u);
        p = 2*scale-up(2-rate);
        cap=up(u/10);
        slope=up(u*u*81/1000);
        for(int s=0;s<=M;++s) {
            Q target=square(u)*(Q(s)/100+Q(s*(s-1))/125);
            group[s]=up(under_root(target));
            if(square(Q(group[s])/scale)<target) ++group[s];
            if(square(Q(group[s])/scale)<target) throw std::logic_error("group bound");
        }
        for(int i=0;i<W;++i){
            Q t=1/cube(2*d*d*(1+Q(i)/W));
            if(t>=Q(1,4)) throw std::logic_error("endpoint envelope");
            endpoint[i]=up(t*(Q(1,2)-t));
        }
        auto bound=[u,this](Q r) -> I {
            return r<Q(5,4) ? cap : up(u*F(r));
        };
        for(int i=0;i<2*W;++i) ordinary[i]=bound(d*(1+Q(i)/W));
        for (int b=0;b<8;++b) {
            span[b]=std::array<int,4>{W/8,W/4,W/2,3*W/4}[b%4];
            bool convex = b<4;
            if(convex) while(d*(1+Q(start[b])/W)<Q(34,25)) ++start[b];
            Q inc = square(d)*(1-square(Q(span[b])/W))/(convex ? 2 : 4);
            for(int i=0;i<2*W;++i) {
                Q r=under_root(square(d*(1+Q(i)/W))+inc);
                better[b][i]=bound(r);
                if(better[b][i]>ordinary[i]) throw std::logic_error("nonmonotone table");
            }
        }
    }

    I cost(int i,const Side& other) const {
        I raw=0;
        for(auto y:other) raw+=ordinary[i+y.lo];
        I best=raw;
        for(int b=0;b<8;++b) for(size_t j=0;j<other.size();++j) {
            if(i+other[j].lo<start[b]) continue;
            I candidate=raw, largest=0;
            for(size_t k=j;k<other.size() && other[k].lo-other[j].lo<=span[b];++k) {
                int pos=i+other[k].lo;
                candidate-=ordinary[pos];
                candidate+=better[b][pos];
                largest=max(largest,ordinary[pos]-better[b][pos]);
                best=min(best,candidate+largest);
            }
        }
        return best;
    }

    // A lower bound (in units 1/(W*sub)) on the SUM of interior coordinates.
    // Each use of an affine upper bound is separately necessary.
    I need(const Side& a,const Side& b,int s) const {
        const I impossible=(M+1)*W*sub;
        I necessary=0;
        for(int j=int(a.size());j>=0;--j) {
            I lhs=W*p;
            for(int k=0;k<j;++k) lhs-=p*(a[k].hi+1);
            if(lhs<=0) continue;
            for(auto y:b) lhs-=W*endpoint[y.lo];
            for(int k=j;k<int(a.size());++k) {
                int x=a[k].lo, h=a[k].hi;
                lhs-=W*(endpoint[x]+cost(x,b));
                for(int i=0;i<j;++i)
                    lhs-=h==W-1 ? W*cap : min(W*cap,slope*(h+1-a[i].lo));
            }
            if(lhs<=0) continue;
            if(s==0) return impossible;
            int deep=int(a.size())-j;
            auto constrain=[&](I constant, int varying){
                I gap=lhs-constant;
                if(gap<=0) return;
                if(!varying) necessary=impossible;
                else necessary=max(necessary,(gap*sub)/(varying*slope));
            };
            for(int varyA=0;varyA<=1;++varyA){
                I base=varyA ? 0 : s*W*(scale/16);
                constrain(base+deep*W*group[s],varyA);
                // Use the affine bound for the first h points of the suffix.
                int h=0;
                while(true){
                    constrain(base+(deep-h)*s*W*cap,varyA+h);
                    if(h==deep || a[j+h].hi==W-1) break;
                    base+=s*slope*(a[j+h].hi+1);
                    ++h;
                }
            }
        }
        return necessary;
    }

    U64 check(Side a,Side b,int s) {
        ++nodes;
        if(need(a,b,s)+need(b,a,s)>s*W*sub){
            ++leaves;
            return sorted_count(a)*sorted_count(b);
        }
        int width=0,pos=-1;
        bool right=false;
        for(int side=0;side<2;++side) {
            const auto& v=side?b:a;
            for(int k=0;k<int(v.size());++k){
                int diff=v[k].hi-v[k].lo;
                if(diff>=width) { width=diff; pos=k; right=side; }
            }
        }
        if(width==0) throw std::logic_error("unresolved profile");
        auto& v=right?b:a;
        int mid=(v[pos].lo+v[pos].hi)/2;
        auto before=v;
        for(int k=0;k<=pos;++k) v[k].hi=min(v[k].hi,mid);
        U64 below=check(a,b,s);
        v=before;
        for(int k=pos;k<int(v.size());++k) v[k].lo=max(v[k].lo,mid+1);
        return below+check(a,b,s);
    }

    void run(){
        U64 total=0;
        int roots=0;
        for(int l=0;l<=M/2;++l) for(int r=l;l+r<=M;++r) {
            ++roots;
            U64 n=check(Side(l,{0,W-1}),Side(r,{0,W-1}),M-l-r);
            if(n!=choose(W+l-1,l)*choose(W+r-1,r))
                throw std::logic_error("box coverage mismatch");
            total+=n;
        }
        if(roots!=25 || 2*leaves!=nodes+roots) throw std::logic_error("bad tree");
        std::cout<<"OK. Nodes "<<nodes<<" leaves "<<leaves<<" profiles "<<total<<std::endl;
    }
};
int main(){
    Proof(Q(19,20),Q(97,100)).run();
    Proof(Q(97,100),Q(99,100)).run();
    Proof(Q(99,100),Q(1001,1000)).run();
}
